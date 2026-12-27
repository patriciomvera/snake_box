import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s2400873 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15435907174) (lf 155655) (lf 155655)) (lf 62125695688745) (lf 132505178546321) (lf 3309863)) (node (lf 5301985295) (lf 1396146674501730326) (lf 136903761928345) (lf 3162467)) (node (lf 10470252682) (lf 70922862534705) (lf 9150634525732254580904) (lf 95667712540696)) (node (lf 3288670247) (lf 14564335817) (lf 13872528070710125199416) (lf 136351119769646))) (node (node (lf 4764852231) (lf 106114751783057) (lf 7852433491) (lf 3506487)) (node (lf 14026940557) (lf 35737953542169) (lf 1810649) (lf 3244397)) (node (lf 1286297) (lf 1663171) (lf 1080994217999302828) (lf 95667980976156)) (node (lf 3154485291) (lf 113263322349706) (lf 2007229) (lf 12885729344))) (node (node (lf 92918464454791) (lf 3691421747) (lf 1540279456911474710) (lf 3178821)) (node (lf 117110136348821) (lf 136902151184565) (lf 2007269) (lf 3187075)) (node (lf 1417379) (lf 56630151028807) (lf 132507057856689) (lf 12215148598)) (node (lf 3288702989) (lf 44535523139655) (lf 3350935) (lf 1597546))) (node (node (lf 7453250302387237781643) (lf 7852236853) (lf 66526426865689) (lf 3539279)) (node (lf 100615582834823) (lf 4362575925) (lf 62129454243881) (lf 95667175669776)) (node (lf 88858040197222780681601030) (lf 127008023044231) (lf 66528306159669) (lf 933923)) (node (lf 1360113478899417102) (lf 62127843434513) (lf 3490077) (lf 15369683030)))) (node (node (node (node (lf 1335431) (lf 16107044970) (lf 1335431) (lf 1335431)) (lf 35737416605713) (lf 5839167571) (lf 3408175)) (node (lf 113811198697611) (lf 101167352135846) (lf 23220420682) (lf 3457383)) (node (lf 1279072873654419468) (lf 1441222253865304112) (lf 1630362445917470794) (lf 13087473688)) (node (lf 3825606697) (lf 8560262142083443769480) (lf 136905641238745) (lf 113261912113206))) (node (node (lf 79187223900077411688054791) (lf 132504104607917) (lf 14564368595) (lf 3391803)) (node (lf 3422724115) (lf 66524816023577) (lf 1859683) (lf 3457393)) (node (lf 1581209) (lf 1646787) (lf 62129722695729) (lf 113260167282716)) (node (lf 7181000715) (lf 7315497035) (lf 16443482301) (lf 131954281152576))) (node (node (lf 1138699) (lf 7717969971) (lf 118211661586583) (lf 3293509)) (node (lf 1677910023) (lf 136901614182553) (lf 1612345848116297766) (lf 3383707)) (node (lf 1482925) (lf 47834057990151) (lf 132506990739632) (lf 13825064995)) (node (lf 12684992683) (lf 1504246261309030414) (lf 3514795) (lf 1597554))) (node (node (lf 774704907479523466) (lf 12148170901) (lf 119311441764505) (lf 3424599)) (node (lf 819738705199775878) (lf 4094009373) (lf 66528037642281) (lf 113259361976336)) (node (lf 127005338443943) (lf 1646665) (lf 16712114389) (lf 100067235512366)) (node (lf 97318524510351) (lf 14027448525) (lf 3440927) (lf 14362230870)))) (node (node (node (node (lf 1597579) (lf 136355548954736) (lf 1597579) (lf 1597579)) (lf 62125695639569) (lf 7718232147) (lf 3522863)) (node (lf 44531361882121) (lf 1515577) (lf 6241755165) (lf 3309929)) (node (lf 19193315342) (lf 12953559217) (lf 1941613) (lf 15369175064)) (node (lf 12416524455) (lf 7181295691) (lf 136905574121688) (lf 126456051843126))) (node (node (lf 11208351879) (lf 132504104607889) (lf 14832836821) (lf 3522875)) (node (lf 12013707411) (lf 106115288719541) (lf 125359560868002) (lf 3506547)) (node (lf 352291) (lf 1745097) (lf 70926084153393) (lf 126454307012636)) (node (lf 94569476931722) (lf 14832738507) (lf 8658034753) (lf 13826023502))) (node (node (lf 5033517067) (lf 98968060313746) (lf 118761685827734) (lf 3342663)) (node (lf 3691175955) (lf 9150449853405299277976) (lf 127558852821190) (lf 3506559)) (node (lf 1368103) (lf 98531217821735768159698950) (lf 64329148424243) (lf 1876003)) (node (lf 15906250925) (lf 113813078204559) (lf 3391755) (lf 13825253454))) (node (node (lf 1140973575) (lf 16443187381) (lf 136903762043081) (lf 3391835)) (node (lf 10330573028832560988180) (lf 12953559197) (lf 132506789404841) (lf 126453501706256)) (node (lf 127005875364007) (lf 5973352521) (lf 2039929) (lf 113261375242286)) (node (lf 96768768688270) (lf 16174948559) (lf 3178789) (lf 868453)))) (node (node (node (lf 2617319431) (lf 97318524526737) (lf 117661972979906) (lf 3359031)) (node (lf 10035389090457605750792) (lf 35737953558553) (lf 1810637) (lf 3457387)) (node (lf 19193315342) (lf 614467) (lf 16175177933) (lf 10201481240)) (node (lf 15637881001) (lf 113813212455051) (lf 136904768684216) (lf 136351656640566))) (node (node (lf 13356032135) (lf 8855301943827497320592) (lf 9003002018649834406036) (lf 3473729)) (node (lf 15944596496403) (lf 136902151184567) (lf 958565) (lf 3252619)) (node (lf 1400995) (lf 1876181) (lf 13577312604388730732592) (lf 136349911810076)) (node (lf 4094009387) (lf 15906611405) (lf 3187075) (lf 1876163))) (node (node (lf 10403045515) (lf 3557187605) (lf 48934106603545) (lf 3408207)) (node (lf 5838659591) (lf 21072674866) (lf 127008761233574) (lf 83572547584016)) (node (lf 30239724199943) (lf 127008023060679) (lf 1666395641519685682) (lf 868387)) (node (lf 26941189349415) (lf 114363102445710) (lf 3424531) (lf 131955220676686))) (node (node (lf 3154239499) (lf 31339772796951) (lf 136903762026649) (lf 3539291)) (node (lf 12416393353) (lf 1581121) (lf 136905372803241) (lf 136349106503696)) (node (lf 8486322024707362447522) (lf 14027399367) (lf 70926621024345) (lf 126455514972206)) (node (lf 35737416622125) (lf 14027432081) (lf 3309861) (lf 933989))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131956831289446) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 35737416622097) (lf 16174948497) (lf 3244331)) (node (lf 96216999387275) (lf 1396146124410372118) (lf 9150562459341049888920) (lf 3359079)) (node (lf 10403070090) (lf 1441187618913452080) (lf 9150666052578913616040) (lf 100065759117336)) (node (lf 3825541159) (lf 15638077641) (lf 13872528070710125068344) (lf 105565330604086))) (node (node (lf 2617434119) (lf 132504104607919) (lf 7852466261) (lf 3522871)) (node (lf 14027202705) (lf 66524816023605) (lf 1810641) (lf 3342701)) (node (lf 1286289) (lf 1728707) (lf 1974385) (lf 100066027552796)) (node (lf 7181017131) (lf 1679437) (lf 1941725) (lf 15369502784))) (node (node (lf 756688309946753158) (lf 7717953587) (lf 1540279456911376406) (lf 3195205)) (node (lf 954862087519248530) (lf 136901614280857) (lf 1892455) (lf 3219847)) (node (lf 1417385) (lf 56630687899719) (lf 132507057660081) (lf 12885426211)) (node (lf 7315267629) (lf 43435743043599) (lf 3416479) (lf 16107044931))) (node (node (lf 15944059559947) (lf 93091568025198314593337364) (lf 66526426767385) (lf 3293521)) (node (lf 118209782161559) (lf 4362575917) (lf 66527500755017) (lf 100065222246416)) (node (lf 88859811084653856798556166) (lf 7896134315035445444742) (lf 64329148440629) (lf 1335410)) (node (lf 1360113478899384334) (lf 62127843418129) (lf 3522845) (lf 126458199326806)))) (node (node (node (node (lf 1597575) (lf 933994) (lf 1597575) (lf 1597575)) (lf 62126769446957) (lf 63227757764691) (lf 3440943)) (node (lf 113811198697607) (lf 101167352135830) (lf 23220338762) (lf 3506535)) (node (lf 1279072875734867988) (lf 1441222253865271344) (lf 1630362445917470762) (lf 113259898847256)) (node (lf 7046832169) (lf 1663051) (lf 136905641238713) (lf 117659958689846))) (node (node (lf 9597689991) (lf 132503030833297) (lf 14832804051) (lf 3440955)) (node (lf 3422740499) (lf 66524279021593) (lf 63229100089443) (lf 3482023)) (node (lf 1581201) (lf 1679555) (lf 70926084186193) (lf 117658213859356)) (node (lf 90068884478223274941366282) (lf 7315529805) (lf 134156258083004) (lf 12885835840))) (node (node (lf 1006739467) (lf 7717937171) (lf 118761685926086) (lf 3342661)) (node (lf 3691192343) (lf 7084382990303170461848) (lf 1612345848116068390) (lf 3408255)) (node (lf 1876141) (lf 56630687883271) (lf 132506990543024) (lf 13825761358)) (node (lf 15906218155) (lf 1504245711217672206) (lf 3547567) (lf 16643981379))) (node (node (lf 918820095555379338) (lf 16443154611) (lf 14564384969) (lf 3473751)) (node (lf 963853893275631750) (lf 11658630518499183001628) (lf 108807751488355205353373736) (lf 117657408552976)) (node (lf 100616656707719) (lf 5436416071) (lf 16712114357) (lf 105564793733166)) (node (lf 97318524477583) (lf 132505178595533) (lf 3473695) (lf 136353804124246)))) (node (node (node (node (lf 1335443) (lf 16643981426) (lf 1335443) (lf 1335443)) (lf 62126769446929) (lf 5839151123) (lf 3211569)) (node (lf 10035244958226898321416) (lf 35737953558581) (lf 1567303803253391388) (lf 3342697)) (node (lf 19193315342) (lf 12953526449) (lf 62129722712141) (lf 126454038577176)) (node (lf 15637749927) (lf 5302214667) (lf 136905574121656) (lf 12214681654))) (node (node (lf 13355835527) (lf 7084346957107568115856) (lf 16443449557) (lf 3244349)) (node (lf 12013723795) (lf 136901614297269) (lf 827491) (lf 3178869)) (node (lf 417827) (lf 1876169) (lf 70926083956785) (lf 10469851164)) (node (lf 95668988559498) (lf 15906480331) (lf 8657969217) (lf 14362001475))) (node (node (lf 9814001136676590682123) (lf 1482805) (lf 118211594469526) (lf 3424585)) (node (lf 5838659603) (lf 4094058539) (lf 127558852821158) (lf 3539327)) (node (lf 30239724216359) (lf 118211393167559) (lf 63228563054643) (lf 1876131)) (node (lf 15906349229) (lf 114363102478534) (lf 3457291) (lf 15369617486))) (node (node (lf 3154255887) (lf 9002857885867424759956) (lf 136903762043033) (lf 3440987)) (node (lf 10330573028832560988168) (lf 12685058205) (lf 136904835915977) (lf 9664544784)) (node (lf 127005338427527) (lf 7047094345) (lf 70926621122665) (lf 117659421818926)) (node (lf 96768768655502) (lf 14027448465) (lf 3195173) (lf 1876074)))) (node (node (node (lf 4764803079) (lf 132503030849709) (lf 116562394103954) (lf 3408183)) (node (lf 9731956873) (lf 66524816023607) (lf 1810589) (lf 3506539)) (node (lf 19193315342) (lf 680003) (lf 16175177901) (lf 136349643374616)) (node (lf 15637749897) (lf 113263389532354) (lf 1121530463204868280) (lf 13087801408))) (node (node (lf 13745036271623) (lf 8855301943827497287824) (lf 1761367) (lf 3506497)) (node (lf 29139004497941) (lf 136901614297257) (lf 1876195) (lf 3375481)) (node (lf 1466531) (lf 1026937276964864194) (lf 13577380161132188794928) (lf 11677319203)) (node (lf 3020251149) (lf 15906480269) (lf 3195139) (lf 15435874371))) (node (node (lf 11476787339) (lf 7852171315) (lf 66526426882121) (lf 3440975)) (node (lf 5838921751) (lf 21072674858) (lf 1908841) (lf 85771570872336)) (node (lf 56628540203047) (lf 127008023109831) (lf 1666395090623021106) (lf 1335402)) (node (lf 26941189349391) (lf 113813011087502) (lf 3490067) (lf 13825359950))) (node (node (lf 5301723147) (lf 31339772698647) (lf 16711885001) (lf 3244381)) (node (lf 14564139161) (lf 35738222010417) (lf 132506789159081) (lf 85772107743256)) (node (lf 8486285992611741450374) (lf 14564270279) (lf 70926621024313) (lf 11677810734)) (node (lf 26941189365777) (lf 132505178579089) (lf 3326245) (lf 1876082))))) (node (node (node (node (node (lf 1138823) (lf 15435972710) (lf 1138823) (lf 1138823)) (lf 62126769446959) (lf 8855378520966094717072) (lf 3309867)) (node (lf 113809185431687) (lf 101717107859607) (lf 190221686292554) (lf 3408231)) (node (lf 1286173) (lf 11806492703664571351088) (lf 59930564976683) (lf 105563317338136)) (node (lf 2751782921) (lf 15638143177) (lf 13872496542763149099064) (lf 12214362166))) (node (node (lf 4764917767) (lf 132503030849681) (lf 5973385237) (lf 3211577)) (node (lf 7674638247921714299016) (lf 35737953443865) (lf 1777873) (lf 3285391)) (node (lf 1581213) (lf 1859779) (lf 70926084186217) (lf 105563585773596)) (node (lf 3154468875) (lf 5436448843) (lf 1941693) (lf 126456722931776))) (node (node (lf 900812294115631238) (lf 63225475784723) (lf 1540278906820018198) (lf 3227973)) (node (lf 1237015) (lf 136902151184553) (lf 56631493189671) (lf 3416479)) (node (lf 1482921) (lf 47833655336967) (lf 132506789224625) (lf 12886237248)) (node (lf 7315365933) (lf 1504246261309063238) (lf 3449251) (lf 16107724912))) (node (node (lf 24740957921293) (lf 12416622771) (lf 14564384981) (lf 3359063)) (node (lf 118209782145171) (lf 4362575901) (lf 66527500754985) (lf 105562780467216)) (node (lf 88859811120682653817520134) (lf 8486430125394151096454) (lf 13724904574675183108148) (lf 16643981347)) (node (lf 1360112928808026126) (lf 62127843385361) (lf 3359007) (lf 14362165334)))) (node (node (node (node (lf 1204363) (lf 16643981418) (lf 1204363) (lf 1204363)) (lf 35737416572945) (lf 7718215763) (lf 3457327)) (node (lf 783705509597364358) (lf 101167352037526) (lf 1810525) (lf 3539303)) (node (lf 1279072875734867980) (lf 106115557171377) (lf 1630362445917274154) (lf 117657945423896)) (node (lf 7046897705) (lf 5302231115) (lf 136905641107641) (lf 12214640694))) (node (node (lf 13355786375) (lf 132504104607913) (lf 16443416787) (lf 3473723)) (node (lf 5570224147) (lf 94300641436780481776877608) (lf 106993846205060452603936802) (lf 3391859)) (node (lf 105563586494608) (lf 1745091) (lf 70926084186161) (lf 10469810204)) (node (lf 96218878664843) (lf 7315628109) (lf 3129472) (lf 136352327729216))) (node (node (lf 2885804043) (lf 92487031301390908245950482) (lf 972895731106496662) (lf 3162439)) (node (lf 5838675991) (lf 9150449853405433594024) (lf 1612345298024710182) (lf 3441023)) (node (lf 1876149) (lf 98530627489893313900199942) (lf 132506722107568) (lf 14362001443)) (node (lf 12685025453) (lf 114912858300615) (lf 3383707) (lf 16644595832))) (node (node (lf 1171471) (lf 12685090997) (lf 16711885015) (lf 3490135)) (node (lf 10330428896601853558792) (lf 12953559221) (lf 136905372803303) (lf 9664503824)) (node (lf 127005875314855) (lf 7047028807) (lf 16443416757) (lf 11677491246)) (node (lf 792729753094504590) (lf 14027448521) (lf 3490079) (lf 15435874405)))) (node (node (node (lf 1597587) (lf 91882494582086001678942224) (lf 7718199315) (lf 3162419)) (node (lf 10035389073414974177288) (lf 31339772813337) (lf 1810645) (lf 3391851)) (node (lf 2342934) (lf 106115490054320) (lf 62129722712109) (lf 10201415704)) (node (lf 12416589993) (lf 7181262859) (lf 136905573990584) (lf 131953610063926))) (node (node (lf 11208417415) (lf 8855301943827497320616) (lf 14564368533) (lf 3350935)) (node (lf 14161207443) (lf 106115288719529) (lf 860261) (lf 3277173)) (node (lf 811043) (lf 1745101) (lf 13577380161132188991568) (lf 131951865233436)) (node (lf 1417261) (lf 14832771277) (lf 1729453183464243264) (lf 14362894422))) (node (node (lf 9597722763) (lf 3825639475) (lf 1777753) (lf 3342667)) (node (lf 47832446984211) (lf 172627352502314) (lf 1044962122311188646) (lf 3277185)) (node (lf 56628003282983) (lf 127007486189767) (lf 1666395641519816786) (lf 15435874339)) (node (lf 8707709976289488486540) (lf 936862535504150670) (lf 3457297) (lf 126457662455886))) (node (node (lf 5301739535) (lf 1499191) (lf 16711885013) (lf 3473755)) (node (lf 12416393367) (lf 12684992669) (lf 136904835915945) (lf 131951059927056)) (node (lf 127005875298439) (lf 5436416009) (lf 70926621122617) (lf 11677769774)) (node (lf 96218677297294) (lf 132505178595473) (lf 3227941) (lf 16107044965)))) (node (node (node (lf 1543626759) (lf 106114751783081) (lf 1744981) (lf 3424567)) (node (lf 11879456911) (lf 31339772715033) (lf 14832803997) (lf 3539307)) (node (lf 10537345169) (lf 811075) (lf 132507057627309) (lf 10469269532)) (node (lf 8560118009301034123400) (lf 927853687049044106) (lf 2007277) (lf 113262583201856))) (node (node (lf 22541666230281) (lf 8855301943827363070096) (lf 48934106488855) (lf 3522881)) (node (lf 46731190542357) (lf 136901614297241) (lf 1908965) (lf 3424633)) (node (lf 1859747) (lf 1630279) (lf 13577380161131920359472) (lf 11678277678)) (node (lf 7315234859) (lf 8707854109071898132620) (lf 3293443) (lf 15436636262))) (node (node (lf 13624270987) (lf 4094107701) (lf 48934106505241) (lf 3457359)) (node (lf 47832446984199) (lf 21072592938) (lf 66528037642343) (lf 9663963152)) (node (lf 56628003266567) (lf 118211393151111) (lf 2007157) (lf 16107044899)) (node (lf 25841409253391) (lf 1712209) (lf 3424537) (lf 136353267253326))) (node (node (lf 3154239495) (lf 1396146674501828646) (lf 14564270233) (lf 3318163)) (node (lf 7969822186296669536392) (lf 70922862567481) (lf 136904835670185) (lf 10200834072)) (node (lf 8486322021408760414342) (lf 15638012103) (lf 66527500640313) (lf 131953073193006)) (node (lf 35737416622121) (lf 16174948553) (lf 3162407) (lf 16643981413))))) (node (node (node (node (node (lf 1204359) (lf 136354877866086) (lf 1204359) (lf 1204359)) (lf 62125695688721) (lf 1728595) (lf 3359023)) (node (lf 113811198713999) (lf 828762948696850582) (lf 23220420690) (lf 3424615)) (node (lf 51131384569869) (lf 1441222253865304120) (lf 58830516477995) (lf 10201096216)) (node (lf 7046766631) (lf 15638012041) (lf 13872528070709319761976) (lf 13087719478))) (node (node (lf 4765048839) (lf 106114751766673) (lf 7852499029) (lf 3359035)) (node (lf 1204243) (lf 66524816023593) (lf 14765719760) (lf 3375473)) (node (lf 1253521) (lf 11953940565911115726914) (lf 62129722695761) (lf 13087506460)) (node (lf 7181033515) (lf 6241755211) (lf 16443613405) (lf 12885770304))) (node (node (lf 900812294652502150) (lf 3691405331) (lf 119311441649815) (lf 3260741)) (node (lf 1677910035) (lf 136902151184537) (lf 1612345848116297798) (lf 3359103)) (node (lf 1876137) (lf 56630687948871) (lf 132506990739664) (lf 1597603)) (node (lf 11879686315) (lf 1504246261309063182) (lf 3482023) (lf 933955))) (node (node (lf 42333143965709) (lf 12685058227) (lf 136903762043093) (lf 3408215)) (node (lf 118209782145159) (lf 4094074909) (lf 66528037642313) (lf 13087408144)) (node (lf 100617059377319) (lf 8486466154191170060422) (lf 13724918087123332661300) (lf 16644333688)) (node (lf 97318524510375) (lf 12396716465226540220488) (lf 3408159) (lf 131955757547606)))) (node (node (node (node (lf 1335435) (lf 16107061360) (lf 1335435) (lf 1335435)) (lf 62126769446953) (lf 63227623530515) (lf 3506479)) (node (lf 927820697673220230) (lf 100617260679318) (lf 6241820701) (lf 3228009)) (node (lf 8117414155484147122316) (lf 12953559225) (lf 1630361895557480490) (lf 10201374744)) (node (lf 11879653543) (lf 7181279307) (lf 136904835801273) (lf 15369420854))) (node (node (lf 10134610055) (lf 132503030800529) (lf 14295916693) (lf 3506491)) (node (lf 10109185075051545919507) (lf 94300641436780481642561560) (lf 106994141352965631956762658) (lf 3424627)) (node (lf 319523) (lf 1679561) (lf 70926084153425) (lf 15369207836)) (node (lf 95669055742114) (lf 14027432139) (lf 8658034801) (lf 13825065027))) (node (node (lf 5033287691) (lf 100617462112403) (lf 118761685926038) (lf 3211591)) (node (lf 47832447000599) (lf 9150418326558640242840) (lf 128108608413863) (lf 3473791)) (node (lf 1026919682631073954) (lf 98531217821732469624815622) (lf 1085497268139327664) (lf 14362632278)) (node (lf 11879686285) (lf 114912858267791) (lf 3424519) (lf 117661569302606))) (node (node (lf 1140973579) (lf 12416622741) (lf 14564384921) (lf 3539287)) (node (lf 10330573011789929414664) (lf 12953559213) (lf 132506789404873) (lf 15369109520)) (node (lf 100617059360903) (lf 4899528713) (lf 1117027413064843444) (lf 13087653934)) (node (lf 96768768688294) (lf 132505178595529) (lf 3522847) (lf 15436914790)))) (node (node (node (lf 873787397950750854) (lf 106114751783085) (lf 118211795902611) (lf 3506485)) (node (lf 10035389090457605750796) (lf 35737953558569) (lf 14832803997) (lf 3441003)) (node (lf 2342926) (lf 581699) (lf 13429734148748914294828) (lf 131951596797976)) (node (lf 15637815465) (lf 99740291179273090748661770) (lf 1121530463204868280) (lf 12214747190))) (node (node (lf 13355901063) (lf 8855234388183685070992) (lf 16443416725) (lf 3375425)) (node (lf 14161436819) (lf 106115288719513) (lf 893029) (lf 3342709)) (node (lf 1368227) (lf 1876173) (lf 13577380161132188991536) (lf 10469916700)) (node (lf 3288703019) (lf 15906513101) (lf 3162371) (lf 1876035))) (node (node (lf 13624254603) (lf 4094074931) (lf 66526426882133) (lf 3359055)) (node (lf 3691175943) (lf 172627352502314) (lf 127558852591782) (lf 3309953)) (node (lf 56628540153895) (lf 113812943986823) (lf 1666395641519816754) (lf 15436374118)) (node (lf 1433647) (lf 114363102478478) (lf 3391763) (lf 13825294414))) (node (node (lf 43433863553039) (lf 31339772796967) (lf 14564368537) (lf 3490139)) (node (lf 14563877015) (lf 864795044384964764) (lf 136905372803273) (lf 9664610320)) (node (lf 6715398561535624495238) (lf 99135754527527676485877768) (lf 66528305946681) (lf 15369355310)) (node (lf 1450033) (lf 16174948557) (lf 3260709) (lf 16108003440)))) (node (node (node (lf 2617368583) (lf 132503030849705) (lf 6241820755) (lf 3473719)) (node (lf 14026940559) (lf 66524279136281) (lf 14832738461) (lf 3178861)) (node (lf 12953297049) (lf 1630403) (lf 15906480301) (lf 10940022812)) (node (lf 1400875) (lf 112163810721930) (lf 2007261) (lf 117660629778496))) (node (node (lf 40133852274697) (lf 1466419) (lf 1540279456911474758) (lf 3547567)) (node (lf 99516339658901) (lf 106115288703129) (lf 1941733) (lf 3449251)) (node (lf 10773348927599370633250) (lf 47834058006599) (lf 132507057856721) (lf 12214255651)) (node (lf 4094042157) (lf 1695823) (lf 3326211) (lf 868419))) (node (node (lf 13624500363) (lf 7852204085) (lf 66526426882073) (lf 3490127)) (node (lf 118207768879251) (lf 1548349) (lf 62129454243913) (lf 10939924496)) (node (lf 56628540137479) (lf 127007486173319) (lf 66528306159701) (lf 16107462768)) (node (lf 1360113478899417126) (lf 44535523123217) (lf 3391773) (lf 14362124374))) (node (node (lf 5301723143) (lf 1396146674501828630) (lf 16711884953) (lf 3514795)) (node (lf 10470252690) (lf 70922862567473) (lf 8855486620552901755048) (lf 10939990040)) (node (lf 1384489) (lf 13490512009) (lf 13872528070710125199448) (lf 11677876270)) (node (lf 26941189333009) (lf 14027399313) (lf 3211559) (lf 16644874360))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x205610382130ed5 0x205437082050dc9 0xc5c18e84c6902b 0x4bc09a84c8902f) (w 0x206e1c0833a9033 0x20761ed837907ad 0x1a0a40fc33d098d 0x1b242f246838d92)) (q (w 0x182a410c6370bcb 0x18da411c6870d7e 0x208418448258d92 0x18f62e5863c9043) (w 0x17b418585c90c75 0x1af635f86bc8c77 0x15fa303c6c90c0d 0x1b1c2d6482789ba))) (q (q (w 0x1b2436345cd8b9a 0x189e36486269053 0x4fc324867d0bf1 0x171c344482b864e) (w 0x1bc2417c4cd105b 0x20a435d483180e6 0x20ce41385ad1053 0xf6241ac1930a05)) (q (w 0xebc40d4837805e 0x1a9a41dc3d91073 0x172c2f7483d8d92 0x1b4c420c117107f) (w 0x56c0ef48438b5a 0x211e102830a908b 0x1b4a424c6d10b59 0x17be2f785ad0b96)))) (q (q (q (w 0x212e30686ab0bd5 0x1cd2426c0db0229 0x314145484f85ca 0x20ee41d83da90a3) (w 0x1bc2429c1a703c1 0xf6242ac6eb06b6 0x1b0430a485787e6 0x93609f824d0be2)) (q (w 0x140230ac29b04f9 0x45a42cc37d099e 0x189c31b485b9096 0x217e18382d710bb) (w 0x1912430c4ed0a91 0x218e193867b0d72 0x5a432c17109a5 0x1972433c7b50e9e))) (q (q (w 0x19fc32f465d8d56 0x17162e2861c8cbf 0x179c30ec6c50c51 0x1e6c3a2801690d3) (w 0x21ae1ad83d28e8b 0xcea366c6cd0b59 0x21be24c886d892a 0x3fa438c5c70c19)) (q (w 0x1e0a07fc101001a 0xfa419d41018502 0x21d63d1879d10e7 0x1d4e19d8753002d) (w 0x186631b86c90c31 0xa04364c5c90c41 0x1afc33448778bda 0x110c43cc5e90cd3))))) (q (q (q (q (w 0x21f62e285e890f7 0x21fe2f686c90505 0x1d063c38741002d 0x1834440c6ab0d9d) (w 0x172c30848838b5a 0x22160d681f08c23 0x1e7c3c5829b0fd5 0x22260b8828e910f)) (q (w 0x1992445c5c90bd9 0x1b0c2f94665904a 0x53a446c13f0c4a 0x1724307488f842e) (w 0x53a2e4c5ed03c6 0xc9a2f6c7e10e9e 0x17042fd474f8c82 0x87444745c1827e))) (q (q (w 0x4dc09d828e8bf7 0xc7c1918452911f 0x224e11183149123 0x19c244ac61d0c35) (w 0x226633388978d8a 0x129a44dc87d0221 0x13dc437833b07ee 0x22762ca85990ad2)) (q (w 0xf6244fc35b07b1 0x16c43f548a186a6 0x1ec43e9886e9147 0x1eb2452c3f107fa) (w 0x17aa453c5af0b66 0x22ae1e488a98cba 0x22b63f384ed0fc5 0x135a457c5190a95)))) (q (q (q (w 0x19aa458c16909e2 0x22d626588b3905a 0x18342e385eb0231 0xf4c02e808c8c1b) (w 0xc7c1b348b787b2 0x22ee43d81189173 0x7d245ec6bf0cb5 0xd9c02f88bf82e2)) (q (w 0x230604483d907ae 0x1b1a461c4111009 0x1b1e2d68309104a 0x1cda412c2e50e61) (w 0xc9426c48c585ca 0x137426548c7863e 0x18ee31d81189193 0x1cf639e876f002d))) (q (q (w 0x223e448888f002d 0x1d2e3d8874b002d 0x78a061c2690185 0x105c22742698c1a) (w 0x5ea234c4690c1b 0xe0c280417b826e 0x942465c54b0a92 0x8740f948cd84d6)) (q (w 0x19fc36848cf82ce 0x23462f781188da3 0x234e25e84c10b25 0x23561c083850a99) (w 0xb3a46bc5c70d51 0xc2a46cc1430292 0x1afc35748db8406 0x50c0a482cc91bb)))))) (q (q (q (q (q (w 0x5e60c8817891bf 0x113618f83230899 0x161a470c6c50c35 0x18dc18348e38d76) (w 0x239e42e82d891cb 0x1b042db48e9860e 0x4fc00185f111d7 0x23be2af858291db)) (q (w 0x152a478c6c50d59 0x69c0f248f383ee 0x16e42db800291eb 0xf5c1bc88b88b6f) (w 0x71c0d845b987b6 0x23e6362860891ef 0xa6c38d48fb8c52 0x69c3c048fd8532))) (q (q (w 0x24061f7833a91ff 0x18c2481c24905b9 0x56c26645cb8b96 0x241614d830a8c63) (w 0x195a483c55d0aad 0x171c31c4657907a 0x5440cf81f48b8f 0x171e2e386a88c73)) (q (w 0x1f32354c89504f9 0x15ba41ec79b0536 0x226c13f48958866 0xa7c484c0cb1137) (w 0x1ab647c86ac9217 0x7c247cc6ab0d31 0x92416c490d831e 0x24460d3850c921f)))) (q (q (q (w 0x186c34ac6c50d29 0x245615a83149227 0xb6a2a1c5430a41 0x170e2e182df0c52) (w 0x142435786bf0d2d 0x172c16b46af8aaa 0x24662778546922f 0x1bd248dc3f1094d)) (q (w 0x81448ec77d0406 0x205448e491f83ae 0x248614f87ac923b 0x113c1a984650675) (w 0xd4c228492388a6 0xf34228492588d6 0xcec214842b094e 0x16aa1e6c9251246))) (q (q (w 0x1afc343492784e2 0x5ec0c8828a9253 0x24b61ad83da9257 0x1e743cd83ed10e9) (w 0x24be218833a90eb 0x8f2498c35307a5 0x65c28049338292 0xcea49ac5470a96)) (q (w 0x114a49bc46508d6 0x11ec19d493986ba 0x238647086709277 0xa3a479c51111e5) (w 0x50c168493d847e 0x2506215833a927f 0x8e611d81430471 0x8ee3d284ab0f4d))))) (q (q (q (q (w 0x16624a1c55d0b21 0x66427f494589b6 0x14324a3c5910b2a 0xfb4439494991f2) (w 0x18b443881e090e7 0x25361f883d29297 0x5a495c92b051d 0x190237fc7090dfe)) (q (w 0x1906193800311d6 0x2f405c803f0076 0x23b2475c0f101e6 0xcea4a7c241048e) (w 0x136c2c9495187fa 0x240e47d890292a7 0xd8a4aac4e10991 0x6642ca495786f6))) (q (q (w 0x186418549598b22 0x1da403986e28c33 0x257643c844092b7 0x17ea4afc0cd0229) (w 0x93c14549618562 0x179a2fdc5fb12c2 0x20a42c149618d8a 0x225c36545838b5a)) (q (w 0x258e2d684851053 0x259601e82ab01e5 0x92424388e104fd 0xe4c32048e18822) (w 0xde426b4967871a 0x21a416d49698706 0x113a4b6c95f12d7 0x48c202496f88da)))) (q (q (q (w 0x25c619a8331094e 0x11e016837f008d 0x19c24b9c4ed0a99 0x122408a867192c2) (w 0x104c204864092c3 0x11f423b833a92eb 0x7dc26d854c88fb 0x25de154830b0b0e)) (q (w 0x254249dc4751275 0xe44244495187ee 0x1a64355867492f3 0x25ee1ad84528d33) (w 0x22da486c90d03e9 0x19524bec3d90062 0xc1cb85bf0c6a 0x1c041548586872f))) (q (q (w 0x9fc364866c8cab 0x21f643e827e8d93 0x21e408c497f822a 0x4524c1c4411303) (w 0x261606d887b90f6 0x19b24c3c18f02f5 0x110c368c5ad0da2 0x1b2e36585ac9313)) (q (w 0x1a22325c64b064d 0x137426385ad1102 0x14fc2c846898efa 0x19b633f866c9103) (w 0x1b4a4c5c3dd0789 0x26362d682dd0b96 0x1b4c311c63f0c45 0x113a4c7c5ad04fe))))))) (q (q (q (q (q (q (w 0xf4a4c8c44b006e 0xf6a4c9c3d70066 0x265649c835d005e 0x112a4cbc3f11325) (w 0xd9a4ccc99106ca 0x251a1b3c3d31326 0x11b4253499b88da 0xa2c01a817a933b)) (q (w 0xedc253499f8512 0x220425349a18772 0xaa409387009347 0x1aec29b8587102a) (w 0x131a4d2c76b0d4e 0x19a422049a789ba 0x26ae05a828a9353 0x13d426981910b31))) (q (q (w 0x26be0b684d2935b 0x191419349b189ea 0x134c01c83628c8b 0xd7c26c49b389a2) (w 0x134441a84d8936b 0x18a436286ca906b 0x16424dbc2db0c53 0xc41ec49b989da)) (q (w 0x26f60c984fe9377 0x13aa324c649064d 0x26fe26384cd030e 0x19da4e0c46d1331) (w 0x1a243bc46778cfe 0x18a631482d88d13 0x270e3bc89a70ef9 0xc52343c8bd0d0d)))) (q (q (q (w 0x20a424348bd85be 0xd1c1e248298b5a 0x271e1ad844a938b 0x45a4e4c4ed0a8d) (w 0xa6418549cb80ea 0x1d44558116939b 0x274615c8594939f 0x942058c0b10185)) (q (w 0x4dc0bb40c38276 0x946260856e82ef 0xd8a258c13d0961 0xc8c20d4363863e) (w 0x6be09c81ae8837 0x10620d8c1390361 0x4dc0be44198646 0x15be25e885882fb))) (q (q (w 0x6ca1b2c31f06c9 0xc841cf41b38272 0x148625f8520873f 0xe6a1cec3210739) (w 0xc841d0439b8642 0x20e619088388743 0x140a27fc4bd09fd 0x12f42804503897a)) (q (w 0x216609d88cc8a03 0x5e2466c2f91239 0x130444a4179826e 0x23de09c88f6912b) (w 0x6aa48ec31f12ad 0x16bc41341ab8262 0x159625c8564904f 0xd421a7c317069d))))) (q (q (q (q (w 0x12d42754351862e 0x159e25c856689d7 0x145a0b0c12f02c1 0x4bc0b24517896e) (w 0x58e097816282cb 0x12ba1a6c3170699 0x4d425644af826a 0x11a606f8468895b)) (q (w 0x9322a1c4bf0a85 0x4c2fd424d8266 0x125e24b89708bf7 0x23021cbc319072d) (w 0x224449148c18022 0x255e18c89669247 0x22724b3c31b12e9 0x22441e6489d91a6))) (q (q (w 0x16f62de8002879b 0xa2dfc5bf0005 0x173c01440038b76 0x16ee2e980528053) (w 0x2ba029c5d100a5 0x175c05745cf8bb6 0x2be2ec80ae8ba3 0x4fa2e9c5f1027d)) (q (w 0x17d409f45d78be6 0x176e2fb813e8bb3 0x98a09fc5f9027d 0x190c19342638c2e) (w 0xc9e32383268be3 0x16b21bbc65306ed 0x1b3c2d645f38da6 0x17d636a85b48b5b)))) (q (q (q (w 0x177a2dac6d70b69 0x1b1402945df8d8a 0x174636285d080a7 0xa22eec6bf0bb9) (w 0x1afc05740298d7e 0xdde35f8376815f 0x16ea2eac6ab0ba9 0x19fc2f045bb8d56)) (q (w 0x173e33f85ce8bc3 0x1a022f1c63f0bc5 0x1b0432645f78d82 0x17f636085fc8bf3) (w 0x175a001c6c30005 0x1b0c2f845d78d86 0x185e35c868e8be3 0x19122ecc6b90bb1))) (q (q (w 0x1a942ed463f8d72 0xc9e35283268bb7 0x16f2321c67d0cc5 0x19f432445bd8cfa) (w 0x16fe31a85be8c8b 0x5a09bc137002d 0x4e400b413d827a 0x4ee09d80168273)) (q (w 0x5a0a0c141002d 0x1d8c00b46358eae 0x19263af80168c8f 0x5a326c71f002d) (w 0x1d6c00b46538ece 0x5e36f80168cc7 0x53a004c009029d 0x4c0a7400f801e)))))) (q (q (q (q (q (w 0x53e3a3814e8027 0x12b2257c31d095d 0x12cc25744ad863a 0x12b625984ac895f) (w 0x15ba258c4bb0961 0xc9409e456f8326 0x53e3dc814e827b 0x18d22a1c3b70a85)) (q (w 0x1f2432346358f7a 0x19263e286488c8f 0x194a326c7270c99 0x1f0433146538f9a) (w 0x5e37380168cc7 0x131a33ec0051181 0x115c322467f9166 0x9cc009468188b6))) (q (q (w 0x1a9644b86ca8d1f 0x195622a846f0ca9 0x122a355c33d07a5 0x1afe36586b9912e) (w 0xb62360c3911389 0x257c38046c38c3a 0x3c004813a8d8b 0x1b4e17283068d9f)) (q (w 0x152a36ac39112c5 0xaa418546d78772 0x138c272882a8dbf 0x1c05a892a89c7) (w 0x1d1e2e686368e3f 0x24d23abc6c30bcd 0x22a408b475b8a32 0x1d43b1c3cb0ebf)))) (q (q (q (w 0xe7a3b3c12b0dc2 0xf641e987b980ba 0x1a9635284889183 0x9324b1c7470615) (w 0x68c12649718312 0x2716445811492eb 0x2439e49d39092 0xf1a39ec00f0026)) (q (w 0x275603a875f8ebe 0x275e03a83e10ebd 0x1b124ecc06d022d 0x117c4d446c58252) (w 0xa4445e49a98bd2 0x233646686c6917b 0xf124edc18f0511 0x19dc34549dd867a))) (q (q (w 0xe441a384c7090a 0x277e3a383068d17 0x257c4f0c671090d 0xf624f1c1290e02) (w 0x279602e80051172 0x27a61b389e7873e 0x21b63b7877710d9 0x33422086650615)) (q (w 0x1dac380845f0552 0x48c0928121102a 0x255c22d843e8ccb 0x45c06980d90786) (w 0x2124336888b13a6 0x27ae36588970916 0x274a4bfc24912fd 0x27be22789ed818a))))) (q (q (q (q (w 0x26a24f8c0c508a1 0x104436289a9819a 0x21424f9c1290e02 0x191434849f5847e) (w 0x117c06689828d23 0x27e6478855493ef 0x27ee39d877513d5 0x19aa4fec0cd0881)) (q (w 0x12ac21f850911f2 0x27fe2088391068e 0x27da500c4ab0ef1 0xb944ef4a0380ea) (w 0x3344ae895e940b 0x281e20889fa92bb 0x281c4f7c9ef0ee5 0xb944664a098ee2))) (q (q (w 0x1c844f988cd8ed6 0x19963be84110cca 0x282448d83f313de 0xfcc33249ef894e) (w 0x129c50387711236 0x1dec1c886be8ccb 0x1e044f784070ee2 0x1ddc19d841d10da)) (q (w 0x270a4f7c77f0ede 0x114419e835b1402 0x1b344e98929018a 0x1dcc4f7891b0ef6) (w 0x1ddc19d841d0cca 0x21b43bf87810ede 0x4ac4e586e08ccb 0x2576208895c9387)))) (q (q (q (w 0x119423b87730e02 0x1ddc19d866508aa 0x1dca332c77f0ede 0x28143b549ef8822) (w 0x101424b812b0e42 0x1654148886d094e 0x1ddc19d84750ad2 0x1daa24bc6650ede)) (q (w 0xb7c18785cd11ca 0xa4424b88810b56 0x11d425385690b2a 0x21b43b787770676) (w 0x9244c744978cca 0xae438087690196 0x14f23b4c2910252 0x1dac40a830b0b8e))) (q (q (w 0x164414884db0ed2 0xfcc3be85690b2a 0xf743bf84971236 0xcec23a886d094e) (w 0x125e332876f0eee 0x1c7a2e3c2b90b31 0x1b7c3804665816e 0x494090876b102a)) (q (w 0x1b8450187008dbf 0x121a38fc1230242 0x27ac44b8769891e 0x2334390486d8d96) (w 0x18f441f86df1386 0xfe41fb877d0be6 0x1dc424b8499094e 0xcc22946df8f02)))))))) (q (q (q (q (q (q (q (w 0x239626d8546919b 0x134a39ec7770e79 0x12ac28449eb82a2 0x16fe2df86509403) (w 0x127624e849f0675 0x112a24fc5c10d45 0x106a501c33d080e 0x281e228844b016a)) (q (w 0x1342504c4ef09a1 0xde42a34a0b86b2 0xe0c2a44a0d86fa 0x741e54a0f8a96) (w 0x1342508c3490886 0xecc1ce4a13867a 0x28560628114873b 0x142250bc33d08a1))) (q (q (w 0x1a8250cc3ad074e 0x2c407e46178c2e 0x13641be84d28163 0x239647284c69437) (w 0x255a1b0c36108a1 0xd1c21f40d981b2 0x2876105813e92af 0x287e1988379140d)) (q (w 0x28861988359140d 0x2872511c4070ab1 0x160c18586450ac2 0xaa427484e711de) (w 0x1db43ba876b134a 0x1b3435e85cd0e76 0x272a274c5f30c7a 0x1c8424786e113c2)))) (q (q (q (w 0x104409089fb024e 0xcd43c087730906 0x270c3b54583892e 0x212435e888b0caa) (w 0x14642a384db0d9a 0xc2a477c4a50f02 0x13a415486550a52 0x11bc38084550ed6)) (q (w 0x17cc31e86cd0d7a 0x1df4424888b1386 0xe8c36f858311de 0x1e043bf83bf092e) (w 0x1c7c436872089d3 0x1cec3ba87730822 0x129a2c1c7810efe 0x13a42c1846b143e))) (q (q (w 0x12341c886a489d3 0xf1a274c77b09d2 0xa4418345839152 0x1a962ae85928cab) (w 0x180e2ec86030355 0x5da36fc2b90629 0x1c7e26984d10072 0xa3c14682650185)) (q (w 0x20e6214883890db 0xcea477c4f70675 0x13424d2c47108ce 0x13cc50549c389e6) (w 0x282e073836093f7 0x2876268837b1365 0x11e624084790675 0x120621883b51035))))) (q (q (q (q (w 0xd40c8828502ed 0x164a26ac45109aa 0x155240dc56b0566 0x1662512c6cd11ba) (w 0xcd424b4a278576 0xec44ce4a298662 0xe2c2454a2b875e 0x28be208848a945b)) (q (w 0x1dca4eec3dd13b9 0x28c619e8347140e 0x2052519c3dd094d 0x14f425386c507f2) (w 0x1ddc43784971466 0x27745034a358ede 0x197c51a8773133a 0x173442486a71116))) (q (q (w 0x28a43bd839109d2 0x1df43b7877710de 0x13a426d84ed09e6 0x28cc50983c493bb) (w 0x197c20886d5091a 0xe444ee877f1092 0x1b563b784b10ef6 0x21bc19e898b1339)) (q (w 0x1b543b98a2109aa 0x12c43bb88490cbe 0x16643bd83910ede 0x145a26ac4e913ba) (w 0x149c0de89bf0c2e 0x142428783730756 0x24a434a83c5098e 0x212436686cb0cbe)))) (q (q (q (w 0x13543bc84ab1462 0x1dd43bd83911452 0xdce3bf84e90ae2 0x255a26ac3910ef5) (w 0x19b44fe45278822 0x11fc38084551092 0x185e23687730822 0xdce3bf837309d2)) (q (w 0x152a274c6d10a4d 0x32c08a46d187ba 0x255e1c586aa8dab 0xd9a4c5c35b09a1) (w 0x131a4dfc3d306f6 0x121a4eec33d0956 0x175c3094a13880e 0x20dc2284215842a))) (q (q (w 0x15a44a3461386ba 0x13b40bd48378662 0x96c2b3494789f2 0xcea12dc5550ab6) (w 0x10444144a318ad2 0xdc01680fc9053 0xd4c503402d9172 0x193a51bc331146b)) (q (w 0xbb439e4a398be2 0x83c2e04a3b85de 0x55c2644a3d8416 0x36c08c4a3f89ca) (w 0x290e01881769483 0xec44974a458572 0x291e1be83d2925f 0x2402524c0e5089d)))))) (q (q (q (q (q (w 0xfbc498490187d6 0x292e0ca854c9263 0xd6c43587b907b1 0x29361c583da8f73) (w 0x26d24a0c3b11281 0x10a420d49b582ea 0x114405a89c6949f 0xe1441a4a5186b6)) (q (w 0xb242cc4a5389a2 0xd544e14a5589ea 0x295e0c781769387 0x122a52cc4110881) (w 0xf641c5835b13de 0x104421f49ef87ae 0x297626e853c94b7 0x260e06684111305))) (q (q (w 0x297e1a98613116d 0xcf43bc84ab0d11 0x28a443983d913de 0x1dbc3bb83730ee2) (w 0x17cc41f811700da 0x185c3c088490cee 0xa2230bc77f0ef6 0x1b1c3b54689847e)) (q (w 0x16242d582df1476 0x152c2a381f7032e 0x11ec49d886f0a32 0x1dbc3bb8a2910e6) (w 0x25f24f7c3730ee2 0xf6426c8a3b813a 0x28a4439854b06b6 0x16aa530c76f0eee)))) (q (q (q (w 0x8cc0a481cd04a2 0x1dcc24189f3024e 0x151c49a819714c2 0x21bc28c84b10a96) (w 0x1ddc5148873092e 0x1e041b987710ede 0x230224bc77f13de 0x125c4f7c32f06f6)) (q (w 0x1dc451488730c2e 0x125e3b7877706e6 0x123451b88290ee5 0x125c253877f10de) (w 0x1dbc3bb8a2910e6 0x151a1b9c3730ee2 0x185e27b84978b46 0x29862538a2990de))) (q (q (w 0x166a531c56b0b29 0x10444f14a658ad6 0x238606788e093c7 0x1dac09589d70dc1) (w 0x1dc426a83730b66 0x12ac33f44d58efa 0x1de43bd83470a4e 0x1dfc2a384db09da)) (q (w 0x24ec23685190ee6 0x19fe3bb876f08aa 0x151c3bcc5a70b21 0x19fc5304a6789ee) (w 0x19fe3b887770ede 0xd3c032801b0125 0x192c155864f0b82 0x123c1ef85850be2))))) (q (q (q (q (w 0x12241e382530aba 0x19743b3873d0b56 0x130c44b86bd0baa 0x7dc0cb82290622) (w 0x179c2f485eb0722 0x272c3bd854b126a 0x24dc03a83a30a32 0x1dcc38087210dc2)) (q (w 0x27cc09481250256 0x136c1c2886f0efe 0x1db43ba87770ede 0x1e042d8876b0e76) (w 0x1dfa2f8c45506e6 0xdcc2d8876b13e6 0x151c28c89370ee6 0x1e043bb876f0be2))) (q (q (w 0x225c4bc877a8be3 0x123437089cb0bce 0x1dac2f884a70256 0x1dc433f87810b62) (w 0x27522f8c4d506e6 0xf743b8877b0722 0x13542f884030dc2 0xcec1dc854689ab)) (q (w 0x17a433489fc8773 0x25743bf45f18d8a 0x11b423f87730e02 0x25f426c467f88aa) (w 0x1464258893506b6 0x1dfc4f98773126e 0xfc409587770ede 0x1dac26a85af0efa)))) (q (q (q (w 0xdcc33f87810b62 0x16bc3be83f113de 0x13541b9867f0f02 0x28dc4f187728cff) (w 0x123426a867f0efe 0x129c3b7877710de 0x299c3be473b8cfe 0x21bc39d876b0b66)) (q (w 0x19fc253876f0eee 0x255c221473b86e6 0x17a444b86690912 0x117c36280cd0bce) (w 0x4ac3808a5f0ee6 0x1e042d8876b0252 0x129c246886f0e76 0x1dbc3bb867f06e6))) (q (q (w 0xd4074473b89aa 0xae4258845109b2 0x20dc2ca8a5106b6 0x1d9e2b487770ede) (w 0x16544ac8a4509b1 0x96c2548569106e 0xe2c19e86b507b6 0x11742458445064e)) (q (w 0x17c444b88f10cd2 0x10442f385e90922 0x1dcc36289e3019a 0x10743b687750ece) (w 0x21cc2d787810efe 0x49439081290e02 0xfc43be85b30ed6 0x1ddc33f83730e76))))))) (q (q (q (q (q (q (w 0x134212dc4d50ede 0xfa449d437389da 0x17c612585b689ab 0x151a33fc2c50b31) (w 0x68c28546c58b12 0xe140cb85028e43 0xd405a81368e77 0x1db61ae84508ecf)) (q (w 0x7c23b7c2a90f31 0x10a441d4775833e 0x1dde49c835d08a2 0x129a3bdc08907ad) (w 0xeac28b4781893a 0x7e40fe813e9273 0x4c007874092fb 0x7ac52b47418f1e))) (q (q (w 0x243a049e38062 0x27ce11281f08e83 0xf6a522c21b03e1 0x5f40fa4a578112) (w 0x23dc0fa4a5f921a 0x6c40f74a6183e6 0x22ee06688ba94cf 0xe7a534c16909a5)) (q (w 0x226421f4a6b875e 0x1e3c3a048998916 0x29b60c9817c8e83 0x152a537c16903dd) (w 0x20b44724a71839a 0x29ce0a881e291cb 0x165a53ac1cf00d1 0x184453945978aba)))) (q (q (q (w 0x112c3b3845094e7 0x29de124827e8ecf 0x29e60a1821b1195 0x114253dc54503e1) (w 0x2cc09d4a7d949e 0x29ae53583d894ff 0x20e61ec883908a1 0x114c227837b06c9)) (q (w 0x6e60dc88ec9503 0x7d2541c1710519 0x297a542c139026e 0xf641eb835b00be) (w 0x13640c98176950f 0x69c0ef4a8989a2 0x1aa635482d89517 0x78247dc8fb05ad))) (q (q (w 0xd6c26c49039206 0x2a261ad8a88951b 0x5760ae815511d9 0x1ffa547c2490ab1) (w 0x28e41a64a9191a6 0x23c42ac4a39862e 0x2a5630881de9527 0x1fba54bc24904f9)) (q (w 0x2a6625d84bd1316 0x25ea4e6c2051399 0x20e61ad892d1072 0xc7618e84b311d9) (w 0x12f425f85470fed 0xe141be845092f7 0x9b418782ca9537 0x79254ec59512b2))))) (q (q (q (q (w 0x115450b48fb91f6 0xc401984d8942f 0x1a260a88688953f 0x77a550c4ed09a5) (w 0xd544374aa382a2 0x24f60a8893c954b 0x22e2553c3b1073d 0xdec45c4aa986fa)) (q (w 0x18c03288ec9557 0x2abe27b8546955b 0x1ba2558c3e1139d 0xf22559c08100e6) (w 0xf8429e4ab5868e 0x2ae606d8440956f 0x1e7248bc9170be5 0x8843d54abb8102))) (q (q (w 0x243234abd8dee 0x2255fc7fb001e 0x1b3a560c21d042e 0x7ba561c21d042e) (w 0x3c0048139026e 0x1d12562c013029e 0x1e8c004800f0026 0x2b2650d8362958f)) (q (w 0x2b2e3d283470f3d 0x2b360ca819103dd 0x7d2567c51b14f1 0x2a6c2804ad182de) (w 0x2b4e4a8854c9537 0x2ab256ac31303e5 0xe441e24ad78076 0x2b661c883c6878b)))) (q (q (q (w 0x2b6e528858f1315 0x259a56ec4ab0f21 0x3a21c6c393071a 0x7ca1c9c44f1322) (w 0xcea56fca9f02e6 0x7ca570c3f907fe 0x26f2571c02f006a 0x2b962c98595070a)) (q (w 0x2b340f9805b0361 0x2b360ca81910286 0x129a573c4dd0a6d 0x15ac2c84ae992a2) (w 0x21bc4d185aa95d7 0x16ac136859295db 0x100419d4aef8ad6 0x2bc634384c68803))) (q (q (w 0x106c503800706c9 0x2bd61c2850295e7 0x142a57bc58f0332 0x13d42694af9834e) (w 0xfc01e882a95f7 0xfcc04383d695fb 0x22e41d888c095ff 0xbd42d54b0186ce)) (q (w 0x21bc48d4b03893a 0x2c1e15c8288960b 0x20be255882f0b59 0x140a584c411090d) (w 0x2dc0614b0b8706 0x29ec27f4b0d84d6 0xcd42024a7b8706 0x9ac1444b0f8662)))))) (q (q (q (q (q (w 0x113c586828a9623 0x2662586c2b913a2 0xc52589c44b06fa 0x7ba58ac21705de) (w 0x2cc0614b1780b6 0x16aa58cc28d0512 0xcd424a8b1b8a42 0x129c2a185aa963b)) (q (w 0x2a1e0448a86963f 0x2aca58bcb1703e5 0x7ca590c3f10806 0xf62591c1970326) (w 0x207253dcaa914f6 0x1d02592c32f073e 0x8da593c22d0452 0x1e22594c95115c2))) (q (q (w 0xc942584b2b8102 0x150e0e885428963 0x24ba4dec4bd1379 0xc8c4a0492f8642) (w 0x1b3e00986ce9283 0x2b3a596c3ef155d 0xe0450f4acf8296 0x27be1c089ee943f)) (q (w 0x20da18ec1350639 0x1454348378672 0x2b964698ae4950f 0x20ca581c14b1605) (w 0x2c3bb48338b5e 0x576097815c8eef 0x25da271c4b509c5 0x53c36749778b62)))) (q (q (q (w 0x11c62388a368d9f 0x273253cc14b14f1 0x243453d49cd8b66 0x2cbe17286c694f7) (w 0x2332598c1cb0a41 0x5bc43648cd805e 0x2cd625584c89667 0x29b259bc5131055)) (q (w 0xc5259cc039099e 0x2b1459dc2b105da 0x2c5c0e581b0967b 0xac418a4b3f83de) (w 0xad41588ac49683 0x2d161a384ca9687 0x2d1e036815103e5 0x2d2615a82b10e79))) (q (q (w 0x2c64061800702f5 0x12f425f85489697 0x2d3e2d28548969b 0x11425a8c3cf09b1) (w 0x59c465436586ca 0xbc1464b5382e2 0x2d5e0b88ae496ab 0x16e25accb251171)) (q (w 0x2d5c1464b5b80be 0x2d7e3348a5a96bb 0x2d862698a1b0a05 0x98a5b1c5ff02c1) (w 0x98e12182e70176 0xf325b2c33d09ad 0x93c14443cd8732 0x12942518b1e96cf))))) (q (q (q (q (w 0x13744094b1f85da 0x4c5424b69900a 0x53c560800f150b 0x18d25b5c217043a) (w 0x85c560800f0026 0x4c3294ac1843a 0x2db63ff8009001e 0x122a564cac909b1)) (q (w 0xe442874b6f8722 0x2dce216844e96e3 0x7cc58b802f011d 0x44c1c8858296eb) (w 0x245611689148b07 0x15525bbc0e30515 0x4ac11b4b798822 0x2df60c98b1896f7))) (q (q (w 0x2daa035c06b03a9 0x4f20eac221011e 0x12ec004800f0026 0x2e060b88b6096ff) (w 0x3c5c1c013026d 0xf843ed4b85829e 0x87418a4b878dee 0xe0c5234b89858a)) (q (w 0xc7c1e94a4789fe 0x13742c049bf937e 0x2e3601b828c9717 0x29625c7c44701d5) (w 0xc45aa4b9188be 0xe0c1c0859896ab 0x2e4e0cb8b608703 0xa2a345c4110d15)))) (q (q (q (w 0x17c1eb4b9581ca 0x4c37f4b9780b6 0x1c440048711001e 0x3c00486629733) (w 0x210a5cdc7f30026 0x2409c4b9d80ea 0x243a54b9f8026 0x2e863e98013001e)) (q (w 0x2e8e3ea815b0f11 0x164a5d2c22d0629 0x12842ca4ba78a82 0x45a5d3cba70b56) (w 0x12ac34545c98b92 0x2e9e5d383149753 0x1c7a593c289164d 0x1ab40ef4bab89da))) (q (q (w 0x12ac0ad86ad8aae 0x9d41248bab0c6a 0x4dc5bf81f7164e 0x8a439e81a7029e) (w 0x3c0048abf1736 0x13042b586cf0026 0x2e944498ba70aba 0x1a92593c3150452)) (q (w 0x2374264855709b6 0x18ac255815b105a 0x2eac16b86350c5a 0x92413a81d7034e) (w 0x1cf411181ee8d4b 0x4e416f8b9b0d4a 0x2409b8b7f157e 0x15c45488013001e))))))))) (q (q (q (q (q (q (q (q (w 0x2c9c17682ef029e 0x4e414487408273 0x1b3c0098009026e 0x53c2b88a91001e) (w 0x4e659382ed05de 0x164a352c8dd0bd1 0x4e459384f90b42 0x1d2a593c30f0273)) (q (w 0x18d425588670d16 0x1f04323844b129a 0xc7c00880150642 0x2bb4246800b0646) (w 0x13dc276858f0b56 0x1a2e26d84bd0b16 0x1a2c3a5c3130a91 0x2ba2345c139164e))) (q (q (w 0x24ec2c885690b4e 0x146c0a784bf0a32 0x4e416082c50d16 0x13dc1878aec90cf) (w 0x53c49d88670b16 0x1a2c25f851b0a32 0x4e609c82c50582 0x56c57c891304f9)) (q (w 0x1a42345c2490956 0x62c27583a90842 0x143c2ad855706da 0x1a2c0ef84c9099a) (w 0x20b443884ab034e 0x186c478861f11f2 0x186e0ad824904fa 0x1c32035c1b300d5)))) (q (q (q (w 0x1e4a0d9c0db0196 0x222c36a461f834e 0x92413e86210d17 0xc40d881f08d23) (w 0x1a443ed4867800a 0x244e1e2870b0f12 0xe4438586d50f11 0x196441f88970916)) (q (w 0x1e4a489c9130cc2 0x244c40587150d22 0x9bc21c84071227 0xcf418f82cf0676) (w 0x134c26881510322 0x5f2137c2910962 0x5e60c8817910ce 0x21c4140861f03c9))) (q (q (w 0x45c2f485eb0b8a 0x1c0c066878a8873 0xcf44894aed8366 0x2bb42278451080e) (w 0x1c4a21cc439018a 0x1b8a489c15b0196 0xcf44898789139e 0x244e0628aed08a2)) (q (w 0x2c9e3c98ad90f11 0x56c44d82491009 0x4642f5865d164e 0x96c59084391226) (w 0xa441378179167e 0xff41f883dd097e 0x1a5428641798806 0x69c08b83910bce))))) (q (q (q (q (w 0x2d245cd8ba11642 0x5e45a182b50562 0x153409483f1094a 0x146c28c859d0626) (w 0x4e43a584bf0a22 0x9be42d81e082f3 0x1d2a21cc00f002d 0x18d20bcc1790b46)) (q (w 0x1fbc00780130012 0x216e0ad8a968e97 0x244e0bc8b4f0629 0x24a42d6857b0991) (w 0x56c545860b10e2 0x182430e82dc9517 0x2a2c47f824903be 0x1c52545c15b0956))) (q (q (w 0x203414f8b278252 0xa7c09487129687 0x4c55f4b49900e 0xa7c0948718957f) (w 0x2d0c5a48a8b1026 0x69c4ad826e9517 0x88c11881f70f26 0x1bc40ad86909687)) (q (w 0x9bc03986d90dee 0xb6a5a4c129034e 0x252e0d38b211296 0x96c54582311691) (w 0x4e448981f70446 0x32c039889a9693 0x1bcc12481290e2a 0x2d0c5458b491016)))) (q (q (q (w 0x12c409c871f04b6 0x88c118822d03ee 0x10542e8489b9226 0x174605c80c70496) (w 0x179c0d081a502ba 0x1cc08b826f0b92 0x4a409287150e66 0x202c40086f304a6)) (q (w 0x2a2e5cd87f10f7e 0xf5c288838b0a19 0x1b45908ab30a8e 0x18b443888f910a6) (w 0x7dc54581a705ba 0x88c12d82290462 0x267c11f8913045a 0x5e4489822d0446))) (q (q (w 0x202c52d87e49517 0x187433482dd034e 0x1bca5a1c6090c16 0x77c5a4c1a700e6) (w 0x12fc58284551686 0x2acc2a3835b06aa 0xc7c19e85c91642 0x12c4269815109a2)) (q (w 0x7dc118822304b6 0x252c2a342319226 0xb7c17685a51736 0x88c12d822903ee) (w 0x9a24a5c913045a 0x10d43474b059642 0xdec223848301d6 0x12fc2d1859d094e)))))) (q (q (q (q (q (w 0x252c0948b050a8e 0x8c411f828b018a 0x134c268815102ea 0x7dc25881391516) (w 0x8b4111825b0452 0x9ba0bcc1791226 0x10d60d3823180e6 0x17ca0bcc1791135)) (q (w 0x1cc08b468f952a 0x244e424888b1137 0x252e40584350ded 0xf2a545c3f50a99) (w 0x2c161a38a958102 0x78c0ef804d0371 0x2d0e10283088373 0xa0a5a7c299060d))) (q (q (w 0x13d433f4ba5848e 0x2e9e04082688cff 0x1642547c411151d 0x20025d6c4c1097a) (w 0xf241e383470722 0x247c40a87a8975f 0x1e4c0ad88009763 0x20425d9c1e310a6)) (q (w 0x258a5dac5b30b62 0x52449f4bb78536 0x1e2c576897e927f 0x2eee090870c9773) (w 0x2e4a5dec4e70c95 0x5925c9c86502e2 0x2efe0ef81e1003e 0x58a5e0c1230dd5)))) (q (q (q (w 0x2c8c5b041638046 0x17f45df4b2389a6 0x23e42854bbf8ba6 0x2f1604481f09787) (w 0xd3a5e3ca9f1591 0x22c530434f8ca2 0x2f2623f85948ca3 0x1caa57dc16915f5)) (q (w 0x100c2a54bcb8242 0x87c10d85ec979b 0x2f46201854c979f 0x1baa32ac63d0ca9) (w 0x84c55b4bd3824e 0x2f5e0948aec97ab 0x45c16d806d0ee9 0x1dd62f9883f0b96))) (q (q (w 0x46e16d88690235 0x16da434c2c10b29 0xbd42f64bd981ae 0x19c44bc4bdb85e6) (w 0x29b60188a6c97bb 0x159a5efc873094d 0x17f42e94be18842 0x45c03681f08bfb)) (q (w 0x9243144be3833e 0xb943c587e917cb 0x272c5e94be78f3e 0x1f9c23f891b0f9e) (w 0x2f9c2d885b30fd6 0xb9416c862f1116 0x9243cf81210e56 0x1fa25e9c78b0fd2))))) (q (q (q (q (w 0x1b525f3c78b0492 0x157451147578eae 0x2fa65dc87e89447 0x2bb414c897f0fd1) (w 0x1e7c3c58bd30e1a 0x13dc53285ec97a7 0x21bc23f821b043e 0x16cc14888870fce)) (q (w 0x1f840fb83090606 0x16da532c79f0f6a 0x45c06880d70096 0x4340e085d3022a) (w 0xb6431785e11116 0xc2418382970526 0x1e2c3a687df0f66 0x2b4a025c48d0f3e))) (q (q (w 0x21bc24a81c189ee 0x16c42d987eb0fce 0x1cac4738a650096 0x1e7c3da87e10936) (w 0xb9424d872a8097 0x1d5a025c79f0096 0x1c3424d872b05ca 0x1e2c5f38bd30096)) (q (w 0x243c3f4404b8f3e 0x189c48745e18f16 0x254430b47578c6e 0x1c3230bc86f092a) (w 0x2e2a473c29f0252 0x239c5f44a658b5e 0x12c094878b0fd6 0x192c206876891cf)))) (q (q (q (w 0x14e417483e50b82 0x187444b88d7121e 0x1b5414e85e70bd6 0x494386872b1772) (w 0x148426d83a30252 0x16ac3f485110b26 0x94c176856b0582 0x88410b86eb0bda)) (q (w 0x1f7c3d981f7043a 0x4e43f3878b0e9a 0x178616f85e08ed3 0x1e2c2f0868b0c5d) (w 0x178602581290e1a 0x2fa25e9c61d121d 0xc540948be98522 0x12c47387690bc2))) (q (q (w 0x1da617785ec8bc3 0x166a5f5c38b0911 0x16a42f682c509fa 0x21bc23d82ed05de) (w 0x21a22cdc7e10f6a 0x21bc23d88698ad6 0x2c525f6c7e10f6a 0x4a45f685ed17d2)) (q (w 0x239c025859b1712 0xdb4275404b8bc2 0x1baa275c4c9099a 0x3445ec459b8256) (w 0x5640a9894e8bc3 0x245a0d2c1a1034a 0x15a448048e7834e 0x155c5f0855a922f))))))) (q (q (q (q (q (q (w 0x17dc35b84ad17b3 0x2632256c5d30b82 0xbb43b44be1834e 0x1f403c85bc8ed3) (w 0x2fb61018bc097d3 0x2f9c3f281a710bd 0x1fac3cf88870b62 0x2bb242fc04b0ee6)) (q (w 0x16c430c827f0242 0x2f9c5f6878b0fd6 0x221c42f82e50e56 0x186602587730f3e) (w 0x217e37580730221 0x242a443c88b0256 0x4ac38686eb00e6 0x12a4483490b8252))) (q (q (w 0x1fac485878a920f 0x2fb61f8854c9217 0x18645f3890b0ee5 0x2bb44c746198096) (w 0x277c172872b0242 0x26e2485c78b0492 0x1f8c45684d3120e 0x18ac0a8815b11ba)) (q (w 0x92423f890f0d52 0xb945e5462b8fce 0x242c2d98bb90c56 0xb94314462b8f16) (w 0x9243cf81210e56 0x4fa354c78b0fd2 0x3440ef8be90342 0x222c08a811704f6)))) (q (q (q (w 0x243c316862f10e2 0x1c3435482fd0602 0x18ac14b82930532 0x1d343ef87b30fd2) (w 0x186402587730f16 0x221c31040d18f3e 0x1e2c0948aed14ee 0x222c576885e84f7)) (q (w 0x243c31781290256 0x56c25642fd8f16 0x17140d381a10506 0x179c2f4890311e2) (w 0x92403982070222 0x1c34576829d0b36 0x9ec17e825d0252 0x1f9c2b8874d0fbe))) (q (q (w 0x3443f4878b0272 0x12e02587730c32 0x17b2068c84b03c1 0x23ba088c2b30576) (w 0x9ee2a5854d0a3a 0xbf613d83fb0801 0xa2458b8ae314fd 0x156a180c1711506)) (q (w 0x2c5c53343fb8956 0x147616f85aa8803 0x2b340b884b116c1 0xe142ca459b8096) (w 0x186640d856b09fe 0x1592310c199135d 0x108e2c085870846 0x145a24fc49f0a2d))))) (q (q (q (q (w 0x19540ce45658752 0x12a457c80410d3a 0x135c288896906c6 0x15242a68a8b09a6) (w 0x1b1a020c4f102da 0x55424f419d840a 0x2be428781df0752 0x1b2c2d6869510e2)) (q (w 0xb8c17087e90956 0x148c3a687df0d8e 0x1a8c28b4155834e 0x2be428785c10752) (w 0x239c34a82430953 0x1f7c3f484ab0d96 0x7f40d385230e9a 0x17b20aac15503f2))) (q (q (w 0x2184375851b0082 0x206c36381f70406 0x1063f2804b09da 0x161e36586950a1d) (w 0x9b4144462b8956 0x20408b465584ce 0x1aa644d8bc08d3b 0x1caa3bac1f70ee9)) (q (w 0xc2c59782a91776 0x16e43e7478b8b62 0x67c315838b0722 0x7dc0f981f102de) (w 0x222c08b806d0f16 0x1fac2d887e31092 0x217e02587e90f3e 0x2e4c2a0826b0b55)))) (q (q (q (w 0xa4418082891632 0x5c4184830b05be 0xfc4564488790ca 0x2cfc2cd8a9f0a96) (w 0x221c0fb830103e6 0x12c40b88a1b10de 0x1f942e6863710be 0x16c402587b50fc2)) (q (w 0x17322cdc79f0fd6 0x2fa44be485f8b62 0x90c12581170f16 0x1ecc424898d1116) (w 0x69c2d8874d0fbe 0x13ee27d833a8f17 0x217c31b878b0fd1 0x1fac2cd87730fca))) (q (q (w 0x34436459b8f3e 0x45403680c514c2 0xb94395478b822e 0x152242fc6a905b6) (w 0x206c5e785ed0a36 0x1f8c25584c909b6 0x221e0a8817102ce 0x179402587e90f16)) (q (w 0x217a341c7e50d06 0x1dcc0d386270bca 0x17342d987e70d06 0x189e2cd879f0fca) (w 0x18aa341c7750611 0xd345ec839105a6 0x174c2e085f90d6e 0x20bc26484e106da)))))) (q (q (q (q (q (w 0x221c3f187e70956 0x1e2c00e815102e2 0x20fc4788929022e 0x17cc36586cd13a6) (w 0x1fa42b8874d0fbe 0xb8c170804b0fca 0x189c31b879f0d06 0x2f6c2d545f98b36)) (q (w 0x89410f8589025a 0x14641fb854b0a8e 0x1f8449d847f0932 0x2c0c09646838f6a) (w 0x152c507858b0806 0x4445e7851b0a92 0x1a0c44e82b3057a 0x12c2cd87e70f6a))) (q (q (w 0x17e63cf85f90b66 0x1f9c0aa80410fc5 0x1063f28309040a 0xb9439585ef0d51) (w 0x17e43b9879f0082 0x1062cd86270c6e 0xf643f184db13b9 0x2c843e789c90a8e)) (q (w 0x222c08b806d0102 0xb6c316862f105a 0x1f9c3f28773034e 0x5563f4879f0b66) (w 0x146c49d81111139 0x5543da87e10a32 0x12c3cf85b30fce 0x1cac1188bc08223)))) (q (q (q (w 0x10408882e505fe 0x1e7c2fc8773034e 0x2442020c59b0fca 0x59c58c41118722) (w 0x78c0a88b1882ab 0x69c55184d285ff 0x17be062828c8b37 0x17e608c884b03c9)) (q (w 0x189e3a084f90f29 0x1a0e18b831b0889 0xc2a354c1f304b5 0x21f44264773841a) (w 0x224486477581b6 0x74c0e688608f17 0xe1e1c3804483a7 0x2342425c5a90b29))) (q (q (w 0x5dc463485f80ea 0x1dbc38141778016 0x2484382476f91fa 0x5445b2488791fa) (w 0x239e21d8aec915b 0x23be0a7800f173d 0x23f62b582c30b29 0x1c7a1cbc3a7072d)) (q (w 0x1fec55f4903831e 0x1be414d86e2920f 0xe7602f839c9217 0x1e92488c1370511) (w 0x24863ce87a70d82 0x1a7a4b4c3910ec5 0x2f7408b498f8b6e 0x314539828c935f))))) (q (q (q (q (w 0x2d124eec8d10be6 0x5b458c4a6782a2 0x544148828c94e7 0x166253fc1e30616) (w 0xc7c2684a8b89da 0x1d1c4234325864a 0x2400984388e8f 0x2a8e2b485948873)) (q (w 0x244255fc2030869 0x23fc406413b8276 0x244617286da91ff 0x2b8e18b83190ec5) (w 0x2d162d88205176d 0x13320cec5b30339 0x5431a4b65868e 0x1342de46358022))) (q (q (w 0x1e2414d87dc9727 0x1d0414d8b6c973f 0x24009864c9773 0x4c324464d801e) (w 0x156a5ddc00f0012 0x20aa5e0c2490822 0x2f2e3ae87f50f86 0xb72157c88d055d)) (q (w 0x14644e4488d834e 0x2f6e1ca848a979f 0x2cd25eec1c711dd 0x4e44064be782b6) (w 0xe444eb4bef9012 0x2fc644d86f293af 0x2db25f9c89b0dd1 0x1f5a5fac2ef05da)))) (q (q (q (w 0x69c4044bf790a6 0x38c0588b7697f3 0x5140a482368163 0x23ee0d388fa96ef) (w 0x2fee3ec82070dd1 0x16ea5fecab31085 0x8a418a45bb872a 0x2eee3fb8bba97ff)) (q (w 0x10e2600c2b314c5 0x257c38544398dde 0x257c03986d89807 0x1baa603c117180b) (w 0x195458c4c099136 0x303654886ce9817 0x2964607c8790229 0xa1422484d89823))) (q (q (w 0x21ac1d9854a9827 0x172c16e4c158f72 0x288441a4c17834e 0x130c1ad8a9914a6) (w 0x29ce0a28a729833 0x29ca60dc4bd09a1 0xd6c2284c1d856a 0x2ffe1778bfe983f)) (q (w 0x3c0a780091705 0x238a610cb191707 0x308e26e88e38b9a 0x24b4612c3211075) (w 0xbb458d492d86b6 0x2dcc1284b1b8292 0x15742d54b73912a 0xdc223891c984f)))))))) (q (q (q (q (q (q (q (w 0x30a60e88236923b 0xc52612cc2507b5 0x170e0fb85e70b86 0x267a615c03902f5) (w 0x13e44cf4b4b9696 0x277603989dc985b 0x3f2326c72f0c99 0x75c5d8442f885e)) (q (w 0x239e13a88e69763 0x2f52560c7ef1581 0x16cc4234bd58b66 0x2b9e2d78ae6908f) (w 0x702465cb4d1195 0x4cc0d241c18662 0x127e25b849e834b 0x253a58fc149163d))) (q (q (w 0x52c13d494f8266 0xbf60a582fc84f7 0x2eda0e0c3290381 0x8ac17e4bb78b62) (w 0x1f1c52d87b285fb 0xcc53e4317862e 0x72c47748cd919a 0x30be28d854a94fb)) (q (w 0x30c61768b771681 0x2a6c0a282b516f9 0x20fc6034a9b82f2 0x222c6044c078be6) (w 0x4a46034c339092 0x301e0958c330256 0x69c5fc82070de5 0x30d644d86f69867)))) (q (q (q (w 0x1eca61bc3e11569 0x117c38a46838d06 0x257c38b47b38fca 0x269a61dc7e71873) (w 0x1c6408a84ab087a 0x231c180443d88be 0x257c3894c3d82e2 0x257c38d4c3f8fc6)) (q (w 0xf943224c418fd6 0x31160c984009887 0x311e26480271471 0x2d2a4f8c33d13e1) (w 0x310a624cb19031e 0x2ddc62443e387c6 0x4ac4e586f496ef 0x5560a281549887))) (q (q (w 0x1b4590889f1565 0x17fc0008164913f 0x609985d7049a 0x425984b715f1) (w 0x7940df82570302 0x69c429888d05b6 0x17ac30e869510e2 0xad40aa40018bce)) (q (w 0x6fe54f808e82cb 0x214e189812b16ed 0x44190808d07b5 0x31260058b77863e) (w 0x12dc28983c31471 0x118423181170192 0x45457c89a70a1e 0x241c0d384ab1846))))) (q (q (q (q (w 0x2e6c3a58b6d1732 0x1a54424888b1776 0xf0e36689290d96 0x8fc03687771255) (w 0x4540628c171086 0x212444585f304b6 0x96c424888b17e2 0x4ac1e1814b17fa)) (q (w 0x2d0414882b7056a 0x96c603843b062a 0x69c4db43c390a6 0x1bcc10389dc90a7) (w 0xc3c09588531012 0xf0e12d83c305be 0x20aa495c9db133d 0x3344e2482b87ca))) (q (q (w 0x157c28a882a933f 0x267c3f487e50dd6 0x137440c88170556 0x97c4458c3f1876) (w 0x2c2438c42ab8756 0x16ac24682ab0e1a 0xc44573853d0a22 0x1374095867703ee)) (q (w 0x4a44458c3b187e 0x257c5cc42ab8aba 0x308a3b4c2ed0ed2 0x24a435e88270556) (w 0x7dc57384b70d9a 0x2c540aa8769062a 0x30fc2d688d71876 0xaae424888b0252)))) (q (q (q (w 0x11844d380c91471 0x1c342558115156e 0xdc421e87e90dd6 0x12dc1d582ab0f66) (w 0xc540fb8ae70a7a 0x310461f84dd0ed2 0x554094812b1876 0x212444583c3162a)) (q (w 0x16b446b86cd1252 0x31046118c3e8557 0x16fc1a644619876 0x2e7406480c700de) (w 0x45408b8463134e 0x1fa4375870d0956 0x1ecc40b8819087a 0x310461f846109ba))) (q (q (w 0xa4415b812b1876 0x1b3444589290556 0x26045c842ab9092 0x156c49e84cc869b) (w 0x113c2288407067a 0x23c44948a15087b 0x212436586cd1116 0x1186409880d0956)) (q (w 0xbbc28fc51f0b55 0x241c0a88b348b7f 0x4523b4cb191736 0x17be46481510bde) (w 0x16ac19e84a1140d 0x7dc57385110bde 0x1da41768b3b163a 0x235c148855d162a)))))) (q (q (q (q (q (w 0x308c419888b1252 0x137442486cd0b5a 0x22143a5476982ca 0x21b409b8b1b1582) (w 0xfa44398417085a 0x21bc0b284a7089e 0x1fbc3bb8891124a 0xf9401f8376902f)) (q (w 0x122c206874f09ce 0x24dc1eb83a30716 0x193c1a88817094a 0x1b403780030b6e) (w 0x222c33b8891022e 0x31406380c90faa 0x274c5ce88490d9a 0x1fbc40287130de2))) (q (q (w 0x1da43aa87bb0fda 0xaac09581290876 0x54453040038786 0xf5c19e8399099a) (w 0x129423289371076 0x45c21e806d007f 0x222c4788929018a 0x1b2c36689d30fba)) (q (w 0x1be42558b9d1092 0x1f344038813101a 0xf0c15580030ffe 0x54456a40038256) (w 0x114419e88c90bde 0x210c08a806d018a 0x1b3449488491116 0xf0c155800308aa)))) (q (q (q (w 0x222c4ec881686a3 0x2e7442480c50faa 0x10f21bbc6f113a6 0xd4423043e5818a) (w 0x4ac1e182ab06ee 0x10f2001c00308aa 0x3140368891007e 0x310c08a81170fb2)) (q (w 0x203c40484ab0fee 0x1b3444588f11252 0xc40188490d96 0x2a6a001c3c30556) (w 0x301c424888b142a 0x2b1201fc25b0006 0x2d34155cb3b02ca 0xc01f8223159e))) (q (q (w 0x30645fe825a8007 0x301c09580030962 0x5945c0403f84b6 0xfe001803f0962) (w 0x301c095889f1085 0xd46001803f04b6 0xcc04f83cf011d 0x136458b81f3185e)) (q (w 0x88c0b88b3b158a 0x307425884bd06a2 0xe001803f02f2 0x21b201fc33d134d) (w 0x1e721a8c28f016e 0x2e4a1bbc7a716de 0x122a1e1c13f003a 0xd1c3ed40ad815a))))) (q (q (q (q (w 0xcc42148364887b 0x4d42ad43658836 0x10441fd44298266 0x1eac41787a687f7) (w 0x10f440244618f4a 0x2a0221eca590886 0xa9c3b9436586ca 0x17be3ad833a89cf)) (q (w 0xcbc19b83b31269 0x17ba327c8c107a6 0x16aa3adc33507d6 0x1da6061826b04ce) (w 0x1e7205bc0b71355 0xbcc2d547739596 0x1e742558b708fdf 0x20662088a2c902f))) (q (q (w 0x2cca328c16f0ca1 0x12c426c482b800e 0x227e00388cc910b 0x2eb2466c86f094d) (w 0x54458b493d88da 0x267e2358a369303 0x26ae18f832107a5 0x2716191831f0895)) (q (w 0x17ba4edc59f0b21 0x11b44eec46508d6 0x12fc2a34a2d87e2 0x306c5294a39897a) (w 0x1d9c09e8a8c94a7 0x165209ec35b14a2 0x2a6e4e38c191826 0x3a2310c62114e5)))) (q (q (q (w 0x1f3419d40e981ea 0x29ce236846b0ffe 0x2eca560c35310dd 0x3c2565c3d700da) (w 0x2ec57e4ad58176 0x276a05dc0f101e6 0x1e5257eca0706fa 0x2c263c486e317aa)) (q (w 0x16aa58dc4ed1439 0x1f1419d4b339102 0x221c3c14b418fee 0x2e4e59f854a910f) (w 0x1b5a4f0c9e10229 0x13e451343b5876a 0x1e742d887dc8daf 0x229c5da87a897fb))) (q (q (w 0x21de43b8114914f 0xc125dac2a30ba5 0x16bc3ec4305840a 0x16bc4044c078fba) (w 0x16bc4014c13901a 0x15e44754c17900e 0x11ac4374c1b8af6 0x213e42787a8987f)) (q (w 0x1b8a620c76f0615 0xb3a625c6f102b6 0x10c44cc411f823e 0x56c3ca4c4d8856) (w 0x26bc3d34c4f9006 0x26646268af298a3 0xa4411f88e8989b 0x23a60b88a83051e))))))) (q (q (q (q (q (q (w 0x1c62568c02f15a1 0xecc4f34c53824e 0x31561f8854b06ce 0x315e3fd87c910dd) (w 0xf5c19e806d1175 0xfc41d98c5987a6 0x27cc0d3877e98b7 0x1c64096896d013a)) (q (w 0x73447b890705e6 0x202c09c85ab05be 0x13e42c489bf13ca 0x316c2a3854b1392) (w 0x24ec23f87e90e32 0x315c48d899d08aa 0x23de1f887c90ff6 0x2abc27b87791235))) (q (q (w 0x23de1f888f708f6 0x129c27b847b0ef1 0x23323bcc47b155e 0x21ea466c7fb0f92) (w 0x60c4ba4c5b819a 0xb6416d84cb0532 0x18f42e5882d0606 0x1e5a4bac66f0cd6)) (q (w 0x3140678c5d8516 0x22642098975087a 0x734483825304ce 0xe442d5834705be) (w 0x16242c781f7100a 0x272440584db09f2 0x146438c85470a96 0x233422a893b08fe)))) (q (q (q (w 0x1de4437899d0fd2 0x1f243fd81390f56 0x1de647b87db0ff2 0x1b403b81f104b5) (w 0x7bc53387e892eb 0x80c203825b1626 0x225c49483030916 0x198432c865b0c7a)) (q (w 0x241c0e48975078e 0x16ac16f826d0722 0x220426d85450522 0x202c2c889590b2a) (w 0x15a43d589b9100a 0x23dc3ed813910de 0x100c37b83fd07ba 0x1f243fd895108ea))) (q (q (w 0x1b2422047798ef2 0x22d645a843e8d93 0xdce1b9831f1635 0x211247bc0391719) (w 0x2bc41e54a67834e 0x145534af1868e 0x1112580cb0106ce 0x22a408c487990f2)) (q (w 0xc6018817c9153 0x7c2454c8a91569 0x1f92536c1ef14da 0x129a58dc391175e) (w 0x1d4454484b9096 0x203c3ed8805170e 0x462454c6f70fd2 0x27e42f34b8d80ea))))) (q (q (q (q (w 0xbe017889e93f3 0xf2244fc15104d1 0x9c416549f193e2 0x78c45683c898bf) (w 0x2f3e1fb8bce915b 0xa440fb830104b5 0xc061848b43060e 0x318657b83cf094d)) (q (w 0x318e1598b110b29 0x2e52632c1711631 0x3943064b95849e 0x1db6073876c8c1b) (w 0x1bda633c0810791 0x6540aa4c698426 0x346068811898d7 0x60c0ef4c6d80e6))) (q (q (w 0x29c628d8a7098df 0x25ca638c5691371 0x2efa639c9c903a2 0x184453f4bbf98de) (w 0x6941404a7f8c7a 0x31de0d281e298eb 0xf6a568cad101d5 0x5c426c4a6b94d6)) (q (w 0x21e643c811298f3 0x319a63dc2490ee9 0x2c1412d4c67867a 0x1a6634c8508960b) (w 0x31f624581a912cd 0x1bd2338c6710915 0x257c4e58717024e 0x122c1c8880898ff)))) (q (q (q (w 0x263e4c785169903 0x2a1600780091509 0x22ae03a88ab1719 0x4b2641c2c30259) (w 0x267c4374c85857a 0xfc448d8a39190f 0x321c48d4c89938a 0x16cc3a24c87975a)) (q (w 0xf641e9805d0c92 0x112c22880b50c26 0x27144538bad10e6 0x2eb443984a71582) (w 0x2b064e28c89114e 0xb2c54e81491639 0x25642588a9b1917 0x307c2b4859501ea))) (q (q (w 0x2b0464488a7106e 0x2b063b4828a9537 0x2a6a644ca710465 0x7ac4424c8d88da) (w 0x29c444a85aa991f 0x323c648c2330292 0x14642a5854709e2 0x21bc19d835b125a)) (q (w 0x11ac51c89ab0bde 0x323445383f108ca 0x24643274a9b9536 0x28e44d5886f141a) (w 0x3236453891b07e2 0x20344098a01100d 0x1eac2d888129403 0x246c2d18c8c9927)))))) (q (q (q (q (q (w 0x16cc5a04c8d914e 0x15a42c8487590ea 0x325e5cb81b0992b 0x9b44ac81c911dd) (w 0x326659885ab0b2a 0x6c4002808916b5 0x7242d54b5b835e 0x16cc3d541c98a36)) (q (w 0x2a944604c9b901e 0xb0c4774aa59356 0xfc451c48ef8592 0x1eac63d8782993b) (w 0x32860f7825a993f 0x153428c84f713d1 0x27a64d5854b12e6 0x15042c58b010b55))) (q (q (w 0x27a44d584f709da 0x21bc2d18b2c9603 0xfc44d58c9d1236 0x167c2ca4b2d991a) (w 0x2b1a651cc8d094e 0x4b2652cbbb0b66 0x328c24d8c8d0592 0x320c6524ca7894e)) (q (w 0x328c24d8c8d194e 0x2302641cb2d094e 0x1264651c59106fa 0x329e437859f094e) (w 0x129c641814b0f36 0x328c6464c83991a 0x126464185b31682 0x167c59684a7092a)))) (q (q (q (w 0x32142ca4c83894e 0xfa443a8c8d0ad2 0x2cb41df8c8307da 0x256464585949947) (w 0x92464d4c8b8ad2 0x1e542ca82910eea 0x21d46468ca30ad2 0xefc64183ed07d2)) (q (w 0x2cb42d98a9b0fce 0x32a60908c8a9947 0xe9c22e88630925 0x225c334848b14b2) (w 0x278408a85e70bd2 0x1c5c0668c9b0822 0x1fd465181050242 0x2a6c2d987e70f86))) (q (q (w 0xfb41f48875083a 0x218e59683bf1906 0x14e419e8c791029 0x17ac33488d7088a) (w 0x326c20881150bd2 0x329458184b10a22 0x164465484db0566 0xf7441b89590b2a)) (q (w 0x3343d48c8d0ad2 0x4843828a9b0f3e 0xfb41f48875065a 0x218c59683bf1906) (w 0x328e2088c9a902b 0xa4440a8c85193d 0x2a6c431879f0b2a 0xfb443a8c8d0ad2))))) (q (q (q (q (w 0x2cb464183e9077e 0x20342d887a6902b 0x2db42d88ac690c7 0x320e4f78814965b) (w 0x194e32985b10e89 0x323638d85b10e09 0xef40908a750a95 0x21bc19d84830a32)) (q (w 0x1b445d870494eb 0x16c445d871a993f 0x3453a8477193e 0x253419e881508aa) (w 0x320c4d583d700da 0x2a6c02083f1193a 0x17a45af800094eb 0x22412d8117130a))) (q (q (w 0x1044318a750ca6 0xf5c19e84c300da 0x25344cb89ab06ce 0x205422a8a9b07e2) (w 0x2f3c19d40019906 0xfc423a89ab06ce 0x2a6c40a8c83193a 0xfa443a40018002)) (q (w 0xcea53ac3bf10eb 0x2d042d987a30f36 0x1e7c62c87049683 0x11fc22a8a9b0b66) (w 0x229c40a847514ea 0x1c5a5afc0011906 0x29d45af87e718b2 0x4453847508fe)))) (q (q (q (w 0x320c40a84551536 0x1b945d884348003 0x13e464485aa94eb 0x14644f485470b12) (w 0x2d7e40a8a9b07d6 0x24bc1908a751276 0x320c40a80010f46 0xfc44f34a7583ae)) (q (w 0x316645389e78eb6 0xc846418a9b14ea 0x142253ac7a30002 0x23e419e84c70a4a) (w 0x1b43358a6b105a 0x12ac06689830882 0x1c144f28c9b0822 0x11543d4847f09aa))) (q (q (w 0x2a6c3cf83210716 0x320c40a80010f4a 0x1fba644c7a30f4e 0x151c563812d0b12) (w 0x315428c821b043e 0xc841f8847f1276 0x2054000892f1536 0x1e9c53a825b1906)) (q (w 0x1e8c62c8c890f46 0x41908c831536 0x229c3ff89e68fdf 0x41908c831536) (w 0x260a4f3c7ef0b62 0xbcc5428b9900da 0x1041908455025a 0x44f4821b043e)))))))))) (q (q (q (q (w 0x29d654d89e7102a 0x16aa62cc2f30259 0x2d7c2a3858914ea 0x320c497847f0ef2) (w 0x279c40a893b0766 0x326a53ac0010642 0x1f9c38b895d92ba 0x16cc22a8a9b14ea)) (q (w 0x279c40a847f0fde 0x1fbe3f785b312f6 0x1fbc43ac3f110e9 0x320c40a83bf08ea) (w 0x104444c47ef93ce 0xcf4649804112f7 0x229c02e83f107b2 0x2a6c19a8475073e))) (q (q (w 0x41c5881508aa 0x13c4648854a93cf 0x136253ac8a70a8e 0x226419e8a6b03d6) (w 0x1042588c930822 0xecc1cc854b14ea 0x32741f8847d125e 0x115454d88a70906)) (q (w 0xc841c58c83102a 0x22664f387ef0002 0x316400982f50259 0x162427a81370b56) (w 0xf4454f84d109b2 0xe641d984b108fe 0x419088151276 0x25ea53ac8990fde)))) (q (w 0x326c53a883b067a 0x205422a893b179e 0x1fbc00083210716 0x2a6c020889913ce) (w 0xfdf 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,932356186426179713),(1,136352395354240),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(20,127242025229758921382625287),(22,569517707961641409315949715604),(23,14429577351),(24,1035927981128999055),(31,13208765039629923311714),(32,14362869846),(35,109412682498185),(37,14362787926),(41,15384917846936875270155),(53,4787153802823830214726680507973770),(86,190220477849619),(87,15532527832722154094611),(88,534855084556336815274632355976),(91,116010826260627),(93,25577393810344079191474197003519500690074068238353),(97,12081062034),(104,216198623455789070),(108,2028456387322359833842973107478546),(116,833265996756304006),(127,1278107),(128,93698835389548385819475990),(136,1630362445917315119),(141,32988167585806),(143,74960522092585459421347997),(155,873790146729820294),(156,16712081601),(157,7158165463545855164550),(158,69823436044572409723961478),(159,14905419600110310195234),(160,873793445264703622),(167,107214464712872),(170,101167352111273),(174,2089335797133173826439968242941962),(176,10846928735012546469894),(177,10847144907794660253719),(178,106115154436265),(187,1040438728521531560),(188,16175136961),(189,1035923583082487942),(190,1035927981128999046),(206,62126769537071),(210,30225580708309479234822183),(213,10994736874783114616842),(215,11678351531),(216,11544125578),(217,117657945169943),(220,3367548648892260790728930442054176270729756678),(223,8523413688828961087626),(224,1121528813668868272),(228,1099010814994915499),(233,1121528813870096557),(234,564562924715097516459835867270),(266,2271877479334687806636249575604240),(280,26391433527313),(284,1080969475564880016),(285,1035933475129811008),(294,282280554095039643588122443794),(296,136355885252788),(301,1425454),(305,129359342861335169339727897),(308,216198623187353614),(311,26391433527310),(317,75264524556531677361733805),(341,8412584592956764577964),(343,2434136759790973803798492227059736),(382,9187564032778806075537),(383,91280688606981318882222094),(384,792351447766887050477721624636),(386,96718788444595699669467183),(395,188030850367555),(398,29922832695026112912244742),(402,15571148995),(403,14794739153262386675778),(422,4464630027625292808206),(423,15053002578592818323462),(424,116010759012502),(432,1040450275608019079),(433,963883583378350214),(434,8486470661086043586694),(435,69521130771167260737863874),(441,75264524642109967430238414),(443,1558358733653426240),(448,136903225057464),(451,1049431081818857606),(454,247614305056168015007240699910),(457,7969961829223346929810),(459,262471398731836522570574807046),(461,13826097355),(462,130305953980587),(463,13691871370),(464,13826089098),(474,132505983885488),(476,596757225045801650684908077250),(481,16616688715104353277841031299877453839),(482,1504261104783188038),(486,8412683685344517996683),(497,122407908650548009959440401),(498,7505377983709173572500941930512407),(509,13651108587333000814642),(512,96768768704678),(524,14363033811),(525,14228807826),(529,931043344366741608341088698420),(532,203417369329699),(535,65289853522526062416937096),(538,58827093696529),(540,810742502202146832),(542,12618608887587232473110),(550,118761685803158),(560,8486367035408291201062),(564,118211795427475),(568,136903627759817),(572,9187505488733100589209),(574,1026940025743884441),(576,1026942225639678146),(587,132506722214096),(590,1026942224498704541),(591,33853944681719847509622818),(596,492747478663925329136374149912835142254626),(598,503637843795665278203456558679590902759458),(599,194621209362531),(600,227),(618,9187505488733436240066),(625,2454431560583041301546289728946210),(627,11806492734451232350225),(628,4722884453457547944015),(629,891425031574052344718489354278),(637,72846377841457033391915177),(639,1080992019110232232),(640,1117020816129196200),(641,1117024664621220008),(651,1639371844329504812),(654,134156258082877),(655,1098999269116313773),(656,131957301805228),(659,12618090917005236035663),(673,15906513073),(690,1639371844329496620),(691,1675405039931916340),(695,136355079839911),(705,481929145895534606),(707,576519582752784426),(715,1121523865061097589),(717,91282459710610469839831087),(726,3473536),(730,1819525176011653184),(731,14351864145614343323654),(732,8486466158039661658246),(733,15680214370903931322379),(734,14942159955973048975366),(735,1098999269116354733),(736,15089887040847405711394),(737,1292639208275845162),(738,3449143),(739,1121523865061171383),(740,26391433494542),(741,3547451),(742,3383424),(743,15827675737901506920467),(744,1878064268478455827),(745,14315123789751604543522),(746,3481873),(747,14499591230488700059682),(748,14647165183078376472610),(749,14794739135668052885538),(750,3449113),(751,3416349),(752,14351864157160289263626),(753,3547421),(754,3383583),(758,963869287847886934),(759,614091105752709608941368705218),(760,117572279005925255671791622),(761,3539072),(762,1801510777502171200),(763,3187043),(764,211692274780913678),(765,68915892985502365178314899),(766,10884029392041627942946),(769,2150183021712667094620374800023562),(771,3383599),(774,972895731307700371),(776,3547439),(777,972895730972352647),(778,11437526296992653131814),(779,1121528813669032130),(780,75264487744095128357609640),(781,19940752691209069401735408180477222959),(782,3416379),(783,100059182391339),(784,127008761110697),(785,3547447),(787,75264229273503114548084790),(788,8590426162),(789,4722884455657577725994),(792,13208332681418425950255),(794,126456924520550),(796,96216797241383),(797,4722659247634971279374),(798,3547457),(799,14647165200672710262850),(800,2028448957264014187361744988487686),(801,3318097),(802,14942313105852063088706),(803,80273610948722),(804,1080944184179867760),(805,15052993570294320398402),(806,810742502202245148),(807,9150670554527931424966),(808,932345739924816007),(809,9150449831962003685505),(810,103916131229862),(811,3023183),(814,3481935),(815,3514703),(817,80273610948714),(818,1035943925054292115),(820,3449175),(822,3514711),(824,19260915786),(827,3514715),(830,64685206127272410331078795),(831,1121523315305357481),(832,122408203798455938494070850),(833,188030850195478),(835,2941263),(836,101167351095335),(837,28790153241),(839,576487143736950822),(840,517944747164483609),(842,3416427),(844,1562808451506913354),(846,19193782319),(850,3039519),(852,96768164479022),(853,114363102478407),(854,287236849347309189185243791398),(855,35063092006408789468790858),(860,27985068106),(862,3449209),(863,8590606410),(864,12322906983028797079631),(865,27984887858),(866,9187582063123053093072),(867,70373106745392),(868,26599578134316626766872598),(869,3408000),(870,3440768),(871,1026919683100868776),(872,132506990280785),(873,1441222253865271325),(874,19193585689),(875,1121528812863414441),(879,1121502422705299632),(895,684627416971264024),(911,8560329705972183711912),(912,1630362445917470765),(925,1117024664621359281),(926,810743601982406702),(928,819754099772031030),(930,864771402066083904),(931,576522879072927791),(933,1035926881885814886),(935,14315123807345938333762),(937,64080595611984007657504902),(939,176479334268983),(941,614091105752709606192388309186),(943,43985767317518),(945,43435675926542),(947,7969961822627082592394),(948,129757137494162),(950,972895730905047175),(951,1116992773347090489),(953,8486466157489234174016),(954,47832514355250),(955,8412683685340961161351),(956,16712081522),(957,936862535503962251),(960,8412688189493700214941),(965,932341341543014539),(985,963853891262038105),(988,1040449725382910156),(1015,8412706203341916602497),(1034,972891331851583617),(1035,896330855206393169521863557162),(1036,190229135646807),(1037,136904768413877),(1038,113813011112078),(1039,1612398074985767010),(1040,1292603466162077744),(1041,2941231),(1042,1035913683047817277),(1043,13872496542763753201752),(1044,70376462450775),(1045,100617059221639),(1046,3481959),(1047,4722884455657577693222),(1048,1035907085977903119),(1049,544999334170386520),(1050,74962256293719262832951494),(1051,1121528264047395029),(1052,8523422700980246069390),(1053,68916778559838786648817806),(1054,1116999922856960055),(1055,3547423),(1056,3547150),(1057,1048590),(1058,11142297321521979711530),(1059,1441214007528063023),(1060,3506304),(1061,1121515068431245496),(1062,19193847863),(1063,1080969474155085885),(1064,101167352135703),(1065,70375925317679),(1066,7637848342013284106256),(1067,113812742217870),(1068,16443138194),(1069,11437499296285676986415),(1070,2629947),(1071,70374045958161),(1072,1121528814205984944),(1073,136352327802986),(1074,1044962122311065775),(1075,792729753228730503),(1076,136903694753973),(1077,1040449725382910154),(1078,100616455241874),(1079,125359158264002),(1080,3481903),(1081,1026937277300465858),(1082,64080780110953243766431822),(1083,30790016876566),(1084,391858252255772686),(1085,48384350666774),(1086,1292563883072307222),(1087,1292563332980850710),(1088,9187577559523492823249),(1089,2482304),(1090,15503769766),(1091,9150449851754151936057),(1092,1040432131183337622),(1093,3514655),(1094,172630506618927),(1095,7932924192900087103622),(1096,14430003350),(1097,1085473625686343855),(1098,136355885293748),(1099,3416411),(1101,19193520145),(1102,1121528812863504568),(1103,752127529204236302),(1104,968388282987126926),(1105,1117010363989803073),(1106,132505983918158),(1107,136355549544577),(1108,72544035643035236495671318),(1109,360331405596737553),(1110,6775072593529606585026371066912782),(1111,132505111470256),(1112,1085494517078286505),(1113,2941271),(1114,31435871735624144177905702),(1115,7674777888649368436870),(1116,1035945575462789254),(1117,396364600662237198),(1118,106114683740217),(1119,1040432130981970062),(1120,114363102494918),(1121,126450683011155),(1122,85769557909565),(1123,15503745190),(1124,13208413754460270542886),(1125,9150670557827942449320),(1126,118761216082034),(1127,869295345141883022),(1128,8590114830),(1129,16711983288),(1130,132505715417264),(1131,3481969),(1132,1116994424628682904),(1133,11806492703664302841873),(1134,3449203),(1135,1116998273120780461),(1136,4243165515951429312537),(1137,576527279736946744),(1138,128457260727661745998151750),(1139,83568722632727),(1140,69822218379288219287560252),(1141,3122240455364105195389349438561857214248787978),(1142,2028404384168011861222355525255174),(1143,9187505471138766872729),(1144,3416435),(1145,132505110683697),(1146,1360145914492403726),(1147,109413756493959),(1148,3481963),(1149,3947873475242431397902),(1150,136903694655641),(1151,136351119769643),(1152,8892357580805304344770),(1153,70126220951324129169359015),(1154,11806492734451232464944),(1155,98967590600818),(1156,252231819058159630),(1157,9150404794861318774800),(1158,96218677321870),(1159,172631043571767),(1160,702640711069573136),(1161,8590319633),(1162,1085473625686335657),(1163,75264672261099652355055810),(1164,1085497268072218825),(1165,132505916866767),(1166,119310837670039),(1167,1080943079768596527),(1168,100953792367942524675424320),(1169,8412683686994054316182),(1170,118211393167510),(1171,1062970470956474549),(1172,3449191),(1173,8486331036855090684078),(1174,69823878775441777262977166),(1175,1026942225639629000),(1176,1085485721589465289),(1177,8855301946026721869968),(1178,74962293209726508034818248),(1179,1026940026482163906),(1180,1639371844329545772),(1181,1121521666105114818),(1182,16711983319),(1183,1116998273120706712),(1184,1026942225236975816),(1185,136904768684149),(1186,136903694680169),(1187,9187564044322335940742),(1188,1914089222441615402),(1189,79172488003631),(1190,132505044336838),(1191,247607957162471252242194317318),(1192,1085492868750647490),(1193,136905573728361),(1194,13208377720165357658150),(1195,114363101438023),(1196,136905573990569),(1197,819750799357165583),(1198,8855301917433446195225),(1199,19193847833),(1200,6174621718),(1201,70373106712624),(1202,84629271881429188815798289),(1203,247614305056154502556540813318),(1204,58829174259726),(1205,19260735530),(1206,47832782684185),(1207,136903627784342),(1208,2312442300053332916468614301057042),(1209,1121528813870252208),(1210,792726998207307791),(1211,931027632500442595834974445593),(1212,190222693007439),(1214,122105197422654854925770786),(1215,63225677144086),(1216,96768768434215),(1217,517962341497905166),(1218,48384350666807),(1219,1035925232752582790),(1220,576509136654090262),(1221,1044962122311327951),(1222,8590344234),(1223,2271899769509577041454780643360774),(1224,118761685926023),(1225,114363102478471),(1226,968389382498762887),(1227,132505044336775),(1228,69521204589670402503540930),(1229,75264635363109006095343816),(1230,136903963369680),(1231,14430101705),(1232,15906570445),(1233,9187577559523492856024),(1234,9187505488733838868674),(1235,13208413754460270772294),(1236,1292599619347955737),(1237,13960339651),(1238,1121523315976634537),(1239,58830046748686),(1240,1121523315976364201),(1241,70126220951341723301773506),(1242,1040455772629557383),(1243,8590426154),(1244,1121530463808970968),(1245,936862535235461255),(1246,1080992019110232231),(1247,8486479672687237652682),(1248,75264118741673954950840514),(1249,1121523315976560841),(1250,14497276099),(1251,1040450275608510671),(1252,1121528814205984976),(1253,19193782289),(1254,11806425149669825175577),(1255,43985767284753),(1256,1121530462130938039),(1257,1048598),(1258,43985767317521),(1259,62129588264977),(1260,2343055),(1261,136904768725208),(1262,614091105752709611690617602242),(1263,70373106745400),(1264,6174687254),(1265,100067437764751),(1266,69521130771167260804972683),(1267,959380532969472129),(1268,9187564033879257505968),(1269,127558852821031),(1270,1237120),(1271,14564319433),(1272,100953275899579284265820174),(1273,1085463728873414798),(1274,101167351095319),(1275,544983389170769934),(1276,1292596872448065618),(1277,1121523315976626377),(1278,1540279456911474713),(1279,34760602292582300919717967),(1280,13356559728525194395722),(1281,118761684885575),(1282,70373106712605),(1283,118761685942470),(1284,1085494518957547718),(1285,1040450275608289415),(1286,132506990485703),(1287,132506990485680),(1288,103375480398456633684475911),(1289,23221395548),(1290,2343063),(1291,118207567044679),(1292,1630361895557636173),(1293,127008761258150),(1294,70126220951343373106135234),(1295,14430118089),(1296,127008090284233),(1297,1666466566462398514),(1298,576524531696156754),(1299,1121523865061089449),(1300,9187564041576711323842),(1301,136903627743435),(1302,72846267160995340651978946),(1303,190223229837386),(1304,9187582055974079889602),(1305,14765719633),(1306,972895731240788169),(1307,118761685901513),(1308,16175112400),(1309,62871780463817277515817103),(1310,123616834470152191827386402),(1311,13208413748962376736809),(1312,157236001693710),(1313,819750800968704143),(1314,1085463729074946190),(1315,8855486620551492485288),(1316,972895731106373779),(1317,1085495067505270953),(1318,113812742193227),(1319,14564352146),(1320,1040450275608486035),(1321,9150666051479267909830),(1322,1121523315305160857),(1323,932356186829086859),(1324,1540294300385599510),(1325,1540294300385599558),(1326,111225898316026437949849648),(1327,8486322025257252274310),(1328,96218408665226),(1329,136903694680245),(1330,13872496542763753201720),(1331,11142315362309238030383),(1332,1044962122311000233),(1333,113812742193290),(1334,8597218666330316988586),(1335,1040428282691272873),(1336,132505111339181),(1337,977399330868134008),(1339,1396179110161997846),(1340,9150670557827942441133),(1341,576949579437753854169768378502),(1342,1067478468093370536),(1343,1072111387911986405949902807054),(1344,8486470663288824971398),(1345,1040432681274695830),(1346,68915929865478614002499726),(1347,7933036814229268979851),(1348,69823804979453883109982342),(1349,1121528813870317752),(1350,1040455773166624934),(1351,1666395641519726647),(1352,15369437304),(1353,1878064824006098994),(1354,1504245711217672239),(1355,1396179110161997862),(1356,125908511481958),(1358,9187577545776375971992),(1359,127008760782983),(1360,1121528813870399654),(1361,136903694917816),(1362,8523422704278848528588),(1363,14832722058),(1364,1049465171377447046),(1365,1035947225669755014),(1366,16616688715103144019930474951534026758),(1367,1121528814205796553),(1368,62127709143057),(1369,113259361722383),(1370,12322888959833724805134),(1371,111225898279992691517685777),(1372,1540279456911474743),(1373,927847080649941007),(1374,797233348962942992),(1375,58828234547217),(1376,8707854095876281778322),(1377,564559297937638673671957897362),(1378,8412526042313250930856),(1379,864790096045736000),(1380,8523413693231168536710),(1381,747785304637775418065544413231),(1382,12416573609),(1383,1117025214175502509),(1384,64684283645937042022654098),(1385,8892375604000108069040),(1386,84628054252211733247762454),(1387,136123913954124955811270482328714163101705),(1388,1504261104783187982),(1389,75264155684704447117074579),(1390,8486321992267675230262),(1391,1040455770549117063),(1392,1026937277300359313),(1393,5302149134),(1394,9187577558973266985127),(1395,13577348635934797389872),(1396,8892357585203820658882),(1397,136904768684213),(1398,117659959230487),(1399,1121526065158389941),(1400,31435871780660140250316814),(1401,69521204589671502350762184),(1402,1117024664621359272),(1403,131957033476281),(1404,1630362445917470767),(1405,1121523315976298665),(1406,9187473962986691526857),(1407,113813010899089),(1408,616566985941897781339550613689),(1409,9003074067446503940253),(1410,12323208724203830894666),(1411,1121502422369714342),(1412,911196412064095052748571549750),(1413,1117024664621293736),(1414,9187451444437322227862),(1415,1080981022584717456),(1416,1103483076057931942),(1417,70428415467721786926940354),(1418,106115221545133),(1419,96768768655499),(1420,101167352152230),(1421,100953792403909748506320910),(1422,1099010264769462444),(1423,1098993220996997297),(1424,132505177284623),(1425,74962256293718159898493070),(1426,113812943519882),(1427,12952879128),(1428,564564738694185799157019934888),(1429,927841582420713487),(1430,9150449850655983337601),(1431,70373106647069),(1432,131957301805227),(1433,75264635367607107359219900),(1434,13208386729564038815782),(1435,153825742750172195952898288667683769876514),(1436,128106460790951),(1437,106115154485424),(1438,68915892985501815422681256),(1439,130303940485286),(1440,8855392030665196699777),(1441,11806492730053185994799),(1442,544997681681326127),(1443,96768767614991),(1444,79167991668751),(1445,8486331036855224877224),(1446,16175112368),(1447,11806492703664571342873),(1448,8523413690482456576143),(1449,614091105974070521880817033383),(1450,101167351849095),(1451,75264635363083714307678375),(1452,69521130766659259036942470),(1453,1035945575932330155),(1454,75264635363083714307678358),(1456,9150666051479267508390),(1457,14462490573459618586630),(1458,13208332681419566997542),(1459,828762948898177171),(1460,1117019159076413545),(1461,8412584591307564245134),(1462,1116991675178483832),(1463,190222692925519),(1464,1630361895557521450),(1465,1117027412192166038),(1466,7600851288121161212048),(1467,932352336927522950),(1468,1666395641519816791),(1469,8855306447427124691112),(1470,1049439880529477801),(1471,124806650757288),(1472,74962256293718160435437736),(1473,1026919682631073959),(1474,8412526040113757872262),(1475,927820695726858321),(1476,1121502422705234089),(1477,113643749955257346237980728),(1478,157235464552465),(1479,8006783227888810475654),(1480,12618117945200002408470),(1481,1085481871218172070),(1482,968375087236817043),(1483,114363102224523),(1484,810742502202212376),(1485,98967590600810),(1486,8590581777),(1487,9150512902143969075257),(1488,927840490828922958),(1489,8486430115490425069607),(1490,1396146123604934675),(1491,355810761995763734),(1492,34760565385583354886938703),(1493,75264524642109965081100456),(1494,16711983320),(1495,12323460916986400858126),(1496,1080969473349263407),(1497,11142869348493644128270),(1498,960678044181140015910979174434),(1499,66524816007216),(1500,74960116241692341310070841),(1501,1080962878159519856),(1502,1010195646232350740450671951938),(1503,411078048925822023393198867443441444667426),(1504,1666395090623062071),(1505,1914089222441812010),(1506,932341891634380939),(1507,8523413693231168536719),(1508,136905573728409),(1509,594245071879327059109264850984),(1510,132506990280849),(1511,136905372786893),(1512,132506721845393),(1513,229255892402231),(1514,13577312602188029632529),(1515,117660697673751),(1516,112443752355270242096021554),(1517,190222692925451),(1518,1026919682966642856),(1519,8412706208291061620930),(1520,70375925235759),(1521,157241975365675),(1522,70376462188599),(1523,108203104088588605979025455),(1524,14942159963120948363279),(1525,23221330012),(1526,132506722099376),(1527,106110926061674),(1528,157239827316783),(1529,1288142752789938223),(1530,1116998823144915064),(1531,11142761204927982592014),(1532,131948911910955),(1533,8855364976073895190575),(1534,1117005970171502670),(1535,132504104665261),(1536,136903694672053),(1537,1288142753326882894),(1538,10552222236475899895823),(1539,1117024662808698958),(1540,1288147150836514863),(1541,103916198355110),(1542,6789212565475876470904),(1543,2809878),(1544,63227824889878),(1545,136355549028458),(1546,8892371093253386789040),(1547,1117024664419311718),(1548,9150666051479267893455),(1549,25577717216070220029365154163137664180975942377482),(1550,127006546518185),(1551,1040450275608486038),(1552,8412544060560386654376),(1553,4722911480553876947000),(1554,8412692695292820635790),(1555,129757137567861),(1556,8855504605810728960144),(1557,1035937327380496551),(1558,616566985941969825737838313646),(1559,132505111232685),(1560,8855306450726129352848),(1561,1080943078694838315),(1562,157239827382319),(1563,100949475365900790123339790),(1564,1288161445024759895),(1565,1288161449185837168),(1566,1040432681274704047),(1567,1026942225639727298),(1568,96723215973969597569703984),(1569,1288161447776223311),(1570,1049435481946030249),(1571,487301631484064890391735115939970007236679),(1572,113812541128848),(1573,8486322008206566809616),(1574,69521389061617488005497026),(1575,8855473083357954695207),(1576,864741711292137486),(1577,9731719192),(1578,72846267097939447303913648),(1579,14832697458),(1581,48384350666777),(1582,828760198038306870),(1583,9039769388963176186008),(1584,72544146350521829964587151),(1585,1121515066753458342),(1586,1040432681274736815),(1587,1504311682318065711),(1588,648581026087968817),(1589,100617193644201),(1590,216198623455789073),(1591,11142090152090762821673),(1592,1121528813870317781),(1593,1121528813870252205),(1594,6287794585089217214182284782297110),(1595,6125535308259966939286511575982094),(1596,1040455772025577647),(1597,63227757527095),(1598,57491281283139507029716096038969032710),(1599,1288161442340200527),(1600,1558377419982389327),(1601,932355636670365825),(1602,9187343341552919609488),(1603,9187564034979238895810),(1605,75264487681060677097013400),(1606,1116998270905753624),(1607,1040440377453437071),(1609,136352327802994),(1610,136904768684245),(1611,114363102232747),(1612,616567892894579966335822430379),(1613,131954281291890),(1614,16175112399),(1616,96768433111086),(1617,1080969472342941779),(1618,8855301945476630511745),(1619,75264044981722556546015426)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400873,get4 s2400873 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400873 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x51c0a58a391949 0x21d23f7c7ef029a 0x21d64f38c83077e 0x24bc24c8a391681) (w 0x44f388750fde 0x1c12000c8151906 0x1f9a3f7c7170b66 0x326a40ac79f0b66)) (q (w 0xcf441d806d1306 0x2f3c3f7881518b6 0x115423684751276 0x26ac0008127094e) (w 0x120c04e892c9077 0xcbc19a85190a96 0xcf462d8c8c90eb 0x49c4ae87ee9133))) (q (q (w 0x115423688150002 0x25ee1f9800092bb 0x152c506809d07b1 0x228e451879e93cf) (w 0x329a4aec95d114d 0x229c4ae84a7175a 0x21ba4aec97b1356 0x26ac00085a313ce)) (q (w 0x129c4ae8c9d12f6 0x2bb443d49e792f6 0x30ac003803710da 0x2741ec833d1556) (w 0x10462a822f044a 0x279c4f78455145a 0x257464e89ab024e 0x102117c00112f6)))) (q (q (q (w 0x21d43dc88c11132 0x4093822f1076 0x11544ae8c9d12f6 0x279c4f7886f13ce) (w 0x25ec4d5895d193a 0x1444472866a8003 0x12ac1a389ff0a4e 0x6a40d1898e845f)) (q (w 0x56c12486ac8cd7 0xf1c34384c88d5b 0x7c40f7806d02a2 0x13245a383c68d0f) (w 0x1a5c34d89290cbe 0x218a34bc4ab16e2 0x1a5a34dc7c11276 0x24ec5fe46978722))) (q (q (w 0x1a1a3dcc0010f62 0xe442558697033e 0x1a5e3bc8c928d0f 0x16c440387bd1275) (w 0x54329483b8f4a 0xc92329c00b0022 0x33c3c1487589da 0x33c3cc48998e0a)) (q (w 0x226644c85b10e36 0x1ee41c886b90ccd 0x228c34b84110d36 0x11d419a833908ca) (w 0x77c47981108ccf 0x19e433a861111f2 0x5c412d81a70916 0x226419e84d902a2))))) (q (q (q (q (w 0x149c52c8a5b1076 0x1a5c25884110cce 0x1ee4451869b0722 0xcd4232847508ee) (w 0x11de25284550672 0x2ff40d3808104dd 0x152c0fb88630002 0x9c45884667894a)) (q (w 0x22660b886550b56 0x1b8c3728bb70df1 0x4b4082849291cb 0x10431f846f0cf6) (w 0xf1c206841106d6 0x2b8c44b865d0916 0x179c2f58763135e 0x10361c889cb00ea))) (q (q (w 0x7160e281bd05b5 0x1032249c76f110d 0x218c0008bfd0f42 0x16c43fe840c8cf7) (w 0x218c0008bfd0cf6 0x11dc48c833b0746 0x8944728a390ca6 0x2264252854b03ee)) (q (w 0x199c12d821b165a 0x12942a58547032e 0x24dc1c28a1c881b 0x146420646678676) (w 0x11dc00086670932 0x10362528a390ca6 0x11ac41d822f1145 0x12c420685ef065e)))) (q (q (q (w 0x129422a8a3910c6 0x45fe869708ee 0x8bc31a440d8ca6 0x1a6c00587b510ea) (w 0x129422a87b91276 0x11de206846d0d2e 0x1c4c3c882990605 0x214421e43038f4a)) (q (w 0x19cc31e86690606 0xe44133848b0cf2 0x1f543a588011186 0x1e4a181c2df0002) (w 0x5442e58655121e 0x104429388b50cde 0x149e1a382df045e 0x31426488b30879))) (q (q (w 0x99c32a828b02a2 0xa6412486c884cf 0x12ac1338789019e 0x1e743eb870b0822) (w 0x2e6a133c0010a4e 0xc0c1338ba1045e 0x16242c785ab14e2 0x151c0fb84db032e)) (q (w 0xdcc24c85190a96 0x28e402084b108ee 0x1a5c206846d08fe 0x8be25284550002) (w 0x104422a8c0f0881 0x11b440a8c9b04cf 0x2054066822f114e 0x229c23f87ef08da)))))) (q (q (q (q (q (w 0x16cc3ec422f845e 0x1c12181c0010f3a 0x10364af8373824e 0x11de3d489d70f4d) (w 0xdda293c1270dc9 0x179c44b80011946 0x17be09387ef12be 0x11de2f784770dc9)) (q (w 0x8bc437849515f9 0x11dc40a879b0f46 0xf143d345ef914e 0xcf408a85eb0cba) (w 0x2054227844b018a 0x17bc25383dd08ee 0xcf45034653845e 0x2b843728ab10cab))) (q (q (w 0x20543d4879b0f46 0x8bc2f784a708ee 0x19be00083768ccf 0x96c0b88b170e89) (w 0x314040878306c2 0x20fc08a81170daa 0x49c3f7866f0cf2 0x2c3c41b84170146)) (q (w 0x432984070cce 0x129c4538477102a 0x96a23bc22f0bde 0x16742c845ef90ca) (w 0xcfc1c68c808ca7 0xf1c50388150692 0x17ac19e88970cba 0x1d408b89cf0bce)))) (q (q (q (w 0x409386f5161e 0x11dc2d987f50eba 0xcfe11784a707ba 0x257c2f388971901) (w 0x1fbc23b85b31946 0x3344554349867e 0x1bd41ee89ce871b 0x8bc25384770b66)) (q (w 0x282c03086488ccf 0x322c1cd8c990c1a 0x2b842b4883701fe 0x48c050809f07f2) (w 0x1fdc3e288a70002 0x199a04fc22f094e 0x1f9c04f8b0f0caa 0x16cc000833f0692))) (q (q (w 0x27e11784a708ee 0x2022050c58b1631 0x31fc2f3889712f2 0x11dc2d9848d102a) (w 0x21bc24a8afd013e 0x16cc3e287f7013e 0x27e11788a708ee 0x164219fc9c50f69)) (q (w 0x276a1a4c9b91626 0x10621cdc86f09ee 0x11de2b4841995e6 0xe4425589430d5d) (w 0x12ac34c84848ccf 0x2c3e086350722 0x14fc253848d10de 0x18d628884bf09ee))))) (q (q (q (q (w 0x19be4e484c112a1 0x19741e3839110c5 0x218a33dc1170bd6 0x19ea34bc48d135e) (w 0x16c4372467b87ba 0x1a5c25346998df2 0x152a33dc22f0cf6 0x89425386978b46)) (q (w 0x1d412d86990806 0x27c117867b0102 0x19ec51c8a288cf7 0x257c3844699813e) (w 0x4400a8017024e 0x20fc34c80178016 0x10441c884850cf2 0x123404f867b0ef2))) (q (q (w 0x1962242c0750946 0x1a661c886c10d72 0x13b434dc3251365 0x1d420886990de2) (w 0x129c1ee83fd0806 0x8bc00084b1090a 0x27c33d87790876 0x100c03a86f2890b)) (q (w 0x1f044374699894e 0x28e437982250382 0x128c040807504b6 0x19ec11784850d32) (w 0x2eb41cd4485813e 0x1514343439b867e 0x31c42c886f109b6 0x1d437789510ad2)))) (q (q (q (w 0xf742018b2104b6 0xcfc1cd84a70d32 0x27c11784850ef2 0xd1c1c6439b8cf6) (w 0x17ac32e8bae871b 0x1e442538a4107ba 0x8bc36b839b0fc6 0x45a242c67b013e)) (q (w 0x28cc55a46878736 0x8bc34385eb0cba 0x12c44d646878736 0x10434384848d33) (w 0x1216117867b0d32 0x27144ac856915d1 0x8bc04f8147090a 0x287c52544858cf6))) (q (q (w 0x13e44e28c4d0b32 0x2c6c1e346878d32 0x4642f5865d0d5f 0xb242a78aed07ba) (w 0x25642cc85a7032a 0x1a6436b84f90736 0x27c33d84850d0e 0x1d7a164c001045e)) (q (w 0xe6c11784a707ba 0x12344d744858722 0x2aba242c39b090a 0x19ec24a886f12a2) (w 0x52c28d84850f82 0x2f4c3c94687813e 0x2f2408b82bd0bce 0x2c0c2d5812d05be))))))) (q (q (q (q (q (q (w 0x129c19885690806 0x12143e0868715d2 0xe6c117814b0a36 0x121604f867b0ef2) (w 0x2e6c343c26d1139 0x1f0457485690b56 0x14fc5758b9a8d73 0x1b245d686b88d93)) (q (w 0x2eb44a846b9894e 0x1fcc557833a8d93 0x126424a87c10d92 0x13dc2c846c98d72) (w 0x169c3e0833b0f6b 0x125424c86c9097e 0x169c3da46b98d72 0x146425f8ae90676))) (q (q (w 0x15a424a89a28b4f 0x1b26117809f0cf6 0x1ef420886350ccd 0x1b242d38875067e) (w 0x1de424286b90a22 0x8bc04f867b0592 0x1ef41a387628b4f 0x155231ac875067e)) (q (w 0x136c32c88f11286 0x12ac1a38af10796 0x45a32cc4110722 0x31c433746678ce2) (w 0xd24020466f9372 0x15ac33384070822 0xe4431a866f0e96 0x121400087790d72)))) (q (q (q (w 0x19ec2d3839b0592 0x1d8a2d3c22f013e 0xe4433380411406 0x121435c85a70cb2) (w 0xe6c04f87790592 0xf1a04fc22f0cf6 0x123432e84a707ba 0xe4408b89af0bd6)) (q (w 0x129c3438b328593 0x186c12d439b8ad6 0x1ebc3e8878914da 0x7241488c850faa) (w 0x15145d0889d1606 0x16cc2d88c9509f2 0x100c1fe839b0f3a 0x31c42b487d7094e))) (q (q (w 0x8bc3e987b115d2 0xc0c0008bfd0ef2 0x2ba42b48881013e 0x1ec43e98bfd094e) (w 0x8bc04f83030002 0x2ff43e987b10c2e 0x604f83030002 0x181c258859b0fad)) (q (w 0x86c3b888db0c6e 0xbf443086e903ee 0x43ce8ba10a36 0x1a64276832518e2) (w 0x2a2c14889b90ad6 0x14644e18752813f 0x2dfc009800f0012 0x27c4808c731392))))) (q (q (q (q (w 0xc9434c84c10ad6 0x27e4dc8c7109da 0xc2a0e4c6530a8d 0x1a54264850b03b2) (w 0x1b3436586371252 0xa44562873d0b9a 0x15a448385950956 0x2e6c563874b0676)) (q (w 0x144428d85190a82 0x13dc26d8a390002 0xc2a117c1c909f2 0x2374264855704ee) (w 0x173436686371252 0x16542ae813b0c4e 0x12ac56384db0002 0x4c0048663120e))) (q (q (w 0x148c51c84f9001e 0xc0e148896285fb 0x4563874b05fa 0x152c0fb81c909f2) (w 0x418142fd845e 0xe642cf83bc8607 0xc0c2ca85690676 0xbf42a581cf03ee)) (q (w 0x28e40e484f7045e 0x22da181c2fd0282 0x1b3449484c7067a 0x1e9c3d287ab0956) (w 0x72426d80010606 0x152c17e821b0456 0x29245804303845e 0x152c4c38b190cca)))) (q (q (q (w 0x113c4a08aca8737 0xb2c58085ab01be 0x13e427b8a390b16 0x16b4438854b03ee) (w 0x9243c840df8002 0x2fc42aa85590956 0x28542278407186a 0x16542ae83d91552)) (q (w 0x222c36688dd01be 0x21c45d9806d1092 0xc0c1cd825b0b5a 0x29c40e4822b0436) (w 0x8bc2a581f705fa 0x12ac3cb40df8002 0x20c426584c702b6 0x1b41ec833d17e2))) (q (q (w 0x24a444588711766 0x96c36688490b5a 0x7dc0e484db0002 0xbf42a5821b0456) (w 0x2c04495422b845e 0x152c309821b14e2 0x37c003822b0186 0x30e0e4822f05fa)) (q (w 0x16541368c871601 0x30e0e480c30ad6 0x30a06fc4110889 0x30e1f889ab013e) (w 0x29aa0e4c4c1122d 0x2814394422b800a 0x165427b82911606 0x2e8428d87b10b22)))))) (q (q (q (q (q (w 0x1b32117c6d71802 0x274a17ec55711ba 0x237420887cf07ca 0x12ac3668a251252) (w 0x8bc2ae87db0fae 0x30c3ea879d0002 0xd243e7422f813e 0x156c5e0855d080e)) (q (w 0x12ac36688dd0aae 0x1ec43eb87db0492 0x30c11787890faa 0x134204fc001013e) (w 0x1e72181c9b306f2 0x117c4fe4349973e 0xf1e090870a8737 0x210a1f2c12b0001))) (q (q (w 0x2a4c36544458102 0x59c58b808e890b 0x2a0c12d44f9919e 0x25242d6459b818a) (w 0x164462f85988b4f 0x7c401881ee8c0f 0x12542778ad28063 0x9dc27544ef90de)) (q (w 0x185e32f884884ef 0x224a2d3c3910b4d 0x2c243c142bf857e 0x18d62088b6e8c4f) (w 0x2a3a329c7890f26 0x36c55c8a770aee 0x237433486790c46 0x21ba2bbc4110ce6)))) (q (q (q (w 0x272c3714659941a 0xec41e946638256 0x78c61981e48763 0x19c64d387a48ccb) (w 0x13400e81a311d9 0x222c4e9811705b6 0x19ce365861d1092 0x19ee31b86bb12ed)) (q (w 0xbe417280010d8d 0x1ae61a389888d0f 0xc1c104820d1769 0x3344b046c98612) (w 0x4a438b83530fce 0x1f14437848d0002 0x24e239ec38b0fee 0x172c34a8509038a))) (q (q (w 0x1a7c266868d0d0a 0x29842db84ab02a2 0x202432480a7101e 0x24dc1ae88030732) (w 0x115462d87e706b6 0xe2c19e873d094e 0x1df43ec83d707b2 0x1cc037807500e2)) (q (w 0x4ac09486f50e2e 0x1fdc3e2875d0f86 0x716036800107ba 0x16da342c33d18b5) (w 0x1234244473d8696 0xa7c12489088ea7 0x23ac0d185ba8ec7 0x2f41ba80911796))))) (q (q (q (q (w 0x259407880f30746 0x1d743e18455126e 0x3c63fb87c50fea 0x12544378a350fb1) (w 0x1fdc3e284a70592 0x115456a80f086eb 0x155c34484c881e3 0x3c414885750af6)) (q (w 0xd3425587e706ea 0x23c42ee89291012 0x4642f385e90bd6 0x203c3b1879507ba) (w 0x3c60e287351022 0xad444a851f1775 0x132228fc30f0562 0x8fc0a885570ae6))) (q (q (w 0x24a428f828b051a 0x17a4250893711e2 0x45c25583750bce 0x31406687e71012) (w 0x1f143b1879501e2 0x203c40887170fee 0x494094812b0dea 0x3c61ee81c50002)) (q (w 0x294c3ec833d12d1 0x202425883751832 0xd36066834c86eb 0x3c440183750fce) (w 0x1c5c0e283dd101e 0x3c640880010252 0x4221bac937094d 0x22ea084c0bd083e)))) (q (q (q (w 0x129a1b8c37106d6 0x1fdc3e283a31276 0x244084457587ba 0x2f422c80ef0882) (w 0x3341b885750c8a 0x16d43a9899d0fce 0xbe41ee87f50f86 0x49439a812b0dea)) (q (w 0x3c42b881290e2e 0x17742f388970bbe 0x71408b85e90cd2 0x25e45f740918002) (w 0x13f452387d9091a 0x276c279838b0ae2 0x45c2f388970122 0xf742538001038a))) (q (q (w 0xa205ec0f108f6 0x3132014c03b02be 0x21e2077c99d08da 0x3bc3f380cd0822) (w 0x1f141df83c1101e 0x3c4094871707ba 0x2f400081c50122 0xf9c32185b48213)) (q (w 0xf9e00082f906e2 0x1f9c27ec86f1339 0x1fdc3e2810907ce 0x15c4094871707ba) (w 0x71404883a501e2 0x1f9a084c0bd0002 0xf7c1b887d910d6 0xf9c3f3437187ba)))))))) (q (q (q (q (q (q (q (w 0x1c5c1ee87d910d6 0xe2c07885710252 0x40e28091074a 0xc9c2fa43e78212) (w 0x1f0c3f38c5b08b2 0x13f400082f90fea 0x4241b883e70782 0xf743fb87c5017a)) (q (w 0x4a438b812b0dea 0xe941c580f10ae2 0x24600081c50122 0x26c01580f90085) (w 0xe2426b83d90322 0x11ec27983550b32 0x39407386488057 0x26e00086ca8087))) (q (q (w 0x12449b83a31835 0x1f9c20380430896 0x29642aa87170e6a 0x15e42b98129024a) (w 0x136c19e881b1022 0x19a449484c9099a 0x179c2f488f10bba 0x2cec11081150dea)) (q (w 0x3141428b151776 0x1f143fa875d0f86 0x2f60b381510fee 0xf643f3838d0fb1) (w 0xf3461d40f988a6 0x1a343ec883f07ae 0x3e419e84cd139e 0x2c7458f86f50836)))) (q (q (q (w 0x192409581eb0e2e 0xbb459d812904d6 0xa2c58a8bbb049e 0x5bc0b381510fee) (w 0x203c40484ab017a 0x16aa07cc0911006 0x7c443781098396 0x30ec036892516e6)) (q (w 0x1a343ec883f022e 0x1fdc3e284cd139e 0x2024401880f0956 0x24dc61f851e8323) (w 0x7163fb87c508a2 0x1f9c61d84111351 0x1bd40c8833d038a 0x1c5c17782170256))) (q (q (w 0x3e415882b71776 0x59c0a888110122 0x203c40484ab017a 0x9ac5dd40f99006) (w 0xae45ab828b162a 0x203c25580bd01f2 0x2f640481671006 0x2d5c58a856b1775)) (q (w 0x59c05e80030572 0x3e64c28796817b 0x1e5a0c8c88303c5 0x146c46541c59482) (w 0x9244c6424f8286 0xade10281de850b 0xbe4193c0011085 0xb6417085d286e3))))) (q (q (q (q (w 0x172c4a789d30bc2 0xe2617c80010be6 0xb8c14b807b00fe 0x18dc184830b06e2) (w 0xf0617c80010b9a 0x274a1e6cae71025 0x86c36743e78196 0x116646e855688a7)) (q (w 0x1f3a17ec4ab05f9 0x1f6c3eb87d507f6 0x13f61a380de89af 0x147e43984d5106d) (w 0x21222aac4a507b1 0x10442ac45738002 0x1eac0ce877e8ab3 0x10b420d4575901e))) (q (q (w 0x15e652785950837 0x23422bdc4751545 0x33408c45df818a 0x192606688d08c87) (w 0x2c62344c3910ebd 0x2acc134468d831e 0x1f4c3d8833a8d9f 0x1ec23afc3ff07e6)) (q (w 0x2aec62847639356 0xf841e447718f3a 0xaf423f85988efb 0x1454f8a608f6b) (w 0x1f123dcc1711592 0x24ec2cc47e390ea 0x3dc5c785548fdf 0x20ee2238aaa902b)))) (q (q (q (w 0x59c1358b151819 0x15c4146828b16ba 0x2c52428c0030572 0x2e82431c0030572) (w 0xae40b38b570ad6 0x13fa431c8630006 0x164c1c28879910a 0x2b0c631826b123a)) (q (w 0x1ec415c88d3043a 0x22060018b070166 0x218c4408c0b0629 0x218e42880030572) (w 0x220656281670801 0x2d5a443c06d11a1 0xae418a8c0b0b42 0xdc40a48998006))) (q (q (w 0xdc07545558aaa 0xe1427f84d9151a 0x2cc631881b01ee 0xc15c8b071632) (w 0x15ac5b548158962 0x234c40a8b5703d6 0x226410e80030572 0xf6a40ac85110c6)) (q (w 0xf62428c31f0642 0x218e1ed83af875e 0x2c622d0c5a115c9 0x2d2433248998572) (w 0x1b0c304466583be 0x11b458646c38cca 0x81c36148a38006 0x792453c7e70dd6)))))) (q (q (q (q (q (w 0x18bc438888b180a 0x1b0c61982d50c5a 0x220c33242d5914e 0xb5416f86df03ee) (w 0xa2c11f815104b6 0x27b414688a30252 0xb5609580030572 0x2acc13781a70fad)) (q (w 0xb52441cbfb0d87 0x16bc5b642d5902a 0x89c36f48159776 0x168418a48a385de) (w 0x2c6415a818f02da 0x8c20c7c2b5028a 0x96c453c8ff040e 0x22ce2d786f902ca))) (q (q (w 0x1cc08b85c304dd 0x594609825b034e 0xad40c788b30dea 0x305a0c7c12b05aa) (w 0x10c60c804902ba 0x142a2e1c7c30fea 0x154c05d850f0752 0x1f9c22f89f70816)) (q (w 0x203c258824b0b86 0x8fc0a8828f018a 0xb740f2829104ae 0x1774438831505b6) (w 0x17ac0fb861d0d2a 0x45c13785e70bd2 0x1d7460981250e6a 0x2fe440887c30fea)))) (q (q (q (w 0xbbc094871700e6 0x96c5dd86f5036a 0x229c37c40bb9862 0x2ee12d80bb0b5e) (w 0x25c264818515ad 0x14b429585250132 0xb7428582570496 0x98a0c2c4ab05b6)) (q (w 0x16dc556874f0ac6 0x26404b838f0076 0x138426f852f1402 0x132405385310a4a) (w 0x2240458151026e 0x85c14881f103de 0x1f2c3b287fd162a 0x16bc40984ab0f9a))) (q (q (w 0x3b421283e284c7 0xec156809901e6 0x175c2db86250192 0x2802076c5d3027e) (w 0x14ac19e83d30716 0x138404c84c707ba 0x3b2079c5af007a 0x2cec0fb80f30ba2)) (q (w 0x98c0d18b6d04a6 0x17540c2819f0352 0x187434a85dd1252 0x179c2f485eb1116) (w 0x1ff417c8275022e 0x204c25587cb0eca 0x173c35840ed8b5e 0x105406380b90ab6))))) (q (q (q (q (w 0xb9c16c40f38496 0x616478861d17b2 0xe2c292881f07b5 0x179c34a850f0a16) (w 0x2552131c5e91252 0x68c0fa85d302a2 0x6141218263033e 0x16bc2f385e91252)) (q (w 0x7c2131c6b30956 0xc4c5b68b730212 0x182084cbf50562 0x4dc29083bb0766) (w 0xa340f385fb0ed2 0x42418a8b150516 0x1fac492877710de 0x98c08a895f018a))) (q (q (w 0x1bc03880f30b6e 0x1c6c39c80ed00da 0x1f3440981290956 0x1ff43b287cb0df2) (w 0x304c2d787ff17ea 0x3fc2588b81182e 0x16fa030c0bb024a 0x248c0098b73187e)) (q (w 0x21b43f382b1089e 0x314066828d06a2 0x1fdc3e281290e2e 0x16ac0218b728027) (w 0xbbc10b8b3f162e 0xecc3bd40718292 0x1da402185430a42 0x2cec5ca8289051a)))) (q (q (q (w 0x21bc0388bbb0562 0x19a45c887e7133e 0x1c5c00981150bd2 0x1f1405e880f0252) (w 0x2e0403087f71022 0xb5460380bb0962 0x2b42009c18f0256 0x13fc2aa8a8d03d2)) (q (w 0x2d5c1c280f716ce 0x206c59d8a6316ba 0x12c415c8c310ad6 0x162425085aa8087) (w 0x129c5bb887280c3 0x1844e8859f0ad2 0x30c458c817511a6 0x154c21f40718572))) (q (q (w 0x69c28782dd1812 0x19a44458bf1186a 0x183c1c5861d0d2a 0x19941de86090c16) (w 0x115415c88d309aa 0x167c2b4833d0676 0x171c4c584d1064a 0x30a40e780710b26)) (q (w 0x2e1417786df03ee 0x12c40a881751386 0x96c4698b191696 0x96c44182b91862) (w 0x1c6009818f0256 0x2d5c1c2891d10f1 0x15ac40d8a6316ba 0xae458a8ba10177))))))) (q (q (q (q (q (q (w 0x5c40218b18817b 0x186461040438572 0x1c458a80bd0086 0xae4469818f0256) (w 0x111c45b40138026 0x30ac4dd404381d6 0x2a7c046407182f6 0x5145be8178817b)) (q (w 0x3ce1cf83d681db 0x3de1e8812b116d 0xdf4280812b0179 0x3c07980f7129a) (w 0x152c28d85190012 0x28e4258813917da 0xc4c15a82b107e2 0x2e540738042817b))) (q (q (w 0x225413584830516 0x5e42a085ab0866 0x152a021c1390622 0x246c02183150b4a) (w 0xfc451c812910de 0x1f92021c12b017a 0x121a079c6eb086a 0x104407bc8410cf2)) (q (w 0x252c079c25b01e6 0x2fc207fc25b00da 0x19e441f85cb111a 0x3fc1eb838b0912) (w 0x96c0758287047e 0x23459240ff87e2 0x261c0fb80ff001a 0xd541ab83530a9a)))) (q (q (q (w 0x246c24688c106fa 0x4ac021832f13de 0xfc43b18129017a 0x19c32240438026) (w 0x161401d8463012a 0x136c024855d0b6e 0x5e420e806b0b56 0xf744a883f7114a)) (q (w 0x1f443ed8c2f0496 0x1d243d787d30f62 0x1c2c37481390fba 0x17542f486bd0252) (w 0x17ac4388bf703ee 0x2acc0928729022e 0xa4428d825b0256 0xc542e9813f1742))) (q (q (w 0x2cec16f8257122a 0x7dc0fd81ff05b6 0x1f5c5fb81a7111a 0x1ba400987490fa2) (w 0x17ac43885e70c3a 0x96c0958ab3022e 0x27d4314403b8086 0x2d5427c404393a6)) (q (w 0x2c5459d8ac5119e 0xec1118b4d0256 0x12c40df40498026 0x2d4c09581f3162e) (w 0xad4562851b049e 0x2d3402482b10572 0x126009803b0446 0x5c42588b5103e5))))) (q (q (q (q (w 0xad4562824f185e 0x88c5a682b10572 0x2d3458a8b3c80cf 0x2202033c22300ce) (w 0x2d3403381450286 0x4c01d80490446 0xee26789bc8027 0x1eaa024c3f30dc9)) (q (w 0x1e9c3d2879f07f6 0x1e9417e87aa80cf 0x2b4a04ac0010f4e 0x235457440bd89f6) (w 0x269406140ff8676 0x12fc53e4109877e 0x63e2328a7282f7 0x204fc139013d))) (q (q (w 0xfb401541bf8272 0x73e1fc875e8057 0x2d0a0e0c3330381 0x27143b341ff8b66) (w 0x9ae23a8c9484c7 0x139a143c8750cdd 0x28e449a42ad8b62 0xb564e28998856b)) (q (w 0x279417ec9ab06cd 0xd5e4e28b1286ab 0x2a12181c3250605 0x4c43014367829e) (w 0xc062d983008777 0x11da1e8c1310cd5 0xdc41d43e38b12 0x10962d78c2287f3)))) (q (q (q (w 0x1862219c00108c1 0xcac3ad443f8566 0x80c410811688c3 0x20412d446380e6) (w 0x14496826288ef 0x2a245468a9f06b6 0x133e4b5811684c7 0x139e37c85af0de9)) (q (w 0xaae1118acf0555 0x12542d180bd1195 0x191205ec4ef0932 0x14a247c491091e) (w 0xf7c4b380630352 0x117c4ea8a110922 0x1d843fc8391135e 0x1bdc40587e90e32))) (q (q (w 0x17a433485e70026 0x18e08b85eb0cba 0xe443f289f70e29 0x179c44b80630916) (w 0x4a439b8013022e 0x96a031c12b024a 0x202c0fb8223086a 0x13e6095854b0dee)) (q (w 0xdd63e485a306e9 0x202c3e489370591 0x13e428c837489f7 0xfdc27d437580c6) (w 0x4c03187fb06ea 0x3c4344880880c7 0x16bc009806301e3 0x17b41a68b9880c7)))))) (q (q (q (q (q (w 0xdd6062889e869b 0x16ac1c2856d0905 0x3ce079848d094e 0xdd614583750511) (w 0x12544e28659140d 0x2e541ba87690942 0x18c095812901e6 0x15140fb825b097a)) (q (w 0x30840bc83150a82 0x24540bc84bd17fe 0x129428c83bc81e7 0x24dc05e83a100d2) (w 0x2e6c0a7800f0592 0x4a400983bf069a 0x5e425e812b024a 0x462034c3130562))) (q (q (w 0x2b24227883f018a 0xcf421683c90cc2 0xefc46384d912a2 0x69c3d940bd87ba) (w 0x1af4438858503ca 0x112c08b85e90bd6 0x2f420d81510ade 0x1ac2ae8005001a)) (q (w 0x129425183f70b56 0x1a428d824f185e 0x96c07982910626 0x4ac09281290026) (w 0x12f426d80630962 0x23a031c91502f2 0x2c5c0f987b9005e 0x18c11182ab02e2)))) (q (q (q (w 0x12c40958013077e 0x2e0a031c179097a 0xbbc1878b1901da 0x5e425e806305da) (w 0x18e00985af01e2 0x4c40889d71825 0x1a6031812b0df2 0x26bc4ea83df091d)) (q (w 0x148c2da880d0722 0x1ff439c86f900d2 0x4c17c80630f96 0x18e001812b024a) (w 0x2b140f98171049d 0x139c11188cf1676 0x1d437086ef0006 0x4ac031806d0102))) (q (q (w 0x1d421c40038026 0x1ce42d7873480c7 0x1ae58a8b4a80d3 0xc15c81490286) (w 0x2df421c40bd8986 0x22ec22a8c010b32 0xae400983e10db2 0x3b609580030252)) (q (w 0x10fc5cc838d0871 0x3c626180030026 0x51400182b90d19 0xaae44c800281e7) (w 0x132c12d853103c5 0x514155815102ce 0x196c308892901e2 0x4ac0768ab50cc2))))) (q (q (q (q (w 0x3b600983470252 0x59c12d40bd817a 0x5445c181e301e3 0x4642f588711632) (w 0xc15c85711522 0xaac10380f08233 0x1bc438980cd0232 0x2e0c1444119983a)) (q (w 0xae42b88a91181a 0x4a408c42ab8006 0x221208cc12b0556 0x2d745ab82b1923a) (w 0x298c21f812b1862 0xefc08c81450ad6 0x46600182b90026 0x5442e440bd817a))) (q (q (w 0xc5412d81f71632 0x2f40a482ef162a 0xea05ec0030572 0x300458c8a0706fa) (w 0xae42bd846d0b32 0xbfc12d403b8006 0xc15c8149162a 0x130c1a742ff83ee)) (q (w 0x17b4129843f0b82 0xf403282ff01e6 0x26404b801b06de 0x2ac42f585d510e2) (w 0x1c34375811707c2 0x7dc01d87df0e9a 0xc09480bd0026 0x2cec44c401b8256)))) (q (q (q (w 0x81c2e4434d8006 0x96c513846d0dd6 0xd340a881670326 0x1b7c59d82ef0556) (w 0x4ac00180bd0036 0x4c58a84768037 0x3c205ec0030572 0xefc095834d1566)) (q (w 0x96a078c0f30026 0x3c455980630176 0xae400983bf0256 0x59415540f18006) (w 0x3c20b3c2211676 0x2eea00dc01b017a 0x96c58a81650176 0xae400983bf00ee))) (q (q (w 0x59c12d40778006 0x1dc37a88a30102 0x176a03bc0030026 0x25c129803d00ca) (w 0xbfc0fb82ab0132 0xf600182b9062a 0xf417782ed0555 0x1f9c2368a26807b)) (q (w 0x200c1a68ab50326 0x197401e8c1d01e6 0x1bd42f585d510e2 0x310c2fa80910e2e) (w 0x4c17c81290256 0x1d743fa80030ae2 0x30c200dc01b00ee 0xc15c856b16ae))))))))) (q (q (q (q (q (q (q (q (w 0x3b4236872a807b 0x5b40c98731144e 0x1b6c03a80030556 0x6c092803d0026) (w 0xec395403d8256 0x96c0fb8ba7019a 0xf41778b15062a 0x4c09481250df6)) (q (w 0x54400d80030572 0xf40928734807b 0x52458c403d8036 0x10fa032c0030572) (w 0xefc0a28a630562 0xc15c828d0026 0x1cac1a3811880ef 0x3c41f0803b1156))) (q (q (w 0x19409587350db6 0x31400d8013024a 0xc15c803d051a 0x1b7c2d0834c8037) (w 0xaaa01dc0030572 0xae4079843f00d6 0x64201dc03b0006 0x6c1df812b1566)) (q (w 0x544009825b03ee 0x4c0328b7a8027 0x1dc155401381e6 0x3cc0098b1502e2) (w 0x4e01d80030572 0x2cec1778c1d0555 0xc01d80130dbe 0xee06687128027)))) (q (q (q (w 0xe00181390025 0x2fca009c8f10ab1 0x222c32f8ab30d5e 0x39c0728140807b) (w 0x29a40cb8a6e80cb 0x16602c810280d7 0x1de003800d011d 0x1e543d4829b1021)) (q (w 0x1e745ce86e4812f 0x16408740998002 0x87c229405580aa 0x2ee1f88b9680b3) (w 0x19a4245895714b5 0x10442f385e9112e 0x10c424083b8817b 0x104001804a81db))) (q (q (w 0x3c636285aa8083 0x12c2368adb0725 0x2f22079c4070822 0x168c5064103857a) (w 0xe0c2a284fe821f 0x5964d085208233 0x1c2419f829111c1 0x300447e8a630f0e)) (q (w 0x4400a814f0c8e 0x56246886f0016 0x9b411e812305ed 0x65c2c585ab061a) (w 0x2ca40ea823c82cf 0x3c0a78ae110e6 0x129c0cb84bd0012 0x540b38a630af6))))) (q (q (q (q (w 0x13cc2768197097a 0x19841e486c28013 0x85c12d8ab31082 0x129c05183dd03ee) (w 0x26403a8910801f 0x560008be51086 0x1e5437189d70f25 0x210c03a86f6829f)) (q (w 0x53c000801502cf 0x1e745978728802b 0x46200ac001002a 0x543da82bd18ca) (w 0x50c0a481f7025a 0x2620b6c0a30472 0x1664148819192c6 0x64e00081f70232))) (q (q (w 0x64c0b880a110c9 0x9441f484b10286 0x28611c8149066a 0xd8c03b841b0725) (w 0xce26c81f50066 0x1d743ec83c10f51 0x189c29e86830fea 0x16b436688d70cd2)) (q (w 0xcc59c8a0715da 0x28430384db0232 0x50c0fb816d0242 0xcbc1ee84b1038e) (w 0xfa40a4833504a2 0xce05182390002 0x28639a86870f51 0x16b44b1865d1241)))) (q (q (q (w 0xcc2d5416d8082 0xce0e681d1094e 0x281c26c8aed113d 0x96c19e81191566) (w 0x4a410b800f0b32 0x94401980030626 0x5240fb833507d2 0x28c25885ab0286)) (q (w 0x3e0e681d1094e 0x50c1c18a311615 0x2bb408040338296 0x40600084931882) (w 0x188c0808a1501f9 0xb342f9863d107e 0x54410b80450002 0x134c38f89c706be))) (q (q (w 0x50c0a481f7106a 0x10b419884b10296 0x3c019826b086e 0x129c0518b0f0b56) (w 0x297a022c1cd03a2 0xb408b806d0456 0x1eac5c887ac805b 0xb46208aed0e0a)) (q (w 0x297a016c04b0002 0xb42258991079e 0x1b3431e883f0cd2 0x85c00082cd0be6) (w 0x71c0a1814903ee 0x9ac21b842d0662 0x2c3c2d5800f0066 0x7340e884a70146)))))) (q (q (q (q (q (w 0x1cc273402d808a 0x222c43888491766 0x113c57640fd8bd6 0x4a407e8115018a) (w 0x114016825b0472 0xcc135842d03ee 0x129c05185ab001e 0x2032016c1cd03a2)) (q (w 0x1163d38793120a 0xc4c16581210029 0xb412888730fde 0x52c0a1814903ee) (w 0x129c00780330146 0xb60e681d10b56 0x1fbc50f829102d9 0x524128833b10e6))) (q (q (w 0x40600083dd0296 0x1ea43d28b8b0f59 0x42e686bb12c6 0x1e9452e87ac82db) (w 0x20320c9c0010f52 0x137c3b287cb166e 0x14ec25a84dd09c2 0x48438b41c78a7a)) (q (w 0x204434382a90e6a 0x17042898bbc83ab 0x1eec3aa8801100e 0x14ec0e384b5031a) (w 0x1b1c12e81d50a7a 0x16b446b816d0326 0x2194080841d04d6 0xb400180010472)))) (q (q (q (w 0x6d40fb800f0066 0xf7425885ab0aba 0x7340e884a70146 0xb5401e8572801f) (w 0x314367402d84b6 0x134c34d815116e6 0x10b4135825b005a 0x86c11483fd07e2)) (q (w 0x7dc0078ae90a8a 0x12c42d5814b0292 0x74425380a307ba 0x4512400f839a) (w 0x16643de83130956 0x232016c7c1064a 0x231c202885103d6 0x104401681190a8a))) (q (q (w 0xcac3e4833f04a2 0x2c194832d0022 0x157425380a3001e 0x7440a181490b56) (w 0x2cbc3cd400f839a 0x7dc2ca83130002 0xcec24d87270b3e 0x3c24a84990296)) (q (w 0x2ea404f402d89e6 0x1f0419f87bd09fe 0xce26d83290f92 0x6c0948aed13c1) (w 0x104421d88290002 0x21bc27b800f091a 0x50c246802d0066 0x122201ec14b001e))))) (q (q (q (q (w 0x864582408d8cea 0x23432e86c1170e 0x203c24683bf0722 0x23043ed408d801e) (w 0x202c0078499011a 0x13dc08c803d100a 0xb4019886f06fa 0x52c0078143091a)) (q (w 0x23650387e8807b 0xdf401e8a070081 0x50c016803310de 0x3c24a848d0296) (w 0x642016c00f13b6 0x1144437812706a6 0x24fc46f80e31122 0xc4c148814b0002))) (q (q (w 0xce016800f03ee 0x2acc51080fd022d 0x21bc4cf825b0006 0x89c0a581f7138a) (w 0x3c0168229042e 0x4b40588014807b 0x2d2c6208770802b 0x5410c812704b6)) (q (w 0x126c246814303ee 0x125c1bf8a370066 0x18f450f8a0706fa 0x27144378a210be6) (w 0xb401e80010296 0x3e0a4800f092a 0x126c397872710dd 0x1ca4172879c802b)))) (q (q (q (w 0x29dc45e890e8067 0x17a42e285e70c3a 0x203c5ea86f6807b 0x23e428440b18f56) (w 0x43d383910b5a 0x1b41b882ea81fb 0x60c2ec81f50c66 0x67c0d1825b02a2)) (q (w 0x223453b828304ba 0x18742e282d905ba 0x1cb408a85e70bd2 0x1cdc12487330e3a) (w 0xf6402e813c8203 0x131a02ec61310d6 0xc3924119988e 0x5b614f82a90e46))) (q (q (w 0x6ec054825912e1 0x43408583070612 0x26da054c5e30c7a 0x5b437d410b85ca) (w 0x35606a8ba4821b 0x2f606680bd0229 0x5b61d283ab0a11 0x6360c681830991)) (q (w 0x274a0c8cadd0f25 0x42f941938002 0x66e0cd83868377 0x121a0e6c1210db1) (w 0x29aa0e8c4110aee 0x2160018745010a 0xe401bc03710d9 0xe60018745010a))))))) (q (q (q (q (q (q (w 0x177a042c65104b5 0x1cc43680030002 0x1c41f88bb083ab 0x5440ba816b0d1e) (w 0x40eb81a703aa 0x21400187a70dca 0xe601c80030e8a 0x1bdc038c0731081)) (q (w 0x5ae1548424810b 0x12cc3fc8b790fbd 0x48439841758972 0x4c36541d58e26) (w 0x89e03986f48027 0x22c0b7800514c1 0x222c1028c388117 0xc000857312c6))) (q (q (w 0x12c44da416f84b6 0xaf4070828a8457 0x1c15e8bc910b2 0x1fec06682668473) (w 0x64a12cc711175a 0x9b60018267818a 0x151c3b482911859 0x24bc0fb85190616)) (q (w 0x30c4f4847b1276 0x2c1df899707e2 0x96411580030002 0x1400380390082) (w 0x2b02145c08b0472 0x11ec49d892f0766 0x129a155c00b000e 0x264c1c582ab0ea6)))) (q (q (q (w 0xa2c0b7851f0522 0x15cc2f986770c7a 0x8ac00180010016 0x1c01c804104b2) (w 0x9b40458239000a 0x2c236876c8017 0xe600181ba8017 0x2a0a0b7c1451265)) (q (w 0x6645b041bb81c6 0x49c36d422b89a6 0x386070882a8473 0x40212cca7f0be5) (w 0x406001872311ce 0x1e9a136c6350e31 0x2a82145c6f30426 0x1dda155cb8316fe))) (q (q (w 0x2a345448a43006a 0x98e54c8262806b 0x22145648007006d 0x195c55b40078962) (w 0x4d45b88758806f 0x17c52b42b18262 0xb2e03a8ad88573 0x197c09186f7170e)) (q (w 0x203c1df80011092 0x31a43d542eb824a 0x1ae217bc1250246 0x32c63642ff819a) (w 0x1cc09586f6861b 0xc9600187971212 0x32c36a829f10f9 0x202c1ca8052865b))))) (q (q (q (q (w 0x78455681fb129e 0x21c40ac8153034a 0x17ac123824110ee 0xc9403980cb0bce) (w 0xa7c37b8c350e6e 0x4a438c812b024a 0x1e5c3fc87c70ec2 0x14e3bc88130006)) (q (w 0x4440f28153093d 0x21c424882e705d2 0x17ac4d784cf0d2a 0x69c34e80810bce) (w 0x14e029877e8223 0x4ac37b82070869 0x1dfc029880f1016 0x21c463b823080a7))) (q (q (w 0x258a0acc1170bd6 0x11120fdc1fd054a 0x1dfc02982318002 0x251c133828c8483) (w 0x7dc409800b0a9a 0x1b1c14882a90f2e 0x18f41838b4f0aea 0x1bdc12087db07e6)) (q (w 0x1c6400085f300e2 0x9063bf80530f56 0x1bdc12081231189 0x43bf85f300e2) (w 0x212120c0530f56 0x17cc120877f024e 0x274a029c0530002 0x2164248677015a)))) (q (q (q (w 0x2b63cb883f1099 0x7dc11183090f55 0x99e16182728483 0xc3c0298b15120d) (w 0x906120805284e7 0x240424e856d0b55 0x2ac08a428d87de 0x206c40982ad049a)) (q (w 0x93637b87f90f2e 0x1c642b580bf04cd 0x2fe14d82991026 0x2fc11285410499) (w 0x1eac10f821b120e 0x2fe11f80530446 0x15ac27b849d0b55 0x48438c82a91026))) (q (q (w 0x1f6a126c7c90ff6 0x151c14682679396 0x23144b180bf049a 0x1eac37b890705c6) (w 0x88c112821b043e 0x14c3e487fb03ee 0x17cc31e88491116 0x317205fc25705be)) (q (w 0xa4411f80c504f2 0xa36424888b022a 0xd5c152c6c10fd1 0x16241f1809f100a) (w 0x160440984ed0392 0x202c2d5855d051a 0x152c26d849d07ba 0x1f243fd8549141e)))))) (q (q (q (q (q (w 0x1b3435e88490cbe 0xc961f883d6855b 0x14442d387db13b2 0x2124445838b1016) (w 0xab4288880b0a1a 0x26dc16f80bf118a 0xab62d688f9131a 0x219c0be84c3095d)) (q (w 0x144428d8b3f0a16 0x16aa0bec80b00a6 0x17dc0be88cb09de 0x1604211855d0d66) (w 0x1f243fd817909b6 0x16b447c86cd0d7a 0xa4409c88130006 0x1eac0298893159a))) (q (q (w 0xb7c12b80bf055a 0x311205fc9b7131a 0x544200417d8286 0xa44065887704af) (w 0xbb415f88930e32 0x1e5c0298223120e 0x4a446c42ad8006 0x5e40be82ad162a)) (q (w 0x400181390446 0x258a05fc053017e 0x1eac000898d051a 0x1fa2156c1f7051b) (w 0x204c19e899d18b6 0xf9c3ed85af07a6 0x150c22a83b313ae 0x2af42d581650a42)))) (q (q (q (w 0xbb4001879705f2 0x1c6405f880f1016 0x87410b89070252 0xf9a15fc2ad00a6) (w 0x15ac1a6c8130b5e 0x2fc40780030f2e 0x85c48381290e32 0xd3e1568053043a)) (q (w 0xc4c2508a630699 0x4a438c80030f2e 0x14c10e8217120e 0x203c156834f057e) (w 0x2da429e42ad817e 0xc1f38796857f 0x203c17b828c869f 0x1eac4db88c5017e))) (q (q (w 0x4a41a78718851b 0x1b42dd428d851a 0x202c0f9894f155a 0xa040a8815f02ae) (w 0xb9c12383150522 0xb6c16e82df05d2 0x17a42f5861d0b8a 0x1c6406586d50bce)) (q (w 0x49409486f70e6e 0x400d812b0f2e 0x1fe43e38761051a 0x201415680bf00a6) (w 0x55e36a87188037 0x91e3cb815f8252 0x16cc4b182f71189 0xa3613288888503))))) (q (q (q (q (w 0xb6e1ed805f14d5 0xaa43cb81bb0e31 0x6ee14880530536 0x6ec409846d1515) (w 0x43d589630522 0x7dc3f480530446 0xb42a180088377 0x3064647846d07b2)) (q (w 0xbde258835b1316 0x28840b280090a05 0x11b439d4009801e 0xd3438c40098012) (w 0x1bda0b2c46f08da 0x129c051834f93ae 0x1e5c1ac886f02ca 0x1ac004886509a2))) (q (q (w 0xbdc3ed82ad033e 0x6ec40784b11016 0x1fa402987c90ff6 0x4095834e8013) (w 0x28cc1e2865d0b5a 0xd6443781650377 0x13443cb87db067a 0x1f243fd88651316)) (q (w 0x202c40787e90962 0x11b457a416580a6 0x2d4074857a85ef 0x31e4228844b140e) (w 0x202c3ed81bb067a 0x140c40784b115be 0x1fec3e48a2110de 0x14c004817d05ee)))) (q (q (q (w 0x2f1205ac7e902ca 0x2d41ad813d0572 0x1f240b2817d05ee 0x14c2588adf0fd2) (w 0x67c05f40b58012 0x3a44ba866681d3 0x1f6c1c8844b080e 0x1bdc3f4880b1236)) (q (w 0x2427784a70806 0x3a605a87fb0f92 0x16b40008003048d 0xf14330865d107e) (w 0x1f6c1ee80e9067a 0x13bc405891b094e 0x2d43fd87c90012 0x24dc25288ae81d3))) (q (q (w 0x1f243fd80b501d2 0xa02004c0090fd2 0x1f2461e83010522 0x21343cb40b580a6) (w 0x17cc31b883f016a 0xbe400080090b9a 0x36c17c8192816b 0x1a09ec00901d3)) (q (w 0x13640f98b93079e 0x203c09e879702e2 0x2421d8053016a 0xbb413940b58962) (w 0xa4443b413d862a 0x14c0a88169027a 0xc3cb800901b6 0x31820b2c0b50f56)))))))) (q (q (q (q (q (w 0x13642698ac910de 0x4f405f8adf1436 0x2421d87c90ff6 0x7cc05a87ab0962) (w 0x14c0b281ef033e 0xcf4458880e817f 0x117c46884430b5e 0x2bec09488130e32)) (q (w 0x19a43cb80db0962 0x7cc03681c50bd2 0x1eac001805302ca 0x2d605f8009016a) (w 0x104c32283450b6d 0xe8c2e9813f0812 0x68c0d48c5b1572 0xab422a893b0cd2))) (q (q (w 0x204c08a8a630bd2 0x4a438c829f053a 0x1fe43e3876101b6 0x1e5c00487c90ff6) (w 0x241c129880b0006 0x14c05a821d042e 0x115434240bf8522 0x16bc4098a6309b2)) (q (w 0x12c403681eb11a2 0x203c10e8217120e 0x2406d80530446 0x2d418980030f2e) (w 0x21da09ec1290e32 0x2d402982ad0c72 0x1e5c00480db017e 0x3aa05fc13d0006)))) (q (q (q (w 0x23dc05988c50242 0x5c414484d91506 0x12c4004843b00a6 0x1eac4b182910d8e) (w 0x2fc00080b503ee 0x1c6409088c48013 0x243cb80b38532 0x2d40fb86c712c6)) (q (w 0x2605f87ab0002 0x2ce36380b312c5 0xd3205ac2f90002 0x4a4437871915de) (w 0x85c40784ff120e 0x2d43d58223043a 0x1f243fd81f70a86 0x160a05fc00900a6))) (q (q (w 0x26f413540eb80ea 0x67c2d781ef1026 0x21cc1f8801b101e 0x32c4e980eb0fb6) (w 0x4a409587190dee 0x2402987c90ff6 0x2fe05f83dd1016 0x4f63ed80cf0d71)) (q (w 0x203c37b82130169 0x55a05ac0bf0f56 0x17cc41f8157824e 0x2d41f8826682cb) (w 0x17cc41f81650dee 0x59a05ac0bf0002 0x1c6205fc2f90002 0x2edc14c881308fe))))) (q (q (w 0x59617c800112c6 0x11bc05f82fd0fb5 0x67c286838b024e 0x153413a800914da) (w 0x14442d688f91016 0x129c0b281f70a96 0x14c17c800118ae 0xbf409e40bf816a)) (q (w 0x19ec409846d0fd2 0x14341c580bf0e32 0x152c5368511033e 0x11540b281f70a9a) (w 0x16b447c8c57094e 0x201417c80010b9a 0x2d440582750012 0xbf80a6))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1572993),(1,1581239),(3,1040449175492681894),(4,1892466),(5,136903090692231),(7,118761685655725),(9,576524531696066610),(10,14832697372),(11,157243249713168),(13,15435972650),(20,8539149479943677134524627072172039),(21,136904701501641),(22,136903694622893),(23,14429577351),(24,8486322025807343861928),(25,927847086824210493),(26,571997215260460429914624344232),(27,101252260268172000826359825),(28,3539127),(29,1035911484024741911),(30,10589300389802106347542),(31,13208765039629923311714),(32,1753174),(33,101167351726140),(34,96723216019022086518161456),(35,109412682498185),(36,941366134459334672),(37,14362787926),(41,1425522),(42,66497856761722834556936331),(44,8892357563211104788655),(46,69823436044572960352682178),(48,1121526065225474236),(49,6641602578039987363855),(50,7932973750639742083210),(51,13651626560119993008178),(52,1117024659453255708),(53,1040455770481967273),(56,29058523153),(59,113259563843727),(66,8590540819),(69,113811735830663),(70,972894081033060438),(72,131950053294161),(74,1035933475196633138),(75,9150666030035837517881),(76,113262583742528),(77,3408064),(79,136905372663886),(80,1080969474155085872),(84,589390329467440288004370983481474638241821),(86,238056482160727),(87,15532527832722154094611),(88,111230030706471565601341519),(89,576523428828733488),(90,114912387809335),(91,116010826260627),(93,132505044082827),(94,7674777843013864054809),(95,1085477469010010167),(97,9187564034978701901902),(104,216198623455789070),(106,1396163716931960851),(108,2028456387322359833842973107478546),(111,1540294300318351382),(112,100617059246215),(116,5839003703),(117,481929145895534609),(118,72846340947973834647601346),(119,75264118741672855439212738),(120,75264524664624667032158396),(121,5050891987919362374788929914036307),(123,6174687246),(124,819717810250506310),(126,864750508660351040),(127,72846193337987499277435056),(128,869280500190732316),(129,136905573720217),(132,616566985757434843652125376704),(133,70373106597917),(134,702645112874147868),(135,132505983852743),(136,33853870908256001022246941),(140,59485062437019639940397353020015870024),(141,32988167585806),(143,74960522092585459421347997),(155,873790146729820294),(156,16712081601),(157,7158165463545855164550),(159,14905419600110310195234),(160,873793445264703622),(167,1080963975791370294),(170,101167352111273),(171,157239894491191),(172,247607957162471254441687392270),(174,2089335797133173826439968242941962),(175,157243115716663),(176,10846928735012546469894),(177,10847144907794660253719),(178,977343795664707632),(181,4464621029226359300121),(182,1630361895557537869),(183,1080969475833340048),(186,24832032869),(187,1040438728521531560),(188,16175136961),(189,130304208887976),(190,128104917229737),(194,126044241612911115149656093),(198,1612345298024603689),(199,119311441690744),(200,1035927977571672118),(205,128102769434758),(206,62126769537071),(210,30225580708309479234822183),(213,10994736874783114616842),(215,11678351531),(216,11544125578),(217,117657945169943),(220,3367548648892260790728930442054176270729756678),(223,16712081537),(224,136905372541104),(227,61149518160634641779709352876397953068),(228,9187582063121241071810),(230,86321326653456),(231,116562259484750),(232,544998783005155383),(233,1121528813870096557),(234,126450682527768),(253,576496489585778713),(255,1441214007528095791),(266,2271877479334687806636249575604240),(275,1080943082922696719),(277,9150666051479267647654),(279,9187564034977695195214),(280,12885549103),(284,85772174852112),(285,1035933475129811008),(288,11807001671999679250492),(294,4888645092605461055222756032389177),(295,1117025214175510701),(296,136355885252788),(299,96768768704551),(300,55313890847087887261229070),(301,1425454),(305,571996610391708742179544744038),(308,216198623187353614),(310,12765831504980081238040),(311,26391433527310),(315,59822521210098784730594229708680224808),(317,75264524556531677361733805),(320,513472484289781816),(322,70376462147626),(323,1121528814205984984),(325,864770300876505137),(326,8523229028602338467990),(338,100953201657754272081248335),(341,75264524642111064458494120),(343,2434136759790973803798492227059736),(344,24294055971),(346,9150670557827942711496),(347,11142342363015744405542),(351,911198830800934786673031118896),(356,118754437095438),(357,1504261104783187985),(362,8486475169637500305608),(365,113812742430862),(373,1080950229882986575),(382,8486466158589753508040),(383,4722830402015615115289),(384,96722588838731328396992572),(385,8560329705974331482318),(386,96718788444595699669467183),(390,2029358046731506491409),(395,188030850367555),(398,29922832695026112912244742),(402,132505044336782),(403,1572878),(406,66524144877593),(415,14497112150),(420,9150512907648506642489),(424,116010759012502),(426,8486466158589753491595),(427,8597218685024632193230),(432,1040450275608019079),(434,8486470661086043586694),(435,8412526041763293757582),(441,105562847576088),(443,1558358733653426240),(448,136903225057464),(452,2028404388097426621357220071292934),(459,262471398731836522570574807046),(461,1540297598853333017),(462,130305953980587),(463,13691871370),(471,932357836432261262),(472,995409880751382726),(474,132505983885488),(477,262473513392659557448776220682),(480,30226060373202688702545954),(481,16616688715104353277841031299877453839),(482,1504261104783188038),(483,113260234391576),(486,111230325503078931186376752),(488,277331515976455221854708318214),(498,1187969),(508,126458401448087),(509,13651108587333000814642),(512,96768768704678),(518,1288135056275726400),(524,8486475167988299972808),(530,544997684231733304),(532,203417369329699),(535,65289853522526062416937096),(537,1035933472109625382),(538,58827093696529),(540,810742502202146832),(542,12618608887587232473110),(543,9187559539074045223080),(546,8590581807),(550,118761685803158),(556,1896079222515712050),(560,74962293182703809349656776),(561,576496490458243089),(564,118211795427475),(568,136903627759817),(572,9187505488733100589209),(574,1026940025743884441),(578,576524531696025650),(583,14942313110799596929053),(585,1116998272919207993),(587,132506722214096),(590,1026942224498704541),(591,33853944681719847509622818),(596,492747478663925329136374149912835142254626),(598,503637843795665278203456558679590902759458),(600,227),(615,4026875918),(618,9187505488733436240066),(619,13651626560120932646962),(625,2454431560583041301546289728946210),(627,1117024658647949328),(628,4722884453457547944015),(629,891425031574052344718489354278),(631,8892371100401084678320),(638,12618090917005168861206),(639,1080992019110232232),(640,1117020816129196200),(651,1639371844329504812),(654,134156258082877),(655,75264487744119319358464194),(659,105563384446992),(690,1639371844329496620),(691,1675405039931916340),(697,3506368),(700,136903359135890),(701,16711852216),(707,576519582752784426),(715,1121523865061097589),(717,1040432681273638935),(723,576520133112619050),(726,3473536),(731,14351864145614343323654),(732,8486466158039661658246),(734,14942159955973048975366),(736,15089887040847405711394),(738,3449143),(741,3547451),(742,3383424),(745,14315123789751604543522),(746,3481873),(747,14499591230488700059682),(749,14794739135668052885538),(752,14351864157160289263626),(754,3383583),(758,963869287847886934),(759,1044962122311065646),(760,117572279005925255671791622),(761,3539072),(764,211692274780913678),(766,10884029392041627942946),(771,75264192533143952200892568),(774,972895731307700371),(776,3547439),(778,11437526296992653131814),(779,2744448),(781,19940752691209069401735408180477222959),(782,3416379),(783,100059182391339),(784,127008761110697),(785,3547447),(788,8590426162),(789,4722884455657577725994),(792,13208332681418425950255),(794,1558308700170149967),(797,4722659247634971279374),(798,3547457),(799,14647165200672710262850),(800,2028448957264014187361744988487686),(801,157236001447950),(804,70374582853646),(805,15052993570294320398402),(806,810742502202245148),(807,9150670554527931424966),(809,12766074740593524400182),(810,118761685942343),(814,3481935),(815,3514703),(817,1288135608514502710),(820,3449175),(822,3514711),(824,886434588447054839993682411584),(825,2596413378661401616472103234846738),(827,3514715),(829,124528251687765581851271193),(830,64685206127272410331078795),(831,1121523315305357481),(832,122408203798455938494070850),(835,4362469405),(837,28790153241),(839,576487143736950822),(840,517944747164483609),(842,3416427),(843,132505983910064),(844,136904701575337),(846,19193782319),(850,3039519),(852,96768164479022),(853,114363102478407),(854,287236849531992806552810938410),(860,4722830402015615115286),(863,8590606410),(864,12322906983028797079631),(867,70373106745392),(868,7870367246532081557997141132328977),(869,3408000),(870,3440768),(872,132506990280785),(873,1441222253865271325),(874,19193585689),(875,1121528812863414441),(895,684627416971264024),(912,1630362445917470765),(926,963148483613934191257938182154),(928,819754099772031030),(931,576522879072927791),(933,1035926881885814886),(935,14315123807345938333762),(939,176479334268983),(951,1116992773347090489),(953,8486466157489234174016),(954,47832514355250),(956,16712081522),(958,12322933991431280402446),(960,8412688189493700214941),(965,932341341543014539),(1009,136904701403248),(1034,9150666023438097121409),(1035,896330855206393169521863557162),(1036,190229135646807),(1037,136904768413877),(1038,113813011112078),(1041,2941231),(1042,1035913683047817277),(1043,13872496542763753201752),(1044,70376462450775),(1045,100617059221639),(1046,3481959),(1047,4722884455657577693222),(1048,1035907085977903119),(1049,544999334170386520),(1050,74962256293719262832951494),(1051,1121528264047395029),(1052,8523422700980246069390),(1054,1116999922856960055),(1055,3547423),(1057,1048590),(1058,11142297321521979711530),(1059,1441214007528063023),(1060,3506304),(1061,1121515068431245496),(1062,19193847863),(1063,1080969474155085885),(1064,13893132430),(1065,70375925317679),(1066,7637848342013284106256),(1067,113812742217870),(1069,11437499296285676986415),(1070,2629947),(1071,70374045958161),(1072,1121528814205984944),(1073,113813212414094),(1074,1044962122311065775),(1075,792729753228730503),(1076,136903694753973),(1077,1040449725382910154),(1078,100616455241874),(1079,125359158264002),(1080,3481903),(1081,1026937277300465858),(1082,136905372786883),(1083,30790016876566),(1085,48384350666774),(1087,1292563332980850710),(1088,8412539555311223431340),(1091,9597616150),(1092,1040432131183337622),(1093,3514655),(1094,172630506618927),(1095,7932924192900087103622),(1097,1085473625686343855),(1098,136355885293748),(1099,3416411),(1101,19193520145),(1102,1121528812863504568),(1104,968388282987126926),(1106,132505983918158),(1108,72544035643035236495671318),(1110,6775072593529606585026371066912782),(1115,7674777888649368436870),(1116,1035945575462789254),(1119,1040432130981970062),(1120,114363102494918),(1122,85769557909565),(1123,15503745190),(1124,13208413754460270542886),(1126,118761216082034),(1128,8590114830),(1129,16711983288),(1131,3481969),(1133,11806492703664302841873),(1134,3449203),(1137,576527279736946744),(1140,69822218379288219287560252),(1143,9187505471138766872729),(1144,3416435),(1146,1360145914492403726),(1148,3481963),(1149,3947873475242431397902),(1151,136351119769643),(1153,70126220951324129169359015),(1155,98967590600818),(1156,252231819058159630),(1157,9150404794861318774800),(1158,96218677321870),(1159,172631043571767),(1161,8590319633),(1165,132505916866767),(1166,119310837670039),(1167,1080943079768596527),(1171,1062970470956474549),(1172,3449191),(1174,69823878775441777262977166),(1176,1085485721589465289),(1179,1026940026482163906),(1181,1121521666105114818),(1182,16711983319),(1186,136903694680169),(1190,132505044336838),(1192,1085492868750647490),(1193,136905573728361),(1196,136905573990569),(1197,819750799357165583),(1199,19193847833),(1200,6174621718),(1201,70373106712624),(1203,247614305056154502556540813318),(1206,47832782684185),(1207,136903627784342),(1209,1121528813870252208),(1212,190222693007439),(1214,122105197422654854925770786),(1215,63225677144086),(1216,96768768434215),(1217,517962341497905166),(1218,48384350666807),(1220,576509136654090262),(1221,1044962122311327951),(1222,8590344234),(1226,968389382498762887),(1229,75264635363109006095343816),(1230,136903963369680),(1234,9187505488733838868674),(1235,13208413754460270772294),(1237,13960339651),(1240,1121523315976364201),(1243,8590426154),(1244,1121530463808970968),(1247,8486479672687237652682),(1248,75264118741673954950840514),(1250,14497276099),(1251,1040450275608510671),(1253,19193782289),(1254,11806425149669825175577),(1255,43985767284753),(1257,1048598),(1261,136904768725208),(1262,614091105752709611690617602242),(1263,70373106745400),(1264,6174687254),(1265,100067437764751),(1268,9187564033879257505968),(1269,127558852821031),(1270,1237120),(1271,14564319433),(1272,100953275899579284265820174),(1273,1085463728873414798),(1276,1292596872448065618),(1277,1121523315976626377),(1283,118761685942470),(1284,1085494518957547718),(1286,132506990485703),(1287,132506990485680),(1289,23221395548),(1290,2343063),(1291,118207567044679),(1292,1630361895557636173),(1297,1666466566462398514),(1298,576524531696156754),(1301,136903627743435),(1302,72846267160995340651978946),(1303,190223229837386),(1305,14765719633),(1307,118761685901513),(1308,16175112400),(1309,62871780463817277515817103),(1310,123616834470152191827386402),(1311,13208413748962376736809),(1314,1085463729074946190),(1315,8855486620551492485288),(1318,113812742193227),(1320,1040450275608486035),(1322,1121523315305160857),(1324,1540294300385599510),(1325,1540294300385599558),(1327,8486322025257252274310),(1328,96218408665226),(1330,13872496542763753201720),(1331,11142315362309238030383),(1333,113812742193290),(1335,1040428282691272873),(1339,1396179110161997846),(1340,9150670557827942441133),(1341,576949579437753854169768378502),(1344,8486470663288824971398),(1345,1040432681274695830),(1347,7933036814229268979851),(1349,1121528813870317752),(1350,1040455773166624934),(1354,1504245711217672239),(1355,1396179110161997862),(1358,9187577545776375971992),(1360,1121528813870399654),(1362,8523422704278848528588),(1363,14832722058),(1364,1049465171377447046),(1365,1035947225669755014),(1369,113259361722383),(1372,1540279456911474743),(1373,927847080649941007),(1375,58828234547217),(1379,864790096045736000),(1380,8523413693231168536710),(1382,12416573609),(1383,1117025214175502509),(1389,75264155684704447117074579),(1391,1040455770549117063),(1392,1026937277300359313),(1395,13577348635934797389872),(1396,8892357585203820658882),(1398,117659959230487),(1403,131957033476281),(1404,1630362445917470767),(1407,113813010899089),(1415,1080981022584717456),(1420,101167352152230),(1423,1098993220996997297),(1425,74962256293718159898493070),(1426,113812943519882),(1427,12952879128),(1429,927841582420713487),(1432,131957301805227),(1434,13208386729564038815782),(1436,128106460790951),(1439,130303940485286),(1442,544997681681326127),(1446,16175112368),(1449,614091105974070521880817033383),(1452,69521130766659259036942470),(1453,1035945575932330155),(1456,9150666051479267508390),(1457,14462490573459618586630),(1458,13208332681419566997542),(1459,828762948898177171),(1460,1117019159076413545),(1463,190222692925519),(1465,1117027412192166038),(1466,7600851288121161212048),(1472,74962256293718160435437736),(1473,1026919682631073959),(1475,927820695726858321),(1476,1121502422705234089),(1478,157235464552465),(1482,968375087236817043),(1483,114363102224523),(1484,810742502202212376),(1485,98967590600810),(1486,8590581777),(1487,9150512902143969075257),(1489,8486430115490425069607),(1493,75264524642109965081100456),(1499,66524816007216),(1500,74960116241692341310070841),(1503,411078048925822023393198867443441444667426),(1504,1666395090623062071),(1505,1914089222441812010),(1506,932341891634380939),(1507,8523413693231168536719),(1510,132506990280849),(1511,136905372786893),(1512,132506721845393),(1515,117660697673751),(1516,112443752355270242096021554),(1517,190222692925451),(1518,1026919682966642856),(1519,8412706208291061620930),(1520,70375925235759),(1521,157241975365675),(1522,70376462188599),(1523,108203104088588605979025455),(1524,14942159963120948363279),(1525,23221330012),(1526,132506722099376),(1528,157239827316783),(1533,8855364976073895190575),(1535,132504104665261),(1536,136903694672053),(1537,1288142753326882894),(1543,2809878),(1544,63227824889878),(1545,136355549028458),(1546,8892371093253386789040),(1547,1117024664419311718),(1548,9150666051479267893455),(1551,1040450275608486038),(1554,8412692695292820635790),(1555,129757137567861),(1556,8855504605810728960144),(1561,1080943078694838315),(1563,100949475365900790123339790),(1566,1040432681274704047),(1572,113812541128848),(1573,8486322008206566809616),(1575,8855473083357954695207),(1577,9731719192),(1585,1121515066753458342),(1587,1504311682318065711),(1589,100617193644201),(1591,11142090152090762821673),(1593,1121528813870252205),(1594,6287794585089217214182284782297110),(1596,1040455772025577647),(1597,63227757527095),(1598,57491281283139507029716096038969032710),(1611,114363102232747),(1614,16175112399),(1616,96768433111086)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400873 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x243bc817d0a01 0x2fc3d582230a9a 0x233205fc0b500a6 0xd2c63e413d816a) (w 0x6c1c588970686 0x45417e85e701f2 0x24ec3f488a90746 0x274c2d7881308da)) (q (w 0x4a409587190196 0x1f243fd87f90ec2 0x202c13a8009100a 0x4f422a80bf101e) (w 0x55c37b401b816a 0x17cc0b2883f0426 0x4f400d80010f56 0x277a00dc0bf101e))) (q (q (w 0x1c6414c80b58502 0x84c05940bf824e 0x2c92059c0bf0dee 0x1fa403687db150e) (w 0x1234426811712f2 0x202c13a847d15d2 0xcc44a88053065e 0x277a05fc7fb0f92)) (q (w 0x2fc38c8299118a 0x212433b85f3107e 0x2fe00d80b3101e 0x129c23580ad0fd1) (w 0x17cc13a80bf0936 0xcc4059880f12a2 0x2b63fd87c90036 0x2440286c10119)))) (q (q (q (w 0x17cc41f815e811b 0x259a056c0ad0f56 0xd4c03687e90052 0xe3c1e9881d067a) (w 0x12243ed838b072a 0x17a44f0889712f2 0x1bdc06586d50bce 0x20143fc87610256)) (q (w 0x10f2014c3690012 0x11ac1bd87e91182 0x17a4253866908aa 0x2401486d5091a) (w 0x4a438c80cb1016 0x3aa014c001065e 0x1f6c1ee880b0196 0x1c641ff86f707da))) (q (q (w 0x400d80290252 0x934462401b815a 0x9044b1890705be 0x151c0fb821f0436) (w 0x173431b87ab0a96 0xc000805307e2 0x2aaa014c01b0f2e 0x2304045891b126e)) (q (w 0x2b628c83f10b46 0x115423e867b0e31 0xc3d587c90ff6 0xa2059c01b0f2e) (w 0x243e487fb015a 0xa600d879700a6 0x11f4409816b0e31 0x20143e487fb1276))))) (q (q (q (q (w 0x1e5c00187ab0012 0xf32056c4550036 0x26fc37b846d0426 0x129c05683b315fe) (w 0x14c3d585110b46 0xa440785cd0d4e 0xc0008009100a 0x10a05fc01b0f2e)) (q (w 0xa442ae85ab05be 0x1aec4098425104e 0x400488050b9a 0x129c22a80bf0006) (w 0x6c3cb8029101e 0x29ac0668886817f 0x1fa433e88b90e32 0x2fc4ce800b08fe))) (q (q (w 0x425380ad065e 0x6c3cb80530006 0x14e0048029101e 0x11c44608aa913b5) (w 0x141c24440bf8016 0x230419e89a70216 0x212433b87ab1016 0x440286cd1252)) (q (w 0x204c39b848d0006 0xa440780ad017e 0x1f2443784990936 0x6c3cb80530ff6) (w 0x2a416c40538012 0x1eac3fc88c50216 0xc00085f30b96 0x2a639b801b0f2e)))) (q (q (q (w 0x1bdc109851f057d 0x1a9c02983dd07e6 0x1fec014880f0b9a 0x1eac00080090f92) (w 0xa600d87970006 0x1eac36382eb1189 0x1e5c00180011016 0x148c01487db0036)) (q (w 0x2b8423a883680a7 0x1fec02982130dee 0xc3d580090f92 0x14e291801b0f2e) (w 0x49c38c82a90169 0x14c4098b690162 0x173435387ab0a46 0x6c3cb80030002))) (q (q (w 0x14e00480290fb6 0x203c20182cb0ded 0x202c424865f00a6 0x6c3cb80030002) (w 0x14e1ee80290fb6 0xc3d580010169 0x2c205ac01b0f2e 0x201426e82a918a6)) (q (w 0x1e5c00187ab0012 0x148c01487db0036 0x1f6c23682a48163 0x202c00488050052) (w 0x21bc1be808c817f 0x202c05f84a70b32 0xa4405888130af6 0x14c3e487fb016a)))))) (q (q (q (q (q (w 0x212432f85cd0d4e 0x6c3cb80030002 0x2a2046c0290fb6 0x2a6253848d0936) (w 0x212432f8053017e 0x6c3cb80030002 0xcbc28c82b4817f 0x3ac05980a881d7)) (q (w 0x23440780bf1026 0xc00085cd00a6 0x236004801b0f2e 0x1fa2054c0530151) (w 0x204c38c80ef05fe 0x2b40588127065e 0x14c3e480b5170e 0xc00085cd0d4e))) (q (q (w 0xa43ed801b0f2e 0x11540468009100a 0x162428e40298152 0x14642a585470482) (w 0x14c3e487fb1276 0xc00085cd0c6e 0x203c054801b0f2e 0x3ac059408d8052)) (q (w 0x42e680531026 0x2400d87970006 0x26014880f0152 0x2a400484a10119) (w 0x31e41e7854a8013 0x6e61e81710456 0x16b432e86d10791 0x4115801b0f3a)))) (q (q (q (w 0x1b463c833d02e2 0xc3b58c3d0962 0x1e741c883ca8037 0x1dac63c833d0f4e) (w 0x190c3cf40298006 0x20fc32e8029151a 0xaf438285f30b5a 0x1b40b880010036)) (q (w 0xc3b58c3d0962 0x1dac0b881e9167e 0x2474631401b8006 0x318a014cc7902e2) (w 0x2a343cf898908aa 0x31e419e80010052 0xc3b581710962 0x217c3ce4029818a))) (q (q (w 0x8942a286e507ae 0x21b4062802916c2 0x29845ee800d00be 0x4310801b03e6) (w 0x12c443281710f46 0x234200dc0030ed6 0x31403680030002 0xde01b877c8053)) (q (w 0x1dac00d8029117d 0x19243cf40298006 0x1c1401b879d151a 0x1ea411586e5057a) (w 0x99456380590432 0x7dc0148a831112 0x22fc0f7806b00da 0x31e426d833d0036))))) (q (q (q (q (w 0x1e8c00084b110ca 0x6e001876b02e2 0x18fc122840f0ab5 0x127c34f86a10b6e) (w 0x70c0c585290a2e 0x1a3c1b6804f0042 0x17cc3088b3503ca 0x1b2c47885ad105a)) (q (w 0x8625585870752 0x16b441686ab134d 0x1c2438588730b5e 0x11b438d84650e22) (w 0xde38884608053 0x71c0fb81d91941 0x67c0de815106d6 0x161c26489a70a12))) (q (q (w 0x1a9c41688f90232 0x16b42b0855f0716 0x137441980290b9a 0x12ac01b87170b5e) (w 0x10ec38787130012 0x11b438d846b08aa 0x1c2438589370746 0x1c12014c7150e22)) (q (w 0xc12d800104b2 0x278c0f580e503ee 0x306454686ff182a 0xe6423684b1005e) (w 0xa4435892d00da 0x24dc385846510e6 0xf12014c7110e12 0x20d42d6833d0cba)))) (q (q (q (w 0xbe29185af07c2 0x88c37d81110e01 0x254428c854b024a 0x1b64258802f0e2e) (w 0x1bf4001812b0e06 0x11b438d8465126e 0x1c4438480290e2a 0xb7c613403788d6)) (q (w 0x7dc26d83090afe 0x254428c854b0a8e 0x1b4c474849280a7 0x48c12d86fb05ca) (w 0xcf448e86d9152a 0x14c38b8835005e 0x212431e86bb0cbe 0x115425885f30b9a))) (q (q (w 0x11b438d8465126e 0x1c540148391077e 0x11ac388870910de 0xbe01b87050002) (w 0x1bec01bc1230db1 0x170428a872080a7 0x23e44d383410c96 0x24a412f818d0abe)) (q (w 0x1b3447188330b5a 0x16bc26e80090956 0x1c3c38386fd0e2e 0x1c2449b83a308aa) (w 0x1c4c01487150e22 0xa6236871b005e 0x2544236802f13b9 0x1c4438484650052))))))) (q (q (q (q (q (q (w 0xfc41ad805c8053 0x16630b83c4805f 0x21bc503837d092d 0x1c440148ae912a2) (w 0x2e3436c405d8e12 0x20fc36580010256 0x1c52035c679112e 0x100c36c80750592)) (q (w 0x125448d870b094e 0x10a02ec02900ba 0x126c519408d8002 0xb9417d86fb0a7a) (w 0x402e87170052 0x2f9438140a98e0a 0x166426d80a9011a 0x173435380290522))) (q (q (w 0x84c01b40ad8002 0x1c5c36989630df6 0xde382800100ba 0x1b6408a80710b35) (w 0x137437d87130246 0x124c04680a905ca 0xdc14880ad0e36 0x18dc382805d0e2e)) (q (w 0x17cc41f85cd0d4e 0x277a01bc0090002 0x2e32038c0010926 0x273a046c07513e2) (w 0x4ac36c8b0f0caa 0xf7402e870b0052 0x284c22540a9806e 0x273c2f3833d112e)))) (q (q (q (w 0x1b641f08075022e 0x2a4253848d0256 0x17438b80290e16 0x28dc43740a9806e) (w 0x1c2401484a70152 0x174054851f0e22 0x29da056c7110e12 0x242f482910b8a)) (q (w 0x271c06281150af2 0x2a40568a51183e 0xdc00187030052 0xa44f68c1e8153) (w 0x1c6c02e87170b5e 0x4ac58740ad8152 0x1b62058c03700ba 0x197c0588ae1011a))) (q (q (w 0x1c442f98849107e 0x1c6c2d780290e12 0x2b438583dd0152 0xc2056c05d0e2e) (w 0xa14036819f121a 0x1b64103811704b6 0x20fc29e81f70256 0x242e685f30d4e)) (q (w 0xf74056871309ba 0x1c6c02e87170b5e 0xdc00187030152 0x21bc03688a0815b) (w 0x1c442f9883f022e 0x129c054871b0b5e 0x1c5c3848029015a 0x2e74385402980ba))))) (q (q (q (q (w 0x16bc09586d90052 0x1c5c01b80a90e36 0xc576402980ba 0x225c03586cb0002) (w 0xa438a870d04da 0x1d43c4406b8e16 0x1d43ee40a98dc6 0x10d43c940ad8df2)) (q (w 0x1bca058c25b0dc6 0xcb2059c0730256 0x2205ac29f18ea 0x56c2b880bf895a) (w 0x77408985e711e2 0x69409881a102a6 0x187c0d387bf0fe2 0x396000800304b6))) (q (q (w 0x2d207cc1bf1011 0x1b5406585e90b8a 0x1fc400080030f26 0x3e447f8b270f7e) (w 0x39205ac1d70002 0x5641348909052a 0x1bcc61980b30196 0x75c094812b0e2a)) (q (w 0x1efc3f880030f26 0x405a85231826 0x16bc3cc40b3834e 0x2d600080030f2a) (w 0x396422882317cd 0x14642d540f992a6 0x32c01441118932 0x4f600186628233)))) (q (q (q (w 0x1ec20abc073099d 0x56618f8321129a 0x1264437810f1181 0x7dc2778ba2821f) (w 0x2acc06580d10bf2 0x1c2c00187890256 0x43c0ac80010252 0x28e445281590166)) (q (w 0x12f40bc40d1914a 0x5e4000410f8002 0x596124800882bf 0x1c2c559829f1212) (w 0x1f743c481290256 0x59e00081390006 0x28b427884b10069 0x246c000810f0006))) (q (q (w 0xcf460780de806b 0x120c19a88c10012 0xe1401a804b15da 0x59c09483f11236) (w 0xc0ac80d102be 0xd6000813903ae 0x5240a1811f17fd 0x452068c1390006)) (q (w 0x4a4167403d807a 0x37e0008003062a 0x400189830095 0x43c0bb8936821f) (w 0x11541c2850100d6 0x14fc09584a71566 0xc0bc85a30252 0xefc000813903ae)))))) (q (q (q (q (q (w 0x146425f8009006a 0x37c251892680d7 0x4e40bc8545062a 0x9ba08fc06b0002) (w 0x47c2a581f71566 0xefc059806b07ca 0x49c5cc406b806a 0x55c08d84390196)) (q (w 0x400187410102 0x1ac16f82ef05da 0x1ae01a80010166 0xd40598081099d) (w 0x6640bc403585be 0x4035822d062a 0x81c0584035806a 0x400187950dc6))) (q (q (w 0x313a035c03503ae 0x7940f08c4b040e 0xd405980010006 0xa442ae80f88163) (w 0xc64292861b0d5a 0x12d434a850f0a16 0x211425580e50c12 0x240c26940e58ae2)) (q (w 0x8dc030802c81f3 0xc07c84f51852 0x39441840618002 0x240fb80b301cb) (w 0x75c01a84b100c2 0x4ac0fb80b304de 0x1a2c01440618002 0x1dd416e804b0c5e)))) (q (q (q (w 0x2cc12480010006 0x18418a82c70522 0xc32014c0090002 0x2cc09586f3040e) (w 0x4a438a80351012 0x1aa014c0290002 0xa4030c0010256 0x13646338bfa8053)) (q (w 0x21c432e80b103c2 0xb5c47d862d02a2 0x2cc00484b10492 0x14cc048406b806a) (w 0xd4559806b03c2 0x92416b862d10e2 0x2bb2035c0b30012 0x130c2bd811504c6))) (q (q (w 0x1bc2048c1d70006 0x1cc072853117ce 0xc3c04880b1044e 0x20b4445806b0252) (w 0xb5c316862f10e2 0xb7c01a80b30492 0xa4258800900c2 0x55c37940618002)) (q (w 0xa416f80b300c2 0x4ac273402987ca 0xb74317888b1136 0x2412480b30002) (w 0xa601a8029016a 0xca401ac46d05a9 0x1a9436a40618646 0x92425c84b30aae))))) (q (q (q (q (w 0x12842d48a9c80d7 0x2ba048c0010006 0x31c12580b9082a 0xb9c12182d8815f) (w 0x1c6c2d787168163 0x2e606d804a8167 0x96c18a8acd01bd 0x2ca06fc0010052)) (q (w 0x172072c0b50d22 0x17643b81b30196 0x1c0c0548937021d 0x4001805d0f0e) (w 0x2ce425388c108aa 0x39408881790a7e 0x16ac59f800902a2 0xc06f814d04e2))) (q (q (w 0x4ac09483150522 0x176000802904b6 0x17602e84a30d2d 0x17a42e2816504fd) (w 0x32c18a82910daa 0x2d400081290166 0x12ac0c2405d80ba 0x170460b80690d6e)) (q (w 0x5443fe8b61024a 0x4c40d18183053e 0x171416e8a770506 0x4542f385e90c3a) (w 0x2425882490196 0x94c09480b31826 0x87410b80b5102a 0xa412d805d0446)))) (q (q (q (w 0x2154374405d8002 0xf2c049846d0896 0x9c083804b080e 0x28bc245801f0032) (w 0x12ac283831d12c2 0x2bc2e086b7030a 0x15c4000800300d6 0x17ac32e85d5112e)) (q (w 0x4c448782e90162 0x179c30e82dd0352 0x17141418a770306 0x6612481150bd2) (w 0x60c00c870f055d 0x29dc14182e90262 0x171448782dd0162 0x4542f385e90c3a))) (q (q (w 0x9242b8800105f2 0x7e08c81b28033 0x11542368a590095 0x8840fb801880d3) (w 0x174094801f0012 0x66000802904b6 0x2e2443481250c99 0x4014825b00ba)) (q (w 0x12c092810080d7 0xc00c806b08da 0x96c02e8129042e 0x1e2200cc0010052) (w 0x11b4025814f017a 0x15ac4348b1f08aa 0x2e2400187030e82 0x4e40048221042e)))))))) (q (q (q (q (q (q (q (w 0xa412d805d0252 0x303c034406b8002 0x7c00c8b9b10d2 0x2e24001812900d6) (w 0x24014825b042e 0x2f7a00cc05d0002 0xf2034c59f0ad2 0x24163803d803e)) (q (w 0x400c805d062a 0x2a9c523859080d7 0x126425084a3154a 0x2e240d6817b0b56) (w 0x96c000805d0272 0x84429c40938052 0x123c26d83dd027e 0x11740588591094e))) (q (q (w 0x187446b851108aa 0x17ac2d5804b021e 0x3dc4378adb0bce 0x3cc0158141022e) (w 0x7c4018817300da 0x2404981ef178a 0x1e343c2873f0962 0x1c0c3ca87870f1e)) (q (w 0x6d439186e3058e 0x2e2418a82c10e82 0x494095814f0f12 0xc02e81390032) (w 0xa412d806b0002 0x24c2c680688127 0x1e243c3878f062a 0x4e400c812b029e)))) (q (q (q (w 0x1ac000800300ba 0x17603a8c368033 0x1a600083110031 0x7bc3c58867026d) (w 0xbbc014825b16b6 0x5e2035c0010032 0x4a401e409382fa 0xf600480690002)) (q (w 0xbbc3a0821d0125 0x4001801905da 0x45a034c02904b6 0x644054840713f2) (w 0x157400483811382 0x2564425867f17be 0x12c23680910af6 0x1e1c09582c50252))) (q (q (w 0x1d0403480b50f1e 0xc01e82ed05de 0x1332048c0010032 0x2c40a885d30e7a) (w 0x240f780a70322 0x1e4402e878900d6 0x29bc30e89290cba 0x68c2f385e90bd6)) (q (w 0x257c21d819f0352 0x1b8c048870312da 0x4a403487950256 0x1d04391817f043a) (w 0x1e143c687870f26 0x96c001803d0e7e 0xbc417782df0052 0x6000801905da))))) (q (q (q (q (w 0x38c1684019910e 0xf609187388053 0x2342034c0011739 0x1264552406b8002) (w 0x24e00084448123 0x1ea2053c0010609 0x418540af8ce2 0x2ce00085348163)) (q (w 0xc1a05ac0010a6d 0x429e40bd8002 0x38e000863a81bf 0x1732072c0010d7d) (w 0x42f940f38002 0x3e600086cc81ef 0x2122080c0010d95 0x42d641078002))) (q (q (w 0x446000898c821f 0x13a208cc00113a5 0x4417411b8002 0x4de0008a24823f) (w 0x1b1a0a7c0010c51 0x431541578002 0x59600088da82bf 0x2f920b3c001136d)) (q (w 0x441441698002 0x5ce000896282d7 0xa120bbc0010da5 0x433941798002) (w 0x61600086c882ff 0x210a0c9c0010d71 0x42c341998002 0x69600085a68343)))) (q (q (q (w 0x1212021c0010085 0x423141b38002 0x42e000810a836b 0x2f820ddc00113bd) (w 0x402241bd8002 0x6fe00081fa808b 0x214a0e2c0011225 0x43a341c78002)) (q (w 0x4e000801283b3 0x82042c0010109 0x402c40218002 0x16648586e48003) (w 0x6ea0eec21302e5 0x171407c41e185ca 0x7a60cf817883cb 0x2a5a0f5c8170f49))) (q (q (w 0x1dbc0b941e583ca 0x7ee0d2878883df 0x1e4c0d283250f11 0x5c400342078a22) (w 0x43c2558bc2800f 0x85e3ea87d70423 0x85c0cf85110349 0x2bb210cc511033e)) (q (w 0x2564477817b1802 0x12fc27e859d0b2a 0x39210ec0410396 0x116c22b80d301b2) (w 0x13f422a821d101a 0x1fc4020811b0822 0x366083866d0eb2 0xd94072c0c50231)))))) (q (q (q (q (q (w 0x1400680d90237 0x85c10c88010362 0x3660e5819f0a22 0x5ec2a08c631701) (w 0x18840f9886d088e 0x12c40b8886518f2 0x72c0d7805b001a 0x8660f48792842f)) (q (w 0x86210bc0d9042e 0x6bc06c8217000e 0x1e0e581b10396 0x224c14881e5040d) (w 0x6bc02d839d033e 0x1e72103c5a50396 0x14440a88207034a 0x36400d8007033e))) (q (q (w 0x81e0e581af03ae 0x85e59f854109a5 0x6943c48b9f03c9 0x1c0cf8511040e) (w 0x12c410b817102a2 0x81e06c81cb035e 0x25cc4dc89a50605 0x85c0f3820709da)) (q (w 0x36425884bf0a32 0x16740e581af0022 0xedc2d1899c8023 0xa0a103c0111662) (w 0x188c0fd824901b6 0x5c4103804101ee 0x3640cf851102a2 0x81e0e581af000e)))) (q (q (q (w 0x12c4103899d1591 0xedc2d1800501b2 0x2a5a103c0111662 0x6960d287890692) (w 0xc541488a9703f5 0x79c07b8623034a 0x81c591815102e2 0x12c40cf85110022)) (q (w 0x6bc02d800701b2 0x72c0d885a50396 0x462038b6e800f 0x6c2003c0070011) (w 0x16e00381cb0176 0x16c59883b7192d 0x44a02dc1cb000e 0x4a400f40bb90fe))) (q (q (w 0x44e26e8b3481b3 0x5f20d2c40104b5 0x51421f417d832e 0x296c3368106832f) (w 0x115425884d9067a 0x13fa0d7c0410012 0x6420bec38502fa 0x2c6409b80130492)) (q (w 0x24208855d0ad6 0x19b455c81908363 0x11540048411020e 0xe540ae41cb8082) (w 0x2cd457c815f0a2a 0x1e4430f824b0486 0x2f042ad87930f2a 0x23e449484110396))))) (q (q (q (q (w 0x41c3368317021e 0x3e446e817508aa 0x51458c80090082 0xe140be84ff04b6) (w 0x6bc0d8859309b6 0x3ec389415f8082 0x2f040678a97098a 0x3e446e85c50522)) (q (w 0x41c336844114b6 0x10422a80090822 0x28642138640819f 0x4dc125848717b6) (w 0x1e440c883fb0686 0x237433b87930e7e 0x9408788f901f2 0x19b4208844114b6))) (q (q (w 0xc5c0678009020e 0x5d422a81070cda 0x33e02080f911ba 0xec255895f0e29) (w 0x314147823f0ab6 0xaf400484110882 0x222c33688dd019e 0x10422a810701f2)) (q (w 0x12c40af8af709a6 0x1e0c12480948077 0x1e9c5f38782812b 0x11b401d40cf8f4a) (w 0x57e12481bc8077 0xbe4236846f00e1 0x682038c72305ca 0x297c3c98191033e)))) (q (q (q (w 0x218c1eb835d0716 0x314036895b1072 0x198c3c48115022e 0x41c445812b094a) (w 0x1e0c3c3878f126e 0x1442f8407180e2 0x42c0c2814f145e 0x19dc079863705ca)) (q (w 0x49c3cc86e3020e 0x1e1439f878d08fe 0x19b452d8a59004a 0x1c40258455020e) (w 0x19b452c8aed0e46 0x1c40258455020e 0x945eb8782804b 0x1154083866d14b2))) (q (q (w 0xf52012c0710096 0x1b405484d5075e 0x115443d806b067a 0x1e3c3c381231276) (w 0x2bb4236804b004a 0x2bb4608405188da 0x1e52038c4550096 0xf643c88191007e)) (q (w 0x2a449683e9145a 0x3e40cc892900da 0x1c449b84650246 0x1e1c3c780510f32) (w 0x960128121004a 0x2bb200ccaed0031 0x37a01fc0c5183e 0x5cc3538291128a))))))) (q (q (q (q (q (q (w 0xf7410980f303de 0x129c37187830242 0x1e5424d8123024a 0xf740464051804a) (w 0x2bb4445865f094e 0x1e24054806b020e 0xc92038c6e31236 0x1a43c489310032)) (q (w 0x1b8c083867717d6 0x484038848d093a 0x48c01287870f1e 0x1463cb801980a2) (w 0x16aa038c29b0179 0x92422c4015802a 0x1f043de84ab01f2 0x2ba2046c5230fc6))) (q (q (w 0x15a4046895101e2 0x52c24d85ab0aba 0x23617a851b0012 0x2eaa009c2490025) (w 0x3c60a188610436 0x52444a849b0b55 0x49604682f50a36 0x5f63e681d1067d)) (q (w 0x12720c2ca0d1411 0x4940a5848d02fa 0x146c04684b1030a 0x616072844e82fb) (w 0x5f42d5855d0025 0x12a009c51b05ea 0x49413a8013030a 0x2340a48251085a)))) (q (q (q (w 0x146c17a817d0b56 0x49653388068027 0x4945db8a670f49 0x3dc31e8611008a) (w 0x2b3c127825b03ee 0x23413a80d10026 0xed42d540138012 0x52c0a482510676)) (q (w 0x12a022c51b141e 0x112046c27518f6 0x113422785ab0856 0x3ec07a808d16e6) (w 0x245ff8291059e 0x9d409c82ef0452 0x11628d81430292 0x22046c42f089d))) (q (q (w 0x66c04640d192fe 0x314068408d86c2 0x152c2a48951011a 0x3c5e689c5049e) (w 0xb3428d814b08de 0x1140a182750292 0x20fc0af8bf081a3 0x3d612d800901ee)) (q (w 0x5440f240fb824e 0x152c25883f11592 0x146c10d8a7915be 0x3ec06880090962) (w 0x3ee06d811881a3 0x50406289810175 0xd24234808d00ea 0x152456f802f12a2))))) (q (q (q (q (w 0x3c07a824f0a96 0x16407d804b08de 0x12c428d814b024e 0x20f40a18149059a) (w 0x9d402280d10492 0x784394400f8012 0x57c12d402f8f3a 0x2046c21b00b3)) (q (w 0x2a5c0a884d9067a 0x188c13a84930962 0xba05dc3dd01ee 0x93c2a580bb07e2) (w 0x24009851b011a 0x11413a800f0926 0x5dc1728756805f 0x124c01787330f4e))) (q (q (w 0x1140098275001e 0x6b45e2400f8012 0x1e9c1728168805f 0x2402280130e66) (w 0x50c0f480308027 0x24258800f01e2 0x2402c851b04ea 0x4c004808d0026)) (q (w 0x1a4c13b8bd8801f 0xa5c2ed85c10d6a 0x58c13e40138526 0xe7c17e403184fe) (w 0x57c5cd404586aa 0x23609386e280b3 0x2ee2058427026d 0x2a2c4dc82710555)))) (q (q (q (w 0x181a068c21f0436 0xb9400a40f18d32 0x12fc260833305be 0x153c2018438802b) (w 0x51c0a681f70406 0x1fdc25f84bd0296 0x179408a40f5840a 0x18dc00a80bc824b)) (q (w 0xa442f680cd024a 0x40c469893d0e22 0x52c0a38ac70982 0x71c3f94103829a) (w 0x5340a38ac7002a 0xf7405941258296 0x253402287f7026f 0x141405d87d309c6))) (q (q (w 0x1fcc2558b6f0346 0x49412d80e11172 0x28bc388838b074e 0x225c46b82430736) (w 0x53c0b3816b0cd2 0xccc07c8101021e 0x1d2c3db8751066e 0x17b42088ac7002a)) (q (w 0x1fec0a3814d0296 0x28e2022c1030ffe 0x1f4c4e584390806 0x52c0a68147193a) (w 0x2c64014828e8177 0x1fdc3f9811302a2 0x222c07c89290176 0x240a7823f020e)))))) (q (q (q (q (q (w 0x2b1c00a874b0ffe 0x40c0a5814d028e 0x100c1194029808a 0x52c0a38547169a) (w 0x1bba022c4bf097a 0x20445640bb838a 0xce41ee80bb039e 0x5340a38ac701ea)) (q (w 0x12f4432825b0296 0x27ac0f140bb8976 0x20625e84bb0102 0x8d40528127008d) (w 0xe7a023c14b028e 0xf5c21c804700ae 0x5440f1806d00e6 0x2043e984d309a2))) (q (q (w 0x43c438865d0176 0x219412d80f5008a 0x12f419b84bb0052 0x52c0a68147158e) (w 0xa444698bb88053 0x1160a58147029a 0x2b1c02280150375 0xa40a5814d028e)) (q (w 0xa6073882a802b 0x1b44c5899514bd 0x6641c584070fc2 0x1234244848702d6) (w 0x96c16f819f0b56 0x2402c816902f2 0x12ec0a68101112e 0x12f40a584c1028e)))) (q (q (q (w 0x54001878f097e 0x4a400f806a808b 0x11e00a80030f1e 0x534023812b00c5) (w 0x1f4c00a814b028e 0xb6c0fa4015808a 0x11e00a886e808b 0x254202bc01510e5)) (q (w 0x546124059802a 0x20600a899a80c7 0x11f2052c0151275 0x5423c40bb802a) (w 0x39e00a878081c3 0x2d4a07ac0151071 0x541b34103802a 0x50600a8bdc824b))) (q (q (w 0x2e0a0a1c0151101 0x5428f4147802a 0x42600a81088293 0xaaa076c01501d9) (w 0x545ef414b802a 0x3fe00a80fe829b 0x342048c0150121 0x3ec0254015802a)) (q (w 0x3960728c1e81a3 0x58e18d83190915 0x3920bec82d021d 0x19dc0b1418588da) (w 0x2442534163820e 0x66e17282d88123 0xd6c072846500c5 0x3960c3816080c7))))) (q (q (q (q (w 0x6820c3c07b022d 0x257c3e741af8476 0x272c37841b18e16 0x261402541cb8faa) (w 0x3d20e7c33d06b6 0x2d943aa41d1818a 0x2c620f0c12f026a 0x213c0dd41e596ce)) (q (w 0x76c08b41e78f52 0x2840b3888b03d3 0x45a0f7c84f020e 0x90c0db81890786) (w 0x59c0f380a11116 0x1d740838119029e 0x2860b1884f0fea 0x7a0b3c4ab1011))) (q (q (w 0x58c34041e7824e 0x81e0b185bc83f7 0x192a10bc1630e9d 0x58c2db421982c6) (w 0x5760b1815c843b 0x2fa20dcc1630371 0x58c2f0421f82c6 0x88e0b183d08443)) (q (w 0xe220bfc16302fd 0x58c1e0422982c6 0x860b180208457 0x8ba0b1c6370179) (w 0x184077422d8006 0x3be09c810880c3 0x522084c8670801 0x3402a413987e2)))) (q (q (q (w 0xc635823c801b 0x55c0b4878280ab 0x2f4109890a8293 0x8be07b863d02ae) (w 0x8ce2128a171191 0x2aca0bec17d1669 0x33436c42358246 0x53c13c8118846f)) (q (w 0x20b446e8012847b 0x3e40b984ab05c6 0x20245db8157021e 0x25fa11fc75d0fea) (w 0x102065c2990196 0x25fc3ba80c501ea 0x1341dd42418492 0x91e0d387a6848b))) (q (q (w 0xcb2126c28d1505 0x2174038424f8492 0x98405e4251921e 0x85205ec5670542) (w 0x185417082e30302 0x96a129c071176e 0x63c19f42598126 0x96a0c7c32b0876)) (q (w 0x6540a0426194c2 0x96a0a0c1f303ea 0x170410c4087810e 0x7ce112825a832b) (w 0x96a10cc18918dd 0xb8c5df421b8436 0x98e0fb8400844b 0x1bd2132ca4504b5))))))))) (q (q (q (q (q (q (q (q (w 0x2134329426780d2 0x9ae0a08a8284d3 0x9aa018c5fd0061 0x1b4126c171049a) (w 0x222c08c8117018a 0x44227426b820e 0x872008c0250f26 0x1e4c10b8391010a)) (q (w 0x41c44581870f1a 0x1e640f380ac830f 0x94c090872c815b 0x44124801f0336) (w 0x148c15882690082 0x1b41268075077e 0x262008c25b018a 0x2b4008878303ce))) (q (q (w 0x222c311825b049a 0x1b430e88970d2a 0x3dc0498637018a 0x4640cc809b020e) (w 0x5da008c3bf01e6 0x2a439181270ede 0x460088008815b 0x1de126807710d9)) (q (w 0xe5a0e8c06d03a1 0x5ac0698a2f0852 0x1f407a80410822 0x23c4062806d00f2) (w 0x26c08c81990cee 0xa9c0b94079820e 0xb8c10f813f12fa 0x22340e3824b0486)))) (q (q (q (w 0x3dc0cc825b0b96 0x1d243ee87d704d6 0x1f6008879d0fa2 0x2a341ad8a3b1829) (w 0xc920f3c3f100c6 0x225c0368a2f0716 0x79c020809b0332 0x1f6258807d04d6)) (q (w 0xb8c0c081a90451 0x2edc0bc8a9701ae 0x1e241a4811904a2 0x1f443a487dd0fae) (w 0x35e07b86230f3a 0x14642a589e309b1 0x940e788c107b2 0x35c1f8809108aa))) (q (q (w 0x46008807d0962 0x230203ec1d10331 0xfd462440918762 0x4400440d79356) (w 0x5e613582588023 0x13410782210ba5 0x66408c82e305c2 0x9240a781110456)) (q (w 0x1ff43b287991022 0x6a610782288223 0xcc135823504b5 0x3dc0cc863d0602) (w 0x440bc87d90f62 0x1c5c090884e839f 0x73c3ca80cb04a2 0xb8c0d440cb8022))))) (q (q (q (q (w 0x8bc36e86ed176e 0x6405641a98152 0x1fc0d48127003e 0x66408c863d00f6) (w 0x444065806901ee 0xca056c011039e 0x1e24128824f078e 0x2b60e780ad0fba)) (q (w 0x6f40d38133177d 0x1e415182e302ea 0x211c0ff80f5040a 0x23c403680c504b6) (w 0x464135863d0c22 0x130c07b809b0332 0x89a03cc275077e 0x9ac12d81ef0246))) (q (q (w 0xf437c40cb8332 0x96c180807305ca 0x66413587cd0c7a 0x2b4065807901ee) (w 0x1b40cc403d8022 0x1e5404b824100f3 0x4601e80ad0022 0x10442680190e45)) (q (w 0x20fc03682e500c6 0x6607b8199045e 0x18c1eb88190081 0x41c0cc867700da) (w 0x4400c83f3012f 0xdca008c03d015a 0x26441f87830daa 0x663ce80f702f2)))) (q (q (q (w 0x66404b80730091 0x18c020403d8036 0x66408c806d01b6 0x4400c803d0f06) (w 0x12dc05a40118012 0x69c5df4019896a 0x18e0b880768093 0x1de0d582070c09)) (q (w 0xb8c170820f0061 0x1ec03f8228815b 0x8ac035820b041e 0x1ee293870480d7) (w 0xd4203fcc7904b5 0x2b403840b58892 0x5c40f2813a815b 0xb9411e81768197))) (q (q (w 0x1d7207ac0f30c6e 0x1cca088c12f056e 0x2ac0bf41338246 0x272c03d413b84aa) (w 0x214111407b8daa 0x66400e81a10a12 0x142424483ad0232 0x5441488232810b)) (q (w 0x2a041b28351016e 0x11412d40b78052 0x1fb43aa8048808b 0x2d1405640499002) (w 0x1e441248bb70536 0x18dc40187ed0eaa 0x2b607c85c501e6 0x5e640681c704b5)))))) (q (q (q (q (q (w 0xb4c28585650341 0x170435186b717b2 0x3e446e82e105c6 0x6ae121817e8353) (w 0x1d943fe85570496 0x142a0dec0f911ba 0x13aa0d1c1a30386 0x5e43498acf04ae)) (q (w 0x6f412f81a30b82 0x6340d4815703ee 0x12ac29187650ffa 0x3e44948807101a) (w 0x5f60c0817c82f3 0x6ec0b981a90316 0x1a540bc818b8956 0x1ff4291880d0136))) (q (q (w 0x5e600888070eca 0x68400e804f040d 0x92c1698119022e 0x170409f86b717b2) (w 0x41c44582e105c6 0x121a027c0f911ba 0x2f6405e8551084e 0x28f409386b70e36)) (q (w 0x6f4109825f0df2 0x1ff40c6804f02ae 0x19dc07986370eca 0x3e446e8929020e) (w 0x83c02740bd8956 0x12ac05e81bb02e6 0x201c0bc8811101a 0x2f600887fd0eca)))) (q (q (q (w 0x81c037c06f022d 0x85408a80c9018e 0x7c53b40c9827e 0x15f4011819282f3) (w 0xd1c08f84c702c2 0x2aac32740238956 0x1c2c1f8808b1236 0x126c02085ff0046)) (q (w 0x1bec01b87030bae 0x24a438a870f0dfa 0x8e0eb81d501f2 0x2441a9816b0081) (w 0x2ec48d848d008e 0x272c39483f101d6 0x24639381270db6 0x222c01180bb8242))) (q (q (w 0x8e2011c011020e 0xc9c03980530242 0xaa4153802304b6 0xb8c17082e50536) (w 0x324272817c80a7 0x1cc438e872d0df6 0x2f4437840738e66 0x324198820d0a02)) (q (w 0x1d543de871301fe 0x75c0fb85230fda 0x100c006808e81d7 0x16c2a68bed03e2) (w 0x3fc19880c10a02 0x3628c81450936 0x1f0425583910109 0x1464075800d02b2))))) (q (q (q (q (w 0x42420081450206 0x1cc24d80510286 0x19dc445852302f2 0x7dc07c85c5020e) (w 0x2ec56781d702e6 0x12a202dc1071116 0x1cb4039c4ab034e 0x23e39987310e3a)) (q (w 0x1bc436e86ed00e5 0x7f404781230de6 0x5cc02d825b0406 0xb9417082e300a6) (w 0x1a5429180bd05be 0x5fa029c0110136 0x1c3c37e819b0496 0x3dc2e5810d0e2a))) (q (q (w 0x6ec15382a90546 0x41c445809080b7 0x1cc5f1810a80e7 0x1ce0fb81071116) (w 0x7e404781e90215 0x148c02d807304b6 0xa8c0ab81071116 0x1b9a02dc1bb054e)) (q (w 0x40c011800d0412 0x50c084840105e6 0xaa41518011159e 0x14408281f7054e) (w 0x80c0e6400d8246 0x16c091800d04b6 0x6ec0ab80710552 0x26c31b869500a6)))) (q (q (q (w 0x3605e801101e6 0x8e2011c1230de1 0x14e090884f03ba 0x222c0858245022d) (w 0x144409b405b820e 0x1cd4109823880e7 0x741258076811f 0x4c40ed81b7009a)) (q (w 0x42c08a81170336 0x3dc2e581071116 0x7ec2ae8832809b 0x126c28885130b56) (w 0x4345738041027e 0xdc38786fd0e26 0x58203bc7150e2e 0x9c36d85ff038a))) (q (q (w 0x44c09385d7134e 0x1ccc38e872d0956 0x3e4494884f104a 0xa9c17d80770536) (w 0x3cc35382df0552 0xa9c17d80770242 0xb7c07986a70552 0x1de17182e105ca)) (q (w 0x131c048c02716c5 0x83c08984ab0bae 0x1c7439684dd108e 0x2ee42788250e66) (w 0x247c37a820d0191 0x1d743fa87170246 0x129c03985aa8183 0x109453284550aba))))))) (q (q (q (q (q (q (w 0x3040ee802309ba 0x18dc0bc80bb0936 0x222c07986bb0d4e 0x3e449485c5020e) (w 0xb8c17082e505be 0x1dc029807702e6 0x2444d3402385ca 0x44c0d182050bae)) (q (w 0x1c3c37e87130956 0x1fb2029c7150e2e 0x2840bf81510226 0x1b4125825b03da) (w 0x1340e38131033e 0x23c08581170336 0x3e449481071116 0xa9c15180f70b96))) (q (q (w 0x4840ab81f70376 0xa8c15482a700a6 0x8c0dd815700e2 0x3cc31b800d017a) (w 0x26c34a80f91252 0x144c059400d8022 0x11bc020402382da 0x53c05581aa809b)) (q (w 0x3f43ce40538232 0xe2c08b806d064a 0x1a54083888b0a12 0x1c63d3823b0136) (w 0xe2c282832503d5 0x1c408b806d010a 0x41c33b888b0a46 0x4411d809b0d2a)))) (q (q (q (w 0x6ba038c00d0f4e 0x61a039c06d149a 0x49c20f80b7003e 0xddc1a0897904b6) (w 0x1e7455d87730132 0x1a5401186770e86 0x9c07986a70136 0x24a43d284dd0992)) (q (w 0x41c445811701f2 0x8ec3d38119018a 0x69c0fa825a8047 0xcf40118073033e) (w 0x41c445811700da 0x24a426e84c902a2 0x1e9c3d2823b01f2 0x3e4494823b015e))) (q (q (w 0x343d680710f52 0x10a006c0090022 0x22c12d40238522 0x8e01181ba804f) (w 0x84c14580010dd1 0x607986a701be 0x2c62021c4b110c9 0x5c42588bc70282)) (q (w 0x98c07140719802 0x20c22780c500ca 0x136405a829100da 0x5c42588b190282) (w 0x83c0584065938a 0xacc5ca4073852e 0x20e15d815480ef 0x1d02042c3570b21))))) (q (q (q (q (w 0x181c16188610a36 0x9434c8a8b002a 0x68c009401589da 0x4e11f84ab0316) (w 0x41c44580d90229 0x22c09e87888117 0x23e00181071116 0x23c06d807d0081)) (q (w 0x4a401f407d8232 0x1f4001808f004a 0x24083888b022a 0xb6c0028a5e807f) (w 0x132002c00314d6 0x131a026c01f01b6 0x18040c8811f01ca 0x141038009067a))) (q (q (w 0x1b400e895b018e 0x1b8c381889b00de 0x1e4439f87930332 0x464045888b1252) (w 0xc01f810701f2 0x662002c12b0252 0x4ac002808b0152 0x113402040038006)) (q (w 0x46442680c5009a 0x18c2002c1071116 0x90c16e401d8042 0x2be2010c0f70b96) (w 0x5c412d401d803a 0x1be044825a807f 0x22da03ec1ad04b5 0x2bfc12d408983ae)))) (q (q (q (w 0x23e4f9825a8117 0x96a048c8bf04b5 0x49412d40a194f6 0x2ae0a1825a8153) (w 0x96a017c02f04b5 0x10c12d405580aa 0x196032825a8087 0x96a057c1d701ad)) (q (w 0x20c12d406380c6 0x1c6038825a8107 0x96a058cb7504b5 0xa412d40b38196) (w 0x5600a825a8053 0xd5a05ac0030019 0x2de2cc85951446 0x35409880dd0371))) (q (q (w 0x2ee0ad88450506 0xb8c05d87550959 0x1cc0ec825d0492 0x3cc31b8205033a) (w 0x237407b86230c22 0x12cc2ab40bb81f2 0x54c25640bd8972 0x9241718a9705c2)) (q (w 0x29e053885b0eaa 0x165a05bc46d016d 0x101c26581b309b6 0x314228844f067a) (w 0x24a407b86230506 0x306025847301f2 0xb840c0812f0061 0x6ec0b98a9705c6)))))) (q (q (q (q (q (w 0x237405e80f70c46 0x129a018c24901f2 0xb0c0a540c7808e 0x21d40708a8b14aa) (w 0x32e426804a8193 0x200a056c0ad100d 0x1a54494875d0026 0x237412480bd0202)) (q (w 0x20dc0a6401381f2 0x34074804b08da 0x7a06ac2750006 0x1ac399828b023a) (w 0x7e3eb80f50456 0x75206bc1671005 0x366018829901ea 0xa4403580b70171))) (q (q (w 0x12ac01887d5015a 0x2f413a813501ae 0x2b607c88dd0492 0x157402584710101) (w 0x34040c55707f6 0xc3d287a70476 0x2de07c88dd04ea 0x35407a849b0e65)) (q (w 0x2e612480b7000a 0x2e425580810169 0x237413a80b701b2 0x212040c24901f2) (w 0xd040ca408588da 0x1eb44d38a3f0ac2 0x144c2038421010a 0x19c2ad855d0a2a)))) (q (q (q (w 0x1e9c11d809501fa 0x1d0c3d287a90f3a 0x92405e892904ea 0x2022033c0f911ba) (w 0x1aa00fc759003e 0x12c26b80db03c2 0x92405e892904ea 0x21400980f911ba)) (q (w 0x101c2ae80b50ae2 0x7c056855b0aae 0x3e446e8249017a 0x4e001808100ce) (w 0x33c533852915f1 0x1e943d487a70476 0xa44060401f84ea 0x29c38a80bb02b6))) (q (q (w 0x18dc13a88091002 0x92405e862301e6 0x1a54009801f11ba 0x184407c89290202) (w 0x20342b8800301ee 0x18dc4048b45139a 0x1a54009801f01e6 0x184407c89290202)) (q (w 0x4c0af800301ee 0x7e00180110027 0x19e13a81850195 0x1ea035c0f7107e) (w 0x1ac3ce80f7107e 0x7e0018013003e 0x213a008c0030021 0x112c0b4833d0002))))) (q (q (q (q (w 0x157426d81b3080e 0x1664093812107ba 0xdc02384a70b2a 0x92425889fb08da) (w 0xc00280670196 0xa6407b883f04ea 0x7c01882910022 0x2022000c0130986)) (q (w 0x4c40884031911a 0xb8c0af84ac806f 0x1cc423819d0526 0x2f42b880f30c6e) (w 0xc407c88dd0492 0x442e584c30492 0x184400f80370026 0x6004800101ee))) (q (q (w 0x5cc0a881f70349 0x3dc311800f152e 0x56c00e40118002 0x1e9c3d2823b034e) (w 0x40434a89290e86 0x3e446e8249017a 0x101c026844e8027 0x8ec07d855b0096)) (q (w 0x3e446e82750006 0x188c53b80c50492 0x2092008c01101ee 0x6ec00ec6f10246) (w 0x44009816502b6 0x3cc31b8003152e 0x2272008c0f70c46 0x413a80d108da)))) (q (q (q (w 0x1405a80110522 0x32407840058012 0x1f8c2768bcf014a 0x148c13a8003000a) (w 0x605a8001001e 0x14a002c21b04f5 0x634027400f831a 0x4e01780aa8023)) (q (w 0x1f45cb80a300a9 0xfc04882610d52 0x83c12a805a803f 0x55c0a781bb036e) (w 0x131a017c2e50216 0xe2c19e85090a52 0x1b8c045808710ae 0x1a1c49486950426))) (q (q (w 0x1e4425580f90202 0x1e4c00480510e46 0x400187830f2a 0xe7c01680128063) (w 0x28ac45c4013814a 0xf641eb8013065e 0x9c0cb81390152 0x31a009c08310a2)) (q (w 0x63c23684710272 0x1e4009402d8ae2 0x29aa009c031016a 0x83c029403196b2) (w 0x1cfc00187830292 0x1e5400480010f1a 0x1e0c028872305ca 0x11e00087930006)))))))) (q (q (q (q (q (w 0xaf42c780e70259 0x21c03783cf0166 0x12c400f807f0bde 0x9c01f88c70006) (w 0x4c05a802b008e 0x4012809e8027 0xefc0048003001a 0x51a015c013003f)) (q (w 0x11413280a11036 0x16e40188aab00be 0x223a018c013004e 0xfe4054839900ee) (w 0xfac431800507ae 0x4c01880ef08ce 0xc0618079004e 0x2d404183bf0026))) (q (q (w 0x1e442840058056 0x12c45504005800a 0x1401f8013016a 0xc12340058056) (w 0x184417082248027 0x81407b819d03b2 0x13c3088218804f 0x64407b819d03b2)) (q (w 0x243c9878d0e7e 0xc3c180b50ae2 0x4002861f0f2a 0xac26180268057) (w 0x1e3439f87830c3e 0x1400087950006 0xc01e401f803e 0x80409f402b803e)))) (q (q (q (w 0x57447a81df043e 0x84308851501a6 0xe410880410232 0x6bc3d2802d072a) (w 0x1e843a180b5003e 0x1400980030f4e 0x4cc5f840138056 0x8640274021800a)) (q (w 0x3dc30881a70956 0x5d401b80490042 0x184417282e105c6 0x6740ec88f11116) (w 0xb404d810701ee 0x2d42b880010006 0x860028013040a 0x1b44288057012d))) (q (q (w 0x764148857b0332 0x1405a80130042 0x1bd409181ee8027 0xc3d48809157e) (w 0x2400980050043 0x74c0e485aa8027 0x26c40a3851b18e6 0x27bc07684b11542)) (q (w 0x13b41df80c31036 0x218c04e80888057 0xb44f480a51556 0xfc405783bf0186) (w 0x2d400f800b0026 0xc01580050006 0x2d400280af003e 0x12ac00740058026))))) (q (q (q (w 0xbc0bb82e5105a 0x3cc391810f0c6e 0x1cfc3c680510f22 0x2e00080030f06) (w 0x126c3f8802f0e65 0x5444ce8433023e 0x105c20c833d06f2 0x25bc1b2845106a2)) (q (w 0x2c014846d0006 0x20fc50a8005016a 0x74011400f81ee 0x1f5400187a500d2) (w 0x3e005800f000a 0x774255801102ad 0x1f4437487d70426 0x46087882d0e92))) (q (q (w 0x1bea009c0030819 0x8c172801d824e 0x20fc0918115019a 0x2c009801f81ee) (w 0x3c07b883f0082 0x17431a86f28027 0x19742b880050022 0x2640838677021e)) (q (w 0x3c02080030026 0x72a008c005016a 0x20fc00887a5003e 0x2c007804101ee) (w 0x213a005c0050006 0x1f6413380230246 0xc00587950f52 0x2e00480050002)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,55),(1,193),(2,207),(3,15906488491),(4,114),(5,16108011566),(6,2031808),(10,616566985868011711553083981870),(11,157243249713168),(12,202317723639856),(13,127005874454574),(14,85771637981208),(16,16107044911),(17,12281454652),(18,119309226369078),(19,279805280176537693578814898210),(20,118209782013998),(23,4169441597198803779613),(25,927847086824210493),(26,9187514494833246453960),(27,1360219033223684131),(29,136905305563302),(31,127005875298350),(32,1753174),(33,127558852468782),(40,12215099446),(44,132505379938498),(48,9187514494833112236232),(49,8523323604192432619566),(50,571993588077029086371523338286),(56,75264155639667901020430382),(70,100065826226192),(71,1085460978416599086),(73,647215),(82,136903761952962),(88,7600851283172352196654),(90,248),(95,61479228956678916948735770943967002658),(123,432),(124,420),(131,428),(133,4362420253),(135,424),(140,22),(141,1035946125620822150),(157,264949393766427766621917691927),(165,9187564043223227007144),(167,491570),(171,4362567728),(177,226503757889592),(183,1080969475833340048),(185,4362534960),(189,130304208887976),(204,14),(206,62126769537071),(216,1288147154997805134),(218,35738154819601),(221,4362567736),(223,35737282355225),(224,136905372541104),(236,62126769504303),(247,1080969474155085871),(249,132503030603822),(266,2271877479334687806636249575604240),(278,1121528812863414350),(280,12885549103),(283,684626314036174864),(323,1121528814205984984),(697,3506368),(754,3383583),(774,972895731307700371),(835,4362469405),(846,19193782319),(875,1121528812863414441),(1037,136904768413877),(1055,3547423),(1080,3481903),(1082,136905372786883),(1093,3514655),(1102,1121528812863504568),(1131,3481969),(1134,3449203),(1199,19193847833),(1230,136903963369680),(1253,19193782289),(1349,1121528813870317752),(1369,113259361722383),(1373,927847080649941007),(1420,101167352152230),(1429,927841582420713487),(1510,132506990280849),(1511,136905372786893),(1536,136903694672053),(1537,1288142753326882894),(1585,1121515066753458342)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400873 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x140058ab30331 0x2aec08b400f8246 0xca008c0050006 0x7bc008819d0126) (w 0xc083888b001e 0x4ea005c00b000a 0x4640a781bb041e 0x1c8c01782e50d0e)) (q (w 0x1cfc3c6879500a2 0x3e00080030f06 0xec631806500e1 0x2c00d803f000a) (w 0x5cc1488b188027 0x18c05881f702de 0x6c01f80050006 0x3c009800b001e))) (q (q (w 0x222c008400f816a 0x3c008c0030ae6 0x2acc091801c8027 0x140df818303c6) (w 0x764102810f10e2 0xb8c0d382d3017e 0x6401382e105ca 0x4c1028037033a)) (q (w 0x15c400584c30002 0x2374087887111ae 0x8400780b501f2 0xaf444e400b801e) (w 0x40018783001f 0x852009c47f0016 0x6dc0c482551396 0x6ec0ab814f107e)))) (q (q (q (w 0x1c8c17280f70216 0x439f878d0f12 0x660058523000a 0x11fc0058121001e) (w 0x232009c0b50026 0x439182e5036a 0x11fc008800f0242 0x3e00580b50026)) (q (w 0x7cc20181c100c1 0x1e7400589cb0dca 0xc00280f7107e 0x257c0204011816a) (w 0x1c1407b883f0022 0x62008c003001e 0x4e008800100a2 0x66236822d0015))) (q (q (w 0x46a00dc49b1339 0x6c02c860d0052 0x6e236800b000a 0x30040f9817b1799) (w 0x1b417286db011e 0x20fc08b80231396 0x6c00586d701ee 0x11b400980110032)) (q (w 0x140d84011816a 0x462009c0f7107e 0x1c5e6401b846e 0x1d400d808f03e6) (w 0x14009811700da 0x2c02080f7107e 0x1e22003c011001e 0x4600280010d3a))))) (q (q (q (w 0x222c008869d0031 0x2d400380030ae6 0x222c0028c028023 0xc11880030ae6) (w 0x440208007001e 0xc0218014800f 0x3e00584ed0002 0x2a2c2f2829102c5)) (q (w 0x1c8c01282e5022e 0xc3c180511656 0x3c00580050002 0xa1c28d814a8003) (w 0x206c5e780a50dae 0x1c005800109da 0x5a000c009016a 0x3dc020883f1396))) (q (w 0xc8c194800d006a 0x1400087b10006 0xc43a80b48007 0x10016) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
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
  intro h15 h29 h31 h45 h55 h59 h79 h80 h112 h125 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u109 := (R u45 Z2276 45)
  have u48 := (R u112 Z2435 112)
  have u61 := (R u125 Z3124 125)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have good : Claims4 f s2400873 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4153 u117 117),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1189,Z2056,Z3505⟩,⟨(R u15 Z320 15),(R (R Z1366 u31 31) u59 59),Z2269,Z3765⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),Z1624,Z2697,Z3922⟩,⟨(R u18 Z971 18),(R u98 Z1836 98),(R Z3093 u59 59),Z4032⟩⟩,⟨⟨(R u1 Z101 1),Z1216,(R u34 Z2125 34),Z3578⟩,⟨(R u80 Z394 80),Z1406,(R u112 (R u80 Z2474 80) 112),Z3813⟩,⟨(R u112 (R u80 Z816 80) 112),(R u98 (R u65 Z1692 65) 98),(R Z2802 u117 117),Z3943⟩,⟨(R u29 Z1025 29),(R (R Z1904 u109 109) u117 117),(R u126 (R u125 Z3210 125) 126),Z4071⟩⟩,⟨⟨Z173,(R u29 Z1236 29),(R (R Z2193 u47 47) u59 59),Z3632⟩,⟨Z504,Z1433,(R u98 (R u82 Z2587 82) 98),Z3866⟩,⟨(R u82 Z902 82),Z1752,Z2898,Z3984⟩,⟨(R u18 Z1088 18),Z1959,Z3328,(R Z4094 u117 117)⟩⟩,⟨⟨Z244,(R u18 Z1306 18),Z2239,Z3688⟩,⟨Z546,(R u29 Z1501 29),Z2654,Z3900⟩,⟨Z938,Z1792,Z2969,(R Z4011 u121 121)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2021,Z3456,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4158 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1196,(R u45 Z2065 45),Z3538⟩,⟨Z342,(R (R Z1389 u95 95) u123 123),(R (R (R u45 (R Z2300 u13 13) 45) u47 47) u61 61),Z3789⟩,⟨(R (R Z693 u13 13) u16 16),(R (R Z1630 u16 16) u31 31),(R (R Z2721 u55 55) u61 61),Z3927⟩,⟨(R u18 Z981 18),Z1850,Z3111,Z4038⟩⟩,⟨⟨Z113,Z1223,(R u98 Z2145 98),Z3591⟩,⟨(R u1 Z414 1),Z1413,Z2488,Z3829⟩,⟨(R u112 (R u80 Z822 80) 112),(R u98 Z1730 98),Z2872,Z3949⟩,⟨(R u29 Z1043 29),(R u34 Z1911 34),(R u126 Z3222 126),Z4075⟩⟩,⟨⟨Z194,(R u29 Z1248 29),Z2211,Z3639⟩,⟨(R u15 Z517 15),Z1440,(R (R Z2616 u55 55) u59 59),Z3881⟩,⟨(R u82 Z910 82),Z1764,(R (R Z2907 u119 119) u128 128),Z3993⟩,⟨(R u82 Z1107 82),(R (R Z1983 u47 47) u55 55),Z3337,(R Z4098 u121 121)⟩⟩,⟨⟨(R Z294 u66 66),(R u82 Z1322 82),Z2253,Z3719⟩,⟨(R Z559 u79 79),(R u29 Z1508 29),Z2665,Z3906⟩,⟨Z950,Z1799,(R u126 Z3003 126),Z4017⟩,⟨Z1158,(R u112 Z2039 112),Z3463,(R Z4121 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4163,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1201,(R u45 Z2076 45),Z3543⟩,⟨Z366,Z1394,(R u45 Z2338 45),Z3799⟩,⟨(R (R (R u15 (R Z745 u13 13) 15) u16 16) u31 31),(R u80 Z1646 80),Z2753,Z3933⟩,⟨(R u82 Z998 82),(R u45 Z1866 45),(R (R Z3118 u123 123) u128 128),Z4044⟩⟩,⟨⟨(R u65 Z126 65),Z1228,(R u98 Z2154 98),Z3596⟩,⟨(R u65 Z440 65),Z1421,(R (R Z2539 u117 117) u121 121),Z3840⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1736 98),Z2877,Z3955⟩,⟨(R (R Z1074 u93 93) u117 117),(R u98 Z1936 98),(R u63 Z3271 63),Z4080⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1286 u93 93) u121 121),(R (R Z2221 u111 111) u123 123),Z3651⟩,⟨(R u15 Z524 15),Z1446,(R (R Z2641 u119 119) u123 123),Z3885⟩,⟨Z917,Z1772,Z2922,Z4002⟩,⟨(R u82 Z1115 82),Z1997,Z3363,Z4106⟩⟩,⟨⟨(R u15 Z305 15),(R u82 Z1329 82),Z2257,Z3735⟩,⟨(R Z588 u16 16),(R u126 Z1542 126),Z2680,Z3912⟩,⟨Z961,(R u34 Z1810 34),Z3071,Z4022⟩,⟨(R (R Z1179 u95 95) u119 119),(R u112 Z2045 112),Z3488,(R Z4143 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1211,(R (R Z2111 u109 109) u121 121),Z3572⟩,⟨(R Z378 u16 16),Z1400,(R u126 (R u112 Z2369 112) 126),Z3806⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),(R u126 Z2793 126),(R Z3937 u121 121)⟩,⟨(R u82 Z1011 82),Z1882,(R (R Z3122 u123 123) u128 128),Z4048⟩⟩,⟨⟨(R u65 Z130 65),Z1232,Z2166,Z3617⟩,⟨Z460,Z1427,(R u34 (R u18 Z2561 18) 34),Z3854⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1742 98),(R Z2882 u55 55),Z3959⟩,⟨(R u18 Z1081 18),(R u98 Z1948 98),Z3318,Z4090⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1296 18),Z2227,Z3682⟩,⟨(R u15 Z530 15),(R (R (R u29 (R Z1470 u13 13) 29) u31 31) u61 61),(R (R Z2646 u119 119) u123 123),Z3895⟩,⟨Z934,Z1780,(R (R Z2935 u59 59) u61 61),(R Z4007 u117 117)⟩,⟨Z1130,(R (R Z2009 u111 111) u119 119),Z3405,Z4110⟩⟩,⟨⟨(R u15 Z314 15),Z1344,Z2265,Z3741⟩,⟨(R u80 Z608 80),Z1606,Z2691,Z3916⟩,⟨Z965,(R u98 Z1826 98),Z3088,Z4028⟩,⟨Z1184,(R u112 Z2052 112),Z3495,(R Z4147 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4154,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1190,(R u112 Z2057 112),Z3521⟩,⟨Z329,(R (R Z1367 u31 31) u59 59),Z2273,Z3784⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),(R (R Z1627 u16 16) u31 31),Z2699,Z3923⟩,⟨(R u18 Z972 18),(R u98 Z1837 98),(R Z3094 u59 59),Z4035⟩⟩,⟨⟨(R u1 Z102 1),Z1217,(R u34 Z2131 34),Z3579⟩,⟨(R u80 Z399 80),Z1407,(R u112 (R u80 Z2476 80) 112),Z3817⟩,⟨(R u112 (R u80 Z818 80) 112),(R u98 (R u65 Z1694 65) 98),Z2859,Z3944⟩,⟨(R u29 Z1032 29),Z1905,(R u126 (R u125 Z3211 125) 126),Z4072⟩⟩,⟨⟨(R Z188 u66 66),(R u29 Z1242 29),(R (R Z2195 u47 47) u59 59),Z3633⟩,⟨(R Z510 u66 66),Z1436,Z2594,Z3868⟩,⟨(R u82 Z906 82),Z1754,Z2901,Z3987⟩,⟨(R u18 Z1089 18),Z1971,Z3331,Z4095⟩⟩,⟨⟨Z249,Z1311,Z2243,Z3694⟩,⟨Z548,(R u29 Z1502 29),Z2655,Z3901⟩,⟨Z940,Z1794,Z2975,(R Z4012 u121 121)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2027,Z3458,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4159 u117 117) u121 121),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1197,Z2067,Z3539⟩,⟨Z345,(R (R Z1390 u95 95) u123 123),(R (R (R u45 (R Z2302 u13 13) 45) u47 47) u61 61),Z3791⟩,⟨(R (R Z694 u13 13) u16 16),(R (R Z1631 u16 16) u31 31),(R (R Z2722 u55 55) u61 61),Z3928⟩,⟨(R u18 Z983 18),Z1852,Z3112,Z4039⟩⟩,⟨⟨(R u65 Z115 65),Z1224,(R u98 Z2148 98),Z3593⟩,⟨(R u1 Z420 1),Z1414,Z2499,Z3830⟩,⟨(R u112 (R u80 Z823 80) 112),(R u98 Z1731 98),Z2873,Z3950⟩,⟨Z1046,(R u34 Z1917 34),(R (R u126 Z3229 126) u128 128),(R Z4076 u121 121)⟩⟩,⟨⟨(R u1 Z195 1),(R u29 Z1254 29),(R (R Z2217 u111 111) u123 123),Z3641⟩,⟨(R u15 Z518 15),Z1441,(R (R Z2619 u55 55) u59 59),Z3882⟩,⟨(R u82 Z912 82),Z1766,(R (R Z2909 u119 119) u128 128),Z3994⟩,⟨(R u82 Z1109 82),(R (R Z1984 u47 47) u55 55),Z3339,Z4099⟩⟩,⟨⟨(R Z295 u66 66),(R u82 Z1323 82),(R u112 Z2254 112),Z3721⟩,⟨(R Z560 u79 79),(R Z1526 u62 62),Z2673,Z3907⟩,⟨Z951,(R u34 Z1800 34),(R u126 Z3004 126),Z4019⟩,⟨Z1161,Z2040,Z3464,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4165 u121 121),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1202,(R u45 Z2077 45),Z3546⟩,⟨(R Z374 u16 16),Z1395,(R (R Z2355 u48 48) u62 62),Z3800⟩,⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R u80 Z1649 80),Z2756,Z3934⟩,⟨(R u82 Z1000 82),(R u45 Z1867 45),(R (R Z3119 u123 123) u128 128),(R Z4045 u117 117)⟩⟩,⟨⟨(R u65 Z127 65),Z1229,(R u98 Z2157 98),Z3601⟩,⟨(R u65 Z446 65),Z1424,(R u34 (R u18 Z2551 18) 34),Z3842⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1737 98),Z2879,(R Z3956 u117 117)⟩,⟨(R (R Z1075 u93 93) u117 117),(R u98 Z1937 98),(R u63 Z3273 63),Z4081⟩⟩,⟨⟨(R Z218 u13 13),Z1288,(R (R Z2222 u111 111) u123 123),Z3654⟩,⟨(R u15 Z525 15),(R u29 Z1452 29),(R (R Z2642 u119 119) u123 123),Z3886⟩,⟨Z922,Z1777,Z2932,Z4004⟩,⟨(R u82 Z1120 82),(R (R Z2005 u111 111) u119 119),Z3366,Z4107⟩⟩,⟨⟨(R u15 Z308 15),Z1337,Z2259,Z3737⟩,⟨(R Z590 u16 16),(R u126 Z1545 126),Z2681,(R Z3913 u117 117)⟩,⟨Z962,(R u34 Z1811 34),Z3082,Z4023⟩,⟨(R (R Z1180 u95 95) u119 119),(R u112 Z2046 112),Z3489,(R Z4144 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1212,(R (R Z2115 u109 109) u121 121),Z3574⟩,⟨(R u80 Z384 80),Z1401,(R u126 (R u112 Z2371 112) 126),Z3808⟩,⟨(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),(R u126 Z2794 126),Z3938⟩,⟨(R u82 Z1012 82),(R (R Z1899 u109 109) u117 117),(R Z3123 u128 128),Z4066⟩⟩,⟨⟨Z146,Z1233,Z2170,Z3618⟩,⟨Z471,Z1429,(R u98 (R u82 Z2577 82) 98),Z3858⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 (R Z1745 u66 66) 98),(R Z2883 u55 55),Z3981⟩,⟨(R u18 Z1082 18),(R u98 Z1950 98),Z3319,Z4091⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1297 18),Z2231,Z3683⟩,⟨(R u15 Z531 15),(R (R (R u29 (R Z1471 u13 13) 29) u31 31) u61 61),Z2647,Z3896⟩,⟨Z935,Z1789,(R (R Z2938 u59 59) u61 61),(R Z4008 u117 117)⟩,⟨Z1132,(R (R Z2010 u111 111) u119 119),Z3408,(R Z4111 u121 121)⟩⟩,⟨⟨(R u15 Z315 15),Z1349,(R u112 Z2266 112),Z3745⟩,⟨(R u80 Z610 80),Z1617,Z2692,Z3918⟩,⟨Z966,(R u98 Z1827 98),Z3089,(R Z4029 u117 117)⟩,⟨Z1185,Z2053,Z3496,(R Z4148 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4155 u121 121),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1191,Z2060,Z3524⟩,⟨Z333,Z1375,(R (R (R u45 Z2297 45) u47 47) u61 61),Z3786⟩,⟨Z671,(R Z1628 u31 31),Z2710,Z3925⟩,⟨(R u18 Z973 18),(R u98 Z1839 98),(R Z3095 u59 59),Z4036⟩⟩,⟨⟨(R u1 Z103 1),Z1218,(R u34 Z2132 34),Z3582⟩,⟨Z402,Z1411,(R u112 (R u80 Z2479 80) 112),Z3823⟩,⟨(R u112 (R u80 Z819 80) 112),(R u98 (R u65 Z1695 65) 98),Z2870,Z3946⟩,⟨(R u29 Z1037 29),(R u34 Z1906 34),(R u126 (R u125 Z3212 125) 126),Z4073⟩⟩,⟨⟨(R Z190 u66 66),Z1245,(R (R Z2196 u47 47) u59 59),Z3635⟩,⟨Z512,Z1438,Z2610,Z3875⟩,⟨(R u82 Z907 82),Z1755,Z2904,Z3988⟩,⟨(R u18 Z1094 18),(R (R Z1979 u47 47) u55 55),Z3333,Z4096⟩⟩,⟨⟨Z261,(R u82 Z1316 82),(R u112 Z2250 112),Z3716⟩,⟨Z554,(R u29 Z1503 29),Z2656,Z3903⟩,⟨Z941,Z1795,(R Z2990 u62 62),Z4013⟩,⟨(R (R Z1155 u31 31) u55 55),Z2030,Z3460,(R Z4119 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4160 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1199,(R u45 Z2070 45),Z3540⟩,⟨(R Z347 u79 79),(R (R Z1392 u95 95) u123 123),Z2329,Z3792⟩,⟨(R (R Z695 u13 13) u16 16),Z1643,(R (R Z2724 u55 55) u61 61),Z3929⟩,⟨(R u18 Z985 18),(R u45 Z1854 45),Z3113,Z4042⟩⟩,⟨⟨(R u65 Z118 65),Z1226,(R u98 Z2151 98),Z3594⟩,⟨(R u1 Z421 1),Z1416,Z2511,Z3835⟩,⟨(R u80 (R Z824 u79 79) 80),(R u98 Z1732 98),Z2874,Z3953⟩,⟨Z1052,(R u34 Z1922 34),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4077⟩⟩,⟨⟨(R u1 Z206 1),Z1259,(R Z2218 u111 111),Z3642⟩,⟨(R u15 Z519 15),Z1442,(R (R Z2620 u55 55) u59 59),Z3883⟩,⟨(R u82 Z914 82),Z1768,(R (R Z2910 u119 119) u128 128),Z3995⟩,⟨(R u82 Z1113 82),Z1985,Z3341,Z4100⟩⟩,⟨⟨Z300,(R u82 Z1325 82),(R u112 Z2255 112),Z3722⟩,⟨(R Z586 u16 16),(R u126 Z1539 126),Z2678,Z3910⟩,⟨Z952,(R u34 Z1802 34),(R u126 Z3010 126),Z4020⟩,⟨(R Z1176 u95 95),(R u112 Z2042 112),Z3465,Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1205,(R u45 Z2083 45),Z3553⟩,⟨(R Z375 u16 16),Z1397,(R u126 (R u112 Z2367 112) 126),Z3803⟩,⟨(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47),(R (R Z1654 u95 95) u128 128),Z2757,(R Z3935 u117 117)⟩,⟨(R u82 Z1007 82),(R u45 Z1872 45),(R (R Z3120 u123 123) u128 128),Z4046⟩⟩,⟨⟨(R u65 Z128 65),Z1230,(R u98 Z2158 98),Z3613⟩,⟨(R u65 Z447 65),Z1425,(R u34 (R u18 Z2557 18) 34),Z3847⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1739 98),(R Z2880 u55 55),Z3957⟩,⟨Z1076,(R u98 Z1942 98),(R (R Z3290 u48 48) u62 62),Z4082⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1290 18),Z2223,Z3670⟩,⟨Z528,(R (R u29 (R Z1468 u13 13) 29) u31 31),(R Z2644 u123 123),Z3890⟩,⟨Z924,Z1778,(R (R Z2933 u59 59) u61 61),Z4005⟩,⟨Z1126,(R Z2006 u111 111),Z3395,Z4108⟩⟩,⟨⟨(R u15 Z309 15),Z1341,(R u112 Z2261 112),Z3738⟩,⟨(R u80 Z597 80),(R u126 Z1546 126),Z2682,Z3914⟩,⟨Z963,(R u34 Z1812 34),Z3084,Z4026⟩,⟨(R (R Z1181 u95 95) u119 119),Z2047,Z3491,Z4145⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1213,Z2117,Z3575⟩,⟨(R u80 Z387 80),Z1402,(R u126 Z2374 126),Z3809⟩,⟨(R u80 Z814 80),(R u34 (R u1 Z1669 1) 34),Z2795,Z3941⟩,⟨Z1021,(R Z1901 u117 117),(R u126 (R u125 Z3208 125) 126),Z4067⟩⟩,⟨⟨Z158,Z1234,Z2179,Z3619⟩,⟨Z472,Z1430,(R u98 (R u82 Z2583 82) 98),Z3860⟩,⟨(R u82 (R u65 Z866 65) 82),Z1746,(R Z2884 u55 55),Z3982⟩,⟨(R u18 Z1083 18),Z1955,Z3325,Z4092⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1299 18),Z2232,Z3684⟩,⟨Z532,(R (R (R u29 (R Z1473 u13 13) 29) u31 31) u61 61),Z2652,Z3898⟩,⟨Z936,Z1790,Z2965,Z4009⟩,⟨Z1141,Z2011,Z3434,Z4112⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1363 u31 31) u59 59),(R u112 Z2267 112),Z3756⟩,⟨Z615,Z1619,Z2693,Z3920⟩,⟨Z967,(R u98 Z1828 98),Z3091,Z4030⟩,⟨Z1187,(R u112 Z2054 112),Z3498,Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4156,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1192,Z2064,Z3536⟩,⟨Z336,(R Z1388 u95 95),(R (R (R u45 (R Z2299 u13 13) 45) u47 47) u61 61),Z3787⟩,⟨Z691,(R (R Z1629 u16 16) u31 31),Z2719,Z3926⟩,⟨(R u18 Z974 18),(R u98 Z1841 98),(R Z3096 u59 59),Z4037⟩⟩,⟨⟨(R u1 Z104 1),Z1222,(R u34 Z2134 34),Z3589⟩,⟨Z406,Z1412,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3826⟩,⟨(R u112 (R u80 Z821 80) 112),(R u34 (R Z1729 u2 2) 34),Z2871,Z3948⟩,⟨(R u29 Z1038 29),(R u34 Z1910 34),(R u126 Z3220 126),(R Z4074 u117 117)⟩⟩,⟨⟨(R Z191 u66 66),(R u29 Z1247 29),Z2205,Z3637⟩,⟨(R u15 Z513 15),Z1439,(R (R Z2615 u55 55) u59 59),Z3880⟩,⟨(R u82 Z909 82),Z1763,(R (R Z2906 u119 119) u128 128),Z3992⟩,⟨(R u82 Z1103 82),(R (R Z1982 u47 47) u55 55),Z3335,(R Z4097 u121 121)⟩⟩,⟨⟨Z262,(R u82 Z1319 82),Z2252,Z3718⟩,⟨Z558,(R u29 Z1506 29),Z2664,Z3905⟩,⟨Z948,Z1796,(R Z2991 u62 62),Z4014⟩,⟨Z1156,(R Z2032 u48 48),Z3462,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4162 u121 121),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1200,Z2074,Z3542⟩,⟨(R Z348 u79 79),(R (R Z1393 u95 95) u123 123),(R u45 Z2336 45),Z3795⟩,⟨Z722,(R u80 Z1644 80),(R (R Z2726 u55 55) u61 61),Z3932⟩,⟨(R u82 Z997 82),(R u45 Z1860 45),Z3117,Z4043⟩⟩,⟨⟨(R u65 Z125 65),Z1227,(R u98 Z2152 98),Z3595⟩,⟨(R Z429 u13 13),Z1420,Z2512,Z3837⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1735 98),Z2876,Z3954⟩,⟨(R (R Z1071 u93 93) u117 117),(R u98 Z1932 98),(R u63 Z3269 63),Z4079⟩⟩,⟨⟨(R u1 Z207 1),Z1264,(R (R Z2219 u111 111) u123 123),Z3644⟩,⟨Z522,Z1444,Z2630,Z3884⟩,⟨(R u82 (R Z916 u66 66) 82),Z1770,(R Z2911 u128 128),Z3996⟩,⟨(R u82 Z1114 82),Z1991,Z3343,Z4103⟩⟩,⟨⟨(R u15 Z302 15),(R u82 Z1328 82),(R u112 Z2256 112),Z3724⟩,⟨(R Z587 u16 16),(R u126 Z1541 126),Z2679,Z3911⟩,⟨Z960,(R u34 Z1803 34),(R Z3015 u121 121),Z4021⟩,⟨(R (R Z1177 u95 95) u119 119),Z2043,Z3467,Z4142⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1210,Z2094,Z3569⟩,⟨(R Z377 u16 16),Z1399,(R u112 Z2368 112),Z3805⟩,⟨(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),(R Z2779 u62 62),Z3936⟩,⟨(R u82 Z1009 82),Z1875,(R Z3121 u123 123),(R Z4047 u121 121)⟩⟩,⟨⟨(R u65 Z129 65),Z1231,(R u98 Z2163 98),Z3614⟩,⟨(R u65 Z452 65),Z1426,(R u34 (R u18 Z2560 18) 34),Z3849⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1740 98),(R Z2881 u55 55),(R Z3958 u121 121)⟩,⟨(R u18 Z1077 18),(R u98 Z1943 98),Z3317,Z4088⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1293 18),Z2226,Z3680⟩,⟨(R u15 Z529 15),(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R Z2645 u119 119) u123 123),Z3891⟩,⟨Z926,Z1779,(R (R Z2934 u59 59) u61 61),Z4006⟩,⟨Z1129,(R (R Z2008 u111 111) u119 119),Z3403,(R Z4109 u117 117)⟩⟩,⟨⟨Z310,Z1343,(R u112 Z2262 112),Z3739⟩,⟨(R u80 Z598 80),(R Z1547 u93 93),Z2690,(R Z3915 u121 121)⟩,⟨Z964,Z1824,Z3087,Z4027⟩,⟨Z1182,(R u112 Z2051 112),Z3493,Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1215,(R u34 Z2122 34),Z3577⟩,⟨(R u80 Z388 80),Z1404,(R u126 Z2375 126),Z3810⟩,⟨(R u80 Z815 80),(R u98 (R u65 Z1689 65) 98),(R u126 Z2799 126),Z3942⟩,⟨Z1023,(R (R Z1903 u109 109) u117 117),(R u126 (R u125 Z3209 125) 126),Z4068⟩⟩,⟨⟨Z159,Z1235,(R (R Z2191 u47 47) u59 59),Z3620⟩,⟨Z497,Z1432,(R u98 (R u82 Z2586 82) 98),Z3861⟩,⟨(R u18 (R Z900 u2 2) 18),Z1751,Z2897,Z3983⟩,⟨(R u18 Z1087 18),Z1958,Z3327,(R Z4093 u117 117)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1303 18),Z2233,Z3686⟩,⟨Z542,Z1500,Z2653,Z3899⟩,⟨Z937,Z1791,Z2968,Z4010⟩,⟨(R (R Z1151 u31 31) u55 55),Z2018,Z3452,Z4116⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z1364 u31 31) u59 59),(R u112 Z2268 112),Z3763⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),Z1621,Z2696,Z3921⟩,⟨Z970,(R u98 Z1829 98),(R Z3092 u59 59),(R Z4031 u121 121)⟩,⟨Z1188,(R u112 Z2055 112),Z3500,Z4150⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
