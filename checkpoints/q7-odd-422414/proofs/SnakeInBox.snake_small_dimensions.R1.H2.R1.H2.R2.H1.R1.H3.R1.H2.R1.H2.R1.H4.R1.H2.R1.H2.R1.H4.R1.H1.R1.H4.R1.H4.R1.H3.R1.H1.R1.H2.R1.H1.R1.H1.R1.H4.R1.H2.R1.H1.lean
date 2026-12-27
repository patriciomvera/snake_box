import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12416524455) (lf 16309215443) (lf 139104060407996)) (node (lf 43433863536647) (lf 62126769446957) (lf 1810525) (lf 3252619)) (node (lf 118208171532423) (lf 67624059232283) (lf 1117020816129196200) (lf 1335350)) (node (lf 423355409148067854) (lf 126457260597382) (lf 133605831098546) (lf 16241279043))) (node (node (lf 11208351879) (lf 102815948431499) (lf 16443416725) (lf 8658034801)) (node (lf 114909770817679) (lf 32439284424723) (lf 778271) (lf 131951059927056)) (node (lf 6789122479188201341064) (lf 1548349) (lf 16175177933) (lf 16912449571)) (node (lf 4362346527) (lf 1663051) (lf 1117027414004367540) (lf 16107044965))) (node (node (lf 900812294115631238) (lf 11611234445) (lf 118761685827734) (lf 3260709)) (node (lf 12013707411) (lf 12416622741) (lf 860261) (lf 136349643374616)) (node (lf 10537361555) (lf 139100905971869) (lf 13503521126143398363182) (lf 548918)) (node (lf 319523) (lf 14027432077) (lf 4722911483303528562744) (lf 319523))) (node (node (lf 7453250302387237781643) (lf 97318524510375) (lf 136903762043033) (lf 3342661)) (node (lf 30238650343447) (lf 66524279136309) (lf 1908841) (lf 10940039198)) (node (lf 103914386186389) (lf 811075) (lf 132506990543024) (lf 133053390143546)) (node (lf 98967590600866) (lf 5436465169) (lf 68727732084829) (lf 98967590600866)))) (node (node (node (lf 1204363) (lf 11879653513) (lf 1089988771796639890) (lf 1056863)) (node (lf 87420906365063) (lf 91882494582086001678942224) (lf 6241755165) (lf 3277179)) (node (lf 1253401) (lf 549472143847800858) (lf 15906463915) (lf 1335360)) (node (lf 10671579279) (lf 7047159881) (lf 68727597867093) (lf 827470))) (node (node (lf 13356032135) (lf 11745452171) (lf 65426915254295) (lf 8657969217)) (node (lf 7674566190327676371080) (lf 133603213615283) (lf 6241853521) (lf 85772107743256)) (node (lf 7969822190145161576584) (lf 68723839311931) (lf 15906480301) (lf 11677466670)) (node (lf 2214830097) (lf 1663115) (lf 8121147495) (lf 131956831289446))) (node (node (lf 5033287691) (lf 15906250925) (lf 5973401673) (lf 3162411)) (node (lf 14161207443) (lf 16443154581) (lf 61029808365607) (lf 95667980976156)) (node (lf 10671579283) (lf 1532079) (lf 62129856913457) (lf 15435874358)) (node (lf 1368227) (lf 61028331806791) (lf 136905641107641) (lf 1368227))) (node (node (lf 112710479126669) (lf 11879702671) (lf 977398781112287384) (lf 3342667)) (node (lf 47830836371475) (lf 66524279136297) (lf 108807456308923179341512744) (lf 10603724830)) (node (lf 6936696433977169445004) (lf 1745101) (lf 67627817787443) (lf 639040)) (node (lf 96218610196615) (lf 132505178579089) (lf 68727731888189) (lf 96218610196615)))) (node (node (node (lf 1105927) (lf 15637749897) (lf 14564368595) (lf 974959)) (node (lf 96217938911367) (lf 132503030849705) (lf 16980353229) (lf 86871082516496)) (node (lf 101715631349911) (lf 12685107355) (lf 15839346858) (lf 14362632278)) (node (lf 18144022470681) (lf 13490512009) (lf 139104664576213) (lf 16643981390))) (node (node (lf 110510650499207) (lf 3288703019) (lf 4353854988144777674774) (lf 3227907)) (node (lf 7674638256168252833928) (lf 1089970077883973778) (lf 576512435524599840) (lf 10200989720)) (node (lf 17044376608779) (lf 35738221912093) (lf 139104127393965) (lf 11677769774)) (node (lf 4362346513) (lf 7315529805) (lf 7986896983) (lf 133057014022256))) (node (node (lf 11476770955) (lf 8707709976289488486540) (lf 5973385241) (lf 3162419)) (node (lf 7748434236364146507923) (lf 65424767508503) (lf 4353927053985891008550) (lf 10469621788)) (node (lf 12550627467) (lf 35738222010417) (lf 4722875450107926020144) (lf 16912449590)) (node (lf 368681) (lf 4058707078566841499662) (lf 1121530463204868280) (lf 368681))) (node (node (lf 1171471) (lf 1450033) (lf 14832722075) (lf 3318163)) (node (lf 47832447049751) (lf 66524816023577) (lf 136904835915977) (lf 10604027934)) (node (lf 8117414155484147122316) (lf 56630687948871) (lf 4501537041969656250418) (lf 16107044928)) (node (lf 783718705347707014) (lf 1728595) (lf 4722929499900524331068) (lf 783718705347707014)))) (node (node (node (lf 10134560903) (lf 25841543503883) (lf 14832836821) (lf 8658067577)) (node (lf 79724190736521) (lf 797232803100295312) (lf 139103053652125) (lf 9664200720)) (node (lf 119307280490633) (lf 12550824091) (lf 68727060930637) (lf 16241279011)) (node (lf 35736342749209) (lf 15638143177) (lf 139104933028021) (lf 131955757547606))) (node (node (lf 92919001391241) (lf 7315267629) (lf 118211661586583) (lf 3350935)) (node (lf 5570224147) (lf 12685058227) (lf 13060808269526108487714) (lf 117657945423896)) (node (lf 87421711769747) (lf 139100906021045) (lf 7584210991) (lf 136351119769646)) (node (lf 88521223381137) (lf 15906480331) (lf 7986667575) (lf 138554706460786))) (node (node (lf 13624270987) (lf 495422350444281894) (lf 136903762043093) (lf 3195205)) (node (lf 117108525703317) (lf 531455546046595094) (lf 127558852821190) (lf 133051376877596)) (node (lf 88521223397517) (lf 576496490189815840) (lf 132507057660081) (lf 117660227125306)) (node (lf 1482915) (lf 5436465229) (lf 8389615675) (lf 1482915))) (node (node (lf 43433863553039) (lf 35737416622097) (lf 14765670554) (lf 3309929)) (node (lf 87421443301511) (lf 136351858458792) (lf 132506789159081) (lf 136350046027806)) (node (lf 17044242358287) (lf 127007083520135) (lf 133605898215603) (lf 639043)) (node (lf 3825606697) (lf 133605092925651) (lf 139104127525053) (lf 3825606697))))) (node (node (node (node (lf 1138823) (lf 11342766217) (lf 14430134419) (lf 1056891)) (node (lf 43433863667727) (lf 35737416572945) (lf 8389369941) (lf 3187075)) (node (lf 711652314142883974) (lf 270248416591036442) (lf 1117024664621220008) (lf 12482723875)) (node (lf 10805829787) (lf 1646665) (lf 2007157) (lf 16643981379))) (node (node (lf 13355835527) (lf 12550774955) (lf 9003002018649834406036) (lf 1056889)) (node (lf 114910844559501) (lf 63225878470707) (lf 6376054863) (lf 133050571571216)) (node (lf 7969714099905612644488) (lf 35738222026805) (lf 16175177901) (lf 16912769148)) (node (lf 35736342732825) (lf 1486229663507824650) (lf 1135041812513849524) (lf 16241279077))) (node (node (lf 900812294652502150) (lf 15906218155) (lf 118211594469526) (lf 3309861)) (node (lf 14161191059) (lf 16443187381) (lf 893029) (lf 138548666662936)) (node (lf 102814874558603) (lf 139100905906333) (lf 1974385) (lf 639030)) (node (lf 352291) (lf 15906611405) (lf 4722911483303528431672) (lf 352291))) (node (node (lf 86321394720907) (lf 11879702699) (lf 136903762026649) (lf 3342663)) (node (lf 47830836387863) (lf 35737953558569) (lf 66528037642343) (lf 95668115193886)) (node (lf 103914386186381) (lf 11953940565911115726914) (lf 132506722107568) (lf 136351925076026)) (node (lf 1368103) (lf 62127843434513) (lf 68727732084797) (lf 1368103)))) (node (node (node (lf 1335435) (lf 15637815465) (lf 1744981) (lf 1007735)) (node (lf 96216999387271) (lf 97318524526737) (lf 8389369885) (lf 3309947)) (node (lf 84122774184073) (lf 549471593488007194) (lf 15235375275) (lf 639011)) (node (lf 10671546511) (lf 14027399367) (lf 139104933028083) (lf 15435874382))) (node (node (lf 7305658333200028598407) (lf 12550758539) (lf 65426780905495) (lf 1056833)) (node (lf 7674638247921714299016) (lf 133602810945683) (lf 5973352481) (lf 86871619387416)) (node (lf 7969822190145161560200) (lf 68723570860061) (lf 139104396091597) (lf 11677491246)) (node (lf 4362346525) (lf 1679437) (lf 8121147479) (lf 133056342933606))) (node (node (lf 2885902347) (lf 12684992653) (lf 8120901719) (lf 3244331)) (node (lf 12013756563) (lf 9002857885867424759956) (lf 4353927054535982596166) (lf 10469425180)) (node (lf 10671579275) (lf 1532063) (lf 62129856716849) (lf 16107044918)) (node (lf 1400995) (lf 61028331806735) (lf 136905574121688) (lf 1400995))) (node (node (lf 112711552868493) (lf 11745452199) (lf 1117012018828214424) (lf 3162451)) (node (lf 47832446984211) (lf 66524279136281) (lf 136905372803303) (lf 10603749406)) (node (lf 8117288054694580748428) (lf 14228750536) (lf 4501537042520553046098) (lf 14362001472)) (node (lf 127005338443943) (lf 132505178546321) (lf 4722929499901061333084) (lf 127005338443943)))) (node (node (node (lf 1543626759) (lf 8560118009301034123400) (lf 14832804051) (lf 974943)) (node (lf 783705509597364358) (lf 132503030849681) (lf 14832738461) (lf 95667175669776)) (node (lf 101715094462601) (lf 103916399648939) (lf 129757540335786) (lf 15436374118)) (node (lf 18144022470673) (lf 14564335817) (lf 139104664576181) (lf 16912449614))) (node (node (lf 92919001325703) (lf 4094009387) (lf 4353854987594686316566) (lf 3285391)) (node (lf 1204243) (lf 1482805) (lf 576512435256164384) (lf 102264782405656)) (node (lf 32437673631771) (lf 68723839311917) (lf 1135039063399170220) (lf 126455514972206)) (node (lf 88521357631641) (lf 7315628109) (lf 7986896951) (lf 136355548954736))) (node (node (lf 13624254603) (lf 1433647) (lf 8120901705) (lf 3277107)) (node (lf 86321931657363) (lf 65424633258023) (lf 128108608643271) (lf 117658213859356)) (node (lf 6862900449933387776138) (lf 576496490458316848) (lf 4722875450107657584688) (lf 12482773050)) (node (lf 10773348927599370633250) (lf 4058707078566841466894) (lf 136904768684216) (lf 10773348927599370633250))) (node (node (lf 17043571204103) (lf 35737416622125) (lf 14161633435) (lf 3309923)) (node (lf 47832446984199) (lf 136901614280857) (lf 136904835915945) (lf 126454441230366)) (node (lf 8117414157133615890572) (lf 98531217821732469624815622) (lf 134706483716307) (lf 16241279040)) (node (lf 1035923583082487970) (lf 63227757764691) (lf 139104664527069) (lf 1035923583082487970)))) (node (node (node (lf 11208302727) (lf 10994466657705893576714) (lf 16443449557) (lf 8658067569)) (node (lf 97316511015053) (lf 1080961229026328744) (lf 1135028616360984732) (lf 9664315408)) (node (lf 119309428007061) (lf 12550758555) (lf 13429734148748914294828) (lf 16241680498)) (node (lf 2214846489) (lf 14564270217) (lf 136905641074869) (lf 133055269191766))) (node (node (lf 110511187435657) (lf 7315365933) (lf 118761685926086) (lf 3178789)) (node (lf 3422773267) (lf 12148170901) (lf 16309346531) (lf 126454038577176)) (node (lf 87421711769739) (lf 103916399599773) (lf 7449927759) (lf 138550143057966)) (node (lf 88521290514584) (lf 13758980237) (lf 2039929) (lf 138555109113976))) (node (node (lf 11476885643) (lf 495422350444281870) (lf 119311441764505) (lf 3227973)) (node (lf 954862087250813074) (lf 531454995955236886) (lf 127558852821158) (lf 136349911810076)) (node (lf 103914654638235) (lf 581699) (lf 132506990739664) (lf 12483076154)) (node (lf 1417385) (lf 62127843434573) (lf 8255332411) (lf 1417385))) (node (node (lf 43432789794827) (lf 62126769446959) (lf 14765605018) (lf 3244397)) (node (lf 118208171548823) (lf 1531963) (lf 136904835670185) (lf 138549069316126)) (node (lf 423355959239458838) (lf 127008023044231) (lf 134156727894226) (lf 14362001475)) (node (lf 7046832169) (lf 118211795902611) (lf 139104597410012) (lf 7046832169))))) (node (node (node (node (lf 1204359) (lf 15637749927) (lf 133605092909203) (lf 1056887)) (node (lf 87420906365067) (lf 62126769446953) (lf 6241820701) (lf 3219847)) (node (lf 963853893275631750) (lf 549472143847866410) (lf 15906660555) (lf 12483584058)) (node (lf 10805829783) (lf 5436416071) (lf 68727597867123) (lf 16912449603))) (node (node (lf 11208417415) (lf 11611234443) (lf 1761367) (lf 8658034753)) (node (lf 114910844690577) (lf 92487031319405306755432466) (lf 6376054815) (lf 136349106503696)) (node (lf 7969822190145161576596) (lf 35738222026797) (lf 16980484301) (lf 11677384750)) (node (lf 2214830105) (lf 1679563) (lf 1135043461982617780) (lf 16643981413))) (node (node (lf 1138699) (lf 12685025453) (lf 1777753) (lf 3326245)) (node (lf 10403111059) (lf 12685058197) (lf 958565) (lf 86871887822876)) (node (lf 10537361547) (lf 851282596235411612) (lf 62129856946225) (lf 14362001462)) (node (lf 417827) (lf 14832738445) (lf 4722911483302723125304) (lf 417827))) (node (node (lf 95118293049483) (lf 11879702695) (lf 136903761928345) (lf 3162443)) (node (lf 47832447000599) (lf 35737953558553) (lf 66527500754985) (lf 10603642910)) (node (lf 121506572230797) (lf 1679561) (lf 1085497268139327664) (lf 138550948364346)) (node (lf 56628540203047) (lf 7583965257) (lf 68727732019293) (lf 56628540203047)))) (node (node (node (lf 1335443) (lf 12416524425) (lf 5973385299) (lf 1007727)) (node (lf 96217938927759) (lf 132503030849709) (lf 16980353237) (lf 83572547584016)) (node (lf 101715094462613) (lf 12685107379) (lf 15839543498) (lf 1335374)) (node (lf 720663361889681550) (lf 14564270279) (lf 136905641320661) (lf 16107044942))) (node (node (lf 84122371432583) (lf 6862972516324592599178) (lf 4353854988144777773126) (lf 3162371)) (node (lf 7674638256168252850316) (lf 133603213598867) (lf 576512435524665424) (lf 10939990040)) (node (lf 1269787) (lf 35738221977629) (lf 139104396091565) (lf 11677581358)) (node (lf 2214797329) (lf 6241755211) (lf 8121147447) (lf 136354877866086))) (node (node (lf 5033517067) (lf 15906349229) (lf 5973401625) (lf 3309867)) (node (lf 14161240211) (lf 31339772698647) (lf 4353927054535982596134) (lf 102265050841116)) (node (lf 12550660251) (lf 1433759) (lf 4722875450107926216784) (lf 16241279030)) (node (lf 1466531) (lf 61028197523471) (lf 136905574121656) (lf 1466531))) (node (node (lf 918828891648401546) (lf 11745452175) (lf 14832787659) (lf 3277139)) (node (lf 30238650327047) (lf 66524816023605) (lf 132506789404873) (lf 10603839518)) (node (lf 8117414157133615939732) (lf 1630279) (lf 4501537042520553046066) (lf 827456)) (node (lf 127004935774343) (lf 131955422757064) (lf 4722929499901061333052) (lf 127004935774343)))) (node (node (node (lf 4764852231) (lf 1400875) (lf 16443416787) (lf 909407)) (node (lf 783713206178758790) (lf 132503030833297) (lf 16980353181) (lf 9664118800)) (node (lf 119309428007063) (lf 103916399583387) (lf 15168258218) (lf 16107044899)) (node (lf 35736342749213) (lf 15638077641) (lf 134706483601589) (lf 14362124374))) (node (node (lf 110511187370119) (lf 7315234859) (lf 119311441748167) (lf 3293443)) (node (lf 1812127763) (lf 7852171315) (lf 1859683) (lf 10201071640)) (node (lf 32437673615379) (lf 68723839311901) (lf 7584211047) (lf 131953073193006)) (node (lf 88521357631633) (lf 14027432139) (lf 7986798679) (lf 138554572243056))) (node (node (lf 10403045515) (lf 61026184060967) (lf 5973286937) (lf 3350935)) (node (lf 117108257235091) (lf 531455546046693414) (lf 128108608643239) (lf 126454307012636)) (node (lf 51131384569883) (lf 576496490458316832) (lf 132507057856721) (lf 12482797626)) (node (lf 1384611) (lf 4058707078016750108686) (lf 1121530463204868280) (lf 1384611))) (node (node (lf 25840603766799) (lf 62125695688749) (lf 14765670602) (lf 3342691)) (node (lf 87421443301523) (lf 136901614182553) (lf 136905372803273) (lf 131951999451166)) (node (lf 1302559) (lf 127008023060679) (lf 134706483716275) (lf 16643981376)) (node (lf 1035920284480454790) (lf 12470512450370236071954) (lf 139104664527037) (lf 1035920284480454790)))) (node (node (node (lf 13355786375) (lf 10994520700901422022666) (lf 14564368533) (lf 1056893)) (node (lf 114908697059469) (lf 1466419) (lf 778327) (lf 117657408552976)) (node (lf 101715631349897) (lf 102816351084699) (lf 13429788191944442740780) (lf 16643981347)) (node (lf 35736342749201) (lf 15638012041) (lf 139104664330421) (lf 136353804124246))) (node (node (lf 110512261177481) (lf 11879686315) (lf 972895731106496662) (lf 3195173)) (node (lf 10134659219) (lf 16443154611) (lf 133056343859362) (lf 131951596797976)) (node (lf 10671595675) (lf 139100906021037) (lf 7449927727) (lf 12482723894)) (node (lf 88521290514576) (lf 14832771277) (lf 66528440295513) (lf 88521290514576))) (node (node (lf 13624369291) (lf 495422350444249102) (lf 136903762043081) (lf 3260741)) (node (lf 954862087519248530) (lf 1515577) (lf 127558852591782) (lf 138548935098396)) (node (lf 121506840682651) (lf 614467) (lf 132506990739632) (lf 126456320278586)) (node (lf 1482921) (lf 5436465225) (lf 1702428837122293818) (lf 1482921))) (node (node (lf 43433863536651) (lf 62125695688721) (lf 120960373571738) (lf 3285391)) (node (lf 118207768879239) (lf 67624059232307) (lf 1117024664621465768) (lf 11678277678)) (node (lf 423355959239458830) (lf 126458200129735) (lf 134156727894194) (lf 15435874371)) (node (lf 7046897705) (lf 16309199059) (lf 139104597409980) (lf 7046897705))))) (node (node (node (node (lf 1335431) (lf 12416589993) (lf 16309182611) (lf 1056879)) (node (lf 96216999387275) (lf 62126769446929) (lf 8389369933) (lf 3244411)) (node (lf 963857191810515078) (lf 549472143847866394) (lf 15906660523) (lf 524323)) (node (lf 10671579287) (lf 5973286983) (lf 66528306159669) (lf 14362001486))) (node (node (lf 13355901063) (lf 12550791339) (lf 48934106488855) (lf 1056881)) (node (lf 6493974569610265067656) (lf 102816485367955) (lf 6375989279) (lf 138548129792016)) (node (lf 7969822186296669536392) (lf 35738222026781) (lf 16980484269) (lf 102266258800686)) (node (lf 35736342732817) (lf 13758980235) (lf 8121147507) (lf 16912449637))) (node (node (lf 2885804043) (lf 11879686285) (lf 5973401685) (lf 3309863)) (node (lf 12013723795) (lf 16443220149) (lf 1892455) (lf 10940022812)) (node (lf 12550643867) (lf 1135011022429913260) (lf 62129856913489) (lf 827446)) (node (lf 811043) (lf 15906480269) (lf 136905641238745) (lf 811043))) (node (node (lf 95118293082253) (lf 97318524477583) (lf 1117012018962530504) (lf 3244363)) (node (lf 30238650327059) (lf 66524816023607) (lf 66528037642313) (lf 102265185058846)) (node (lf 103914654638221) (lf 1745097) (lf 1990771) (lf 548928)) (node (lf 88859811084653856798556166) (lf 7583965201) (lf 68727732019261) (lf 88859811084653856798556166)))) (node (node (node (lf 89070240874630) (lf 15637881001) (lf 6241853525) (lf 1007711)) (node (lf 96217938911371) (lf 97318524493969) (lf 14832803997) (lf 85771570872336)) (node (lf 119307280507029) (lf 12685107371) (lf 15839543466) (lf 14362001443)) (node (lf 1318945) (lf 15638012103) (lf 136905641320629) (lf 16241279054))) (node (node (lf 92918464454791) (lf 1417261) (lf 4353854988144777773078) (lf 3187075)) (node (lf 7674638256168252850312) (lf 837768498751226002) (lf 576512435524665376) (lf 95667712540696)) (node (lf 17044376608787) (lf 68723839311925) (lf 132507057627309) (lf 117659421818926)) (node (lf 4362346521) (lf 6241787981) (lf 7986896999) (lf 138553901154406))) (node (node (lf 9597722763) (lf 15906218125) (lf 8120901717) (lf 3211569)) (node (lf 14161436819) (lf 65424767508519) (lf 4353927054535982366758) (lf 10469507100)) (node (lf 12550627475) (lf 12483674270) (lf 4722875450107926216752) (lf 16643981366)) (node (lf 1859747) (lf 4058707078566841499718) (lf 136905573990584) (lf 1859747))) (node (node (lf 918828892453707914) (lf 792729753094504590) (lf 14832787611) (lf 3293523)) (node (lf 47830836371463) (lf 66524816023593) (lf 132506789404841) (lf 117658348077086)) (node (lf 8117414157133615939724) (lf 47834058006599) (lf 4501537042520552914994) (lf 15435874368)) (node (lf 127005338427527) (lf 114912656949392) (lf 4722929499901061201980) (lf 127005338427527)))) (node (node (node (lf 2617434119) (lf 32438747504683) (lf 14295916693) (lf 576527830432464990)) (node (lf 1187857) (lf 132503030800529) (lf 139103053717661) (lf 102264245534736)) (node (lf 101715094446217) (lf 12550824107) (lf 1941613) (lf 16107462768)) (node (lf 2214846493) (lf 14027399305) (lf 139104933028053) (lf 126458199326806))) (node (node (lf 110512261111943) (lf 4094042157) (lf 119311441649815) (lf 3326211)) (node (lf 3422740499) (lf 12416622771) (lf 13060754226330580041762) (lf 10201186328)) (node (lf 32437673615371) (lf 103916399665309) (lf 7584211023) (lf 133052584837166)) (node (lf 88521357598865) (lf 14832738507) (lf 7986798647) (lf 136355683172466))) (node (node (lf 11476787339) (lf 61026184060943) (lf 8120901657) (lf 3178821)) (node (lf 99516339658901) (lf 531455546046693398) (lf 128108608413863) (lf 131951865233436)) (node (lf 88521223397525) (lf 576496490458251296) (lf 132507057856689) (lf 12482887738)) (node (lf 1417379) (lf 1712209) (lf 8389615731) (lf 1417379))) (node (node (lf 43432789811215) (lf 35737416622121) (lf 120960373571738) (lf 3211625)) (node (lf 118207768879251) (lf 101716906541208) (lf 136905372803241) (lf 133051511095326)) (node (lf 18144022421519) (lf 118210990497927) (lf 134706483585203) (lf 16912449600)) (node (lf 3288670247) (lf 14430150867) (lf 139104664395965) (lf 3288670247)))) (node (node (node (lf 10134610055) (lf 11745468587) (lf 16443482325) (lf 8658067521)) (node (lf 97316511015049) (lf 32439284441139) (lf 778319) (lf 126453501706256)) (node (lf 119307817394313) (lf 846779546229620890) (lf 16980517101) (lf 16644333688)) (node (lf 2214846481) (lf 8560262142083443769480) (lf 1135043461982863540) (lf 138552827412566))) (node (node (lf 110512261243017) (lf 12684992683) (lf 118761685926038) (lf 3227941)) (node (lf 10403094675) (lf 12685090997) (lf 827491) (lf 133051108442136)) (node (lf 102814874558611) (lf 139100906021021) (lf 7449731119) (lf 524342)) (node (lf 88521290481808) (lf 15906513101) (lf 4722911483303528562776) (lf 88521290481808))) (node (node (lf 13624500363) (lf 495421800352890894) (lf 119311441666201) (lf 3293509)) (node (lf 1237015) (lf 35737953558581) (lf 127008761233574) (lf 10603487262)) (node (lf 86322065875085) (lf 680003) (lf 1085497268139327664) (lf 131953878499386)) (node (lf 1482925) (lf 7583965263) (lf 2072701) (lf 1482925))) (node (node (lf 43432789794823) (lf 35737416605713) (lf 14094516378) (lf 3309935)) (node (lf 118208171532435) (lf 67624059232299) (lf 1080992019110232232) (lf 442403)) (node (lf 423355959239426062) (lf 117661167575174) (lf 134156727763122) (lf 16107044931)) (node (lf 11879653543) (lf 14295916691) (lf 139104597278908) (lf 11879653543))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ca23dec4010875 0x1a623dfc27d050e 0x1efe3df869304f6 0x14dc3e0c49f079d) (w 0x14dc3c547c387be 0xe4c1b547c58a6a 0x1f262d484ca8f8f 0x1f2e3d485390e65)) (q (w 0x1f2c29a853d0e69 0x1f3603a825a8f97 0x13423e7c27906b1 0x115c35e47d183ca) (w 0xb9c2e047d38f66 0x1f5e1c9846a8fab 0xdaa3ecc4bb09b1 0x128425947db88be))) (q (q (w 0xa1c2a947dd8342 0x1f8629a86168fbf 0x140a3f1c2e705a9 0xed43e347e5840a) (w 0x1fa60d884b28fcf 0x19ea3f5c36d0859 0x147431f87ed8d02 0x14743f6865a8fdf)) (q (w 0x79412c451d86c6 0x1fc61eb84b28fdb 0xd623f9c5730a19 0xc9c36b47f584f6) (w 0x1fe627085be8fef 0x1e5a3fdc0fd0881 0x1e723fec5a90b56 0x1ffe3fe87ad0b6a)))) (q (q (q (w 0x200639c85ab0e5d 0x200e2d585b90e9d 0x200c3ce85ad0e89 0x16a42d687489007) (w 0x1d3c2db87ac900b 0xab40074805900a 0x1a0c3284807839a 0x202619483528ca3)) (q (w 0x1102405c27b04b1 0x5fa406c38b0726 0x20460cd880f81c2 0xd52409c2b7055d) (w 0x18740d088158652 0x206628f855a902f 0x15fa40dc4610ba5 0x147c286481d8b16))) (q (q (w 0x1ddc19f8752903f 0x208e27a85ca9043 0x1ba2412c711001d 0x51400748278c56) (w 0x18ac3a948298282 0x18ac30e87769057 0x51c3828828905b 0x20c6391800e905f)) (q (w 0x3a384c709001d 0x116c3ed47058e0a 0x1bb425287868fb7 0x129c25186ee9067) (w 0x16e439f48339066 0x1c0400748358ed6 0x1d14173879c8e03 0x12441b548378ed6))))) (q (q (q (q (w 0x1d14225874e9073 0x20f623085ce9077 0x194a41fc5d70bdd 0x18ce32082a50c66) (w 0xd8a329c71103c1 0x1c8c0f047118cae 0x1d642d587628e47 0x1b942d686f89083)) (q (w 0x1bd429b86ec9087 0x1dc429b8768908b 0x74c31c8644908f 0x191606484788c73) (w 0x1d4a424c58b0b9d 0x12743ac484b8696 0x1dd42d38772909b 0x1cfc2d68774909f))) (q (q (w 0x214e065800e90a3 0x15f23f7c7ef03a5 0x16c00748558b16 0x216625d850e90af) (w 0x172a42dc49d0961 0x13ac3cb485d8b16 0x188c3ba485f8f32 0x13ac39a48618c56)) (q (w 0x129c37148638e66 0x14ec37648658e5a 0xc9c36e48678de6 0xc9c3b048698652) (w 0xcd439d486b8db2 0x14fc3b4486d8d92 0x3a438c72910df 0x14ec3cb48738dfa)))) (q (q (q (w 0x1c3400748758f0e 0x21de249816a8e1b 0x21e622d83fb087d 0x21ee0ff82050ac5) (w 0x15842ae83950a01 0x1bcc09986d490fb 0xe642b1487f8eba 0x112c39c48818726)) (q (w 0x93428848838e5e 0xefc2994885847e 0x222619a8354910f 0xc1a445c6090f9d) (w 0x77c17c488d8546 0x81c14c488f83b6 0x122c19a883e9123 0x22560d8888a9127))) (q (q (w 0x170a449c6091125 0xfdc1b5489788ae 0x226e151856c9133 0x3a44ec20f073d) (w 0x97a44fc10101fe 0x1a0c31648a1842a 0x228e0e980010c76 0xb62452c5850df1)) (q (w 0x229437d48a781c2 0x22a6195883e914b 0x18b6317862d0001 0x17b2317c2eb112d) (w 0xa8c18248978b06 0x22b617582d89157 0x126a457c83706a9 0x9c41ab48b18826)))))) (q (q (q (q (q (w 0x22d613883589167 0x22de17282e70d81 0x1ca20f9c1c903e5 0x1b4245cc72505ce) (w 0x161424f87691126 0x22ee24f878e9127 0x1e4245ec49f0e85 0x127c3c948bf893e)) (q (w 0x230e0a684789183 0x12f2462c1e505b1 0x17428a44bd839e 0xe541f748c780b6) (w 0x1452464c55d0ac2 0x1e1a465c05700b2 0xb9c1ac48cd893a 0x23461738894919f))) (q (q (w 0x1bb2469c51f0a1d 0xd5246ac49f0942 0x236630488d7864e 0xb5246dc27b0aa1) (w 0x147c2fd48dd8546 0x238617386e891bf 0x1542471c2a30ae1 0x123441c48e58a2e)) (q (w 0x2332473c4751073 0x100c23f48cd893e 0x79412e48e9829e 0x23b607082d691d7) (w 0x3dc21e48ef85d6 0xa8c16b48f18fb6 0x23d606f82d891e7 0x11e247bc5830bfd)))) (q (q (q (w 0xb1c2fd48f9829e 0x127c38648fb8c02 0x23fe20a840891fb 0x156a480c28f0155) (w 0xc841ab490389da 0x241e20f8600920b 0x1da2484c49f0f15 0x22fc173890b893e)) (q (w 0x19ae341866a921b 0x1a0c33246578cae 0x243e2c287928ccb 0x17fa488c4e10b89) (w 0x9e435049138b2e 0x94c13d89158e6a 0x24563df8914922f 0x11fa48cc2eb0ee9))) (q (q (w 0xcac367491b8802 0x247e27185c0923b 0x248601280290885 0x10fa491c41906d5) (w 0x249e1c08925871a 0x156c2b0820b0a01 0x24a620d836a8a03 0x11e2495c2450689)) (q (w 0xdaa496c36b0832 0xedc23c492f871a 0x174c16185a29263 0x1e412d49338b96) (w 0x24de271854e926b 0x172c2e7820f09fd 0x1ab6356800e9273 0xa7e14f82a11145))))) (q (q (q (q (w 0xdaa0eac1d5001d 0x106c2fd493b872a 0x1cb4251872e927b 0x25063048358927f) (w 0x1cb201ec03d06d5 0xe341bf4943893e 0x251e1f384b2928b 0x11ea4a4c401087d)) (q (w 0x1fea4a5c491074a 0x107c2bd494d8fb6 0x25461fe8479129f 0xd524a9c32706ad) (w 0x113425749558c06 0x173a4abc60f0c06 0x110a4acc5cb041e 0x18cc0e94925924a))) (q (q (w 0x1ec215ac2b50ad2 0x5ea319c5db0802 0x24c423f495b8c1e 0x18be2d6862e9263) (w 0x257625280e302f5 0x13724afc329060d 0x15ea4b0c3950716 0x9342fd49638976)) (q (w 0x222630f888892cb 0x108a4b3c62506a9 0xf4221bc439086e 0x158a4b4c53707be) (w 0x1dc0be496b89d6 0x25be099817a92db 0x25c627184570b89 0x14324b9c53f0c2d)))) (q (q (q (w 0x148c28149758a4a 0x25de2ca858d03c2 0x10c24bcc3df0a99 0xf841e8497b81ca) (w 0xf3a4bfc07712fb 0x1dc0bf498187ae 0x261607884309307 0x5ea4aec19b12b9)) (q (w 0x13bc26d498781e2 0x262e1ee84b29313 0x12ca4c6c4e10995 0x1204257498f87c2) (w 0x264e0cb86c89323 0x12ba4cac19b0d5d 0x14ec30b49978916 0x1b224cdc7331333))) (q (q (w 0x19841b1499d867e 0x267e2ec86168cc3 0x4b40a3899302f5 0x14cc0f689889327) (w 0xa426d498983c2 0x26240ed897709b2 0x12ec2bd85950b22 0x138c3e4497786d2)) (q (w 0x1f2639987350f96 0x268619481af06a9 0x172a4d1c3d70961 0xca439349a58aaa) (w 0x8ac40349a78e52 0x26ae25a84ca9353 0x1c9c2ec832b060d 0xa74065800f02a2))))))) (q (q (q (q (q (q (w 0x1bf441486c9025a 0x123420f873b0afe 0x10ea414c47f08ea 0xd2c37149ad8702) (w 0xea44298478935f 0x1bf42bd8581083e 0x1c92414c8290a0a 0x9c21f49b18b6e)) (q (w 0xf5c25649b38876 0x1b8c1a589a6936b 0x26de4cf8726934f 0x16d439d89b98632) (w 0x14ec39649bb893a 0x15fc39787331376 0x123420c841f1366 0x26ee414847f08ea))) (q (q (w 0x1ffc39d893f1371 0x16342c8853b1366 0x16044a8872d0836 0x1ccc4dd85050af6) (w 0xc7411648299052 0x11d402e88529377 0x15ec2c0841f12a2 0x1bf441484bb12ee)) (q (w 0x214e31387349053 0x214c28f861d0e75 0x26cc4d648299052 0x25de30d861690a7) (w 0x1c942db87cb0e6a 0xf7c2a849ad8e66 0x26fe22284ac937b 0x11d24ddc05b1375)))) (q (q (q (w 0xdac4e0c3c30772 0x189c4bc48299052 0x270e1b8842c92f3 0x26b24e2c49d0859) (w 0x1484292873b093a 0x100439783fd06d6 0x65c25849ad9052 0x1b8c364848b138f)) (q (w 0x1764393814d028e 0x127439683df135a 0x148439a84010e5e 0x18741e183b908f6) (w 0xff41b585250e76 0xf8c2a649ad9052 0x272e1ef84ac9393 0x13cc26d82010ba5))) (q (q (w 0xdac29481e0939b 0x11ea4e7c4150b1e 0x14540f6840710ae 0x13cc1dc83c309b6) (w 0x1bf420a89cf06d6 0x215e4d684bb1052 0x14a428a89bb08f5 0xff41b583b90786)) (q (w 0x12ec42b857d0976 0x215e37e8829135a 0xdfa32dc65b06c5 0x13644ddc4db0052) (w 0x13643f284de939f 0x200444189c48fcb 0x20a41f884010e5e 0x12ec42b87e506da))))) (q (q (q (q (w 0x13ac2e54857935a 0x27461fe836a935b 0x20a641488570a42 0x215e1ef89bf10a5) (w 0x17ea4e9c1af0965 0x265437149d58b16 0x3c44f80f7132b 0x250c42b489f8dfa)) (q (w 0xe9423a84810e5a 0x5ea42bc73506d6 0x3c44c949d781c2 0x1764393814d0dc6) (w 0xdac24e89310c2e 0x1ccc39785b50f96 0x1cd431388570e4a 0x264e41c89d490af))) (q (q (w 0x215e41488570e76 0x12b232fc65f06c5 0x11d24ecc3df0c42 0x276424089db874a) (w 0x1cb44a18853088a 0x215c39c873506d6 0x160415e85a493bb 0x220c4ec49df8af6)) (q (w 0x11d4240872d127e 0x1cd41b589dd074a 0x239a42bc8570e72 0x6bc39449d9874a) (w 0x10fc07b86ae93bb 0x15824f0c44508ae 0x16c1de822d047a 0x1bf449884750636)))) (q (q (q (w 0x12ba4f1c3a50a22 0x195c1b149e5888a 0xdac4f188568caf 0xd5c39448579052) (w 0x279e0d0872893c7 0xb5a4f4c4630b9d 0x54423f49eb81e2 0x27be22c885293db)) (q (w 0x10644dcc9b908f1 0x26364c685ca93e3 0x27524f8c5b513e2 0x18744f849f3891a) (w 0x1cb429d8371127e 0x27c639989ef0e5e 0x144423f831d136d 0x27d61b887c2936f))) (q (q (w 0x20a44f989f10e75 0x16342bd84b50afe 0xdc426549f190ae 0x26064c0850093e7) (w 0x1cbc1b887c30e6a 0xe8439688530a76 0x1ccc4f8882908ea 0x27de42b841f0836)) (q (w 0x10fc432818708f1 0x106c20f89f7127e 0x14642a6493f90ae 0x1cb429d89b88a33) (w 0x20a420c85fb0e76 0x27c439c85a910ae 0x26e649f857f0e66 0x1f224fbc0d90845)))))) (q (q (q (q (q (w 0xdc44db83a11302 0x1ccc39c85a90a76 0x12342fd49818e5e 0x214c4c0873b136f) (w 0x215c41489b90e5a 0x15ec25a857f13e2 0xc1242bc943127e 0x271c364493f842a)) (q (w 0x1ce431188569303 0x14ec265485793e2 0x271e0cb817a9373 0x20044e788830ff1) (w 0x32c00789b30e72 0x16042c186fd12a2 0x17c2bd858d0836 0x20a425d850d10b2))) (q (q (w 0xe941b546fd90ae 0x12ec28686fd0ff3 0x156a37ec82910ae 0x162c39d49f189d6) (w 0x1bf4311861d0e72 0x1bf642b84bb0af6 0x7c242bc2e506b1 0x73415841f18392)) (q (w 0x8b60e5822c8563 0xaba0fac1c903e9 0x73440942af839a 0x86e0e1821a9027) (w 0x1f72274c4c109d1 0xd6c1b947dd8c56 0xe8e1ae83a286e7 0xa9210ec1c30439)))) (q (q (q (w 0x130c28d42a5838a 0xfd61af83f48a37 0x12da0e0c1c103cd 0x71c25c41e7838e) (w 0x12e62508810896f 0x18ba408c0f710f1 0x189c4a3462f8c46 0xad626282b490f3)) (q (w 0x12ba262c49d0861 0x17644af49478c56 0x27e624f84b292bf 0x5ea4b6c4a712d9) (w 0x16e44c249fb8942 0x25c63118970930b 0x185a4bdc44d12f5 0x1c4c449fd8b72))) (q (q (w 0x18d631a80009313 0x231bc6370001 0x18ec0e940018c62 0x18ee31e81d28c63) (w 0x74a31ec63f03a5 0x190c0e9463f8c82 0x190632c836283a7 0x15021b1c65d06c5)) (q (w 0x1a1c2ee45418cfe 0x196634485dc8c87 0x19222eec68b0bb9 0x1a1431d46498d06) (w 0x190634286408c77 0x18f2000c6810001 0x1a0432d463d8d02 0x18fe33e863e8cb7))))) (q (q (q (q (w 0x19ba1b1c67d06c5 0x19c431a465d8ce2 0x197e338865e8c6b 0x3a31bc6550c6d) (w 0x76400741c98392 0x73e0e7800e83b3 0x3a0e5c1cb001d 0x75c00741cd839a)) (q (w 0x1956370800e83af 0x3a337c713001d 0x1c5c00746718e36 0x19fe363800e8cfb) (w 0x782007c71f001d 0x2c0f04007800e 0x3600681e08017 0x12da0f0c36103cd))) (q (q (w 0x12fc0f041e786c2 0x79e25f81e683c3 0x1f8a25bc61f1011 0x12944c346818b5a) (w 0x1a1624f89688d07 0x202a15ac1c50569 0x67c4b646878a72 0x1a2e25289848d13)) (q (w 0x25ea363c5a912e1 0x1c0e646e18b72 0xf0c2b047138016 0x1c6e19483568e2f) (w 0x1b8a38fc0f1085d 0x39421747e392da 0x253e209894e9013 0x25a62be84150b01)))) (q (q (q (w 0xf3a4b8c5ad0e49 0xbc41aa497b86da 0x27fe1998638930b 0x1582500c58d1359) (w 0x1c4394a03916a 0x1372502c00b001a 0x22cc2b14a0783c6 0x3c40bf4a0989d6)) (q (w 0x180419089669417 0x283e29b8616941b 0x1c9a508c4b50ad5 0x145c2a648a99152) (w 0x285620a85fe9427 0x145450bc2430a65 0x286e06f84409433 0x1cca2b5c5830ad5))) (q (q (w 0x39439249c39386 0x287e1f8842c943b 0x10fc4d980c510e5 0x11d423c805d1443) (w 0x185a512c3f71447 0x3f44394a278bb6 0x52443948f191e2 0xca44b34a298296)) (q (w 0x28b650787349457 0x149c517c2bf1409 0x173c2fd8a318bfe 0x5fa519c59712b2) (w 0x16bc30b4a3581c6 0x4b423c4a378e66 0x28ee2cb85fa9473 0x10fa51ec12d0d05)))))))) (q (q (q (q (q (q (q (w 0xb1c3004a3f87e2 0x290e16385a09483 0x1802522c0230885 0x1b8a521c5fb1486) (w 0x29263948a478fba 0x1cd2525c1ab128d 0x541b94a4d9396 0x7f60fe84e8802b)) (q (w 0xdaa1b9c0fb087d 0x1802527c4970932 0x106449e4a51848a 0x294e14a8a04927b) (w 0x24f45214a55852e 0x29660d786ae94af 0x17ac41f823b0a35 0x20fe27684d88a37))) (q (q (w 0x12d42b64a5b86ea 0x196c33d851a94bb 0x19ee1ba84d88a37 0x296a52fc3750881) (w 0xe2c2ad4a618976 0xe542ae4a63871e 0x3ec2204a658ac2 0x29a6164812694cf)) (q (w 0x561e88015079d 0x277a3fdc37b0ff5 0x12ec2864a6b8976 0x29be459855c94db) (w 0x29c62c883f90af5 0xfba539c37509b9 0xda42ad855d14aa 0x16fc2708a4306ce)))) (q (q (q (w 0x18042fd8583058e 0x4c31b4a558e72 0x4e1e983cf0092 0xfd253ac8011331) (w 0x2e621684310172 0x1f6253bc1ab0e51 0x1f6253cc82909da 0x28141b584ef14c6)) (q (w 0x8fc1638591074a 0x18042fd885914da 0x287c4ef4a7b8a3e 0x20a453c836706da) (w 0x12ec44188010e5e 0x195c05c4a7d94f6 0xd8a32bc3c907ba 0xfc433686fd0706))) (q (q (w 0x1cac398842d0172 0xff437e43638e6e 0xde4439466d86d6 0x277c3ec840714ff) (w 0xe94336836709da 0x29f442c8a6d00be 0x29f624084bb14f6 0x295639d851f14a9)) (q (w 0x2a0644188010902 0x19dc2df81fd0b85 0x1cac39881fd8c82 0x19062c284870a86) (w 0x11e409e89e70dc5 0x10b41f888830966 0xdbc44188010e5e 0x1cbc240864107ba))))) (q (q (q (q (w 0x1ce439b88831002 0x29f4540848b0d92 0x290a320ca750e66 0x120c39d851f14f6) (w 0x29d439986410816 0x19064008a2d0902 0x1bf233bc58503f9 0x288253ac40114c2)) (q (w 0x11e41d483a50fb6 0xe942864a7d88ea 0x1372541c5211503 0x504439837b1242) (w 0x248623a84790752 0x8f434983e90abd 0x51c371822d0d12 0x11ec02d812d027a))) (q (q (w 0xdac29083a50a22 0x16fc270892107ee 0x161436486770706 0x1cac398848b090e) (w 0x1cd453a87370902 0x2a1629d87330a6e 0x237c521841b1449 0x120c5424a878a3e)) (q (w 0x1cd453a8a870e76 0x1ce429d85370e66 0x21ca542c6410902 0x11d423d8403028a) (w 0x2a2e07e84429513 0xf4c1e780490745 0xeee1dd80a8879f 0x227c08080fd1329)))) (q (q (q (w 0x25c45428616913f 0xdd44a649958e72 0xe941d4836b10e6 0x2a143fd8a88950b) (w 0x1ccc53e8a250806 0x122c36486170a76 0x115c35784450902 0x14dc5438734950b)) (q (w 0x2a1439d86171513 0x265432084810ace 0x10045114a858e72 0x1cdc2d38a849447) (w 0x19044ca84451446 0x10b2320c7390902 0xf741ec867707e6 0xfce256853b0792))) (q (q (w 0x1ce4395873114aa 0x1cbc30b85670e6a 0x19de3208801141e 0x20e427689b51031) (w 0x14ec1f987330e76 0x1cbc39c872b0e62 0x19044008a0f0e6a 0xfce40086170cee)) (q (w 0xf641ee853b03f9 0x102c50f8a6a8cef 0x195a33bc3c90cee 0x1cc41ec86770b12) (w 0x1cec39787390e56 0x2004507873514f6 0x14ec39983f30e6e 0x195e1d2866c8b13)))))) (q (q (q (q (q (w 0x1f6453c84ed14da 0x19042c484ac8cef 0x26561b68a1e8b13 0x29ac37e851f14c5) (w 0x19dc2c4894f132a 0x1cbc29d87330976 0x1cdc4008a0f0e6a 0xfce400861707e6)) (q (w 0x1cdc2c288b90b85 0x1cd429d873314ea 0x203401281f08b13 0x13b426e881903fe) (w 0x147c41c8a6506ea 0x29d42c4873b1512 0x1cd439c853b0e66 0x246c0a2849a8b13))) (q (q (w 0x283c2c486169003 0x6841aa43f387e6 0x29ac1b386fc8b13 0x1f641cc843a936b) (w 0xfca52ac6fd06ea 0x1b221f9c73912e2 0x11fc0a281511152 0x27844d988730752)) (q (w 0x296a454c585088a 0x146c1d5836b1422 0x1cc445483f107ee 0x150c22784530e56) (w 0xeae4cd87370b0a 0xea41b283671001 0x21cc227c4010dfa 0x100451189e11366)))) (q (q (q (w 0x111432085df0756 0xeae39c83f31106 0x137428dc1ff03e1 0xdd42768a65129a) (w 0x147c54388390922 0x200611f822c8c83 0xc5623c8601062a 0x20e453188f10879)) (q (w 0x11b45214315862a 0xe941d4831507ee 0x190425e850d0a1e 0x220c22283158a3e) (w 0x1ce41f984570d5e 0x266a320c3ab0e76 0x288c21d883906ea 0xeac39d86410802))) (q (q (w 0xeae1f98883088a 0x28b21f9c1451235 0xeae39c89710756 0x1b8c0d087f11405) (w 0x147c1a587291172 0x176c39385d70e76 0x1b8c0cb84b28c83 0x11e40a3814d0d92)) (q (w 0x281c34048a98902 0x170c2e2856909c2 0x12b2478c7251172 0xf7c2ed87271152) (w 0x11ea4b8c6410e6a 0x28460a88a078752 0x1ce4394860b11e1 0x25c41f887eb0e6e))))) (q (q (q (q (w 0x1ce439788830c16 0x22a23f5c3ab0e6e 0x1cd41ef84ad143e 0x1fac39983710c82) (w 0x220c397860b0e72 0xeac39b85db0e4e 0x20a41158a7e8c83 0x1fae25d8a6d0a2a)) (q (w 0xe941d48a7f0cd9 0x176420387270fd6 0x19dc53d873b136a 0x90c1b285328fd7) (w 0x12ec53685151052 0x23c615e82ae9153 0x160423c857b0196 0x1f7439449718976))) (q (q (w 0x4f4044818c94eb 0x1abc364869301f2 0x63c4ee81ab0362 0x12cc53dc7290dc6) (w 0x25c41f887250e3e 0x11ec02d85148e3f 0x101c38f88730752 0xf7c30584bb12e2)) (q (w 0x1c7c1a58a488e3f 0xeac3f5873507be 0x1c7e32088830e5e 0x26545368a791151) (w 0x220c39789b508da 0x137c1c784da8fd7 0x140ed81f092e3 0xea418b82af045a)))) (q (q (q (w 0xaf42f98a6d10b2 0x20e44b885810af6 0x25e439a49b58976 0x1f6433b851709c2) (w 0x26d4236899514da 0x182c306871f0fd6 0x1904441872f0756 0x1c7e18886008cef)) (q (w 0xd523f5c3df0965 0x1f0c39a499585ba 0xd1409e834e936b 0x18045328593048a) (w 0x1bf44da851f11be 0x1cec23a84790742 0x1ccc1b887270bb2 0x65c4c387249493))) (q (q (w 0x51c0a686c90dc6 0x19dc5248479025a 0x261e1d5872f0c82 0x68450183d713f1) (w 0xd2c39488b90dc6 0xd9c39c89df0a0a 0x12044e587350dfa 0x126c0a3847f1106)) (q (w 0x190437e836506ce 0x1cec2ec8727130e 0x292c39446418756 0x190424a86c91493) (w 0x190644189870902 0x1fce28f87f311bd 0x1ccc1b88a1f0c81 0x1cbc1d5860b0cee))))))) (q (q (q (q (q (q (w 0xd2c52346419106 0xf7c39485db0e4e 0x175c39d8a870e6a 0x19de1d586410e6e) (w 0x21cc07e897b0879 0x11e423a814f0742 0x2844543873507be 0xdec22048838e76)) (q (w 0xf7c3068a1292f7 0x25ec39984e31486 0x100c1fb887301fa 0x111422b86af1106) (w 0x284454387350cee 0x175c2ed873b0e4e 0xeac30687390e6e 0x27ec37146778c82))) (q (q (w 0x31444f88730202 0x1bf41c6844301be 0x11e423a805d025a 0x190433b84011446) (w 0x220e531843a8cef 0x1cec524851f088a 0x4cc4e3489f8bb2 0x37c07d86e3130f)) (q (w 0x111422b843f0d5e 0x227c39a83df095a 0x100441c84950d92 0x176c2ec87370e76) (w 0x29dc501489f8902 0x147c1eb87291172 0xe4c1cc88189173 0x1cec45c84ac938f)))) (q (q (q (w 0x1ce424087370bae 0x1cec33b84950d92 0x115c1d587370bae 0x1ce44e383150d5e) (w 0x175c39d88390c82 0xc5633b83ab0e6e 0x1cd41ef8a770961 0x1cec24a86c9062a)) (q (w 0x19dc24087370bae 0xe642ad43158756 0x1414531843b0726 0x277c24d81471236) (w 0x100437e836506ce 0x147c4e388829173 0x22e441c84011107 0x1abc17586c69173))) (q (q (w 0x1f241b6843b08be 0xd9c39989df096a 0x1ce439286fd14aa 0x10ea3e4c7350802) (w 0x287e1ef8481137e 0x544523c3a91235 0xddc52689e110e6 0x1cd43e48839143e)) (q (w 0x1c9c18a84011172 0x1ce433b8481113e 0x15f218ac6410756 0x3421d5c5930552) (w 0x334204464181a6 0x1f64399467788f6 0x143411185328e73 0xf6c28c47c98a2a))))) (q (q (q (q (w 0x146606f8a3e87b7 0x206244fc52b1485 0x2f406e48b989da 0x1c9a4f0c1290256) (w 0x10544d64a1f8696 0x11ec1d2836b08c6 0x4b41834a3f88f2 0x269c39282a3147e)) (q (w 0xc542d889990e66 0x1ca44d38a089493 0x11344cc87330fe2 0xc542d88a490d5e) (w 0x1ca44d383569493 0x13d42b182710e76 0xe4c4994a4d862a 0x29241b384f5149a))) (q (q (w 0x287c18a87370e76 0x1cdc2d88a2d0dc6 0x29362d889989493 0x28fc23283671265) (w 0x277453d86af1452 0xc54526873309d6 0x292451686e30e6e 0x216a51fc7370b62)) (q (w 0x1ca44d38a0907ae 0x28b42d883151336 0x1194499485b8b62 0x1b24249848f06d6) (w 0x1ca44ee81ab0d5e 0x123c1b54a4989d6 0x29244cd4a4d8926 0x120442d85b1062a)))) (q (q (q (w 0x24ca42dc7370e76 0x1b242478a4d09e2 0x29fe39481ab14f3 0x143428a83c3142d) (w 0x28fc42d8a2c942f 0xdaa42dc7370b62 0x11ec49983a508ba 0x13ac490813d07ee)) (q (w 0x268e4d18a089243 0x1cec49086c90916 0x18f4325821a9243 0x16cc490899a8c7b) (w 0x1cdc39489a70e4a 0x192e18a873b0dc6 0x21cc490c10112f5 0x11e423d84030752))) (q (q (w 0x122c22286c9027a 0x28dc37184b10966 0x192c39a853707be 0x24ca325c73b0e6e) (w 0x11041d28899071e 0x3ec53e847b144a 0x29ec3578a2908c2 0xc5432586e313ba)) (q (w 0x16cc4d1899a8c97 0xc544d387290e4a 0xf7c25849a78e6e 0x1cec4d3873513bb) (w 0x216c397864b0902 0x1ccc2d78998934f 0x1cdc18a8a491333 0x1abc2308a7e944b)))))) (q (q (q (q (q (w 0x283a514c729035e 0x28a451bc7330b5e 0x192c4d38a250e6a 0x1cdc18a885b0e5e) (w 0x11ec3f385d28c97 0xd14502813d040e 0x15742cb8599048a 0x237c27586010ab6)) (q (w 0x16cc516834b0a3e 0x216e18a86e30e4a 0xdac532827113c5 0x14342cb8321074a) (w 0x269e28f88df0c02 0x19961e786650e21 0x216e39b885b1331 0x8fc53b899d0459))) (q (q (w 0x1804286850f0752 0x22cc532499d8a3e 0xc9c2d98a2d0a3e 0xd2c0d587270e4a) (w 0x2062459c6e30e52 0xf5c1ef873509ea 0x125445986c893c7 0x1cdc325885b1072)) (q (w 0x216e2d987248c97 0x17ea459c02903e1 0x22cc26c4a258a56 0x176c50f48b389b6) (w 0x192e39b86e30c96 0x287e23d85051165 0xa5c50f812d02f9 0x156c2b1869313ce)))) (q (q (q (w 0x13ac1eb83cb07c2 0x1ccc18a85370e6a 0x10544994a1f8a76 0x22ca514c4eb135a) (w 0x1fe423a4a3f939a 0x25141c6843508b2 0x136426d8029147e 0x81c52983ee9493)) (q (w 0x11d4282855d0ab6 0x28a41b383690b36 0x29244d689330ba6 0xfa42ad4a4989d6) (w 0x279c2594a538a42 0x1cd450f8a49088a 0xc5429d85370e66 0x292627a836a943f))) (q (q (w 0x29ee22e845906d5 0x287e3258a1f0c2d 0x14a453ec05b0459 0x1f7253fc50d0a2a) (w 0x216c50f4a85888a 0x13c433d4a1f8e6e 0xdd4201843a8cf7 0xe941d4836b10e6)) (q (w 0x13641c689ce950f 0x2a36231836a9513 0x27944994a8f88ca 0x1ca44d1886d091e) (w 0xc54275848113ce 0x2a4620f893290db 0x1f1a549c4eb135a 0x29f23e3c419077a))))) (q (q (q (q (w 0x13d44994a7d8636 0x21b44cd4a9586ce 0x1f1c290855a90db 0x1ccc2758a9314f6) (w 0x21b42d885af0e5e 0x29e2436c737062a 0xf7c24084b1032e 0x26fc18a886d0e6a)) (q (w 0x21b439a83df0902 0x1cdc4368735146e 0x2812436c64b143e 0x174c122899b840e) (w 0x13ac300855d0b32 0x11d24dfc51f11be 0x9426e46778cee 0xdac4bd837b09e2))) (q (q (w 0x180250fc3a5150e 0x28b251bc527110a 0x1cdc42d8315137e 0x28b6292836a937f) (w 0x13ac2ad89e70fe1 0x283a4f3c4450a3e 0x26fc4f3873510b6 0x269a42dc3150e6e)) (q (w 0x29f428a499d933a 0x216c4cc49a7946e 0x216e436864b0e6e 0x20e424a89e31301) (w 0x21b442d89818902 0x28fa42dc64b062a 0x50423c486d89d6 0x26fe10081f09333)))) (q (q (q (w 0x18024bac3a512e9 0x17fa53cc527067a 0x21ca53ec5990672 0xdec508847b029e) (w 0xdb4370872f143e 0x804357872509ba 0x281427985d305ea 0x26045198a7914fa)) (q (w 0x267418a4873862a 0x27d41d08676933b 0x267439a872f1466 0xc544398733097a) (w 0xac24cec73b0e4e 0x287e23c831f0806 0x142450f84731441 0x1cdc2ed87271422))) (q (q (w 0x269e4d3847a943f 0x175c39d85f5143d 0xc3c2874a1f8e6e 0x1cec4d38a1f0c02) (w 0x1cdc2ed87270bae 0x29f4502899d12b2 0x21cc25e831514f2 0x175c39d85db0e4e)) (q (w 0x1cec32589810e6e 0xc5439b885b0bae 0x1cd41ef8a7490e7 0x260618a844513ce) (w 0x2a324cec0e30989 0x2674357846512ea 0x260439984bd06e2 0x260622283150e5e))))))))) (q (q (q (q (q (q (q (q (w 0x269e4a585250e3d 0x260618a898114f6 0x120441c89e30959 0x1c9c43984451302) (w 0x182c2eb85db0e76 0x1cdc18a864b10b6 0xd9c1ca89328c97 0x21ce16385a290b7)) (q (w 0x149c4c0c3430c01 0x279e10385d293c7 0x287e28f84f70aba 0xa62519ca590e51) (w 0x14dc4314a59847a 0x12f428648638a76 0x2a1e269850c94eb 0x2a3627f81dd0b45))) (q (q (w 0x2a5e1a083431409 0x1cca4d8c9b10e65 0xe9439785b514da 0x20a4208836b0802) (w 0x1bf254cc3990dfa 0x12ec1c68a89086a 0x2a644d88a9b8fb2 0xe3c21d4a998c96)) (q (w 0xa543494a9d8dfa 0x2a7e1eb83e10ac2 0x1ccc550c4bb147d 0x2a762008a9c9547) (w 0x195e27886571151 0x1cbc2da873309d6 0x29544d848a9953a 0x101c2c049b18802)))) (q (q (q (w 0x1cbc2da8aa294ab 0xc5454c88a91362 0x20a44c948a98c96 0x1cbc2da87329363) (w 0xe6422e87d91533 0x13c454c4aa5871a 0x26c455285cb153a 0xc5432588a90b16)) (q (w 0x26c60d789469153 0x14bc54cc2950ac9 0x268e19489a2954b 0x1b2654b8a770d91) (w 0x2752509ca130bf9 0x270453d4a778922 0xef41b54a978802 0x100422e86fc954f))) (q (q (w 0x270a554c64b062a 0x19b41f883a514da 0xe644e1c6fd1052 0x1cbc32584451152) (w 0x28743574aab9552 0x10c41f886fd08ca 0x15fa218c445085a 0x10c250ec58f0552)) (q (w 0xc5454d873306e2 0x2aa4397864b1152 0x22a430b44319556 0x29ec54b8a769537) (w 0x2a5e1798a0494ef 0x28ce50282f31465 0x1ce61b683710e71 0x2a8e29d88631545))))) (q (q (q (q (w 0xd8c33384490cb5 0x1cac3988739079e 0x12a41b143cf8ace 0xd8e2b38739079e) (w 0x192c2188aa31535 0xf6c33243cf862a 0xdc44e58449088e 0x150c1ef86570e66)) (q (w 0x2a8c39d872b0e62 0xf6e54e872f09c2 0x1abc1118a970b9d 0xe9422685110ae6) (w 0x270c37e88291506 0x1cbc27b84f50cda 0x17942a644a9953a 0x12a439a83df07b6))) (q (q (w 0x17643938aa309c2 0x298c4da43db8e76 0x246c2c083a10a0a 0x10ec510880706da) (w 0x100422789b30dfa 0x19c053444f9446 0x12c40d089ae8953 0x1764393872907be)) (q (w 0x266a2a6c3cf0e76 0x195e2ad85630a46 0xd2c09681b10fc5 0x91414a831f0d26) (w 0x88c287855d0aea 0xbd43948a050a46 0xf5c256844d0d5e 0x172c2e9858f0cae)))) (q (q (q (w 0x113c397854d0e6a 0xf6c39d85d90e4e 0x192c4548431079e 0x2a8c1b1444f862a) (w 0x288c39784870906 0xf6c39d844f0902 0xc544548431079e 0x1b241aa43638c96)) (q (w 0x1ca450982dd0642 0x13842e7895907be 0x10c42c585cb10c6 0xf3e18a83630c96) (w 0x1b241edc52d0bf9 0x2a7c517444f9466 0x27522a6c51f0bfa 0x20e432bc36b0a56))) (q (q (w 0x1534258465b87fa 0x25641e78735089e 0x10c41b1858b0b9e 0x27521e7c3150c96) (w 0x173c1e784811462 0x10c41b1858b12b2 0x19ea18ac3150c96 0x82c27f43638976)) (q (w 0x10c6290836a879f 0x193a227c2430459 0x24e2144c2890c76 0xdaa2a6c3670b2e) (w 0x165c1b5463b882a 0x193e22688088c97 0x199e41c8a3b06d5 0x119a336ca4d08f5)))))) (q (q (q (q (q (w 0x1a4e28f89c7127a 0x7c218ac3150e59 0x35406846c98042 0xa04142863881ab) (w 0x1c9e1db89228dfb 0x11e2398c4951331 0x16342bd47338196 0x1ce6202843e8e6b)) (q (w 0x15ea39dc4eb1541 0x24f41b547e387fa 0x158a404c51f138e 0xda42334829840e) (w 0x147c532486386ca 0x16fe2c285be9153 0x266249ec3ff08f1 0x7fc26e4999880e))) (q (q (w 0x13641cc87e49337 0x26d62c1856e935f 0x174a44fc369113d 0x299a4e1c4f305ea) (w 0x4e40c649cb8fb6 0x284e2b38a94940b 0x1ca2510c5990b9d 0x1f1c2e547298c56)) (q (w 0x17ea517c5fb1447 0x17cc2e54a318b8e 0x28ee27a855b1467 0x156a18ac7290629) (w 0x156a394c36b0786 0x1332518c52b1462 0x12ec3f24a67896a 0x9406481c8952f)))) (q (q (q (w 0x26464c8847a9537 0x96a54ec1390e01 0x122c4a34a9f842a 0x2a8e178874e9543) (w 0x2a72554c4bb0a29 0xa1c1ab4a9d8276 0x2ab62ec873c9557 0x18da557c27b06ad)) (q (w 0xd52558c135026e 0x18c2559c2ed065e 0x244a55ac27304ee 0x9dc0e94913892e) (w 0x16bc5134ab784e6 0x340058700944f 0x12b41f086949573 0x181c22288810526))) (q (q (w 0x1d2c29f87250c2a 0x6bc4c74abb8a6e 0x2204149873f0d2a 0x181c2228a8f0d62) (w 0x14dc3a583650c2a 0x7f24c7c53f0e4a 0x184430384870906 0x1d1c3a085370a76)) (q (w 0x161455d8383088a 0x20643a8898f0e9e 0x1d341c985370e96 0xe3429d87490fb2) (w 0x13720fec7430732 0x99c28d498f84ca 0x1c55c42678042 0x181c22285be8a37))))) (q (q (q (q (w 0x13843a685bf8c22 0x2aee29d87429573 0x227a2dfc4e10b7d 0x158a55ec8091072) (w 0x2b062758abf931e 0x2af43a885bf157d 0x1d243928ac10e9e 0x1d343a1853b0a7e)) (q (w 0x10442bd45bf83fa 0x2aec3a44abd8836 0x98429f87249577 0x14842b088590e86) (w 0x12ec26f8abd06d6 0x9860fe85bf1576 0x16fe3a585370e85 0xd34372426184c2))) (q (q (w 0x1cfc3ee86e4957f 0x111429f8725069a 0x1cfa130c26107ae 0x9e438d4ac18fd2) (w 0x2b1625d8abc9587 0x17fa130c2610e85 0xafc0904ac78572 0x11ec06684749593)) (q (w 0x2b361a085fe9597 0xf5c1f48ac10d29 0x181c222852113e2 0x1d2c29d87490c2a) (w 0x2afa560c7430a6e 0x29ec3588745133a 0x18442228ac1151e 0x14fc392826106da)))) (q (q (q (w 0xf843f44ac18e86 0x1fa6149873f0d2a 0x185430384450ac6 0x14fc39285370e96) (w 0xf5c5424acf8e86 0x1c9455f8acf0e7e 0x2ae2542c7430a7e 0x1d3c29d874912c6)) (q (w 0x1d4454284111582 0xdac20c841b11be 0x1d0c29b874b03fa 0x1d2c290856083fb) (w 0x185430387e90a6e 0x14dc3a5853f0e4a 0x1fa4543855c950b 0x14841308a85076a))) (q (q (w 0x1d2c29f872503fa 0x1d0c29d87490a6e 0x7f622286070c2a 0x98619f813f02d9) (w 0x5ca3f4c62b0c2d 0x180205fc16f017e 0x7d2542c2450492 0x12ec50c4a87840a)) (q (w 0xe641b54a1994da 0x12ec5628a891573 0xaa42c7857c957f 0x2b3e12285609583) (w 0xc7a568c83908f1 0x2a442e54ad38bf2 0x24cc54689389523 0x2b5615e82b0951b))))))) (q (q (q (q (q (q (w 0x11022b5c56b0b95 0xfba56bc43b1536 0xb941aa4ad9876a 0x2b761938adb8c12) (w 0x73256fc2e505ad 0x104c5534ae1818e 0x15ea553c47f08f6 0xe02571c58111e2)) (q (w 0x249c2214ae5871a 0x2b9e2008580924f 0x10042bd82bd0b01 0x2ba4157858095d3) (w 0x184c56f4aeb8802 0x52c0a488fc95bf 0x24c449648fd91aa 0x2bb6143871a925b))) (q (q (w 0x2352577c1e305b5 0x8140f84af1869a 0x2b72579c4d909be 0x69c4a94af58346) (w 0x254e1ff836a834f 0x2bde21f89251259 0xea423f4af98806 0x1454227850c95f7)) (q (w 0x2bf60c488d4889f 0xdac57fc39909b9 0x144428a83c3097a 0x22dc4454b0188f6) (w 0x2c041d289cb14f6 0xfdc20088d5042a 0x11040d8827904b6 0x84011869b0886)))) (q (q (q (w 0x1e1c03886150112 0x22f4578872d093a 0x127c46a8afd1216 0xdd458084409117) (w 0x14541e184bd06d6 0x16402b847b0a22 0x1e1c1fb84030e1a 0x222c24f8afd093a)) (q (w 0x22fc40d86b680af 0x81444a88d105ca 0x12743c381f10402 0x22f424f8af10e5a) (w 0x22542008056912b 0x100c38680850d36 0x2354485888b15ee 0x2bf424e849f0f0e))) (q (q (w 0x1ab202bc8d50316 0xd620c5c6b901fe 0xfdc06e488b906e 0x3c2308373024a) (w 0xb7417282e70d5a 0x22540d588d8912b 0x1c04382867f03b2 0x110400e8128912b)) (q (w 0xb9c35b88bf08c2 0x6ac46c82dd05ca 0x225445e87570da2 0x52c09e834b093e) (w 0x235402b890b031a 0x23461b684d0912b 0xdaa44ac8951199 0x291c45d48d986ea))))) (q (q (q (q (w 0x242c3ab8adf0546 0x23f445e86b70696 0x233407d81010e1a 0x127c46a889501be) (w 0xca424a879e912b 0x6bc56e8adb0da6 0x21343a286b908f2 0x3fc07a80c91216)) (q (w 0x22540a4818d0696 0x15e24e88d500ae 0x18c2426c27d04b1 0x9ec42b46498c92) (w 0x23f60c28056912b 0x12fe1b084bf1145 0x2a9a451c1e5099d 0x282453a4a47901a))) (q (q (w 0x21a41e18893117e 0x20e4526836b1182 0x242c02b818f0c12 0xd2c24f87571176) (w 0xe3c220489391aa 0x271c3c948bf8732 0x29ec35b88b71342 0x22f430484411396)) (q (w 0xd2c24f87571216 0x11fc1fb889306ca 0x60c523891b08f6 0x2432460c8d500ae) (w 0xe344a082dd0ba6 0x22fc2b182711182 0x242c45e818f1126 0x11fc1fb847b1236)))) (q (q (q (w 0x235402b8183148e 0x1c32449c49f0f1a 0x296c1bd836b074e 0x78c0f2890909be) (w 0x1ada460caf11286 0x243417285cf08c2 0x160c46082d505ba 0x184c2b8856f096a)) (q (w 0x6cc36846138c1e 0x184a460c3270d6e 0x127c3ab878d0546 0x242c45e834b1126) (w 0x100445d83f707e2 0x235402b818315ee 0x225446083568c27 0x127c3ab827b031e))) (q (q (w 0x15c45e834b0c12 0x250c46a890b0c26 0x52457c405795e2 0x23f446a80570c13) (w 0x17dc439405791aa 0x10fc0118ae48c27 0xf0c28948738886 0x137a449c3a508f6)) (q (w 0x24b245dc0210046 0x22f6221843f06ea 0x2342460ca9f0a21 0x125423d48d183ca) (w 0x2408248d5827a 0x15c46641058006 0x2336209840880af 0x23f61b583fd15a1)))))) (q (q (q (q (q (w 0xd9c2468a1515a1 0x242e27584da9213 0xd5a456c0e51159 0x2204218490d84f2) (w 0x250627a855a925b 0xc5c28785270e25 0x173c4ac8813056e 0x145423685fe9287)) (q (w 0x15ec2be8317061a 0x2ae42e6430d8b16 0x250c18689a19026 0x162c2be857b019e) (w 0x144c18982ae861b 0x17ec2fe83b70572 0xcf42fe43138a4a 0x204c15b87130a4e))) (q (q (w 0xc32289c5cf12b2 0x33c1898513157a 0xc362c5857d0af6 0x76c10385630a65) (w 0x1f9c1cc85cd05ee 0x143c28a8a8f06d6 0xc344d083171582 0x2af42be857b019e)) (q (w 0x143c1dc85148627 0x1dc44af87b48a27 0xf8c3ef49438ebe 0x1e4a3efc5370c52) (w 0x1b9a4d0c69b15da 0x28263ab869712da 0x14dc50ac61b133d 0x291e3b48777106a)))) (q (q (q (w 0x7bc26f837b08d1 0xabc0ef81cb045a 0xdfa53ac0cf062e 0xc1148af3086a) (w 0x1a743458694953f 0x291c4d087df0d22 0x63c4a1882d1412 0x111414e8a750242)) (q (w 0x9c1b682bb1026 0x74055837b1066 0x11ec09688bb04c6 0xd340e581ef09be) (w 0xc5c15781df045a 0x148427f8a9f019e 0xf0c1df83b9078e 0xc5c15781dd06ca))) (q (q (w 0x2a0427080cf0a26 0x144c18b88130b9a 0x15ec067830d0626 0x1a42189cabd0afa) (w 0x1a6a18bc0790106 0x250e18b86ed00ea 0x5fa432c8650629 0x18a41ab49a18106)) (q (w 0x1fae31387ea9413 0x186c523c335155d 0x3c42dc842e94eb 0x1ba40cf86989503) (w 0x193e2dc864e953f 0x1d5c37681330da1 0x25e629b89789573 0x1d7c37a81330dad))))) (q (q (q (q (w 0x2b76291850e95b7 0x204c111851313a1 0x25642e782b70e26 0x15f42bd80cf0626) (w 0x1bcc4fa86ec93a3 0x2a7a56fc6ef0dea 0x2b960c780b10342 0x1e643d485b513d5)) (q (w 0x20b41ac827b0e96 0x2196572886505ba 0x1dbc3b489f50ed5 0xd2456f88650ee2) (w 0x33c409829d0696 0x21961d0857d0af6 0x219256fc6290f69 0x13c41ce83950802))) (q (q (w 0x143c127824913a2 0x88c56e830d0a2a 0x173c15b87131026 0x33c18985cb12b2) (w 0x1da2189c57d0af6 0x285c23d486584f6 0x1da404186e893a3 0x2bc631a864c95cb)) (q (w 0x2be600580070ce1 0x3400580070e09 0x1c005865495fb 0x107c2d04b01801a) (w 0x343844b038bfa 0x1c22582c0070016 0x12c2047c08f0122 0x25c41bf4b0787c2)))) (q (q (q (w 0x2c2e25d84de9613 0x2c363b783710ed5 0x29e2587c4bb09b5 0x2c0e19e85271606) (w 0x143a483c9070b41 0x2c4e10f8b118a4e 0x1e322cfc9070b3d 0x1dc2483c3e107ce)) (q (w 0x147c2ae4b158d8e 0x249e2028926962f 0x17f2487c90f0f1d 0xdc43a14b198b16) (w 0x2c7602c891a9637 0x40a58fc0e50989 0x2c02590c43f1366 0x87c56e4b238486))) (q (q (w 0x2c9e0a2847a964b 0x14e42a94b298752 0x2cb61b483ee9657 0x24da597c2070ab9) (w 0x21ea598c53d04f6 0x13e426d84d90716 0xa5414b8b009667 0x2cde01d8122966b)) (q (w 0x183e30786030965 0x237a59cc62b06b1 0x1802520c51f1482 0x13ac2ae4b3b9072) (w 0x2b3e2968ace967b 0x1ba40d8862b0961 0xfac348805707ae 0x2cfe29686010902)))))))) (q (q (q (q (q (q (q (w 0x14b459f824514c9 0x2b641de8a36967f 0x54a5a0cb3f07de 0x11d45688b4380ba) (w 0x115c37786ab1022 0x105437c84b30896 0x18ac333848d0bf6 0xfa402b836b0356)) (q (w 0xd0c36286e91682 0xf5c59f8b3b067a 0xce42fe4b3f8a5a 0x13d441c4b418b32) (w 0x2d1e53e8563168b 0x26c22aac5551445 0x26c43744a2380ae 0x111454789b18d56))) (q (q (w 0x12042cc80570b96 0xf0c2aa8b470aae 0x15562cc8a7d1682 0x25642e985f3165d) (w 0xbd44d84b4789ee 0x26c622280570902 0x156a5a4c62b0965 0x1f1c4d885cd0be6)) (q (w 0xd524d8c4f7168e 0x6ac5374b478c56 0x1804190833f0d8a 0x26c427b862b0a3e) (w 0x2d2e2d986e494df 0x15545808a6f0dd1 0x29be2cc85ca8aab 0x17fc52788d70d89)))) (q (q (q (w 0x1ba4355862b035e 0x166416e82bf05e6 0x147c2fe4b4d89ea 0x29bc5a685ce969f) (w 0x1b9c50f8b010b32 0x171c46f45558aaa 0x29be2aa84f51072 0x1ba424084451445)) (q (w 0x16642e682f30d56 0x288c4d88b009447 0x2d224d8ca6f0aaa 0xf5c22280570362) (w 0x206459a86910dd2 0x1ba431589d29447 0x14ac54786ab00ae 0xf5c2228a230aba))) (q (q (w 0x155653785551032 0x17324e9c5990bf5 0x15542cc85ff057e 0xdaa2aaca6f1362) (w 0x12ec18949b187d6 0xe641c687d89447 0xabc004844e94df 0x26a45808b4983d6)) (q (w 0x12ec2bd85810b1e 0x2d464e68b00969b 0x136a5a9c4f309b5 0x26a458084ef1692) (w 0x29b428a8a190486 0x22f41bf4b498976 0x8b40f5897116ab 0x2d5e02f84bb1602))))) (q (q (q (q (w 0x87c459838f16a9 0x32c0638b5703b6 0x12ec00280cf0556 0x15ec2ca82ae96af) (w 0xde41d2836b07fa 0x17c25d8b570caa 0xe944a8836a96af 0x201c18e83790976)) (q (w 0x195218ec05f16ae 0x1952202c37b080a 0x25a43fc8379080e 0x12ec02f831d0b02) (w 0x101c1d48654863b 0x2ac18b83d496af 0x2d661d088cb00a6 0x1b8c5ac87330ca9))) (q (q (w 0x211458081ff03d6 0xaf428f85270be6 0x2d5c2bd858113be 0xde41c889711066) (w 0xdb41b3838b06ea 0x12ec18e850f0dda 0x32c0638b548e67 0x2b742814b55800a)) (q (w 0xdec4c489cf03b6 0x16542c88b550caa 0x143c1d483fd0af6 0x144c399836b12d2) (w 0x2d2218ec4bb063a 0xfe4538857b0b2a 0x1cce25d836912d2 0x10143998a2d13bd)))) (q (q (q (w 0xc7453684bb06f6 0x16542c889888e67 0x28b61b483fd0af6 0x82c05589c90d21) (w 0x1bd442285030c42 0xdac54183c7077e 0x138445d801d145a 0x1be437689cf06fe)) (q (w 0x145453682430a2e 0x1cca4e4c4bb063a 0x14544e4891b00b6 0x2aa399c4bb063a) (w 0x97c12c894304e2 0xf8c2b186f49393 0x2ac348831707a6 0x14fc4e443178a7e))) (q (q (w 0x232c11480510dc6 0xc7428a82150dda 0x25c40f183910716 0x11f21c8c4bb0e66) (w 0x16044ef80cb0be6 0xe4432a84070af6 0x29b4399836706f2 0x2d4218ec4bb063a)) (q (w 0x2d5c53685150486 0x163c25d838d06f2 0x13cc5914391863a 0x1fe44e7851314da) (w 0x12ec202839106d6 0xe4618e858f0b1a 0x13cc26d80291699 0x12ec53682431602)))))) (q (q (q (q (q (w 0xdb43e14405863a 0x27c437a86ed08fb 0x10141d083b50772 0x163c2c6836b0a26) (w 0x25da1dcc4bb063a 0x22cc59286f5108a 0x2d442ec84bb03b6 0x201c37386e50b72)) (q (w 0xdd41bc86ef1066 0x16041dc838d09e2 0xc7425d858f0722 0x33c15743798df6) (w 0x12ec1bc83128723 0x12ec1864379863a 0x13c41a48a3e8773 0x26a4289836b071a))) (q (q (w 0x12ec2c6858f055e 0xee41bc80090006 0xc7425d8313063a 0x7fc1018316880b) (w 0x14458088870dc6 0x14637682430452 0xde40018b570a29 0x10142c0831d0772)) (q (w 0x15c02843178976 0x17c53688cb06da 0x89458084f309b6 0x163c1dc8379062e) (w 0x12ec18e84050afa 0xdac44089cc80a3 0x136c0ff80510a42 0x8945368b0109e6)))) (q (q (q (w 0x25a42c7831700be 0xee41bc84050afa 0xdaa028c4bb063a 0x286218bc52109da) (w 0x164c18b850306ca 0xc1148af2863b 0x19521bcc0510976 0x15f411680cf03de)) (q (w 0x10162c78ac10af6 0xaa432a81ef0459 0x1cce2bd857d019e 0x101439985950639) (w 0x81412185091602 0x1443ec84bb09be 0x1f54374431d86f2 0x18642c187d909c2))) (q (q (w 0x210c37286f90df6 0x77c20287330b26 0x12ec02884df06f2 0x1cce0f78b56880b) (w 0x1fe23eac00515e5 0x25a42d287f989e2 0xc7453683910afa 0x101458085df0446)) (q (w 0x1f6425d84df040a 0x1f54157439180a2 0x88c10f8a550fab 0x137c10284051602) (w 0x20ce02887d90976 0x1a42443cb3f0ac1 0x195445d80ab109a 0x20cc29c8395073a))))) (q (q (q (q (w 0x162c44386f50a06 0x15f42c083910df6 0x87c11186e30faa 0x1014580823d0482) (w 0x78c10a8379063a 0x1f6425d84df040a 0xbac16a431d80a2 0x2bcc01281270d56)) (q (w 0x1b9426f81e304a6 0xde439986e286f3 0xa7415b82bb1086 0xe742c9857b0afa) (w 0x1be428189af1602 0x8141dc851f0a4e 0x145402887d909be 0xde625d831d0a1e))) (q (q (w 0xe460ef8349055d 0x2ac348827d0a9d 0x1b8c29c8af31176 0xe742d2857d0722) (w 0x13842818367072a 0x1443ec84df040a 0x1bec37a861b0a2e 0x14cc127824903be)) (q (w 0xc7428783790a26 0x163418943798976 0x1443ec84f106d6 0xde425d831d0a26) (w 0x2c042ca87e286f3 0x8141bc8add062e 0x143c02887d909be 0x25a21bcc4bb063a)))) (q (q (q (w 0x2b7418b8b010556 0x1443ec84df040a 0xde425d831d0a1e 0xd9c2c68a968723) (w 0x186e278836a880b 0x2c04293840513be 0x81406782ab0af6 0x143c02887d909be)) (q (w 0xde425d831d0a26 0x149c2d243798722 0x164c29944059602 0xdac278840503be) (w 0xe441bc857d12d2 0x81418e850f0a26 0x12ec02887d909be 0x1b9c2ec86fa80a3))) (q (q (w 0x112c22686c0863b 0xe4622b86b886f3 0x1e72202c5170bd9 0x1e1a1c8c3790722) (w 0x214a360c6b7089a 0x23c2371c43b071e 0xfe421f857b018e 0x1bda399c969157a)) (q (w 0x1f56379805180a2 0x174c2e6841b1259 0x20ce0c889d68fc7 0x210e21d838f0ba5) (w 0x21360d081b10d21 0x1d0a478c5931599 0x1494300492d8106 0x1d2c1ef874292ef))))))) (q (q (q (q (q (q (w 0x14e029806e9353 0xdaa4d7c6271655 0xefc28849c98b36 0x4cc18349d7876a) (w 0xcae2ec832b145b 0x1b2a52ac0d70255 0x16745664a71892a 0x2c8e2ce836a952f)) (q (w 0x24a259fc4bb1165 0x1f1c59d85ff077e 0x6ac1ab49298726 0xbcc52a4b49864e) (w 0x61c0b44b4d951e 0x35c52a8123057e 0x3d407c870096a3 0x1a41a2860096ab))) (q (q (w 0xda42344b57878e 0x107c3094b5986ca 0x21364268a9e8c27 0x1c6a4dbc591136d) (w 0xfa4552471b8c3e 0x1c4e0068712953f 0xc52540c4a51501 0x18645594aa580ae)) (q (w 0x282e2528a0a8c33 0x12fa559c4a10fd1 0x189c4ee44bf838e 0x2c0e0ef8b0293bb) (w 0x210a598c6211661 0x1274370484388ba 0x2676226899c8dc3 0x2a82576c62915d9)))) (q (q (q (w 0x6cc5a84aa18356 0x283e3138a0e96a3 0x26125adc61f0bdd 0x129451a49858c46) (w 0x10b6251842c894b 0x2d5a51ac6230965 0x1894501406b80d6 0x15ae2d9856a96af)) (q (w 0x277224ec49d0c9d 0x127c3f5464f893e 0x277630f8ac28fd7 0x283a44ac6291129) (w 0x6bc4c24a0f893e 0x2b0e30f899e930b 0x1fd24d3c491134d 0xf140354b5d8c52))) (q (q (w 0x268e31589a280d7 0x15f25afc1970db9 0x29122d2c9690b4a 0x140a94a45803e) (w 0x12ec4dd4b618006 0x135c54349bb8fb2 0xdc421644d78052 0x1e4c1b887ae950f)) (q (w 0x2d960d286ce96c7 0x2d9e26d89710a05 0x2da63d784e30f75 0x143c286805f0459) (w 0x2db616385cc96d7 0x14ca5b7c4e30df1 0x3a5b8c50f0a26 0x2dce003800b001a))))) (q (q (q (q (w 0x1e7a584cb0909bd 0x221a5bac79b0b0a 0xe7402148878a5a 0x2de61e3806e96ef) (w 0xf6a5bdc5070ab9 0x10ea5bec52d0b3e 0x340e74b7f88da 0x7225c0c0070016)) (q (w 0x10542d14b83801a 0x1ed42c287b08b47 0x2a3620f8a8c970b 0x26ca2bdc4010af5) (w 0x4bc31b4b878802 0x122c3274b898262 0x2e360a3847a9717 0x17f24f6c3a913d9))) (q (q (w 0xe34491459f8b3e 0x174a5c7c43f0886 0x1bd25c8c3950726 0xeb432f4b9392f2) (w 0x2e5e28b854e972b 0x1425ccc3710dd9 0x17c48d4b9b8bae 0x4040c5405f80b6)) (q (w 0x25942ff418b884a 0x11ec096830a92cb 0x3400381ca973b 0x2c003870c973f) (w 0x7943a14ba1801a 0x13ac4594ba38f16 0x2e9e2c585cc974b 0x1e3a446c5db1119)))) (q (q (q (w 0x16dc3d54ba980f2 0x3c407086b89757 0x7942db84ce975b 0xa8c2d982d6899f) (w 0x2ec63118616975f 0x2ece0d481a50d19 0x1d125dac5b311b9 0x38e5d686b101c6)) (q (w 0x2c00680070cdd 0x2be60068af8975b 0x2ede3a781e50f59 0x2bda5dcc0570c2d) (w 0xe643de4bbb8802 0xe4c3de438f871e 0x129c1ea4bbd8716 0xdc404183d4977f))) (q (q (w 0x3c416c4bc18a7a 0x2f161118b109787 0x133633a81e70999 0x2f1e172819906a9) (w 0x86a150c2a105b5 0x2f2618283070096 0x2f2e07b80fd0395 0x2f36416859910c1)) (q (w 0x2f3e29f808304b9 0x17fa5e8c07502fd 0x1e7c3698bd3892a 0x16cc2dc879a97ab) (w 0x245c3df877097af 0x12dc56f83528f7f 0x2b7e103829a922f 0x2b405482090535)))))) (q (q (q (q (q (w 0xbcc17a8ba097b3 0xdc429d83d297b7 0x2f7e03a86ee97bb 0x27fa5f0c4830cbd) (w 0x11c10e49ff865e 0x121c241866097c7 0x2f9e1d4851497cb 0x2f8e12c8be304b9)) (q (w 0x2f824c5c4531315 0x85c12c4be1890e 0x2f240e881c0842f 0x23cc15188dd002e) (w 0xba417086388383 0xb864b8836a83a3 0x226a174c32106a5 0x1e7c2ec879b16ea))) (q (q (w 0x2f261ef878696eb 0x1e5a5f4c2dd16b9 0x2fae2db8bd70976 0x14725f6c40711f1) (w 0x266436943b38766 0x2c2228ec4810916 0xe843424bef9176 0x2fce0ff88b297e3)) (q (w 0x1c6a5fac1370c59 0x14d450a4bf784e2 0x2fe627585cc942b 0x1e625fdc271119d) (w 0x1e5c0ee887d142a 0x13fc3f88560942b 0x17342e784450732 0x187c25081a1142a)))) (q (q (q (w 0x1e6a3f8c1dd0ed6 0x98c3f848ab9156 0x141c3b5881705ba 0x1d142be8beb0976) (w 0x1e645e484b28fe3 0x17342e784f7088a 0x194c40b82dd106e 0x128410f861f0fe2)) (q (w 0x259a3f8c76b0342 0xca450ac79d106e 0x2d4a5e4c76b0342 0x2ff625d8b5383d6) (w 0x2ffe194861f06a9 0x16dc2ec88751565 0x163c3298bfd0f2e 0x1dac3a287f11792))) (q (q (w 0x17643a288ab043e 0x1fc610a876b0652 0x22ae3a28bc70d71 0x2d6a3f8c7f10ddd) (w 0x1fc43ac4c018902 0x300e41b85888fe3 0x2ee25e4cbc90ddd 0x301e30f8c058bb2)) (q (w 0x225c1894c0990ea 0x302442c84bb0a2e 0xca430f85d91792 0x160c20248978ed6) (w 0x200c5f583130a1e 0x187c2ec8745112e 0x19d2202c76b0652 0x2dd400b81e11562))))) (q (q (q (w 0x1dec34088f3060e 0xca42ec85df0e1e 0x20dc3cd82a317ae 0x225e3a2876b0f3a) (w 0x18d4323864d0381 0xc1c00b80e70096 0xa8c16a88f3060a 0xca42ec870f0ef6)) (q (w 0x21d42638bd70f36 0x7061d28510802f 0x174c54786478a42 0x14dc3c34b7589d6) (w 0xb9435c8b750f32 0x131c44b801705ba 0x5e3a2876b10ea 0x2f5c377876b180e))) (w 0x1fc412984050e8a 0x4058eb2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1116972981198831736),(9,67959012582317134502898406325194252306),(10,6612337908430164117279736798462024),(11,4908873013804477904939900547219487),(30,954875282531164297),(40,127004197142558),(41,918845935957803149),(43,95),(47,133605092581515),(53,9334975841487306236045),(71,788217355763310656),(92,836883134074876732947563184198),(95,8117414157133615882380),(106,64383048328715367900954771),(113,117657944973335),(130,117657945956491),(197,7932816107608877383704),(211,4722659249284238778385),(224,15839371434),(228,91819019944070),(229,94018043199622),(230,98416089710726),(231,124804368777350),(232,123617129618052973334986786),(233,14905419600110310195234),(234,92918531571846),(235,95117554827398),(236,99515601338502),(240,23757373539),(243,23757471843),(248,95668787273862),(249,126455515512999),(250,126455112851590),(254,14563532854),(267,4058549434985549766694),(269,1342097980676988938),(270,1342104577746755594),(278,837765199746654346),(304,76472675500278829288685715),(307,11879637135),(324,2271877479334687806636249575604240),(335,16616688732438838669006218255830958086),(336,4353697344012589121555),(338,11289920815357093109778),(343,102266662445202),(344,133052988022930),(346,37178785752499914044407826),(368,1040455772965273766),(372,851250702679736368),(390,139104933011682),(393,136905574211810),(394,11677712430),(395,1085497817962438868),(398,1135009371282956318),(405,562982392370028573),(433,1121529913381937353),(441,972895731106177177),(444,136349643120727),(455,133606300901577),(456,136353804386393),(465,181424519471114),(469,1139544311555645621),(473,307042076661126502511570075692),(476,139104933011687),(477,62871706699349633019265160),(487,1080992019110232241),(493,1139544862318100653),(505,1094492920508293259),(506,1522279351851835410),(514,64684394339915032343584854),(534,4353827965996922167366),(536,132507057684680),(539,73752592532275843088703636),(551,1017924578943811722),(574,109408990912586),(590,47834259185689),(594,391830761847857166),(596,53199119357155448965939336),(603,562985691509096496),(604,30238650343438),(606,16242229475),(607,29922832695026112912244742),(610,531473140380385302),(614,123314787545764408914141222),(615,4058752127206894788655),(619,15637995687),(628,13282160193960348811304),(640,9150670557827942711496),(649,15168282794),(652,118761684885527),(653,98967590600758),(654,8966081470965593382998),(672,14905473675745324285998),(678,9335174029561080512725),(682,9335174030106943537182),(693,616564265231199967617458257975),(701,134156727894231),(708,576496490458316831),(719,9335169527061367193780),(721,1135041812513841332),(722,9298276039463032750258),(735,16107036726),(750,1819522427433926714),(772,118208171524243),(775,67625871343648),(777,134706416558269),(780,563016478237302816),(781,1121524415823773900),(790,14351864145614343323654),(791,66528238559257),(792,14315123789751604543522),(793,8855405545307201470523),(794,14942159955973048975366),(795,15089733908562725388294),(796,15089887040847405711394),(797,134704336044232),(798,247603725590029681966163705866),(799,14794739135668052885538),(800,63475173277808086433841299),(801,1783493630414962746),(802,120956615057555),(803,16174915754),(804,11031603344631304355874),(805,1139547611365736648),(807,62128581632032),(808,3186995),(809,963869287847886934),(810,711649014735487006),(811,76473745663681218024734920),(812,1801508028924444730),(813,9335174031211086110920),(814,3318099),(815,14942313105852063088706),(816,15052993570294320398402),(818,18278913415761076199168018648052318274),(819,1139547610761756872),(821,3187027),(822,111064097464474),(823,1035908187906162790),(824,1089951383434608754),(827,1089992070465749194),(829,1121523315976626377),(830,1080944184179867760),(831,702641815480746012),(832,544971292731129894),(833,391843406298734618),(834,62127709175822),(835,508942495175229478),(836,43432789884945),(837,396364600662482975),(841,1139547061341593814),(854,684627416971264024),(864,117657945448526),(867,544997684231471129),(868,95668787273871),(880,47833453879321),(881,1049465171511795922),(894,123616834470152191827386402),(896,80273610948662),(898,837749804301860922),(900,80273610948672),(902,80273610948686),(904,14315123807345938333762),(905,98968060395688),(907,1085489020191482032),(909,562985691509030944),(911,1139540462862295195),(913,1135006073687965820),(915,121510599155912),(916,8892375600151817486536),(920,139102315061395),(921,1094498968695120058),(922,1121529913046376658),(924,1094493471136465043),(925,9187573055923462799534),(990,133605160050886),(991,1080959577744613423),(992,495439944778072134),(993,62127709175878),(994,15435964527),(995,14832836817),(996,9298240001318688735419),(997,131956831797359),(998,4058499894839557218321),(999,4722659247634904252433),(1000,35667370426252419142180911),(1001,1117024659184681049),(1002,86869069840414),(1003,1117012018828288152),(1004,133606233923782),(1005,119311441690777),(1006,48383880863775),(1007,508963937799643153),(1008,4722915986902954598494),(1009,9187564046525251649712),(1010,9150666051479267770566),(1011,119311240405195),(1012,549504033107984449),(1013,62128313196576),(1014,4058747597217511890986),(1015,307042076661049923723839471650),(1017,9335147008512400974026),(1018,4722875425365424463904),(1019,8855139778499468304443),(1020,1121524415823773899),(1021,1040450275608043655),(1022,126458199482487),(1023,136354878636151),(1024,851282595832750218),(1025,16644751479),(1026,16644882551),(1027,1094477525801844870),(1028,139104395927756),(1029,4169459592354651783206),(1030,118211527385238),(1031,3468235601431167705102),(1032,118211795427475),(1033,102266997989522),(1034,4722929468561154310176),(1035,562985691509096479),(1036,139104396050640),(1037,1121523864993988761),(1038,1139547611231568050),(1039,139104396001482),(1040,851266649557827642),(1041,1121530463808848073),(1042,963850593868234838),(1043,10604257310),(1044,1085495067505270953),(1045,12483305530),(1046,2064513),(1047,86322065752122),(1048,1134987379708313724),(1049,3468235600881277681689),(1050,14362271808),(1051,136353803845689),(1052,16980353224),(1053,136353803870262),(1054,1121530462063755417),(1055,1085494518957547718),(1056,1117010367815278650),(1057,1121514518809747640),(1058,131951999442974),(1059,16107036736),(1060,1139547611231617208),(1061,10670833722),(1062,10604380193),(1063,136355683164224),(1064,16643973184),(1065,1035946675981140168),(1066,1139547611231699122),(1067,4722659247085215547417),(1068,133606502359210),(1069,9298280542512233455817),(1070,1139547611231748312),(1071,9187528005075795230806),(1072,2031745),(1073,136354006221005),(1074,62127641862191),(1075,126454441304094),(1076,1134992872366907451),(1077,8929061886975671803965),(1078,9187564043226314375342),(1079,7449608239),(1080,11677851712),(1081,1035946125889290383),(1082,126458199400534),(1083,7563885732483294199948),(1084,508958440845213713),(1085,132505111175335),(1086,9150670557827942449320),(1087,8486340030308973068315),(1088,132505715417264),(1089,1139543211306008777),(1090,13557538989),(1091,9335137965575863779358),(1092,562985691307573277),(1093,74961296599078592185761824),(1094,517946946456313882),(1095,16644513965),(1096,833263249520951440),(1097,124258572648602),(1098,4169256924873861890073),(1100,118211661627592),(1101,36876591452328370553446455),(1102,65289669010057027776749704),(1103,9335169527061703000269),(1104,770176012574310414),(1105,35667370430758767548620847),(1106,9298275992726473170974),(1107,4353683833213707083801),(1108,139104395796656),(1109,64683139736089104216457247),(1110,4464643538426188316697),(1111,74961296599078592185860128),(1112,1135028616293875868),(1113,1044962122310992040),(1114,797207507151290400),(1115,1116976274834137143),(1116,1139543212379734217),(1117,127008760782983),(1118,1040449725516693654),(1119,128107534688406),(1120,8707772990391998341134),(1121,120960373448863),(1122,4353895502947090292758),(1123,15167873163),(1124,1085497266260017296),(1125,15167774859),(1126,1089992620221554834),(1127,4722911454162376327200),(1128,60148413452881787332517935),(1129,139104396001450),(1130,139101778206877),(1131,4722659249284775673885),(1132,1040449725651321031),(1133,38689795687284129957158959),(1134,4353949547791953354790),(1135,139104597450972),(1136,711635265403674654),(1137,36876591447815424003498039),(1138,8744333213820420489264),(1139,139102315430088),(1140,118211057508499),(1141,4058747597217511890958),(1142,4353683833214512390169),(1143,4464643520833666670617),(1144,1139544311152943261),(1145,4353949547791953354774),(1146,680108418677530662),(1147,139102986403957),(1148,120960373448851),(1149,139104060407989),(1150,1139544310079357082),(1151,1103514963975757970),(1152,62870599741574576577020040),(1153,1085497268072218825),(1154,851250702679670816),(1155,16106790929),(1156,139102516641946),(1157,1121528813870399654),(1158,4722659249833927507985),(1159,1135040155125456974),(1160,8596759265629327523896),(1161,1139547609218121885),(1162,1080959577744744497),(1163,76171181365643983679062064),(1164,1116927895785627673),(1165,133605092835482),(1166,702630265642000443),(1167,38690090871222506590363704),(1168,1040450275608092807),(1169,121510599164104),(1170,118211594494102),(1171,8966153565944704819334),(1172,139102785249468),(1173,851282596235452572),(1174,29689968320527),(1175,119311240364231),(1176,14094540954),(1177,9298280542513307254996),(1178,4058639506978097152017),(1179,38690090848701209583083568),(1180,9187577558973267247304),(1181,128107333427404),(1182,120960574505107),(1183,770182610516664370),(1184,1121528814205796553),(1185,86871082655759),(1186,119311374540934),(1187,423388948413816864),(1188,133605160050838),(1189,16980222106),(1190,968386083359498375),(1191,133605831188693),(1192,133605831123098),(1193,116012168577171),(1194,553978492321464352),(1195,553993337540182041),(1196,136905573990569),(1197,553960348433203222),(1198,47830836396057),(1199,562985691509047322),(1200,127007620407462),(1201,134156727935186),(1202,139104597278893),(1203,544971293066723360),(1204,133605831123122),(1205,1121528813870252208),(1206,355801964828901393),(1207,3468253615829677219862),(1208,127008761258150),(1209,4722915986901679333423),(1210,16980394189),(1211,139102986543292),(1212,62129655578703),(1213,1040450275608019079),(1214,4058707078016749674510),(1215,4058707078016749789201),(1216,1139540462862180509),(1217,3468343687822224572433),(1218,66524816048153),(1219,423370802646458390),(1220,623993417178057513059625566343),(1221,4722911470106905747488),(1222,616567892008640794358029500486),(1223,1044962120431968431),(1224,7453178230496327041056),(1225,1139547611231781064),(1226,833236304170287136),(1227,4722929484506018873373),(1228,133605428011155),(1229,1044962120431968425),(1230,531472589483401241),(1231,4722929497701635309627),(1232,3468343696068628963350),(1233,5050916748228279681007576045543456),(1234,9187577559523492823249),(1235,16980222139),(1236,16106790966),(1237,8375353294700285845574),(1238,1121530463808970968),(1239,508963937866612783),(1240,1085484072456257681),(1241,118761685926023),(1242,9039454100151123722290),(1243,139104530301141),(1244,4353900032388126859334),(1245,1094502268303753416),(1246,4722875450107926011952),(1247,101716503879814),(1248,15906521293),(1249,1121523315305160857),(1250,531473140380483654),(1251,139104395927753),(1252,1121531011081502901),(1253,968386083359547545),(1254,1121523315976634537),(1255,1044962122311319752),(1256,1135039062660956314),(1257,1139547610761887925),(1258,1139547611231781084),(1259,14027432106),(1260,139102315454664),(1261,14765670605),(1262,4611978784841914384401),(1263,9298276039463033012434),(1264,534854176828936409132123234440),(1265,139102986281117),(1266,977351494192562208),(1267,1121523865061040297),(1268,1121530461929537689),(1269,4353823445353052389407),(1270,14094393483),(1271,9187514494833447813320),(1272,1121528814205984976),(1273,35667370430758769427931215),(1274,508963388580814922),(1275,73752592536779443454320793),(1276,576509136184401952),(1277,17594266632214),(1278,4722915982503632887863),(1279,123617277192009961460531234),(1280,9187573055923462799573),(1281,72846488431803294284185632),(1282,5903674262249538740366),(1283,14765211787),(1284,508942496047693856),(1285,391843406298734606),(1286,76473265944686529046052896),(1287,67078129066063),(1288,14765482123),(1289,9298280541962477576307),(1290,9150548878163557449760),(1291,1135039062661112010),(1292,9298253519815964197066),(1293,118761685827607),(1294,1121529911972421813),(1295,1139547611097399465),(1296,1139547609419415733),(1297,136905574211815),(1298,1139544862318362829),(1299,4722884457306845331515),(1300,76171514204273961841918163),(1301,4612230989720387518496),(1302,4501275802401721540637),(1303,9335174031760506552529),(1304,76473745654662473696542925),(1305,9335174027911947329752),(1306,544987237864570912),(1307,139102986518701),(1308,14765670427),(1309,76473745654663023385247945),(1310,698105774689484831),(1311,9187523510829668040878),(1312,139104395952309),(1313,9335169527061367455956),(1314,118211594018951),(1315,38690238422629056153649181),(1316,1121528814004502732),(1317,423388948413816861),(1318,14832697501),(1319,139103053611165),(1320,1139540462862213293),(1321,132506722082961),(1322,65288783476248604570755208),(1323,9335169527061367455961),(1324,797232803033186448),(1325,1085494518957662409),(1326,8375371313497647243314),(1327,1040450275608436886),(1328,1094507216106086601),(1329,132506990485703),(1330,132506990485680),(1331,8375353294700285845542),(1332,74054676273597726984421512),(1333,9298276039463368556754),(1334,133606502359242),(1335,133606166700233),(1336,139103052415004),(1337,1044962121573015718),(1338,4612194960922563051549),(1339,1139547611231625431),(1340,139102986395821),(1341,136903762043084),(1342,1139547609687875765),(1343,8338851670303486361755),(1344,396364601467789343),(1345,16175087821),(1346,139102986313901),(1347,4353895520541424107599),(1348,1044962122311344342),(1349,968389381894381703),(1350,5111783788315420822729688700616904),(1351,136903761952921),(1352,9298280542513307295960),(1353,76171514204273961841959128),(1354,9298280542513911234761),(1355,1139531666299461789),(1356,8892393620597372199057),(1357,116009685147786),(1358,716158662817660982),(1359,1085495067303846033),(1360,563001636373930013),(1361,1116928445541433369),(1362,1425454),(1363,114912522731674),(1364,133606166577322),(1365,4722875425365692776465),(1366,102262970998838),(1367,4722875425365692899360),(1368,123615100291544634567647238),(1369,549504033107746847),(1370,117269494144196338226946082),(1371,122105197422654854925770786),(1372,837756402579128347),(1373,15435948086),(1374,133605831155925),(1375,1094501717608415436),(1376,1121529913046163637),(1377,4612217503662865915963),(1378,133606166700245),(1379,1139544860908757171),(1380,57128423418805974448898184),(1381,14765605011),(1382,1139544860908757149),(1383,1139543210836074669),(1384,139102315413658),(1385,76473302842714567560478874),(1386,134706416214162),(1387,972895730300936330),(1388,114912589840528),(1389,8855274911783164182555),(1390,132506319167658),(1391,1080965627274182828),(1392,98416425255046),(1393,1094498968359354514),(1394,86865713946639),(1395,133605831139506),(1396,133605831139509),(1397,1094498968694898834),(1398,4612194960923368357905),(1399,752166012648308758),(1400,11031450212346624032774),(1401,1040455772025503878),(1402,3505174140419878133785),(1403,118211594109078),(1404,1089970077414260850),(1405,14094123147),(1406,837768498281513018),(1407,1040450824424702118),(1408,810742502202261534),(1409,1139547061408456877),(1410,98967590600768),(1411,4722789871817454780433),(1412,1040455773099180166),(1413,133606166544550),(1414,1035945567341568064),(1415,133606233923750),(1416,139103388934314),(1417,139103388950701),(1418,8854982147564640862233),(1419,139104396050608),(1420,1139547611231781052),(1421,56630687883318),(1422,1094492917286953099),(1423,4353827965996116664345),(1424,7969961829221736317074),(1425,1139545409590984885),(1426,132506319184045),(1427,120959836332171),(1428,14765236363),(1429,4722875446807511826479),(1430,117112015749264),(1431,1085497268139139241),(1432,4464621031976145002543),(1433,1085494518957547689),(1434,8892141388778314014750),(1435,65289410570967669760229521),(1436,35737886392352),(1437,139104060244156),(1438,1121528814205984944),(1439,1094502268303425704),(1440,1139547610761617589),(1441,7490215850328657715346),(1442,1139547611097538781),(1443,35738154893344),(1444,576496490391142429),(1445,86869405491230),(1446,75263159357832243644145800),(1447,139104597450940),(1448,65288672696703320975310984),(1449,1121523315976298665),(1450,716156463526002742),(1451,72846488431799445993488416),(1452,119311374590104),(1453,4612235521359776063548),(1454,508942495779250208),(1455,1134992876326101023),(1456,837756402579759239),(1457,1135033558256771143),(1458,85766202204185),(1459,9150666051479267508390),(1460,9298276032309361516649),(1461,1062973769357050028),(1462,1121523863249158325),(1463,9150296691430516383774),(1464,1135039062660710570),(1465,1116991675178483832),(1467,1049431082355728518),(1468,1067447680156934282),(1469,1085495068780265643),(1470,76473708765689468830515373),(1471,995414279334748358),(1472,124806650757288),(1473,6641602578041531351174),(1474,9298249016208954138736),(1475,133605160050823),(1476,123615100178952994481725446),(1477,563012081130143773),(1478,120959836577949),(1479,995413729243398294),(1480,136903225057464),(1481,8855148783502317183006),(1482,122407429003676895716900930),(1483,8744333213820420685872),(1484,711625371812421662),(1485,1040418383730794526),(1486,8117477186631100678186),(1487,810742502403670154),(1488,98967590600782),(1489,126449072070695),(1490,9187564043226314031272),(1491,1139547611231748280),(1492,1089933785140699151),(1493,1089997561647743031),(1494,1035926881885814886),(1495,517946396499173398),(1496,549505682912428126),(1497,83572547657757),(1498,517946396499173414),(1499,1117019159478525991),(1500,70376932425838),(1501,133605092442262),(1502,133605092892873),(1503,4058639521273291726862),(1504,31133308234819161901359135),(1505,4353823445353052291103),(1506,139103389049005),(1507,4722659249834464370713),(1509,968367938397724810),(1510,16443154561),(1511,355810761995763743),(1512,3468199572634148716561),(1513,139104597016733),(1514,9002974981652933689372),(1515,133055269232695),(1516,594274089419844137426158207116),(1517,1121498023584800846),(1518,3800452665383265624078),(1519,7895918079570966880271),(1520,14942425704639981224002),(1521,90069032106221259437998118),(1522,15053106169082238533698),(1523,15167996043),(1524,833228057832972320),(1525,1022434771143934007),(1526,133605428256915),(1527,1040455773099180175),(1528,111608014168078),(1529,8560329705971848167591),(1530,963137300016918435382201303046),(1531,797205857883873312),(1532,1121530463808970936),(1533,6530723929370300702752),(1534,1121529913381609641),(1535,562985691509096480),(1536,8154023897611037581372),(1537,74961296599078592185860127),(1538,576529479699906619),(1539,563014831989858363)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10123f8c2e717fd 0x16dc4cf4405869a 0x28b436948978f2e 0x9c40d08356933f) (w 0x1d643b583290c3e 0xe2c2b14b758dde 0x25441b584ed0fb2 0x257c25d812d1506)) (q (w 0x1e1c43a85370f32 0x2f263ac876b053a 0x41a604c1e30d01 0xadc0928a550032) (w 0x2f22155c2ab0576 0x5a5bac40516ea 0x17641298b75127e 0x1dac1948405053a))) (q (q (w 0x18b200bc6ef0eb2 0x1cc0bf493f81da 0xb7c318862d01da 0x1c6c2c4828304fe) (w 0x4d409b83290c3e 0x6e402b869d12be 0x1d1438787950ef6 0x63c3ac8405053a)) (q (w 0x2dd610a826e80e7 0x2f26194861f1155 0x17645e48073133d 0x1dac1948405053a) (w 0x1d62039c7590dde 0xb441aa4bf797ee 0x1284561876a85a3 0xabc54782aa9817)))) (q (q (q (w 0x2cf42b1851d077e 0x12843ac84eb1346 0x2bb43ac451d8dde 0x48c01d8a4c95db) (w 0xabc06380c11332 0xb1415740c18556 0x1a44cc816f02d6 0x3042328a8f149a)) (q (w 0x10144018aed0d3a 0x1d64096895e8183 0x1e62155c405053a 0x1e5c15580c10a3a) (w 0x1d1460588030b6e 0x1d640398bf7080a 0x267c3b586ef002e 0xca4202829d0bb2))) (q (q (w 0x6843ac86ef0ed6 0x1d645e486ef0ed6 0x301a039c6ef0ed6 0x1d1400b807317ae) (w 0x5e1a687590ed6 0x1ce1a083430ca5 0x22ba060c4ef162d 0x41a155c76b0c52)) (q (w 0x12ec4b8440581a6 0xdac48f879703d6 0x1894467451d8a4a 0x155c5d3879d123f) (w 0x257e2c982710bf6 0xd5a4cfca090f31 0x162c6014a098c56 0x2f26532883895db))))) (q (q (q (q (w 0x1dac3158aed0bfd 0x2fde2c588ae95db 0x147c46f83bd0ac1 0x20dc2c585cf151e) (w 0x1e72601c35505ba 0x1d142c1858b0c5e 0x2bd44194c0b8d72 0x14d458b87989067)) (q (w 0x2bd60f582050f2e 0x5f4184807116e9 0xdaa30ac6150c1a 0xc845a34b7592ee) (w 0x14945474c0d8ed6 0x20dc2c585cf13aa 0x303624a8c0d05ba 0x278c3cc851d0ca5))) (q (q (w 0x200c41b86250a3e 0x162c2c885930f3a 0x1dac2ff86010b06 0x5c3cf8c0d092a) (w 0x303631483588a3b 0xc84605cc0b0bfd 0x1d1435c862b178e 0x125400b86ef0f3e)) (q (w 0x5c3cf876b0a3a 0xafc4af899e8a3b 0x1b4c1938745068a 0x2a14138876b0eb2) (w 0x267e2c58a1492bf 0x5c3cf895f0bfe 0x1d6428e86d3064e 0x18ac601495f8ed6)))) (q (q (q (w 0x25e43c34c038ed6 0x1e641558ba709c2 0x9341a282bf1806 0xc9c57685fb0a2e) (w 0x5c3cf86d30ed6 0xc9c3158bf70eb2 0x5c3cf86d30ed6 0x1bbc28e895f0eb2)) (q (w 0x257e3158b488557 0xb7441b84650b9d 0xc9c315883906aa 0x1e7c155899f0ed6) (w 0x14743698327002e 0x20ca155c76b0eb2 0x1bbc36986b90266 0x1d6428e82ab0ed6))) (q (q (w 0x28243b542ab8e8a 0x278c329451d84e2 0x13243cb84db0416 0x5f2264c4b503c6) (w 0x12fc09b830b008e 0x132416d80e701da 0xa8c2ed8bd70ada 0x17fc2c185990f36)) (q (w 0x1d141ac883705c6 0xc9419082710f3e 0x1dac31580570646 0x1e6c2ed8bd71566) (w 0x185a023c76b0e8a 0xc2e3cd85db17ae 0x11e28e80470ddd 0x19cc0f084c710e9)))))) (q (q (q (q (q (w 0x5fc2b880ed0c6a 0x9bc23c807107e2 0x4b409a8137042a 0x1c3c3bd8615060a) (w 0x1e6c15185db17ae 0x1d142ff807315ea 0x4b41f8847880e7 0x160c2ed83070ade)) (q (w 0x2f5c00b879f00e6 0x1d643a2879b0546 0xd642a485c080e7 0x181c3b5879d106e) (w 0x12fc28f8798897f 0x160c300874517ae 0x270a25fc3210bfe 0x14d43cb8977151e))) (q (q (w 0x1664329851f0f32 0x17fc30089e3097e 0x5c3cf80730642 0xbd427b85d480e7) (w 0x1cc315830a897f 0x1d143ac8057008e 0xaac377876b002e 0x1ce2ed8306808f)) (q (w 0x1b4c185c3271459 0x176c377876b008e 0x1d14155879b0546 0x22bc3b540478eb2) (w 0xa8c155879a8993 0xb5a155c7450eb2 0x38c17288ab0c0a 0x147635c87450dde)))) (q (q (q (w 0x15263cd8bd711e5 0x14741908c0b0f3d 0x5c15580470ed6 0x181e0f7826e8a3b) (w 0x38c172851d0a91 0x1d143ac80470d72 0x12ba023c6ef0ed6 0x1526222851d80ae)) (q (w 0x1856240858b0b9e 0x20dc30a80730f35 0x4cc3b5835505ba 0x1dac24a86d30c56) (w 0x125436940738dde 0x11c3b58073064e 0x5c3cf87590556 0xd343b586ef0342))) (q (q (w 0x11e2c188de802f 0x17fa039c41b0bfd 0x176c3cd42ab8b16 0x20ce13d871a8c2b) (w 0xb4e12c82d30609 0x21d6194861f1329 0x1e6442f87e31679 0x5c1a747e38f2e)) (q (w 0x23ce29f87869157 0x200c30b899f8e5e 0x1dac30f85d9002e 0x28b602b879f0eb2) (w 0x1e7a44bc61f112d 0x17642f74ac39586 0x174a2f7c3290c3e 0xe94547836b09e2))))) (q (q (q (q (w 0x17bc240813d08f6 0x6bc16e86d30d72 0x225c38d84b70356 0x217c2e48a3e896f) (w 0x12dc138827b0fc6 0x2fac18985830b1a 0x2b0c5eb8897098e 0x1d14397879f133e)) (q (w 0xca42ec82d2896f 0x15c25b8a2c85a7 0x22ac3b580170eb2 0x22041e1836a896f) (w 0x160c44d45ef8ac2 0x95430888dc8c3f 0x1f8e00b899e84ab 0x2fd244bc0830f0d))) (q (q (w 0x39c49f48ab826a 0x1626315858891bb 0x1fa629e85b70fd1 0x4f4532894b11f9) (w 0x6ac3cc86d30a3e 0xd4c1aa827104f6 0x176c3cd893f8c56 0x20dc2c486ef0fd2)) (q (w 0x16263a2876b00ae 0x16dc3f4c62b1771 0x264a4cfc7450a7a 0x1e6428f8b1709ea) (w 0x264a516c27104f6 0x1ae42328a8f0a4a 0xd4c16e82e51092 0x267c2ed879b145a)))) (q (q (q (w 0x1cbc3a287590b12 0x1dac31584b7002e 0x16263f1861686a7 0x1bba4cfc62b00ae) (w 0x18ac1aa893f0342 0x200c4cf85db0f36 0x1cbc25b876b106e 0xc3249fc759002e)) (q (w 0x1f8c30b874517d6 0x1f8e25b80570c56 0x267e5eb88f30c2d 0x5c39787450fc6) (w 0x1e6a3f1c62b00ae 0x24fc3f185db0772 0x12dc3ac83530f2e 0x18ac2c443538ed6))) (q (q (w 0x162602b876b1006 0x1e5c25d8c0912e1 0x14943cc836b1662 0x18042c885170a3e) (w 0xbf43cd84950bfe 0x1d143ce85890bb6 0xc8425b80170e5e 0x1d641a983270da6)) (q (w 0x125415545898ed6 0xc843158057133e 0x1e6a3f1c3270da6 0x1f8c2ed8bd50b16) (w 0xd4c19083270b12 0x1cbc3a287590ed6 0x5e25b85df002e 0x15b21a9c9611205))))))) (q (q (q (q (q (q (w 0x19cc0e981e10b0e 0x7460e884cc896f 0x1582266c8970e5d 0x164417045878a3e) (w 0x38c37742e18976 0x17be20c85ee8b13 0x2c223f1c2fd0d01 0x92428848978976)) (q (w 0x14bc524493f847a 0x26c2297c5610ac6 0x26c6297899f87d2 0x28b614b82950ca5) (w 0x17f251fc0670159 0x199a561c2c3057e 0xe641e74aed9506 0x240a1e7c849174e))) (q (q (w 0x14941704af587d6 0x13b41f5856285c3 0x2d261c684dc9663 0x158a5eac4310ac1) (w 0xb9c1aa49119222 0x2fd617386ca97d7 0x22d2467c279119d 0xfc45404bf785ba)) (q (w 0xd6c1af84329807 0x14a629485109813 0x1f42605c3350da1 0x1a0c3a84c0f86e2) (w 0x15dc2bc83129823 0x27ae2dc89ea9827 0xdac60ac4fb0ba5 0x9341228b3c982f)))) (q (q (q (w 0xdbc22484c49833 0xc54572817e86df 0x1c450543158dd2 0x1a6c1ef86a09837) (w 0x14f43c54907920e 0x137260fc53f183b 0x16d43a44c2189e6 0x25cc60e4c238b72)) (q (w 0xb944aa49738c2e 0x10641cc8468983b 0x158a612c5cf0b9a 0x1a41b54c27852e) (w 0x30ae3f5874a9853 0x1ac2496c92d0dc9 0x1ad2551c8b71546 0x1aaa48cc8b71232))) (q (q (w 0x30b621280e301ca 0x2e7a617c22315b9 0xbcc2e74b9f8016 0x14f44754c318b32) (w 0xbb419881d291d7 0x9ec3fa835705de 0xa5414b871283a7 0x1fd617387f49867)) (q (w 0x1cfa61aca0b0e95 0x30e65728c379416 0x279261dc27b1379 0x9e449a49e58902) (w 0x14fc29c878c926b 0x1a941738694987b 0x183e1ef860e987f 0x31061b584f90ac5))))) (q (q (q (q (w 0x1ba23eec3d70fb9 0xea42884c399872 0x1da403c86989887 0x311e14b80c0988b) (w 0x1982624c5d70f35 0x1be2625c489090a 0x1daa626c6e517d6 0xdc44514c4f8c56)) (q (w 0x314e099868298a3 0x2b6210ecaf10439 0x16b436d4af194ca 0x13ac2e94c558d96) (w 0x28fe14a8a3e98af 0x259a62cc1a11671 0x19c0b74c5b8bd2 0x27fe4ff8be498bb))) (q (q (w 0x1c4a62fc7dd0161 0x12ec3e54c61857a 0x1ed42ec875e98c7 0x319e2ed878e98cb) (w 0x5aa62ec34318b9 0x5b2634c48f01b2 0x1c32635c0d70682 0x2f3a636c1450282)) (q (w 0x7945e742cf859e 0x31c6277856298df 0x1e3a639cbb7179d 0xd0c58c4c758b4e) (w 0x18943fa4c778a4e 0x31e603180a88feb 0x94263dc629155d 0x31f603382230a46)))) (q (q (q (w 0x31fe0d581b10d1d 0x32062db85b30fa9 0x320e179858f0b9d 0x18ac173844b0b89) (w 0x303e2dc8c0e990b 0x194a643c7c702d5 0x2fd436d4c89866e 0x1d0c173879097eb)) (q (w 0x1e5c2db87449917 0xd0457e4c8d9846 0xbd45804c8f8686 0x3433e4c9185e6) (w 0x1b42649c00b000e 0x92c0b54c958356 0xbd45c04c97868e 0x305e2a68c169933))) (q (q (w 0x1b3a44dc4b51135 0x176c3a94c9b832e 0x327e2ec8752993b 0x19c2650c23d173d) (w 0x1c005800d0b66 0x2d2c37b4ca38a36 0x16cc2d787489697 0x32945d5874c994b)) (q (w 0x329e07882da9757 0x1a2e22583710d15 0x32a61b8844b0989 0x1eea5afcb5f0df5) (w 0x1b9a655c7510b5a 0x1bda656c7570106 0x32043724caf8bb6 0x2bf42ec87229903)))))) (q (q (q (q (q (w 0x176c2ec87b89963 0x1d942eb87609967 0x16b43b14cb59966 0x3b410e4cb78e7a) (w 0x2a0a026c04d016a 0xea40ea40b5897a 0x6840cd86b4843b 0x6840d786aa9973)) (q (w 0x1ac42db86ba9977 0x129604184a4997b 0x32fe35b84570f21 0x1a3a660c4570ec5) (w 0x1a3e5d986a9035a 0x29b6554824314d9 0x2ece36184570f75 0x1f4a660ccc10d65))) (q (q (w 0x12bc2588cbf07be 0x32fe22686ba895f 0x2daa42ac71310a9 0x4b44fd4cc38a3e) (w 0x5ec0418ab8998b 0x2af44ef417b82fe 0x2af627b82129573 0x331e3ae85a90ec5)) (q (w 0x33262d385a90f55 0x1a8a2d7c5af0f6d 0x1eb2665c78f07c2 0x1ec22d7ccc90b5e) (w 0x31d43c84cc98c9e 0x3336115851498eb 0x2e0e00580071705 0x1e7a667c6150eb1)))) (q (q (q (w 0x285c33b4cd18bae 0x1e62669c369074a 0x1d6266ac6bd089a 0x2eea66bc6b3089a) (w 0x1e43c84cd98296 0x2ea43514cdb8d4a 0x2dde1088b769753 0x1efa127c24f16f1)) (q (w 0x3ec0c547bf84a6 0x2de619f8c8e8317 0x261a5eec4a317b9 0x128c5e044a18942) (w 0x261e2dc8bc28947 0x24da24fc49f1315 0x16b464249378c42 0x2f0614a8c7c9317))) (q (q (w 0x2df25e1c53b181d 0x16b44564b7d83be 0xece26183b2915b 0x30ea169c61105a5) (w 0x14fc49a4c0f8a7e 0x24360ce890c926b 0x31420cec19d17a1 0x188c2e14bd18a76)) (q (w 0x314629f825a9877 0x26820e2c1c5053d 0x16a42e2429f894e 0x26862ed8b9c894f) (w 0x12da0e9c62903a5 0x188c24f44b78b4e 0x24de29a8936893f 0x216a5cec33b1781))))) (q (q (q (q (w 0x18a4607485b8726 0x189631288ce9783 0x26c2467c5b517a1 0x2a0c66949b1852a) (w 0x2cb61b38b2c97a3 0x2c8a607c243173d 0x2c8e41c85ff113e 0x1d5a5cccb990de5)) (q (w 0x1a5a63ec75d06e2 0x1aca642c6a30bb6 0x334e35f8c8f8bb6 0x337637d81910db9) (w 0x337e37a81910dad 0x1d62670c4d90eb9 0x14ec3c647598896 0x1e4a3e2c7c50f52))) (q (q (w 0x175c3da4ce38a76 0x339e2eb87ba99cb 0x11d2674c36d1435 0x9f43e64ceb8802) (w 0x1f3606f829e84fb 0x1eba676c94f13bd 0x32bc3734ce399c6 0x2bf42ed8af8995f)) (q (w 0x1eac2ed875c99df 0x33ce2ed875e99e3 0x112c3cc4cf58f62 0x176c3b14cf78f66) (w 0x1d6267dc7b719f3 0x185667d844b0c2a 0x2dc267ec7590ec5 0xf7c5ee4cff8396)))) (q (q (q (w 0x340e1788b5c9a03 0x341665c8cbb0dd1 0x2aa0d6c1ad0d31 0x30ea0b3c0af02ce) (w 0x6bc3594d0785e2 0x107c2bf4d098ea6 0x17862f089469a17 0x2caa4a3c1450cd9)) (q (w 0x16f613d86170b7a 0x1ad2595cc670ead 0x6e409041ad835a 0x1ba2686c0d318cf) (w 0x8a45f34c9b9936 0x343e1fc857e97cf 0xd62688c1b902d1 0x1d5a2a5c4b30a96))) (q (q (w 0x152c30b4d138bb6 0x6ac0d086c48a97 0x1bb264dcc9b1a2b 0x11e268bc7690342) (w 0x6843794d19892a 0x68432a4d1b8ede 0x20cc3dd4d1d8e12 0x348624a86da9a3f)) (q (w 0x2df2691c0390155 0x349666188d3047e 0x7640e688d30b49 0x330a693c1cf0396) (w 0x1afa694c8d3047e 0x2f22691c6a31a46 0x14ec3ab4bc98bf2 0xaf45634d2b8eba)))))))) (q (q (q (q (q (q (q (w 0x2b1e5868768857b 0xe7a624cc490f3d 0x31f2696c4f9007a 0x1b3a63ecb630bb2) (w 0xd12697c7770916 0x3342c04d31857e 0x17643c94d338196 0xc7465680831a6b)) (q (w 0x6c40d7868c9a6f 0x19fe0d5867e8d1b 0x31fc36781a90d31 0x1bd468186aa8353) (w 0x144449f822c9a73 0x343e2c88d0e9a77 0x24f269ec4170245 0x100c47c493d8292))) (q (q (w 0x34fe1d4847491f3 0x2eba38fc71f08f5 0x30b42c44d4181c2 0x99400d81f08b13) (w 0x158c26e839f10f6 0xedc50b4c2d89da 0x2a3654689389a87 0x33fa39cc0ff0e71)) (q (w 0xd2c00b4cff83ae 0x7240ea8b669a8b 0x33fe0e78cfe9a8f 0x1ba503c14b140d) (w 0x2a40578247848e 0x352e55183589a93 0x2a226a6c8d90f79 0xbdc2e94d4f89d6)))) (q (q (q (w 0x26b44e684eb0b36 0x354e1c5843a9aa3 0x3726aac0c301b5 0x355e09181290582) (w 0x356635981a30d99 0x1d8a6adc9190e7d 0x7c2204d5d923e 0x1dc3534d5f8046)) (q (w 0x358e17388169ac3 0x35963b481b10d35 0x1c6c3a8891f0f75 0x1ad40c886e89acf) (w 0x6643544d698d9e 0x279602b89e49ad7 0x2c1a6b6c1a10c9d 0x163c4d64b0780ae))) (q (q (w 0x13dc2918b009adf 0x1c5a6b8c5630ac2 0x14ec3b74717877a 0x24fc38b4d738ed2) (w 0x16a43b74d75876e 0x16dc3a14d778eea 0x31c4094d798f16 0x35f60cd864e9af7)) (q (w 0x35fe3d485b70e95 0x185a6b5c1951ad5 0xddc4a646179af2 0x360e1de855a9b03) (w 0x2cc2257c057095d 0x3dc0914d858526 0x37c4fd4d8781a6 0x1bb41ef86f49b13))))) (q (q (q (q (w 0x36360438d1c9b17 0x363e313862b0ee1 0x27ea0d6c68d0359 0x32543b44d9181c2) (w 0x1fde3fb8770992b 0x35ac35581a30d89 0x302c3c941a39ad2 0x1f8602b87e09817)) (q (w 0x342a0c8c1911b21 0x15c4bf4d0b8826 0x5f602b817c92ff 0x35a63c98b070d4d) (w 0x35ae14a829715f9 0x137a610c1eb1841 0x2fa26c9c37b03de 0x22526cac5d31a2e))) (q (q (w 0x1d0c35b8d97835e 0x13726ccc7690f1a 0x12c26cdc37b03da 0x4b40be44b180ae) (w 0x185e02b86169b3b 0x20c6cfc34b0df5 0x104c20c88529b43 0x25ce02b89729b47)) (q (w 0x260a6d2c08302f9 0x15c407498380ae 0x2ec602b8bb0901f 0x1e326d3c0e1053d) (w 0x6ac36b4da996ba 0x36b60d086f89b57 0x2cea6d7c1a10dc9 0x81c1e74db18a3e)))) (q (q (q (w 0x21565c08854879f 0x193a6d9c14302d1 0x243c3c84db58356 0x16b42d987b6921f) (w 0x1d342d3874e9b6f 0x15c0bf4db99b6e 0x12ce02b84b282ff 0x12b20c0c0570301)) (q (w 0x15c21944ad80ae 0x10be02b842e8867 0xf4a1e8c05707a1 0x15c1ea43d380ae) (w 0x21e602b887887ab 0x27f24b7c05712dd 0x15c00a49fd80ae 0x4e02b8012802b))) (q (q (w 0x268a05cc0570171 0x15c33249a380ae 0x289e02b8a268ccb 0x28d2550c0571541) (w 0x15c5254a3580ae 0xc5602b83149497 0x672604c0571811 0x15c4be419d80ae)) (q (w 0x265e02b899692fb 0x17820bdc05702f5 0x15c2a545e180ae 0x16f602b85bc8a97) (w 0x2be202bc0571321 0x4cc0be4991840e 0x38c2c486e49b77 0x36f61f889c48b13)))))) (q (q (q (q (q (w 0x10ba6dfc36d0989 0x16240bf4dc187e2 0x37161d087c09b87 0x5fa6e3c3710865) (w 0x27ac3764dc981be 0xdaa4f5c7870e86 0xe841e84dcb8e2e 0x1a726e7c4751b9b)) (q (w 0xd3437b4bdf97be 0x374e1b683d29ba3 0x375613d82cf16b9 0x25ba3efc7df0d45) (w 0x181436c886b05a2 0x6e43ef42d18ec2 0xd341a48b4b05a2 0x315c2e987b109c2))) (q (q (w 0x2f5c230878f1756 0x1f7e0c787731b6e 0x1e3c3088dd30881 0x374e6db8bd708c2) (w 0x374a6ebc3490ec1 0x332c5a5878f00ee 0x6ce0dc81b30d46 0x1dcc6e9c34905a1)) (q (w 0x4440d98dd11bb3 0xf4a088c18f0fbe 0x1a8c5d4836d07c2 0x184407d81b70882) (w 0x36dc5eb84610f1e 0x148c45a8b3c8367 0x315c16182dd1946 0x2d2c6ea87b1135a)))) (q (q (q (w 0x270c08887370366 0x11843c78bab0c0a 0x63c3b98db717ae 0x6ce67483d28223) (w 0x1dcc38d834b0ec1 0x2ea61a68aa48fbf 0x1f7e3b987df04f6 0xdcc3ef8a290f61)) (q (w 0x36dc5eb84611756 0x15413747df8bbe 0x5cc066823f0ce2 0x21c05340cd82d6) (w 0x45e06181170ce2 0x3346e8c4810961 0xa1c3518067022e 0x172c26b835904e2))) (q (q (w 0x2f5c23086051bb2 0x375455283df0222 0x328c16e878f0ee6 0x28a43d88db705ea) (w 0x36dc5d58bd708c2 0x177c2d187df1696 0x11044bd85a30b9e 0x2f5c23085df087e)) (q (w 0x173a066cdb71756 0x33417981250592 0x4446db8bd708c2 0x45e3028354819b) (w 0x1b643b080651b65 0x45c19083350652 0xbcc17a810d1946 0x4443b98db705ba))))) (q (q (q (q (w 0x33407e80f70ce2 0xca46eb406597ae 0x135e4c186a2822f 0x37c088816900c6) (w 0x19c43c787df1696 0x2f5c06680fd01ee 0x3766031816a9b67 0x17442788041149a)) (q (w 0x3dc3388db3058e 0x7745d580cd01fa 0x1940888a5501ae 0x33146db8bd708c2) (w 0x33406f87df1696 0x2e2e5c5878e8083 0x1e3c5d58c571991 0x36dc5eb846100ca))) (q (q (w 0xa2c1478ca29993 0x21c0b5810b014e 0x2aac351428b80c6 0x332424081450516) (w 0x45c5c586d90082 0x315c3d88dd5154a 0x3dc07e867100ca 0x1e3c5d58605019a)) (q (w 0x1dcc6db8bd708c2 0x1063ef8b4b0222 0x7c2032c3491549 0x1dcc6c084951ba6) (w 0x118402087b91386 0x2d2c6db84f109ba 0x2f5c5d583751396 0x1043dc883906ca)))) (q (q (q (w 0x14c460c8600819b 0x16642cb8ca306d6 0x45e5d58db7135a 0x328c1a1833d05a1) (w 0x1dcc30085fb058e 0x1ee45d589c3019a 0x2f5c6db84610082 0x270c6188ca30a4e)) (q (w 0x11845d580410f72 0x2aba145cdb717ae 0x180439b85318642 0x45c3d88527069a) (w 0x1bdc07d844106ea 0x3346188ca30516 0x181402087b91386 0x36dc5eb84611756))) (q (q (w 0x278c65140418ee6 0x11041ba8c31149e 0x3ec0d586d91386 0x36dc5eb8bab08c2) (w 0x245a066c7730082 0x45e13d85cf05ba 0x168c17982c90249 0x28a419487b1022e)) (q (w 0x1cdc3b080cd0f72 0x3ec1b9834d0696 0x36dc5eb84611756 0x2d2a066c1110ee6) (w 0x1dcc02080cd0342 0x33614f87368083 0x446070829f0f1d 0x45e02086bf0332))))))) (q (q (q (q (q (q (w 0x28404e80bf1641 0xd2413782d1068e 0xbdc291850703d6 0x35442cb859b082a) (w 0xdac4d68c57083e 0x2cf42b183bf14f6 0x36dc2758d850526 0x10435f819917ae)) (q (w 0x2eac5a58117154a 0x114422a8660817f 0xb461918dd68517 0x18141ac44518dfa) (w 0x2f1a3efc1990b47 0x181438c828b08a2 0xb943ef8117154a 0x1e8c3c080410d7e))) (q (q (w 0x193c1d680148517 0x561ef86110cc6 0x2a9430282d1178d 0x66400a86fd022e) (w 0x1ec43ef87190b72 0x1e3c02086bf05ca 0x115414587a30b6e 0x12cc3d880410d7e)) (q (w 0x181405f87b107be 0x10435f81990f1e 0xb0c17b40159696 0x66400a84d6817f) (w 0x1afc5a580e10f1e 0x66c0bf40158082 0x5600a8772822f 0xd343b988950e6d)))) (q (q (q (w 0xa2e00a80410d7e 0x1afc14581af0ee5 0xe9453d428b8082 0x11e423d8a2905a3) (w 0x120424586d9027a 0x2c5a228c7b91346 0xb942758605116a 0x10435f81af08a2)) (q (w 0x1ec43b9834b0ec2 0x2f5c5d580150516 0x13d431d40159b6e 0xf4a020c5d30b9e) (w 0x166c57c428b8106 0xed41f6445186d6 0x135e45f84fe88ab 0x12ca31dc23d1321))) (q (q (w 0x2a3c618466387ae 0x245e2cb89ac8fbf 0x26464f8824912d5 0xa544d1c5231679) (w 0x16f62de84b29397 0x1d32555c4450965 0x22a43d84015802a 0xe841b5809b0d0a)) (q (w 0x235449e894b02d6 0x545dc8cb5092a 0x14fc03881390696 0x6341a687370f1e) (w 0x1a8c31580d30272 0x1afc0d586d90362 0x68437b818f035e 0x22404286709697))))) (q (q (q (q (w 0x2eae4cf80a89717 0x632664c5391771 0x2d2c5c58d51827a 0x6ac36c81b10d46) (w 0x2d2e0c781a10dee 0x32d45c5c3a911a9 0x42c06c8baa9b67 0x36de29f8bb89757)) (q (w 0x18ac00a8dd38f1e 0xd2c1a687371b66 0x2d2c07a80f90ce2 0x6ac37b86bf0db2) (w 0x2c25a5c1a1035e 0x1dca6d9c1230f8e 0x5940544b4b9696 0x28e051817282cb))) (q (q (w 0x543c785371771 0x376e07881809baf 0x1a40b581190161 0x18c09d816a8233) (w 0x5b40da806c9bbb 0x20c5df4ddf82e2 0x145c1d088c09bc3 0x230629b83d10aa2)) (q (w 0x9f26f1c4450cc5 0xf5c3e0427d8a72 0x379e0a6847a9bcb 0x28d26f4c3fd1185) (w 0x3fc3844deb87ae 0xfa43334ded8202 0xafc2ff4def87d6 0x2c26f8c5990b9e)))) (q (q (q (w 0x1be26f9c2450496 0x371423a4df58aaa 0x37de3158b049b8b 0x17fa6fcc23d11a5) (w 0xbcc5cf4dfb9072 0x13dc4144dfd85ea 0x37fe15f8df69053 0x1d7a700c62b0e7d)) (q (w 0x25946ff4e038546 0x25962ff89590b9e 0x1dca414c8290ba5 0x147c4164dff8c56) (w 0x18ac3b44e059b1e 0x202441c8a309c0f 0x363c430882d138e 0x1f1c2ac871e9c13))) (q (q (w 0xe4c56c8d8f105a 0x29746614e0b9c12 0x2cec2fd82450b06 0x3804705882b0546) (w 0x94c1c986050c06 0x363c2ac89d51bfe 0x38243e3882d10c2 0xa5c14a8df69c17)) (q (w 0x20b42ac89d31c16 0x38243e38d8f10c2 0x20b41f488089c17 0xfba706ce091b1e) (w 0x12f4707cd8f1506 0xfbc32b83bf167a 0x20b47058e0d165a 0xe4c3e38d8f10c2)))))) (q (q (q (q (q (w 0x274c6fb46579c12 0x2184416828d0522 0x1c41e849d39b1e 0x15742e38a249c17) (w 0x38341f783bf13a6 0x1f1c1c98657154a 0x20b44308d8f1c12 0x195e5518d5a8b8f)) (q (w 0x13741a689bf1721 0x24a4dfc3950716 0x3740914093869a 0x274e37185ca81bb) (w 0x26c45784d5b935a 0x165c1a28acf048a 0x20b42fd88fb0c02 0x11e4461813d0a3e))) (q (q (w 0x1752578c82d08ea 0x171c4168bcd1586 0x13d42e389e69c13 0x29744694e0d9b1e) (w 0x91411e85fd0b06 0x38041518e0d1bee 0x1814301882b14ca 0x38242e3885d1bfe)) (q (w 0x20b4578883909ea 0xd2c6c783f110c2 0x2bc441c84f51466 0x171c41683f110c2) (w 0x160c44d4a339b1e 0x8f42fe882b11a6 0x38346fb82450696 0x147c4548e091c02)))) (q (q (q (w 0x21746ff86050c06 0x363c578883909ea 0x226e41688610b8e 0x13ac333865b0169) (w 0x196e416886109ea 0x91425e8e0f0ac9 0x124454f86011832 0x21842e3885d06ca)) (q (w 0x9142ae4565905a 0x299254fc82d0c02 0x199c54f846d127e 0x159641688610aca) (w 0x37dc41c89e714c9 0x20b470485c70aca 0x26d42fd456590c2 0x20ac70082a30aca))) (q (q (w 0x21746ff86050c06 0x28cc44d8e050cb6 0x20b443085c71b1e 0x298c59d45658696) (w 0x226e27589ce8cb7 0x26924dac62b0d31 0xa4c2c349a58b2e 0x20c5528077136a)) (q (w 0x20b46c78565104e 0x37bc4d2899e93cf 0x209c03b89b513ce 0x171c6c7856510c2) (w 0x28ec1b549a5905a 0x171c6c78491091a 0x37da4dac82d10c2 0x1564148828d1c12))))) (q (q (q (q (w 0x313a2acc8611b1e 0xa7c06f80f1101a 0x15724f3c565104e 0x28ce4308d8f09ea) (w 0x156455289e71c01 0x26d42e585f31466 0x123464d836b09ea 0x363c2e38491092a)) (q (w 0x156641688610aca 0x209c4d28a0b1c01 0x147c57648278aca 0x171c4b2882c934b) (w 0xcf450f8df692cb 0x21846c785c7105a 0xb5c28c856e936b 0xa8c4da882a8a33))) (q (q (w 0x181430182dd0a32 0x16642c185c71c02 0x313c4b2858b1bfe 0x21844168559104e) (w 0x209e25e89a48a33 0x363c2e98c5709ea 0x15644b2858b0b8e 0x1802415c861105a)) (q (w 0x363c41585190a3e 0x260228cc82d0ab2 0x94202482b8a5a 0x206c109812b0252) (w 0x13dc14b82f50072 0x37dc5e68acc880b 0x326c4158d05080a 0x171c28c818f109a)))) (q (q (q (w 0x20b443085651b1e 0x1cb228cce070ab2 0x1a6c6b2828d0f9e 0x2e8429689b1167a) (w 0x287c48b85190ed2 0x315c16e89ad0b32 0x159628c8bb88ab3 0x24f22e3c07502f9)) (q (w 0x108a3e7c36b1072 0xb1616281d907fe 0x17521ffc5b51771 0x17ea416c4f7165e) (w 0x1cb2430c5cb168a 0x2ee248bcc1f164a 0x8fc300493d8bb6 0x259629688d31aea))) (q (q (w 0x185e28c85590c2d 0x218625e858b10c1 0x17524c0c5590a3e 0x2e844d28ac309ea) (w 0x2c5a416c51f105a 0x16645d084f70522 0x1cb44c08917105a 0x185e2ac8617183e)) (q (w 0x89c3968ba304b1 0x22a42ed82710eae 0x234c4d2878f042a 0x147c430860d061a) (w 0x202a12cc6170ab2 0x854113872d1746 0x143c2ed87570c1a 0x9643c687690f1e))))))))) (q (q (q (q (q (q (q (q (w 0x66442b4559861a 0x2f6c60a8ba08c2f 0x9ec30b86b71862 0x15343a1872d06d6) (w 0x1e341a586ed0692 0x1e3c2ed875712ea 0x96428c8527061a 0x2e5a2a6c5590ed2)) (q (w 0xba458c45598c1a 0x146413d85591017 0x138416e84bd0ed2 0x2e5c16e880a8ab3) (w 0x138430687690a32 0x1e1c22680569017 0x1bb41c7846f0332 0xd3435b82ab0afe))) (q (q (w 0x2e045ed82bf056e 0x12f42c585270a0a 0xa744f5482d841e 0x11b41c7808d0afe) (w 0x2e0412588850156 0x20b458c89d51586 0x202c13882870d36 0xe741ca85590e5a)) (q (w 0x162c16e820f1272 0x153425e884910ba 0x9643c687690a32 0x176c1a487568497) (w 0x37ea2a6c3b90f1e 0x166419c85cb09e2 0x20e42788d948ab3 0x1e343b48a790696)))) (q (q (q (w 0x1d5c2a6872d04b2 0x92c1dc878f0bb6 0x2e844e18d989017 0x176c3ab85591016) (w 0x153439683b90f1e 0x1362125c2590496 0x14422a6c9cf0716 0x322c3b445598bf2)) (q (w 0x202e0cc8c1c8e5b 0x12c2416c8031771 0xf5c1a586ef0342 0x6ac25848578c56) (w 0xd9c2408a4d0da6 0x2f7c0be48618c56 0xb405749178dde 0xd2c37749398116))) (q (q (w 0x26063b581a1002e 0x5a4d2cdb70f0d 0x28b405849b5828e 0xb0c17c49e78f32) (w 0x7c09145c98b92 0xb405880af02be 0x28ce3fa879893d7 0x321a51dc33b1911)) (q (w 0x37240914a9f813a 0x2bb603886ef1302 0x1e74519c99f1465 0xbd410380b10e5e) (w 0x7540948063010e 0x1dac3a28981020e 0xe457680d301b2 0xe7c6144af18372))))) (q (q (q (q (w 0x83c3ce8a330162 0x1cbc09482f5040e 0x2bc4045801f0046 0x1d144c08aed01b2) (w 0x28ce3b580390372 0x464445ca8f1115 0xf7c2408799145a 0x2604259851d07ae)) (q (w 0x1dac28c81dd0372 0x119a08cc445136a 0x83c1cc812101b2 0x46c54f856288cf) (w 0xe40dc84670426 0x119c17a8abc88cf 0x464138827b0f32 0x7c010872f0f0e))) (q (q (w 0x26d43b580390116 0x1a41f480b0803f 0x2a7c06c899e87d3 0x200c41b89110372) (w 0x6e41f48a8f0f3a 0x11144da85190072 0x120413044679466 0x170c2f0879f0a3a)) (q (w 0x200c41b89810a96 0x75454780d30f3a 0x14640dc804f00d2 0x7c22280170ed6) (w 0x317c23387991466 0x11143b580390372 0x5aa00fc6ef1466 0x4643c3404f81a6)))) (q (q (q (w 0x7e519801f04e2 0xf5c05480691115 0xe40dc89810966 0x9c400f876b0a32) (w 0x2d742e988368233 0x464130c76b1302 0xa3c103820b0e5e 0x119e3ee80ae8233)) (q (w 0x1dac01c81b90232 0x119a08cc01f0dde 0x6e408c8799145a 0x1bbc3b5803903ba) (w 0x37440b64119803e 0x2bc1eb83550642 0x260409582dd040e 0x1dac28c80390372))) (q (q (w 0x464222801f136a 0xdac1c5802a88cf 0x29c031806903aa 0x6e408682070402) (w 0x170e06980d90072 0x29c10980691275 0x82c130872e8bc3 0x41c01285e1051e)) (q (w 0x267c3cc85c30252 0x111400f80390372 0x119c06980d90232 0xdac013839e820f) (w 0x18c034812903aa 0x2bc05482070416 0x119c06c80d3020e 0x6e400f8119088a)))))) (q (q (q (q (q (w 0x5a00fcd450072 0x193c3c341078692 0x2a408cc99f0f32 0x1841db836b0076) (w 0x34c24088250442 0x19c0b4816f01b2 0x5c00f8a3b1302 0x2ba030c1b9136a)) (q (w 0x20dc1ac827110ae 0xf142408981169a 0x5a43b5851902da 0x6e44da865301ae) (w 0x18400b801f1476 0xb2c08980d084c3 0xec1b5841f0826 0x18c41282a704c2))) (q (q (w 0x35c0b68169078a 0x7c51d80610ca6 0x1860dc89b5002e 0x1bbc4c0829f0f0d) (w 0x41c06f872f1a8a 0x2a424081188227 0x35c329806702de 0x4660dc898101b2)) (q (w 0x2a3c3ce862313c9 0x5b40b48123078a 0x18401681130232 0x5c00f8a3b1302) (w 0x3722030c1b9136a 0x1c46a286ef1302 0x146428e411380c2 0x48c130c4450233)))) (q (q (q (w 0x5b40b484810132 0x7c51d81b91302 0x44e0898061002e 0xa3e1eb83df13cd) (w 0x372a165c9810961 0xa3c3cc809f0076 0x14643c382cb07be 0x194c033816f0902)) (q (w 0x26d408980d901ae 0x6e400f8a3b00c2 0xe4c06e401f802e 0xafc5b6406186ce) (w 0x44e26985ca81bb 0x2802147c01f0d71 0x1a741eb899f1556 0x2604138827912d6))) (q (q (w 0xb2c16785a28597 0x2a943c38dd50f32 0xd2c1a486ef0ed6 0x32343028981002e) (w 0xb2e3a28bd71006 0xb3e0ee81df0535 0x2a82233c8950d71 0xf9c25845a3888a)) (q (w 0x172c05f85d28b87 0x178613d8616817f 0x2ee2233c98108cd 0xb9414746238bae) (w 0x119c3a2428f8da6 0x1b4a233c72f0ed6 0x2604233801f148e 0x119e397876b0a32))))) (q (q (q (q (w 0x13366a284cd0ddd 0x26043eec4810c9d 0x1bbc4c08dc2904b 0x145c1d0871e90af) (w 0x1e1c4128bc10d0a 0x1e7c397876b099a 0xac2233c01708ce 0x12042e140cf819e)) (q (w 0x14644c084670d3a 0x1804190890c899b 0x154428b85e50f3e 0x2ee426683e70b86) (w 0x1dac13d84670d3a 0x26046a286ef0a32 0xd2439785390596 0x2b0c2cf4467802e))) (q (q (w 0x1c7e54785d4899b 0x26043b588371111 0x2cb41b548258b76 0x7fc40c8a2d12c2) (w 0xcf432984ef0182 0x237c2fe83b70672 0x9c09343b78a3e 0x202442b842106fe)) (q (w 0x13741da8bdf06d6 0x81c40c8a2d12c2 0x13bc06081ff0412 0x119c3cc83b703ba) (w 0x25fc34e4209802e 0x2cec479825915ea 0x147c25e833d1606 0x267c14c88a890af)))) (q (q (q (w 0xce42ce888b9676 0xed440488570ca6 0x215e1d0851f0e5e 0x27c42b088371169) (w 0x1dac1db820910ae 0x14441a586ef0a32 0x12f4083872f1302 0x119c3cc851f002e)) (q (w 0x20dc4458a028413 0x14644c086530b32 0x17f4300841f0ed6 0xede23387990a3e) (w 0x3040ff865b09b9 0x147c18783b709de 0x5c11184670f32 0x167c3e38a1e8cb7))) (q (q (w 0x20640ee851f0c02 0xeda42bc4bd09de 0xede00b86530672 0x12f4083865b0411) (w 0x196e1758c3a8413 0x1a72445c2e712cd 0x7e00f88b58c4a 0x146462489a50e5d)) (q (w 0x82616581070412 0xd5c1ac8335051d 0x2692147c7451302 0x23ce083872f0596) (w 0x24d434e8def1429 0x2604300876b0642 0x119c3cc851f0e5e 0x2c1c34e4911842a))))))) (q (q (q (q (q (q (w 0x2444240848d133e 0x23cc62488d30f0e 0x41c23387991302 0x82c1db48f38412) (w 0x234c2c388190446 0x41c23387991892 0xb2c5dc80170412 0x1cbc3c3853f11e6)) (q (w 0x155c38f4209820e 0x29f42cc8b410786 0x23ce0968916876f 0x182104c5190411) (w 0x22d2030c397037a 0x22d64c08a03133e 0x1a74138899f0ac5 0x13e44c0862506b2))) (q (q (w 0x13dc5d344f986d6 0x119c3cc82dd106e 0x20dc45a46258412 0xf6c58c85910f3a) (w 0x1e643a2833d0a5a 0x1dac28c820908ce 0xf6e00b83490e5e 0x15de2bb831908f1)) (q (w 0x20dc45a852b09f1 0x162c2c886530f3a 0x119c3cc87450b26 0x1cbc3b585190412) (w 0x2d3c1ed80170692 0xd5227cc4670f32 0xc8419c86530c4a 0x14643b583db09f2)))) (q (q (q (w 0x22ba1edc0171302 0x1e6428c898109ee 0x222227cc76b08ce 0x1b4c3b5879f1302) (w 0x11144cb45919476 0x164416e88370b9e 0x260427c8a3b0da6 0x5c1ed879f0a32)) (q (w 0x260426444f98642 0x14ba264c3210a32 0xdac1228885076a 0x13dc27a858d0ca6) (w 0x82423387990992 0x1e7a264c4f9058e 0x1b4a27cc3db104a 0x1d144c084f9003e))) (q (q (w 0x5c1a4872f0ed6 0x23b405d82a4803f 0x352c55a865113f6 0x7c35c85890c32) (w 0xd2c1a486ef0e5e 0x1d144c0870f0f2a 0x8242b382cb05f6 0x5c1ed879f0a32)) (q (w 0x7e41b876b0f3a 0x94205dca670625 0x88c291852f0782 0x163c2c6865306d6) (w 0x5c10482cb0176 0x13d427b84c909c2 0x1d140f2853d0f32 0x194233801f10be))))) (q (q (q (q (w 0x299c56040bb802e 0x14f453342518a7a 0x194c6508add03ca 0xd2439781e504a2) (w 0x824165874510be 0x2ec10584e1002e 0x1fb205dc4670f32 0x2ec00f42518a7a)) (q (w 0x82459f8796803f 0xa6205dc107003e 0x14640ee81df051e 0x41c13883db0f3e) (w 0xd2c47942a58ed6 0x942165c981063e 0x9c416584c9842a 0x136a165c799145a))) (q (q (w 0x1e5c05d84bb03fe 0xb2a05dc01f0412 0x9c428c8981120a 0x5c23382a50ed6) (w 0x41c39787450176 0xb2e6a28bde854b 0xa941548c3311d6 0x9c4083872f0176)) (q (w 0x119c3cc82090e8a 0xa3c16540bb802e 0xf6c3cf851911d6 0x21846f441078e8a) (w 0xa3e2b183d7133e 0xa963c380830dde 0x5fc12f804d07a1 0xa3c1eb86ef02fa)))) (q (q (q (w 0x1a743c382a50ac6 0x1c3c083827304f2 0x5c17d89810ef6 0x7c10484670f32) (w 0x1d140f2853d0176 0x12ec2a6404d8ed6 0x2ec02687970ac6 0x119c3cc8209003e)) (q (w 0x7c1a4872e803f 0x1124330401f802e 0x18744cb404d888e 0xf8451a40bb8ea2) (w 0x11d45a18478820f 0xa3e67483d48413 0xa9619c833d1925 0xb2e3b182e70ea5))) (q (q (w 0x1d3437b8b4b1415 0x1dcc3fa87b687b7 0x14b443e44678e9a 0x16cc5dc44f983b6) (w 0x164640482588a5f 0x1592312c6c70d7d 0x10341fa4651802a 0x2f521fac4c50866)) (q (w 0x36dc552440d933e 0x198600a834d0ca7 0x1bdc2308bc70d7d 0x1dcc194874d0cc2) (w 0xf361e684c48d3b 0x3c400a8bb907b6 0x1a743cd86f70e9a 0x1ec2330c4450cc2)))))) (q (q (q (q (q (w 0xd345528b4b08ce 0x2d2c50644678b76 0x147c3b9874d05ce 0x235c36c469d88ce) (w 0xd2c3b08b4b092e 0x1dcc3a682e70a32 0x134c6c1836a892f 0x21ac4c246c794c6)) (q (w 0x110407d84950d7e 0x12f424b86c70ee6 0x16ec1a68d250d3a 0x125e233851f0696) (w 0x1e6c363c44b0a39 0x2d2c34e8481092e 0x20543dc44978a32 0x1d845a584970d3b))) (q (q (w 0x1d3417385190696 0x147c34e44978ee6 0x1d845a58de316ae 0x1d3417385190696) (w 0x119e24b84670ee6 0x125e1a58cb50ca1 0x125c34ec53f0f1d 0x206224bc34d154a)) (q (w 0x14645a584eb0cc6 0x111423387b7092e 0x20244b28cc28cc7 0x198c25e834b069a) (w 0x22a441c4663892e 0x330c694823d0c02 0x12f4369c51f11a6 0x1c3e24b834d0696)))) (q (q (q (w 0x315c28f8bf70ab9 0x125c331870f09d6 0x1edc3b985191696 0x14c4300446788ce) (w 0x14e428c88e5092f 0x1ec441987b904f6 0xd2c3b08b4b08ce 0xf7c3b9834d154a)) (q (w 0x1ec43ee84670f62 0x119e3c78b4b08ce 0x14c630085171379 0x21ac19484950f71) (w 0x14646eb46638ec2 0x1cbe5a68af88e1f 0x1afc3db8a8f18ad 0x1d1616e82e505ce))) (q (q (w 0x13dc592851308a1 0x315c2e985cf097a 0xb9c3db8661152a 0x1ee43a6851905ba) (w 0x2d2c3dc881508a3 0xd52330c26d0a32 0x36c425e83210e8a 0x161c4698511076a)) (q (w 0x9b4330851f1152 0x1e3c28c8b4b04d2 0x13b44c742698e9a 0x198628f8a631152) (w 0x9c41da874506b1 0x14645a58b171032 0x9bc5fd87b68e8b 0x12f43a284d509d6))))) (q (q (q (q (w 0x14645a588d30a22 0x209a3a2c51f0e9a 0x1e1e454851f167a 0xc843c38beb0f6d) (w 0x1d1413188a91b62 0x9a43a685191696 0x1e5607884328e8b 0x226426f879b06da)) (q (w 0x11e428583a507e2 0x1eac36c8a4d0cda 0xc2429d812d0266 0x119c37b80151772) (w 0x1d3413582150f1e 0x2bdc32388988613 0xf6c06f812d0f36 0x2d2c03b898312da))) (q (q (w 0x10fa3cec4670dee 0x1afc3ed879f87ee 0xb643cd80df01c2 0x9bc1b481e3130e) (w 0x1e743518293081a 0x119c37b830908a2 0x1ee419482690e9a 0x1e3c00a85190e8a)) (q (w 0xdd43ed8c2c84d3 0x3843cd880d0d7e 0x1dc4c183db01be 0x9a41b28d850d46) (w 0x1d345dc853b0f56 0x119c37b8b4b002a 0x194c3c787b10a32 0x1c3c3c78519002a)))) (q (q (q (w 0x96a134c7730ec2 0xbfc1ab43098c1a 0xbfe30180830612 0x69c47d84950db1) (w 0xa4c14686a315f2 0x1bdc5a582ff0e6e 0x147c301876108ce 0x161c10582710f1e)) (q (w 0x1dcc1348cb51032 0x10361ef878e8613 0x1c4041826f0e6d 0x2be420a823f1b9e) (w 0x2cec46f8a411486 0x22a406084d51072 0x1e3c28f87870aba 0x2904677445187ae))) (q (q (w 0x1984148828d1072 0x2d2c13882ff0e6e 0x119c65787611966 0x194e3c7877304d2) (w 0x34945928a41173d 0x304228883911a6 0x183432987871152 0x119c65787611966)) (q (w 0x1d32184c30904d2 0x1edc59d832117d6 0x180c5a587871152 0x9a4659851f0ee6) (w 0x98c66144518ec2 0x12f44698451047a 0x9a43b08cb30612 0x1cdc17f878e8613)))))))) (q (q (q (q (q (q (q (w 0x119c6578b4b0ec2 0x1146138877304d2 0x154630686030aa1 0x143c28b878f07be) (w 0x1ec4138845104c6 0xd62228c2690612 0x13ec67746539696 0x2a3c3338a210ba6)) (q (w 0xb9417386bf0f6e 0x143c10f865305ba 0x1ec430185510a2e 0x1d3465989750612) (w 0x32bc3b982ff0e6e 0x1d845a5846704d2 0x194e472850c8aa3 0xc243d8840d0aa1))) (q (q (w 0xec0dd46618f1e 0x14c387c0ad0156 0x1cc23a2c4951072 0xbc01e81d5082a) (w 0x17ec1a28cef02ce 0x9b43a2860111f6 0x25d4233850f0a1a 0x32cc5898be708a2)) (q (w 0x2ba398c76104d2 0x19c401780ab02b2 0x119c23d8acb02a6 0x1bc01e80aa82b3) (w 0x25d40ac8495091a 0x11443b082691966 0x20e4037870e807b 0x18943d54159892a)))) (q (q (q (w 0x2d9c1b58d8105ce 0x16642ce88ff0f6e 0x2b2c0a98671159a 0x2be40ac847b08ea) (w 0x1424135826d007a 0xc243d8877308ce 0x1d345f3845112ea 0x1d841348cb31626)) (q (w 0xc044aa403d8e62 0x56607082e513f6 0xec57c8a9706d5 0x1afc0dc80af0406) (w 0x32cc5a5826f02b2 0x5663068e0b0e9a 0xdac2818811139d 0x2be451081c903ea))) (q (q (w 0x47c08e801b0076 0x9bc05680ab1a46 0x2f1c35f83d100e2 0x1834301886b00a6) (w 0x2c4c5f3878f08a2 0x103401e85150742 0x32bc65989750e9a 0xa1c351876108ce)) (q (w 0x198413d873704d2 0x6e3b983090f62 0xe8400d849502b1 0x1034589803d0a2a) (w 0xa1c13d86a30e6e 0x1dcc2338caf0cc2 0x32cc4ba83090f62 0x1e3c228876104d2))))) (q (q (q (q (w 0x2b5c653879a8037 0xfb40f1838b0726 0x1ec03f826f038a 0x1e8c3c083d100e2) (w 0x25d4657860d002a 0x2f9c22887611966 0xe842a882850502 0x1ec43c7801b07ae)) (q (w 0x119c1a787730612 0x1a0c3cd403d84d2 0x1b641c5843b0266 0x1f1c24a883908da) (w 0x265410940539696 0x33bc1f68395072e 0x14c30088fb0642 0x2d2c01e850904d6))) (q (q (w 0xc243b98caf0c06 0x2c4c00d845112ea 0x9a46598467069e 0x3624015403d8ec2) (w 0x4b45a5838b072e 0x2b2c33883ed08f6 0xc241348467195e 0x1454135826d1ba2)) (q (w 0x119c1a78be7007a 0x32cc4ba86031696 0x6c1eb876104d2 0xf613d82fe8037) (w 0x86a00dc01b0e99 0x71431a83030c9a 0x27ec03d807f01ce 0x1e8c3c0871902fa)))) (q (q (q (w 0x14e14282811696 0x50428386070ce1 0x21ac33186011652 0x32cc09680530642) (w 0x1cdc3a6801b097a 0xc243d8878f007a 0x2d2c2338caf0ee6 0x476138876104d2)) (q (w 0x198c300850508f5 0x9a43b08cb30642 0x33ba08fc01b0ee6 0x141413788fb03d6) (w 0x12544f1847b0a16 0x47c02981330db2 0x6c25e8cb3023a 0x1e3c01e87370e9a))) (q (q (w 0x32bc3b983090f62 0x1d841348b4b08ce 0x282c3cd405384e2 0x2d2c23c811d8806) (w 0x12041ef84b0823f 0x1c43a68603023e 0x14c043808b039e 0xf439b82870d46)) (q (w 0x1dcc18487b10f1e 0x9a45a58467195e 0x1c46ce801b0ec2 0x2d2c2338caf00a6) (w 0x2d2c1ab401b84d2 0xc843318530807b 0x32cc3068603007a 0x1dcc18487b10f1e)))))) (q (q (q (q (q (w 0x6e00d876104d2 0x191201ec3b50775 0x12046be4053818a 0x47e22587ea810f) (w 0x2cda0acc4670ded 0xdc46e241c58372 0x161c10588188427 0x334c6608d068437)) (q (w 0x180c4de875684d3 0x1d7c28b82710c1a 0x6c2ed82818a3e 0x2dd2143c4950c02) (w 0x12543004303892a 0x22c0f4826e8613 0x66c4f58cd28777 0x1a2464287eb031e))) (q (q (w 0x4f44d98caf0c2a 0x1d5c1f6812d105e 0x10542cb841b08f2 0x147c3af8369092a) (w 0xc0c14383090bfe 0xa1e00d85db092a 0xdb41b887e50eb9 0x333c30a8757085a)) (q (w 0x10441fb850512b2 0x182c68c847b07e2 0x2c2181c51f092a 0x1a241f68c85005e) (w 0x1d5c28f83690502 0x4f4657882f025a 0xc0c0ad81630606 0x17ea140cb790bea)))) (q (q (q (w 0x4ac6694303882a 0xbc64b382dd05e2 0xbc440487eb0ebd 0xda43448c85005e) (w 0x1852017c1a10eae 0x33ec01784451366 0x5840ad8caf0606 0xc84096882f027a)) (q (w 0x199c5bc85df1042 0xbe1b484950502 0x3462178c4e11315 0x1254140802f0606) (w 0xbe00d85db050e 0x84410780fd0241 0x2f1c1bd84dd19a6 0x7a44ba873d097a))) (q (q (w 0x19dc2888caf045a 0x20bc09e816102b6 0xdac292894b074a 0xd0c4108b79005e) (w 0x177c30182870642 0xbe00d85db092a 0x36046698bc70e79 0x1d5a140c3650c06)) (q (w 0x29c48342879b4a 0x98c1368dc51152 0x12f43ae850f06e2 0x290c1438aa51842) (w 0x68401b83670c1a 0x334a136c757195e 0x9c1c6895d0246 0xa04667840904da))))) (q (q (q (q (w 0x32bc01b812d06ce 0x5040b0815b02c6 0x1254017882f027a 0x2de42ef88210642) (w 0x49a0adc01b0bb6 0x206c20480c90186 0xd9401f8a8f05ea 0x1cf201fc4fb06ce)) (q (w 0xfc66980c39016 0x9b61b385db1486 0xd943828d810811 0x9b4017428186ce) (w 0x2de42ef88210642 0x176c24a815b1a32 0xfc521426d8036 0x404015428786ce))) (q (q (w 0xddc53d8ad71abe 0xd943828409006e 0x127439e403786ce 0xdc2018ccf19a6) (w 0xa1c1f883671486 0x56c68c826d195e 0x6c2ed802f16f2 0x4f46ef4037892a)) (q (w 0x1b40dc826882b7 0x33ec305817102da 0x125401b860080db 0x321406f8c66806f) (w 0xd43ab868913f6 0x684036812d105e 0x1d4c1b2815b195e 0x6c2ed849513c6)))) (q (q (q (w 0xb0c01b85f50b06 0xbc1b385a10592 0x330432d873c806b 0x160c00d85db0c16) (w 0xd601a8cd319f6 0x100c28483bb0e09 0x36440968d1908f6 0x6fc1ac827b154a)) (q (w 0x174c16e82070ea6 0x147c3af84950c06 0x176c39e819b02ea 0xdc44e6875c80db) (w 0x333c33b899d0a0a 0x13ec305806d02e3 0x278c2cc8cef19a6 0xbc01a849506ce))) (q (q (w 0x1b600d85db006e 0x2674282837119c1 0x11741c68ccf0cee 0x13ec305806d037f) (w 0xd9c4f1859919de 0xbc01b8035092a 0x1b6669801b0bb6 0x34640b6840301b5)) (q (w 0x66c24a8d91025a 0x182c0b885db0e7a 0x176c24a89e319de 0x182c03681bf19a6) (w 0x1664677875709f6 0xd424a836713c6 0x176c01b802f0bea 0x3462036ccd30036))))))) (q (q (q (w 0x32bc09e815b1aaa 0xd9c4f1836500da 0xdc2fa8495005e 0x333a036c0350b32) (w 0x270c421875d0426 0x1b401f8a8f05ea 0x1664677875707be 0x278c1b2860d006a)) (q (w 0x147c3af8495005e 0xd600d85db006e 0xd946c0406d97a6 0x56c3418cce82b7) (w 0x684096882f0e7a 0xa020b8c5df1042 0x1d5c30786150806 0x6840b88d19007e))) (w 0x177c036882116f2 0xdc28f875f005e 0x17c01b0bb6 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1116972981198831736),(9,8295777898883607280199393268129810),(10,16241320050),(11,14362820694),(13,16241868914),(15,1753174),(23,626470806753385048847378505759),(26,76473598085194787922722939),(27,76473487377708747901190267),(30,7564079388915934544008),(31,9187568535829147361433),(32,9187564034978970435768),(35,139104395952245),(38,15052993573043837698114),(39,66496823744058005826723980),(40,127004197142558),(41,14765187219),(43,909811795714834464),(47,133605092581515),(48,4239521313466483597906754623651984),(50,1531950),(53,9334975841487306236045),(54,76473487161535965787406459),(57,1139531666568159420),(67,995357645357703193),(71,788217355763310656),(73,716151515186806918),(81,544756790596415182150296567953),(90,133057082081485),(92,102158585702496302587871302),(93,1134955488233127965),(95,1121523865060966552),(96,1139543212379472041),(97,56219588803889354194018329),(102,73146432067076506370957334),(103,133055068405939),(106,64383048328715367900954771),(110,136904768463029),(113,117657944973335),(130,117657945956491),(131,544983938725314577),(136,73144218192057691023859737),(137,9187577554025263595719),(139,17044108132366),(140,6174736416),(142,599226755274964923006987788302),(143,544997683157917728),(172,16241279006),(173,118210990121095),(178,547232367410423296172934414472),(179,62871116281940435107168392),(189,56220880485794931382935574),(190,17594266632206),(191,17594266599438),(192,17044175241230),(197,968361341193633816),(200,247715023881977881),(206,292759816382890001),(209,86871888822305),(211,4722659249284238778385),(212,10470162465),(214,10201727009),(217,65289926854581615318982670),(224,15839371434),(226,65289410557456870878118033),(228,91819019944070),(229,94018043199622),(230,98416089710726),(231,124804368777350),(232,1349355716732019645531780241755542512803823650),(233,8194393095520625958989047787683869),(234,92918531571846),(235,95117554827398),(236,99515601338502),(240,23757373539),(243,23757471843),(248,95668787273862),(249,126455515512999),(250,126455112851590),(254,14563532854),(260,8117513250619136376978),(267,4058549434985549766694),(269,139104395853993),(270,111611772813446),(278,837765199746654346),(291,918831641232777354),(293,1139547609418915918),(295,130302598029450),(296,463901001410535466),(298,34760712756848120325087279),(300,1139547611097399374),(304,14563377184),(307,11879637135),(318,508932599234945041),(324,2271877479334687806636249575604240),(325,4058644027621698297887),(327,65289926854581065227624462),(335,355810211233259542),(336,4353697344012589121555),(338,9335133469124001595504),(341,1139547611231649980),(343,102266662445202),(344,133052988022930),(346,37178785752499914044407826),(350,139102986346675),(354,604181238061297189234534334598),(357,1116994966062047287),(359,131953543487662),(360,136903762043083),(361,309520977762821076142776508458),(368,9335156016812308357286),(372,851250702679736368),(376,1049405239469809719),(383,304557128347483404903075020831),(389,4501298320399858393117),(390,139104933011682),(393,136905574211810),(394,783713200876290070),(395,1085497817962438868),(398,1135009371282956318),(405,562982392370028573),(425,1085497268072161446),(433,1121529913381937353),(439,531472590087725078),(441,972895731106177177),(444,136349643120727),(455,133606300901577),(456,136353804386393),(465,181424519471114),(469,1139544311555645621),(473,37480722217142522764345388),(475,626472924402846347590622388377),(476,139104933011687),(486,35667407252180525440483343),(487,76473745663680668939722921),(489,495439944778039310),(490,495439394686681102),(493,1089957978893377550),(500,72845344589573134576918664),(505,1094492920508293259),(506,102158585702495751690698770),(511,576527829895536727),(514,5050916743696431468205068545892497),(534,4353827965996922167366),(535,531473140380483606),(536,132507057684680),(537,531472590289027094),(539,73752592532275843088703636),(551,1017924578943811722),(554,131955422748872),(563,16241647730),(574,109408990912586),(587,626468994618903597531540086816),(591,66525755678752),(592,32437673631766),(593,3800421135787424604191),(594,3210089279036695240729),(595,4722911475606074622008),(596,53199119357155448965939336),(598,70374918914128),(599,9150666008041980919840),(600,70374918848544),(601,70374650413088),(603,67128488540726146973396103713404551202),(604,30238650343438),(606,16242229475),(607,9187577559522083152025),(610,531473140380385302),(612,770172164820566063),(614,9335169527061367193785),(615,4058752127206894788655),(619,8855486620552029077654),(628,13282160193960348811304),(636,9335169526511208628397),(640,9150670557827942711496),(649,15168282794),(652,129),(653,98967590600758),(654,70374918914080),(660,112713499254954),(663,576527830231138359),(672,14905473675745324285998),(676,119305602301984),(677,316949526648496153100225544224),(678,1044962122311319761),(682,9335174030106943537182),(684,1139532215317143722),(690,8188248174),(693,616564265231199967617458257975),(699,1103515514134028467),(701,134156727894231),(707,139104395854000),(708,117658348617751),(712,1139547611097301070),(719,9335169527061367193780),(721,119305400754205),(722,9298276039463032750258),(727,136355684073591),(734,2596450523211174949995458282774560),(735,16107036726),(737,576522880884670481),(739,211686776753045521),(740,134704738541736),(750,1819522427433926714),(752,38689795484593007452479513),(759,1085489020795486384),(772,118208171524243),(777,134706416558269),(779,4722659247085215539225),(780,563016478237302816),(781,1121524415823773900),(783,74051207988438006606815287),(785,576529479699947630),(790,14351864145614343323654),(791,66528238559257),(792,14315123789751604543522),(793,8855405545307201470523),(794,14942159955973048975366),(795,15089733908562725388294),(796,15089887040847405711394),(797,8929057396574412693618),(798,247603725590029681966163705866),(799,14794739135668052885538),(800,63475173277808086433841299),(801,1783493630414962746),(803,16174915754),(804,11031603344631304355874),(805,1139547611365736648),(807,62128581632032),(808,133049095176302),(809,68311761869355209122775088),(810,711649014735487006),(811,16644243513),(812,1801508028924444730),(813,4464643554371321651225),(814,3318099),(815,14942313105852063088706),(818,2231312669799934869474340499931202),(819,1139547610761756872),(821,3187027),(822,111064097464474),(823,1035908187906162790),(824,1089951383434608754),(827,1089992070465749194),(829,1121523315976626377),(830,1080944184179867760),(831,5756041752418271633441),(832,544971292731129894),(833,391843406298734618),(834,62127709175822),(835,508942495175229478),(836,43432789884945),(837,4464575984433388511263),(838,83572547919905),(839,85772108693537),(841,1139547061341593814),(846,133048558280751),(854,684627416971264024),(864,117657945448526),(867,576527278931632160),(868,95668787273871),(873,1139543212044009646),(880,47833453879321),(881,1049465171511795922),(894,123616834470152191827386402),(896,80273610948662),(898,837749804301860922),(900,80273610948672),(902,80273610948686),(904,14315123807345938333762),(905,98968060395688),(907,132505983885488),(909,562985691509030944),(911,9187577554573475643545),(913,1135006073687965820),(915,121510599155912),(916,8892375600151817486536),(918,16643637305),(919,41377130217061116285878842228112162930),(921,1094498968695120058),(922,1121529913046376658),(924,1094493471136538771),(925,9187573055923462799534),(940,963872582959571002),(970,4353823459647710224415),(975,118761685950614),(990,133605160050886),(991,131951059410991),(992,495439944778072134),(993,62127709175878),(994,16108011631),(995,14832836817),(996,9298240001318688735419),(997,131956831797359),(998,680086977596620831),(999,1139522869333844115),(1000,35667370426252419142180911),(1001,1117024659184681049),(1002,86869069840414),(1003,1117012018828288152),(1004,133606233923782),(1005,119311441690777),(1007,1139547608614084761),(1008,576527830432489575),(1009,37178933357983199677308966),(1011,119311240405195),(1012,67078129041473),(1013,62128313196576),(1015,307042076661049923723839471650),(1016,4612230989720387510304),(1017,9335147008512400974026),(1018,4464621008333423632416),(1019,1080949679992578107),(1020,1121524415823773899),(1021,1040450275608043655),(1022,126458199482487),(1023,136354878636151),(1024,851282595832750218),(1025,16644751479),(1026,16644882551),(1027,1094477525801844870),(1028,139104395927756),(1030,118211527385238),(1031,247715573772001294),(1032,118211795427475),(1033,102266997989522),(1035,562985691509096479),(1036,139104396050640),(1038,1139547611231568050),(1039,139104396001482),(1040,851266649557827642),(1041,1121530463808848073),(1044,9187564043775399035049),(1045,1139543211641249949),(1046,1117010363922989166),(1048,1134987379708313724),(1049,4612194960923368480800),(1050,14362271808),(1052,16980353224),(1053,136353803870262),(1054,1121530462063755417),(1055,1085494518957547718),(1056,1117010367815278650),(1057,1121514518809747640),(1058,131951999442974),(1059,16107036736),(1060,1139547611231617208),(1061,10670833722),(1062,10604380193),(1063,136355683164224),(1064,16643973184),(1065,1035946675981140168),(1066,9335174031206992150696),(1067,9335142504913243177129),(1068,133606502359210),(1069,1135044011537080521),(1070,1139547611231748312),(1073,136354006221005),(1074,62127641862191),(1075,126454441304094),(1076,1134992872366907451),(1077,8929061886975671803965),(1078,9187564043226314375342),(1079,7449608239),(1080,11677851712),(1081,1035946125889290383),(1082,833234654902837280),(1083,7563885732483294199948),(1084,62128312811537),(1085,132505111175335),(1087,8486340030308973068315),(1088,132505715417264),(1089,1139543211306008777),(1090,13557538989),(1091,9335137965575863779358),(1093,544971293066715168),(1094,517946946456313882),(1095,16644513965),(1096,833263249520951440),(1097,124258572648602),(1098,4169256924873861890073),(1099,1094501717406695558),(1100,118211661627592),(1101,9187564043226314358984),(1102,65289669010057027776749704),(1103,9335169527061703000269),(1104,770176012574310414),(1105,35667370430758767548620847),(1106,9298275992726473170974),(1107,4353683833213707083801),(1108,139104395796656),(1109,117570471193471488694116358),(1110,544983387358937113),(1112,1135028616293875868),(1113,1044962122310992040),(1115,1116976274834137143),(1116,1139543212379734217),(1117,127008760782983),(1118,1040449725516693654),(1119,128107534688406),(1120,38689795552160196069810190),(1121,120960373448863),(1122,4353895502947090292758),(1123,15167873163),(1124,1085497266260017296),(1125,15167774859),(1126,1089992620221554834),(1127,3837386685927263756335),(1128,60148413452881787332517935),(1129,139104396001450),(1130,139101778206877),(1132,1040449725651321031),(1133,38689795687284129957158959),(1134,117570471175457090184601610),(1135,139104597450972),(1136,711635265403674654),(1137,36876591447815424003498039),(1139,139102315430088),(1140,118211057508499),(1142,4353683833214512390169),(1143,4464643520833666670617),(1144,1139544311152943261),(1146,680108418677530662),(1147,139102986403957),(1148,120960708993171),(1149,139104060407989),(1150,1139544310079357082),(1152,62870599741574576577020040),(1153,1085497268072218825),(1155,16107307089),(1156,139102516641946),(1157,1121528813870399654),(1158,4722659249833927499793),(1159,1135043461780512846),(1161,1139547609218121885),(1162,1080959577744744497),(1164,136349642858551),(1165,133605092835482),(1166,702630265642000443),(1167,544971292731113504),(1168,1040450275608092807),(1169,121510599164104),(1170,118211594494102),(1171,8966153565944704819334),(1172,139102785249468),(1173,851282596235452572),(1174,86865042857999),(1175,119311240364231),(1176,14094540954),(1177,9298280542513307254996),(1179,544997684567400496),(1180,62870636662092568835793031),(1182,576525631207882811),(1183,13557440685),(1184,1121528814205796553),(1185,86871082655759),(1186,119311374540934),(1187,111064097464459),(1188,133605160050838),(1189,16980222106),(1190,968386083359498375),(1191,133605831188693),(1192,133605831123098),(1193,116012168577171),(1194,553978492321464352),(1195,553993337540182041),(1196,136905573990569),(1197,553960348433203222),(1199,35738087718941),(1200,127007620407462),(1201,134156727935186),(1203,544971293066723360),(1204,133605831123122),(1205,1121528813870252208),(1207,265729972281516054),(1208,127008761258150),(1209,1035898291227639855),(1210,16980394189),(1211,139102986543292),(1212,62129655578703),(1213,1040450275608019079),(1214,495439394686246926),(1215,495439394686361617),(1216,14362001441),(1217,355801964828868625),(1218,66524816048153),(1219,391843957598109727),(1220,623993417178057513059625566343),(1221,544992735355478071),(1222,616567892008640794358029500486),(1223,1044962120431968431),(1224,1121528813870252205),(1225,1139547611231781064),(1228,133605428011155),(1229,1044962120431968425),(1231,132505379938449),(1232,8117477182782809980970),(1233,1121528813869990061),(1235,16980222139),(1236,16106790966),(1237,8375353294700285845574),(1238,1121530463808970968),(1239,508963937866612783),(1240,1121528812594897041),(1241,118761685926023),(1243,139104530301141),(1244,4353900032388126859334),(1245,1094502268303753416),(1247,9187518995133734576262),(1248,15906521293),(1249,1121523315305160857),(1250,531473140380483654),(1251,139104395927753),(1252,1121531011081502901),(1253,1121528813869965457),(1254,1121523315976634537),(1256,1135039062660956314),(1257,9187577553474769576146),(1258,1139547611231781084),(1259,14027432106),(1260,139102315454664),(1261,14765670605),(1262,4611978784841914384401),(1263,9298276039463033012434),(1264,534854176828936409132123234440),(1265,139102986281117),(1268,1121530461929537689),(1270,14094393483),(1271,9187514494833447813320),(1272,1121528814205984976),(1273,35667370430758769427931215),(1274,508963388580814922),(1275,73752592536779443454320793),(1276,576509136184401952),(1277,17594266632214),(1278,576527829895405623),(1279,2535548816574497813508442351271970),(1280,9187573055923462799573),(1282,5903674262249538740366),(1283,14765252747),(1284,35738154827808),(1285,391843406298734606),(1287,67078129066063),(1288,14765482123),(1289,9298280541962477576307),(1291,1135039062661112010),(1292,9298253519815964197066),(1293,118761685827607),(1294,1121529911972421813),(1295,1139547611097399465),(1296,1139547609419415733),(1297,136905574211815),(1298,1139544862318362829),(1299,576523981604839483),(1300,76171514204273961841918163),(1301,4612230989720387518496),(1303,9335174031760506552529),(1304,76473745654662473696542925),(1306,66526359715872),(1307,139102986518701),(1308,14765670427),(1310,698105774689484831),(1311,72845455256526777952116878),(1312,139104395952309),(1313,9335169527061367455956),(1314,118211594018951),(1316,1121528814004502732),(1317,50583440990237),(1318,14832697501),(1319,139103053611165),(1320,1139540462862213293),(1321,132506722082961),(1322,65288783476248604570755208),(1323,9335169527061367455961),(1324,797232803033186448),(1325,1085494518957662409),(1326,8375371313497647243314),(1327,1040450275608436886),(1328,1094507216106086601),(1329,132506990485703),(1330,132506990485680),(1332,74054676273597726984421512),(1333,9298276039463368556754),(1334,133606166577325),(1335,133606166700233),(1336,139103052415004),(1337,1044962121573015718),(1338,4612194960922563051549),(1339,1139547611231625431),(1340,139102986395821),(1341,136903762043084),(1342,1139547609687875765),(1343,8338851670303486361755),(1344,396364601467789343),(1345,16175087821),(1346,139102986313901),(1347,4353895520541424107599),(1348,1044962122311344342),(1349,968389381894381703),(1350,623997044361407791259945992392),(1351,136903761952921),(1352,9298280542513307295960),(1353,76171514204273961841959128),(1354,9298280542513911234761),(1356,8892393620597372199057),(1357,116009685147786),(1358,716158662817660982),(1359,537329149327595157081480634511),(1360,68725382848541),(1361,136349642924089),(1362,1425454),(1363,114912522731674),(1364,133606166577322),(1366,102262970998838),(1367,4722875425365692899360),(1368,123615100291544634567647238),(1369,549504033107746847),(1370,117269494144196338226946082),(1371,122105197422654854925770786),(1372,9298276039463033053394),(1373,15435948086),(1375,1094501717608415436),(1377,139104060121269),(1378,133606166700245),(1379,126458199072832),(1380,57128423418805974448898184),(1381,14765605011),(1382,1139544860908757149),(1383,1139543210836074669),(1384,139102315413658),(1385,76473302842714567560478874),(1386,134706416214162),(1387,972895730300936330),(1388,114912589840528),(1389,8855274911783164182555),(1391,1080965627274182828),(1392,98416425255046),(1393,1094498968359354514),(1394,86865713946639),(1395,133605831139506),(1396,133605831139509),(1397,1094498968694898834),(1399,752166012648308758),(1401,1040455772025503878),(1402,1085497268072161425),(1403,118211594109078),(1404,1089970077414260850),(1405,14094123147),(1406,837768498281513018),(1407,1040450824424702118),(1408,810742502202261534),(1409,1139547061408456877),(1410,98967590600768),(1411,576511335140163601),(1412,1040455773099180166),(1413,133606166544550),(1414,1035945567341568064),(1415,133606233923750),(1416,139103388934314),(1417,139103388950701),(1418,8854982147564640862233),(1419,139104396050608),(1420,1139547611231781052),(1421,56630687883318),(1422,1094492917286953099),(1423,4353827965996116664345),(1424,7969961829221736317074),(1425,76473708765689469635887285),(1426,132506319184045),(1427,120959836332171),(1428,14765236363),(1429,133053390217294),(1430,14295900304),(1432,1085494517279621265),(1433,1085494518957547689),(1434,8892141388778314014750),(1436,35737886392352),(1438,1121528814205984944),(1440,1139547610761617589),(1443,35738154893344),(1444,1044962121707233446),(1445,16241279009),(1447,139104597450940),(1448,65288672696703320975310984),(1449,1121523315976298665),(1450,716156463526002742),(1451,72846488431799445993488416),(1452,119311374590104),(1453,4612235521359776063548),(1454,508942495779250208),(1455,1134993977985957921),(1456,837756402579759239),(1457,1135033558256771143),(1458,85766202204185),(1459,9150666051479267508390),(1460,9298276032309361516649),(1461,1062973769357050028),(1463,9150296691430516383774),(1464,1135039062660710570),(1465,1116991675178483832),(1467,128103306305670),(1469,1085495068780265643),(1470,9335169527061702738093),(1471,995414279334748358),(1472,124806650757288),(1473,98967590600871),(1474,9298249016208954138736),(1475,133605160050823),(1476,123615100178952994481725446),(1477,139098892509323),(1478,120959836577949),(1479,995413729243398294),(1480,136903225057464),(1481,8855148783502317183006),(1482,122407429003676895716900930),(1484,1035914781552861214),(1485,1040418383730794526),(1486,1085470326144606353),(1487,98967590625448),(1488,98967590600782),(1489,126449072070695),(1490,9187564043226314031272),(1491,1139547611231748280),(1492,1302574),(1493,4888456902748607697545472590856332),(1494,1035926881885814886),(1495,517946396499173398),(1496,67078330433646),(1497,1135043455740772441),(1498,517946396499173414),(1499,1117019159478525991),(1500,70376932425838),(1501,133605092442262),(1502,133605092892873),(1503,4058639521273291726862),(1504,508966136822898735),(1505,3800470679781707800623),(1506,139103389049005),(1507,4722659249834464370713),(1508,1139543211708489904),(1509,968367938397724810),(1511,355810761995763743),(1512,1135040162172682445),(1516,594274089419844137426158207116),(1517,1121498023584800846),(1518,463918595744325646),(1520,14942425704639981224002),(1521,90069032106221259437998118),(1522,15053106169082238533698),(1523,15168037003),(1524,833228057832972320),(1525,4722911454162711928864),(1526,133605428256915),(1527,1040455773099180175),(1528,111608014168078),(1529,8560329705971848167591),(1530,1116978473857392668),(1532,1121530463808970936),(1534,1121529913381609641),(1535,562985691509096480),(1536,8154023897611037581372),(1537,950307905725718559),(1538,576529479699906619),(1539,563014831989858363),(1540,64877025058838),(1541,1134992873239355453),(1542,508942495779258400),(1543,130304208887976),(1544,9297717507334311501850),(1545,136905506840755),(1546,1121515067961442473),(1547,626472924366146531820909822121),(1548,1121528813870096557),(1549,644062579161038879),(1551,15435948079),(1552,1121523314097250473),(1553,15436013655),(1554,9187577548526832779416),(1555,1085495067505139857),(1557,1080912294382583840),(1559,132506319282349),(1562,8854941606369753817102),(1563,391848354101059598),(1564,711616574175698976),(1565,545000433883217976),(1566,16107036719),(1567,1116971876787626000),(1568,8892285521011907362985),(1569,15839084683),(1570,79169132552207),(1571,1139543212379414673),(1573,15052993575241854238749),(1574,74959230563730791508213790),(1576,355810761995796494),(1577,3209999211442194341917),(1578,136349911801884),(1579,1121528813870317752),(1580,35737886392351),(1581,37783470306985980824322080),(1582,76472675437228434505547921),(1584,134702188298408),(1585,1094506666081501295),(1586,1135039059975954544),(1588,7859033637662647066764),(1589,76472675473257231524511897),(1590,86322065752142),(1591,3800385093794521276447),(1592,1085494517749383337),(1593,74961886858856304440893471),(1594,136355683164238),(1595,1139547611231264925),(1596,62870046285209169762017416),(1597,508942496047685664),(1598,9298194943326745714759),(1599,85771571175457),(1600,10604175390),(1601,1121529912375025817),(1602,1089973374069727248),(1606,15436791927),(1607,837753101829955608),(1608,9187311809207024689182),(1609,1080962878159519856),(1610,10469621793),(1611,5111711970866114490478215791067284),(1612,9187500967539676381337),(1613,10604478497),(1614,102262836715584),(1615,102262970998848),(1616,98967926169768),(1617,1089970077414260855),(1618,15436013683),(1620,4464643547224429158422),(1621,138555109113975),(1622,837756396002205711),(1623,1089973375009251358),(1624,9297996781647895527547),(1626,138554706968699),(1627,136351925067834),(1628,10200817695),(1629,86871619674145),(1630,126454038716440),(1631,1035911484024758359),(1632,1116994972370542650),(1634,85214298890262),(1635,1117019163908300858),(1636,576527830432489519),(1637,133050571571281),(1638,124258371461259),(1639,1089988770051088470),(1640,1135024762096869462),(1641,1089973374606598168),(1642,1080981568514555993),(1643,963872585039945786),(1644,1094492917622554763),(1645,1116971880478531599),(1646,9297870667660967288857),(1647,8855148809891132743705),(1649,138553901154415),(1650,1135039055748030576),(1651,1135043453794582643),(1653,133605428486346),(1654,9298276039463033086162),(1655,8929061900173704495227),(1656,1089997566144110694),(1657,1080966173405634672),(1658,1090003063702249584),(1659,1117024663345430617),(1660,1116994970424639603),(1662,1117010367815032890),(1663,1135039057291722886),(1664,508963388580814862),(1665,4464621008332886638617),(1666,10604445729),(1668,102264782405665),(1669,133605495578802),(1670,55616380669045303061651592),(1671,1139544310817661106),(1672,56825306493165181198278796),(1673,102262836715598),(1674,86871888109601),(1675,10603839521),(1676,139102315061402),(1677,126454441230369),(1678,711649014735487009),(1679,623996737628375285744263356448),(1680,1139547059998621724),(1682,76473708765689471380701358),(1683,9150679567770338803846),(1684,9335137993064728445102),(1685,126456320352314),(1686,4888595568657767060404891605606545),(1687,138548934844480),(1688,851282596570955932),(1689,133605830647955),(1690,138546720129083),(1691,9297996769549978296335),(1692,594258977035212479503878324254),(1693,8707773032182098280586),(1694,65289853522512868277403784),(1695,14765670539),(1696,4243016880121228550169),(1697,1135039062661112013),(1699,74962256293718157952106630),(1700,515044717463179285298995609736),(1702,8966158070098450612428),(1703,9187564043226314383574),(1704,720663362091008142),(1705,972895731106586825),(1707,534854175943384603354314457224),(1708,6862891440529069260833),(1709,9187577559522083528914),(1710,74960263297668294092652576),(1711,118761685377159),(1712,9297807599670978142223),(1713,4612230989720387510303),(1714,9664315425),(1715,9298275941595289616416),(1716,9297807601873021796384),(1717,8892168412026620747834),(1718,508957340729876511),(1719,9187573055923462799541),(1720,75264524538501884481355806),(1721,15435948096),(1722,132505983885485),(1723,136354877857856),(1724,15436013646),(1725,102266997989527),(1726,508957340729597977),(1727,131956831346800),(1728,968386083560824967),(1729,1085497268139434189),(1730,1085494517279613073),(1731,65289927079803932852248712),(1733,131951999197214),(1734,52896334436872588398477345),(1736,247715573772009497),(1737,1040455773166362759),(1739,508942495712141337),(1741,1044962121572753543),(1742,85214298890254),(1743,138551015473182),(1744,9298001254454955204623),(1745,1035949424760234184),(1747,2914833287466285522969),(1748,8854788471889406058528),(1749,1080949679992610849),(1750,1116979577060073505),(1751,86865781112865),(1752,139104395788476),(1753,4482848325663525781442146834940040),(1754,508957340729876509),(1756,16644980855),(1757,265729972281516046),(1758,950324398467506246),(1759,896281202939060246),(1760,950324398467506198),(1763,4353895519991332724758),(1764,83015275634702),(1766,914291202865094670),(1768,121504625459232),(1769,8928800659505855479855),(1772,66496823744058005491163275),(1773,391843406231584782),(1774,66496823753066854013345931),(1776,4058639521273291857951),(1778,941312800562167878),(1779,120959836577951),(1781,114907085996064),(1782,968361341193633856),(1783,9335174030111238922385),(1784,1139547609688113333),(1785,7674696810111240904840),(1786,9335137963375833579550),(1788,1139543212043935917),(1789,139104597115068),(1790,1121498023584948377),(1793,8855274888140710928435)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x177c19080c31041 0xbc669801b0bb6 0xbe01a84950bfe 0x20841a68bc11549) (w 0xbc657875700da 0xdc28b851f0ebe 0xbe2ef801b0bb6 0xd630180831181)) (q (w 0x12c201bc29f1549 0x22a46d8406d8c06 0x5c617288ec8187 0x484092839b1245) (w 0x84e09f8168837f 0x592134c4e3099d 0x294051415d82ba 0x165c49785d28147))) (q (q (w 0x149438f40a58b9a 0x5961798b410b32 0x11fa136c4450fd5 0x17ba140c47b1162) (w 0x66c35d42878f8e 0x175c35f42c98de6 0x16c400a43038d86 0x9ec37443099772)) (q (w 0x9ec3bb43598dea 0x21943c643bb8f6a 0x10361ca845487a3 0x1eba228c5a90fc1) (w 0x19222ac75d0bb2 0x2d743af449d8106 0x106c4408468899f 0x2c7a234cbf918ae)))) (q (q (q (w 0x32c0e54531889a 0x167622584b28aa3 0x2c22f7cd030f21 0x29a42fe45fb8376) (w 0x25c2266c4cd0b3e 0xf7c01a460783de 0x165c6fd403584f6 0xfdc568460f86ce)) (q (w 0x180c5f5461586ce 0x191627b85628c4b 0x30ea326cd8106d5 0x13c441c46618896) (w 0x1c3e68c8c9a8cc7 0x227a38fc1091971 0x14fc14547318922 0x1d160da8ddc8517))) (q (q (w 0x37822e1c6270b85 0x66440746278a7e 0x5ee0ba817a8f0f 0x368a3cec97517a1) (w 0x16ac5d847dd86ce 0x70e0e1863c8fc3 0x178231ec5b10989 0x18842e245e18c52)) (q (w 0x1f961b38d2c8c53 0xb12202c1b90809 0x18ac2a542c5858e 0x152e0dc8baa858f) (w 0x1f92228c62108a1 0xbcc1db462187d6 0x18ae2308b86876f 0x22b23f2cb5d1751))))) (q (q (q (q (w 0xce45c047ed83ca 0xf7c51a480b867a 0xde1a48036902b 0x1a40dc8e10dc9) (w 0xdec0e74821852e 0x33645dd84430292 0x55c09348258802 0xc442fb847882af)) (q (w 0x209e06f81808bef 0x2ee2417cd610df5 0x20de2da84cb18fa 0x1c4a42fcd7b0afd) (w 0x325c0b64861857a 0x21f6327876890cb 0x2b8a440cdad0ee9 0x206c37c40b38166))) (q (q (w 0xb2e165873c9113 0x1d2c3b882e70f65 0x1dd458a86b4913f 0x1f4c61d48ad8ede) (w 0x22be69c86f88fa7 0x22c639e85b70eb9 0x936155824d13a9 0x361a45ac0f71a19)) (q (w 0x222460648c18fb6 0x17bc35b48d78dd2 0x9ec46b45ef8f1a 0x1ada470c6f511af) (w 0x20c3c64895912a 0x3dc06848e58dea 0x1b3419a876481a3 0x14ec3d6486990d2)))) (q (q (q (w 0xab42bf48eb8f22 0x145c5e048f3880e 0x11ec466847e91ff 0x14346078514919b) (w 0x52c0a48708920b 0x1d2407886f29223 0x1cf42ed874c922f 0x8fc01783449247)) (q (w 0x144430088fb00b6 0xe9429284911296 0x34243f5492f996a 0x24bc4048a8f0ebe) (w 0x6c2ed8445196a 0x1254594802e926b 0x2004288402f996a 0x24d649a8b2a9003))) (q (q (w 0x33d2252c19b0949 0x2d3c28b8b2b12f2 0x172c15f8ac309c2 0x32d42cc89351442) (w 0x149c69885ce9277 0xdac33385970c1e 0xbc4978935196a 0x32d45888cee92bb)) (q (w 0x4046574965897a 0x100c66981d71afa 0x33d437184d71796 0x3212112c2251656) (w 0x2f7403880790156 0x18042408225199e 0x2594650823f0482 0x2c4c29383df154a)))))) (q (q (q (q (q (w 0x12f46788cef1656 0x13c41ca839d09f6 0x24ec49a8cb512ba 0x36d43a9422599ea) (w 0x6c120c5db0d9a 0x14c226bccf5005e 0x21ac55744fb8c16 0x180c1208b4b0ee6)) (q (w 0x2cac67a8481005e 0x8fc300821f154a 0x32d449d8cef0a4e 0x1d4c0d584968483) (w 0x1b3465a85270c06 0x125e017801b0bb6 0x33d424b848109ad 0x2a9449d8cef1656))) (q (q (w 0x2b5c4c38cce892f 0x32bc23e84dd03c6 0x33d449a8497069a 0x2cac1d483a1044a) (w 0x33bc29382410a22 0x11f64918cb51276 0x11f412084bd0a1d 0x32d449d8cef0a4e)) (q (w 0x176c3b9424185ba 0x9042e9447d8ea6 0x2caa120c225126a 0x18040d784810c9e) (w 0x125e23e8cd3196a 0x16c0a9834d0459 0x135e2848acb08f6 0x9bc6578071101d)))) (q (q (q (w 0x2d745524531869a 0x176c6ac45318a62 0x14c2407c02f1696 0x248c67a860109ae) (w 0x334c103820105ba 0x32d401781db1a62 0x90417a847d101e 0x172c2f9849689af)) (q (w 0xbd41128cf5126a 0xbc12081db1a62 0x8942e984d7196a 0x37443004225926a) (w 0xf5c4cf8c7f1256 0x199c1b3894114ca 0x24ec112851f08fa 0x180c65a892f005e))) (q (q (w 0x894404885c844b 0x32c2120c4f506ca 0x2ab43a8447d8a46 0x1b43e08d64892f) (w 0xf5c5de801718fa 0x24fc42c855b0742 0x32c465082950492 0x13d4112860d040e)) (q (w 0x135e2ec877680db 0xc72298c68d1a12 0x1e403b8aa5069a 0x203e3018d6880f3) (w 0x26c41f58c271961 0x1d5a435c4f506ce 0x203c2ec8697160e 0x11f4532480f8c06))))) (q (q (q (q (w 0x2a3c2e9806d05ea 0x13d41b2880f0a62 0x1b6120848110d6 0x15fc23ecc7d1b79) (w 0x111422e82b7002e 0x163c2e585cd1446 0x182c27a824100da 0x1f1c394406d844a)) (q (w 0xf0c6c142418832 0x172c526858d0936 0x32c2298c2250482 0x16342c7836b1aea) (w 0x173629884f7044a 0x17c394c837002d 0x191c25a8263045a 0x180c38b8d751506))) (q (q (w 0x13ac22a84e10c1a 0x1c5e03682250a62 0x12d46bd843f0e51 0xdac1fe87350afe) (w 0x183430185cf0e2e 0x14c4275845509c2 0x173603682250b9a 0x182c38bcc7d1389)) (q (w 0x16c49883f1002e 0x191c131822d00be 0xa1c393836b127e 0x13ac2e684450832) (w 0x20e403682250a62 0xee427f406d80da 0x27ca298c1dd01ba 0x1b522e6c60b0c1a)))) (q (q (q (w 0x17343d4876f1b6a 0x5c125830d096a 0x2174270838f09e2 0x325402b45cd844a) (w 0x39435d47278c06 0x1c9c543842f0e92 0x32c40940e588de 0x392393c81d08fe)) (q (w 0xc34282872707e2 0x119422e8017184a 0x182c2e6844514de 0x8942c5806d0902) (w 0x12541128b191072 0x2b0c24a834481cb 0x255c00b45cd8bf2 0x37cc347472788ba))) (q (q (w 0xd5435a468f831e 0x17341a1868f0e4e 0x180c23283930736 0xb7419088390902) (w 0x193c12545cd81ca 0x180c1aa84810ee2 0x63c6f981a886ab 0xb74190806d06aa)) (q (w 0xd0c42e839d072a 0x162c2e6895910aa 0x89441c85f91586 0xe6442440e581ca) (w 0x20e40728ba706ab 0x176435940e5844a 0xfc405943998d86 0x159c305843307ea))))))) (q (q (q (q (q (q (w 0x183432e89ab044a 0x79c26540b38c16 0x159c30680b30ce6 0x228c55240b3844a) (w 0xfd6305860d069a 0x3c463e80b308a9 0xc7400b860b092e 0x5c63e849707ea)) (q (w 0x1384278838f08aa 0x1152059c0e5044a 0x183425a84bb0996 0x6bc26b43f58c16) (w 0x1da2219c3991a12 0x1ef2265c77107be 0x1f6463e801708ba 0xfca2e6c22506da))) (q (q (w 0x34d43ab43f38752 0x1a3e37083988cbb 0x5a393c0b30ba5 0x119422e839909f6) (w 0x39405985cd0e4e 0x257a059c0e5092e 0x176436e87770776 0x1004230843e89f7)) (q (w 0x37c0788399002e 0x4cc43489fb178e 0x125c18e8c9b0eee 0x180c27d8aa5069a) (w 0x29342ec86dd044a 0x13ee072806d0166 0x1c9e32e864f18c9 0x1c9c394c1ab0ea5)))) (q (q (q (w 0x120427d8a4d0d9a 0x13ee05980e500da 0x197432781ab0eed 0x31942408a4d0dba) (w 0x1c9e07285d900da 0x634044808519fd 0x203e09e810d01a6 0x9ec40782e902d1)) (q (w 0x4f4033834d154a 0xbcc18e86a70e46 0x10cc0d081b105ea 0x3194301818f0eee) (w 0x1764632864f05ba 0xd9403684810936 0x197439380b306ce 0x1ef400b40b381ca))) (q (q (w 0x1972174c36d18fa 0x1b463284810c9e 0x214254460381ca 0x3e407a82450e0a) (w 0x203c033812302d2 0xbcc34b8cb10076 0x10cc0d8846505ea 0x1b34526813d0ea6)) (q (w 0x1b4301818f0e52 0x10ce27d80e50166 0x1d5a254c1a10ea5 0x10cc18e84a90c9e) (w 0x2cc0368c650902 0x163c2e5406d81ca 0x2ce11284f510d6 0x11d2072c3df0ebd))))) (q (q (q (q (w 0x1b4219c60b08fa 0x29b42308017088a 0x11f654783a5044a 0x10ce03683a50865) (w 0x1912254c22517fa 0x12a400b44fb8522 0x2aa438b44a99962 0x182c001822d0c07)) (q (w 0x180a116c3a5002e 0x182c11681d500b6 0x11ec5658017044a 0x1b41d2847507e2) (w 0x111423e8cb10952 0xfd2116ca8f08c2 0x304c2be43f589c2 0x8942c784330976))) (q (q (w 0x118400b822d08ea 0x1b454783a5088a 0x10ce2c78312845b 0x11f6116842516b1) (w 0x109455f8c7d0d1d 0x125c112847d045a 0x11f61ef8c64845b 0x12a634b85d90d4d)) (q (w 0x8b400b82d119d5 0x1602116c06d044a 0x11e457080c5039e 0x10044d983a9087e) (w 0x27d400b460399d6 0x1b432e83a10c06 0x12ec116822508aa 0x37944a04645844a)))) (q (q (q (w 0x16341b5864518ca 0xe941d0860d0afe 0x12ec17485050cba 0x172a322c225045a) (w 0x15d4347c3f5045a 0x89425d82e90c8a 0x2cc23e4575845a 0x1f041ea80790952)) (q (w 0x19741d0822d0c1a 0x31f427885cc80f3 0x1b41168603002e 0x1e61b58079044a) (w 0xe9411285750e6a 0x2cc1fe80788167 0x11d203cc3a5044a 0x113403c860b1b7a))) (q (q (w 0x1b41168603002e 0x1b72059c399044a 0x72a23ec6cd0bb2 0x231c53f84df03de) (w 0x1f642758aa91432 0x2b2c17485758976 0xdb403c82e988f6 0x894036822d0166)) (q (w 0x8b41b682e88167 0xba603c822500da 0x15f22e6c1d91961 0x49c658858f0576) (w 0x37f45a9801d004e 0x15d4463844f0396 0x89425d8a6d1552 0x2b2c23d80b3045a)))))) (q (q (q (q (q (w 0x14ca00ec06d00f2 0x49e1218dfd0082 0x180c1be83650a1a 0x1e423a80b3045a) (w 0xaee00e822500da 0xdf618e8d371bb5 0x32c427f858f0ba1 0xaa27fc22d044a)) (q (w 0x12a22bac0f90122 0x191603880771202 0x60406f81570251 0x15d418e81530c8a) (w 0xf1c27f81e90066 0x37f41b283bf1506 0x14342278243024e 0x2b2c059822d0576))) (q (q (w 0x1e423a847b025a 0xce00e865d00da 0xba411683f50ba1 0x1b403c84750ae6) (w 0x2f0c5524127844a 0x49c6fe8497043e 0x180c00b8033096a 0x1b40598225045a)) (q (w 0xce00e84550cba 0x49e01681b70245 0x1f041d6835d0cc9 0x15cc174868e82af) (w 0x894036807908ea 0xce03c80330a2a 0xcc0ea81d70b99 0xce03680791596)))) (q (q (q (w 0x2cc1168c830449 0x2a9449f826e8167 0x2c24b81f506fa 0x8b430180170166) (w 0xc00e812d044a 0xcc02a805b0296 0x2e03c806d08f6 0x2c28a857312b1)) (q (w 0x11ec23a803300b6 0x1e4112806d045a 0x7621989048017 0x235423a85891b81) (w 0xd1418685050c16 0x11140ee82ab049a 0x256453d8017151e 0x8942c589d50a4a))) (q (q (w 0x14c2019c00b00da 0x215415f80dd06aa 0x2754155851f0066 0x894036800b049a) (w 0x2a0458d89168017 0x27145cc842f138a 0x16e27186288067 0x147425983dd17c9)) (q (w 0x12c11881c280db 0x5a025c307060a 0x1e6222844b170e 0x2a4a059c0d30425) (w 0x48a0c0c4eb0482 0x320e1c1290582 0x14b448141d5840e 0x7d62c5895883d3))))) (q (q (q (q (w 0xa44060421390aa 0x8b60d886a4844b 0x356a118c005124d 0x18c2121c93114f6) (w 0xb7c1718ab5042e 0xa8607582a0842f 0xaee59e83bf12d5 0x2152160c3890aa5)) (q (w 0xaac42481f5057e 0xba625d8d328557 0xc1e35481ab0d69 0x23b21aac7311011) (w 0x1dc42a38bb90ad2 0x161427087771032 0x115c28c862f0b8a 0x115c28c84b307ae))) (q (q (w 0x1cfc3ba86b50e3e 0x3f4384437d8cae 0x86c14c438981ee 0x147c57a43c78b0e) (w 0x1a141ea8771158e 0x1ddc2ec884a87eb 0x1a6458381a9092a 0x2eea219c4810a32)) (q (w 0x20e41fa84ff9bda 0xd2c3a985d90eee 0x2444203847f0742 0x10cc04480850e12) (w 0x1dba1fac0710c1a 0xffe3b5851907fe 0x21c427f88351771 0x224042808d1222)))) (q (q (q (w 0x22ec049408d8a32 0x1da41fa808d07fe 0x24e58683d4811b 0x234219c34d10e1) (w 0x8c26f8092811b 0x23c38488710042 0x11ec23c83a1080e 0x2363b48071011a)) (q (w 0x2a943b78bc30e7d 0x12d425d87690122 0x23e3b58003011a 0x24e43884c707fd) (w 0x24c298cb0b0edd 0x244401080230122 0x12ec465808c8123 0x2346b983fe811b))) (q (q (w 0x2c7427f408d8122 0x2462008a451222 0x1da402c83f508f5 0x1d4a049c091011a) (w 0xfd423c44d789ae 0x23c0498709080e 0x23e048808d0ed2 0x24e34c83a112f9)) (q (w 0x1dc41f18bdd0a61 0xfd404984750fe6 0x1d4c34c85d90eee 0x53401080230112) (w 0x234306808f1222 0x1c43b480910ed6 0x23e6bb8bb8811b 0x30da048c4011489)))))))) (q (q (q (q (q (q (q (w 0x1dac04686e900e2 0x16d454340938122 0x13142558bdc87c7 0x1da4563873f01e2) (w 0x2443b585b50126 0x2c2c3b7808d0dd2 0x8603880210046 0x24e02a81410e11)) (q (w 0xffc04a8349193d 0x34643bb8d730042 0x24c046847f00b2 0x16d43ca40938042) (w 0x10943748ac70e7e 0x23404983f1098e 0x282a049c4c7084a 0x1ba4038873f1936))) (q (q (w 0x2bba049c093011a 0x20d4584829d01e2 0x1c2420385810e7e 0x24c3b784bb1196) (w 0x2343748021084a 0x31c1748bba8127 0x12ec4658ae70e12 0xfd6049876b0042)) (q (w 0x1641c48d0502fd 0x1c45dd891b01be 0x24c3b5808d0dd2 0x1c240628872811b) (w 0x1004010808d00aa 0x861fa80930ed6 0x1342046c519011d 0xaaa047c1e50a7a)))) (q (q (q (w 0x7fc5d24093849a 0xdaa0ffc90b167a 0x11d2155cac514de 0x10041f78ad9077a) (w 0x16743ba43f5977a 0x14642ce43ff8a32 0x12ae2258dea884b 0x632268c4250ed5)) (q (w 0x48a27fc08901f2 0x68437a45318822 0x15a66f983468a8f 0x2e442e7842106d5) (w 0x16d60058ab28aeb 0x1592298c4170a61 0x2ae44d945cd8a7e 0x136c1078b668ba3))) (q (q (w 0xe7410885028c53 0x140e271898a8423 0x17c2317c5370da1 0x3a2a2c61d0a8a) (w 0x2baa2f8c10101fe 0x2eec4128149029a 0x17c40a58afa8c3b 0x16e400f84010c3a)) (q (w 0x16b440285b3002a 0x4ec042818c8be3 0x2bcc21c8ae28c8b 0x19761b683d48873) (w 0x19962d685f10df1 0x90c53d858d1a99 0x100430e81871262 0x16cc00a85b9003e))))) (q (q (q (q (w 0xd8c1b542438be2 0xd8e15d8a7b1402 0x18765c18b811215 0x81c30e828d069d) (w 0x52347cc571ade 0x136a38bc5b30976 0x13ac38b871f97e6 0x7c2d9801506c6)) (q (w 0x10d44c747238b72 0x163c5fc82b70afe 0x1c8c148828d0c3a 0x7c27583630d1e) (w 0xbec2d980150b72 0x29cc1b5458f8486 0x164c47d8a250aae 0x9944308b731a1e))) (q (q (w 0x155e1a78a850522 0x854289873306d5 0xb4c428468f94b6 0x7c2ab8cab0d1e) (w 0xbec2d980150b72 0x9c412185ad0b1e 0x33b2169caa50e2e 0x5416984011072)) (q (w 0x1c5c52d858f0b66 0x2dca169c5b9003e 0xb4c148828d15d2 0x542dc801f0e2e) (w 0xb4e2d6858f0b66 0x10045758d3308f1 0x16cc00a85b9003e 0xa1a2abc71705f6)))) (q (q (q (w 0x3152169c55705a6 0x37c1ba8a4d0942 0x1be416989490f7a 0x16b42c785570486) (w 0x16cc00a85b9003e 0x32f423083728487 0x16dc0cb81a50de6 0xb4e40285b9003e)) (q (w 0x158c337824903a9 0xb0c5c383f31282 0x13d4421845d0b96 0x126a0eac401149a) (w 0x214c1b283671106 0xb4c2a481d50802 0x16dc30281d50daa 0x10042408243100a))) (q (q (w 0x16cc00a85b9003e 0x1f1c5de885283ab 0x16e400f840103aa 0x75612185b3002a) (w 0x163421f885f0b9d 0x20a2124c36b07f2 0x276c53d42d389ee 0x20140ea85b9003e)) (q (w 0x7c20086030486 0x7542d980150b72 0x11641fc885283ab 0x354c429424386ce) (w 0x33ac24084ac88b3 0x18142228a7b074a 0x35fc2db878b07be 0x16cc00a880503aa)))))) (q (q (q (q (q (w 0x193a2a4c5b9003e 0x19bc39c80f70592 0xd9442e849b07e6 0x180c42986e30902) (w 0x1e2c2a48949170e 0x100440281d51afe 0x16cc00a85b9003e 0x7c40282430b6e)) (q (w 0xb262d980150b72 0x10ea2a4c1b50c89 0xd2400d41138226 0x163e1d0897e8aaf) (w 0x2be20c9c1930b8d 0x44437b45ad8566 0x1afc39b84670e9a 0x4463b986bf035e))) (q (q (w 0x1802233c4951719 0x1dca2e3c33d0a5a 0x2ee43c78737006a 0x146439b80150a72) (w 0x1816526816a806b 0x8c033862115f1 0xfa405780b106d6 0x1cda058c1b9005a)) (q (w 0x4743a646458d3a 0x4765a5814f08fe 0x4a40e1863b0161 0x233420981b90fb6) (w 0xb423f828108f6 0x4743388d9d0222 0x20c5a58ccd0a2a 0x12f454187370f1e)))) (q (q (q (w 0x194465a80350f62 0x253433840b18c8a 0x2264429411d8222 0x4443ed811d06ee) (w 0x10f208ec4030ce2 0x1e6c3ed811d0cba 0x2c41d083a90946 0x1cdc3c780830222)) (q (w 0x191425e8a830f56 0x1332058c0350f62 0x3284280839d0672 0x147c40c8d2511a6) (w 0x2c42c3821b1012 0x12f454185bb0222 0x2d2c3e680350f62 0x1e3a058c7370f1e))) (q (q (w 0x37c066cb4b019a 0xb9c62d851c823b 0xdac11586468503 0x100c1fb83750ce2) (w 0x111421f844112f6 0x14643dc8cb50502 0x3c43cd87731696 0x1914328811d0e9a)) (q (w 0x2c406680350f62 0x6c19c8b22819b 0x147c14a8af91206 0x2c406685870436) (w 0x6e2dd80350f62 0x14641fb859d0f35 0x6c4cf83d71696 0x11fa058c0350f62))))) (q (q (q (q (w 0x4766ce80cd9b9a 0xf5c3c780830162 0x19145a587370036 0xa541db8af88037) (w 0x3672058c5870436 0x16b455b42819696 0x107c1ab865f097e 0x1b6424d83350816)) (q (w 0x1cdc3d187810e32 0x1ee43b98b4b0a32 0x1cba1cec111151e 0x6e452684050076) (w 0x2a4c25e8c2f073a 0xa0423c8931151e 0xf5c1ec83dd0162 0x2d2c39b8083023a))) (q (q (w 0x1914328800b02ea 0x1ec400d87b70222 0xdaa140c78f006a 0xfdc54a8a29016a) (w 0xf6c3db879b08c2 0x1ec400d811102ea 0x1e3c0418281006a 0x37bc05840b58e6e)) (q (w 0x1edc00580b50a3e 0x1ec432286510036 0x2e5200dc111006a 0x12c42ee8387081e) (w 0x2ee44be83d30966 0x1e042ef878f0a7e 0x2d2c28c80150f46 0x1cdc00d86a300ea)))) (q (q (q (w 0x17a41ab403587ae 0x374c03ac2790962 0x5417d80350f72 0x1dcc5a585190e6e) (w 0xd61eb801b0d46 0x69c36c802f1ba5 0x146400a80350ec2 0x6c351877304f2)) (q (w 0x8d413e40358e6e 0xb0420785e50766 0xf9c43c85c311b6 0x29441e340b184f2) (w 0x1ee205ac51f0b0e 0x12c424080b500ea 0x2ee405887b1006a 0x2d2c00d86a3002a))) (q (q (w 0x1e0439b85190ee6 0x1cdc34e801b1996 0xf1c5678b7c802b 0x5600a81588037) (w 0x5201ac3b10fdd 0x2f2446f40158aae 0x2644275854c80eb 0x2d6105899a8163)) (q (w 0xa7a088c519178d 0xd1a0acc6e91a0a 0x14dc35e427d9832 0x6cc4c142818d6e) (w 0x2a0c55f41b380ee 0x14fc35b42c18976 0x521abc34d0d5e 0x32345dc43879616))))))) (q (q (q (q (q (q (w 0x4160828548873b 0x52124ca7b0491 0x16e43f4430d861a 0x2c2a1d8c6b10d72) (w 0xdc40c686bb1536 0x1ab4216808906da 0x34641bc899907e2 0xbc1cc800b092a)) (q (w 0x4f41ab834b0762 0x1ac435c85b9020a 0x63c3468cbb060e 0x22435641058d6e) (w 0x62c57b818d0806 0x1b0c2d98c068317 0x2ca41f98495002a 0x4141a58d090316))) (q (q (w 0xc1c1ab86b1027a 0x4160c7868d1976 0x180a0c5cae70029 0x1dc3a143078556) (w 0x2f743d643578d2a 0x7a1bcc79119b6 0x160400a43b197ba 0xede078801e8767)) (q (w 0x2d221e3ca7b182d 0x29ec51043db89e2 0xf9e28c882c87bb 0x3012118c2310029) (w 0x35bc30e440f8a32 0x83c09544139322 0x5660ac8768885b 0x1ad2251c4fb1549)))) (q (q (q (w 0x14641ce44bf820a 0x133628c89fc873b 0x13ee28c85370aa5 0x258a28ec3291119) (w 0x12a2abca6b0b2a 0x12e0fc82a305be 0x14ba1e6c3cd02fd 0x216400a452f8a32)) (q (w 0x165628c893c8b03 0x25ca2cec5190c45 0x100400a45ad8a32 0xaa615480148803) (w 0x522c9c5930029 0x15fc00a457d8afa 0x12ee25d80148aff 0x522d0c5670b41))) (q (q (w 0x15e400a45bb900e 0x15ce2b980148af3 0x12ca158c5670561 0x162c00a44b38a32) (w 0x170e28c85c48b17 0x522e0c5190b81 0xff400a43f987f2 0x10262b3840887fb)) (q (w 0x17aa203c4070029 0x14642a745c58a32 0x177628c85ec8a9f 0x12b2258c5190961) (w 0x163400a44ad8a32 0xab615680148b1b 0x213a2a9c5190aa5 0x246c00a45e58ace))))) (q (q (q (q (w 0x12f62b384bc8bd7 0x522f6c5671265 0x277c00a462392a2 0x191628c89f88c77) (w 0x52328c9d50029 0x159c521465d94d6 0x1a3653080148ce3 0x52347c7d90029)) (q (w 0x25a400a469d929e 0x1ab64db80148d47 0x52357c5671525 0x1ef400a46b98e76) (w 0x1b6653b80148d7f 0x216a33bc5670ced 0x159c52b46f78ace 0x1c6628c8a268e2f))) (q (q (w 0x52391c9990029 0x2ba400a472795d6 0xc4e18980148e53 0x69a397c8fd0029) (w 0x159c54841a78a32 0x184e2b386128e6f 0x5239cc5671605 0x26ec00a45a58b4a)) (q (w 0x1d365c380148e77 0x2df22bdc57b0029 0x159c5c247618ace 0x1dce58c80148ed7) (w 0x167a399c7330029 0x287400a459f8ace 0x1e3e57180148f03 0x5202fc05f0029)))) (q (q (q (w 0x2ef400a47959326 0x1e8e5dd80148f37 0x521d5c3ab0029 0x212400a438f871e) (w 0xee61dc80148f57 0x523d8cbed0029 0x146462642e185c2 0x1ee663180148f6f)) (q (w 0x12ba3dec5191219 0x159c65144af8a32 0x129e28c84a68f83 0x31d22d7c5670b5d) (w 0x258c00a47d98ace 0x1fce2b38cb48fdf 0x523cec5670f39 0x159c692480799b2))) (q (q (w 0x15e28c8056901f 0x52398c5670e61 0x159c65748139a4e 0x20966998014903b) (w 0x52414c5671b71 0x31dc00a482d99d6 0x210e6b78014906f 0x2a32424cd4d0029)) (q (w 0x304c00a484b8ace 0x21462b3890e909f 0x28a21e7c3cf0029 0x146430b48538ace) (w 0x215642e80148c2f 0x5242cc56715a9 0x15dc00a485b961e 0x215e2b388568aef)))))) (q (q (q (q (q (w 0x1b1a01fc567007d 0x146418446c78a32 0x18ac00a43098ace 0xc0e2b383028c57) (w 0x233239ac7350029 0x159c497485d8ace 0x936126801490bf 0x52109c2130029)) (q (w 0x23c400a46038c06 0x21ae2b3892290c3 0x1b20fac1f50029 0x159c017406d8a32) (w 0x1e603c8014805f 0x521f9c3f30029 0x7400a487391e6 0x6062b38180803b))) (q (q (w 0x52174c2e90029 0x8400a42ab8556 0x21e628c8cc88043 0x16f200dc5670035) (w 0x10e400a45bd8a32 0x24e04980148873 0x194a451c9490029 0xfd400a45198a32)) (q (w 0x33e2b380ce87eb 0x521b1c3630029 0x90c00a45d18ba2 0xd562b383548487) (w 0x52048c0910029 0x342c00a4567912e 0xb0616080148ca7 0x52124c2490029)))) (q (q (q (w 0x104c00a4307860e 0x225e64180148827 0x1a6200ac5570029 0x1fdc3af4557987e) (w 0x22ee61e85648d33 0x159243bc1b910ed 0xf5c25848cb994a 0x236e4148564919b)) (q (w 0x1d5a476c4810231 0x1d0a478c75f0fd6 0x7f42b248f38fd6 0x240622288ec91fb) (w 0x24160cb834b0dc9 0x69405d89a714f5 0x1b2c22284610d62 0x139c1f289ae8177))) (q (q (w 0x69432f81d2834b 0xd543a5873f04f6 0x1d3c3a086ff0e8e 0x122c24484850ea2) (w 0xd2455286cb04c2 0x2ee36589050176 0x18041a283a5146d 0x149405d890111f6)) (q (w 0x236a0d2c6cb0356 0x6943a841d383fa 0x7f453d88da834b 0x1b2a05dc0bb10d6) (w 0x1cfc05d81a50b46 0x20220d2c6930177 0xf5c3a581a51462 0x23cc24084450966))))) (q (q (q (q (w 0x6ac39f41a5888a 0x69636581a504c3 0xda41d284910ced 0x1114525873e87cb) (w 0x19da0d2c1a50d96 0x1b92242c4750822 0x16743a8448993f6 0x2ec00f85b1034a)) (q (w 0x68439f40bb83fa 0x1d220d2c6e51202 0x1e6c347801f13ea 0xfb43a1840d0716) (w 0x139e3a583a1076a 0x139c46a895f0d95 0x1cf424b886b04f6 0x139e3a5834b0e7e))) (q (q (w 0xfb22cec83b1469 0x1e6c1da86031012 0x6bc39f43b5905a 0x6c439f45a38d62) (w 0x2a40318b548cbf 0x1f843a74693831a 0x23561308a708d63 0x1c02480cdaf0e7d)) (q (w 0x2140448a9d009e 0x174c1f3409d813a 0x3ec08784e70416 0x634392829b15be) (w 0x14dc04e834d18ba 0x3643a1899f0e96 0x2a1456f8128821f 0x5845aa834d1252)))) (q (q (q (w 0x3644cf810f0276 0x146c1038120821f 0x1d141a0834316aa 0x274053810f02e6) (w 0x58c4948126821f 0x2d540c68a9d02be 0x27604e810f00c6 0x4842ff82070b91)) (q (w 0x57c0b18b55024e 0x2a43498063153a 0x1d22087c09d015e 0x7c26e874b1a02) (w 0x1a43ed89450ac6 0x48c1038201041e 0x34c686851b02d6 0x2a743808c5d18d6))) (q (q (w 0x214044874316aa 0x27604e810f00e2 0x2a7462e8c6b0a35 0x240404e802d0072) (w 0x1b2a04ec8d5031e 0x168c04e810f84c2 0x58e32f8694813b 0x2d54480409d813a)) (q (w 0x83e0c781738242 0x83c0af86931201 0x43c0c780a900c6 0x1cfc27f8dae84c3) (w 0x63c0af80d30e02 0x63c0b9810f00c6 0x2d520b9c10f00c6 0x1f1c39f8daf0e8a))))))))) (q (q (q (q (q (q (q (q (w 0x43c0c7812b0242 0x9141a583468537 0x15d4358801e87cf 0x6343e383bd01f6) (w 0x4f4087818f02de 0x36bc1f3834b092e 0x1d0c3a5873f0a6e 0xa6c06c80d7133e)) (q (w 0x63c1308173014e 0x1c020b9c10f013a 0x2404130c0850112 0x6940b5429b81a6) (w 0x83c042806300aa 0x5cc087818f0256 0x15608781730536 0x29c054899f15bd))) (q (q (w 0x98409c887682e7 0x223c6d7834d02e6 0x11843ed80690e7e 0x46c087818f08b6) (w 0xafc2b441a580aa 0x4e40c68d11153e 0x36bc08d81150696 0x154087809d031e)) (q (w 0x91405141158e7e 0x29c05481730f8e 0x4546d7834d04c2 0x46c087818f06d2) (w 0x159208ac73f00aa 0x200c1a5811b892e 0x454107ca8f1b5e 0x1cfc0d281fd013a)))) (q (q (q (w 0x454034820e822b 0x7f4087809d0e7e 0x13fc3804115834a 0x2d5409180d302be) (w 0x43c0318115031e 0xd1a0d2c73f1b5e 0x2d44688820f848a 0x21409d80a70696)) (q (w 0x2740c78daf16aa 0x4340d28115021e 0x36ba02ac73f00aa 0x43c0c780551aa2) (w 0x2741308dae813b 0x63c02a812301a6 0x15639f810f022a 0x98454e80d30c09))) (q (q (w 0x43c0c7873f1b5e 0x15404c802d0076 0x27615f82f88133 0x42c5aa8a4d0e89) (w 0x1cfc6d78a9d031a 0xb401d810f031e 0x168c0b1809900aa 0x26629d856480ab)) (q (w 0xc84061410b8e86 0x43e29b811a821b 0x32da08ac3a51719 0x9145e4416383aa) (w 0x14b40d2c24d0ee6 0x20e43cd81e8849b 0x93440281630b8e 0x7a62d985b9003e))))) (q (q (q (q (w 0x9361c7879b0ab5 0x28d439683e10aad 0xde2130c44b0cc2 0x984352879107c2) (w 0x12ec1bc42619206 0x3340c181bc8537 0x1cb4622887113c2 0x2a9433082e71232)) (q (w 0xf5c3e383970536 0x15cc126801f04c2 0x6a455285fd0b06 0xa54146824505f2) (w 0x7a40ed81df14ca 0x20e424a852d0d5a 0x14b46fc8a64837b 0x13e20dec1bd1072))) (q (q (w 0x6f4300824d848a 0x7a42b242618a5a 0x8fc2c082608537 0x69429681bd0c02) (w 0xfac54c41a58a5a 0xa6c617800a837b 0x1592130c1a5097a 0x1841a5829b8016)) (q (w 0x2fc0f88005004a 0x2cf41a987c7051a 0x76c0ef826113e2 0x7a441c84f5037a) (w 0x962030c4950a5a 0xa343e38aa50a7e 0x13d40308a650ab6 0x234a030c52d1072)))) (q (q (q (w 0x180460c823f097a 0x1860d2852d00c2 0x694030824d0ec1 0x7a61a68c9a837b) (w 0x7a126cc1b003d 0x93444342599416 0x7a41a6826f0876 0x135426983550686)) (q (w 0x10542ae823f0a1e 0x1d4532873106d6 0x1d8412281bd0a5a 0x5ea0f4c1a500c2) (w 0xd0c19e888701e2 0x2a940308761048a 0x12ca0bdc1a503d2 0x60c0c381250722))) (q (q (w 0xbe400f817b15a2 0x2b3c1eb81db03be 0xdac20a842106aa 0x14b403a8a650e62) (w 0x6940308761048a 0x49c6ac8752824b 0x73c0968187111a 0x6a464d87cf15a2)) (q (w 0x108420a843b024a 0xea4269807506d6 0x1574288850f06aa 0x91411f81bd14ca) (w 0x1d84190833d0686 0x14b40d280610e62 0x1dd40d586da80c3 0x5ee1168774824b)))))) (q (q (q (q (q (w 0x1b320c1c53d0ac9 0x20fa0d2c7530356 0xa3455241bd94c6 0x8b627085c283d3) (w 0x170211fccc10231 0x125464d424585ce 0x9861c68afe849b 0xbe625f81af16c9)) (q (w 0x6ac36a4343892a 0x15447643538ede 0x209406387a286f3 0xe5e393838f8316) (w 0xe5c0c585770af5 0xde62228378877b 0x27b438043e78e9a 0x62c156840107ce))) (q (q (w 0x11e2156c3bd072e 0x1b9402a80df198a 0x2efa1dec4011186 0x1d0c1a48725125a) (w 0x1b941de844306da 0x100441683a11186 0x46a1dec74d03fa 0x20141ef874b1012)) (q (w 0x1d0c1d28a7b0c8a 0x100402a844306f6 0x1d340fe8445105a 0x40424443bd877a) (w 0x4b402a83bd01be 0x30aa1dec40108f2 0x1d0c1c084d30ab6 0x106c3f3836b1382)))) (q (q (q (w 0x228c2bf838d088a 0x1c0406280cb0886 0x20b423c805d077a 0x176156840100aa) (w 0x25bc365437986f2 0x52c1f9873d0dca 0x154062870113da 0xde445180df0e9a)) (q (w 0x25043a5438d8802 0x125c2b287c3100a 0x1cf44b786cb092a 0x15414f87250692) (w 0x116406f836d00ba 0xe043a187490a76 0x14141d086bf0976 0xab40e780ff0dca))) (q (q (w 0x228c1c685eb0752 0x17620083790e9a 0x19a41d183ad0c9d 0x1f0c1e980130092) (w 0x14dc02a87410dfe 0x80428d401387be 0x210c48580b118ae 0x1c4433580b88093)) (q (w 0xdac45c87508163 0xf5c058840b0906 0x1b1c24f84b3075e 0x7c02a87410e8e) (w 0x2c625d8a8300ba 0x147c35681bd06d5 0x2c205cc4bb1506 0x1243a788031076))))) (q (q (q (q (w 0x12602e84bb0582 0x46a058c4b51319 0x1d2429d82ad991a 0x3a4009874b0092) (w 0x208a1bcc05d003e 0x147c3ca858b138e 0x1cfc17f87248703 0x161c34a82710526)) (q (w 0x26425983d707c2 0x32341bc83811076 0x4c3a580490e92 0x7c074873d00aa) (w 0x20543a7401380ba 0x1543a5810f0772 0xdc43a484270856 0x126009805d003e))) (q (q (w 0x31840028b2515e5 0xff435187ef0f1e 0x12454184ed06d6 0x12ec1c3868f040a) (w 0x4c1b683710e92 0x12ca009c05d003e 0x29ec00f404987ae 0x7f42b285b11052)) (q (w 0x1d0c4048c2a821f 0x111408785d70ea2 0xe94336410f80aa 0xd9405d886b028e) (w 0x81647e80bb821e 0x27c205dc0bb03a5 0x11143a585210092 0x329405d810f00aa)))) (q (q (q (w 0x15422288f3040a 0x2ee29b875e8093 0x1c22087c5370d81 0x335c47841d38cfe) (w 0x26b4161861c840b 0xbfe148828d18ae 0xde644d8d4f1425 0xe360a4814b0e09)) (q (w 0xe8e434891d0eed 0x15921d6c2dd0b85 0x169c2b243af8a6a 0xb9c22582c6877b) (w 0x102e29b859487cf 0x376220dc27b0a9d 0x21a43a944218372 0x73c28a43a38746))) (q (q (w 0xb2445844278396 0x10ae1a68af28593 0x1ba222cc4cd003d 0x16cc45d44898f6e) (w 0x13e6164856489cf 0x2c822abc02f0ac9 0xe9433b455b94f6 0x14f43ea456986d2)) (q (w 0x15de31387788aeb 0x5b22c0c0f11811 0x16022d1ca4d0282 0x12ec1cb45818b72) (w 0x238c2e4c3490b8f 0x7541af83610bb2 0xfba0eac3490eaa 0x99417f89d704c2))))))) (q (q (q (q (q (q (w 0x2cf44f8829304c6 0x9c408642618a3e 0x4361738b391116 0x138452780470489) (w 0x11e28f855d1152 0x1d9c130810d0f05 0x1d9a0eac1d50f0a 0x16043bd42618342)) (q (w 0x1d520eac26103aa 0x176c47142618692 0x15da1afc35f06c2 0x754395835d06b6) (w 0xdac20f830683ab 0x12ec3468a830af6 0x7541a586ea860f 0x15ee541836a8aef))) (q (q (w 0x15dc25d868d0e66 0xabc06586228b03 0x18454185a506d6 0x6f40ff8b6b03be) (w 0x1bac1a685770976 0x2ccc1bf40cb83aa 0x26243898af3037b 0x148428f84bb0b4a)) (q (w 0xff418b45238a46 0x148c0ee80151166 0x147c29082ab0d72 0x754375834d0196) (w 0xd7a065c5810976 0x1d52065c0cb0b66 0x75437580cb0696 0x20644cf884c8197)))) (q (q (q (w 0x1e1428f810d0d5a 0x159400585d90f06 0x1d9c065877d0b6e 0x7561a4834d0eaa) (w 0x13840ea853b0ef1 0x1de20eac0cb0efa 0xd841ad81d51372 0x756065877d0b6e)) (q (w 0x7543be85b706bd 0x1caa0eac2610196 0xd841ad81d5011e 0x23e065877d0b6e) (w 0x1f0a065c4e10a9d 0x1dfc3bc835d06b6 0xb0435c408f811e 0xe9444c847883ab))) (q (q (w 0x23e047874084c3 0x1372160c99f0ac1 0x25ec54d889909da 0x2eca18bc9b306f6) (w 0x53c20188bd01ee 0x175c25c86fa86b7 0x3f455280830606 0x25ec37d87510692)) (q (w 0x1e4c3f988311242 0xc7a1aec5d7088a 0x14cc0ef8885019e 0xd7e28883c30fe6) (w 0x188437d884d053d 0xd2455281f10696 0x13742eb87f30006 0x37c1af836189da))))) (q (q (q (q (w 0xf0c1b583750882 0x27b4508851107ee 0xd7411581510752 0x175c22287930fe6) (w 0xc0c6be86fa86bb 0x1abc07b80ff19ca 0x100c1ad88bd0902 0x1e4c1ae814f11f2)) (q (w 0xd6e22285d70fe6 0x21e37d80870605 0xe9408080fd08f6 0xfdc201836b1062) (w 0x20c08b435d8bae 0x3f408bc6fb0606 0x37c2eb88310202 0x3dc07f80868a47))) (q (q (w 0x33943c9852311f2 0x175c3f98349154a 0x148e222843e810f 0x224a2bbc34b0fe5) (w 0x11041bb836b1142 0x18342bb86fb0106 0x79429183f7088a 0x1fcc25e8349154a)) (q (w 0x175c3a8835b0f5e 0x148c20188310f26 0x355a043c5d7010e 0x1b0c0c786a7005a) (w 0x1b740c8817d0326 0x175c22283690327 0x175c3c980830f92 0xd6c25e8349154a)))) (q (q (q (w 0xdb45df45238fe6 0x148c1d08473087a 0x51c09684450c1a 0x2a943c98083029e) (w 0x1fcc0a686fb0692 0x1e4c04188270bae 0x53c0a688310df6 0xd245528087025a)) (q (w 0x21e2eb87510fe6 0x110221eccdd053d 0x1e7c1b54523888a 0x12f4541852306ee) (w 0xa7a291c44506b6 0x1bec3c987770332 0x37c07e81010606 0x20c41a48aa50a46))) (q (q (w 0x148e04385d70fe6 0x37c07b80ff022d 0x2a0c5c785d70f26 0x100c47c835b097a) (w 0x21c29180650fe6 0xea466640878fe6 0xd6c25e87f3010e 0xfdc3ee8478810f)) (q (w 0x148e1a487f286b7 0xa7a0ccc1991b4d 0xe843068083051e 0x1e4c0cc86c30fb6) (w 0x6842eb83a50ea2 0x1fcc1a587770df6 0xa3e2918aa50bae 0x148e4d9815b1131)))))) (q (q (q (q (q (w 0x1e4c1ba8a1b06c1 0xdac28a835f097a 0x5444f68a1107ee 0xd7e3f9828f0bae) (w 0xd2408081171549 0x56c220879301be 0x26cc1fb836b06ee 0x23a42eb835f1062)) (q (w 0x1bea08bc7f3051e 0x51c0a686dd0322 0x5363f985d7025a 0x2a940d78da70df5) (w 0xc0c1a487770696 0x1d4408b87db0f26 0x1faa08bc7f30bae 0x4546f3879316be))) (q (q (w 0x21c32383c319ca 0x1fcc14785110bae 0x66c08c4117822e 0x11ec2408087051f) (w 0xfdc1b5815b0606 0x8ac47481cb08fe 0x15dc37d81170fe6 0x1f6c291435f8bae)) (q (w 0x1d441af814d0d86 0x8ac2eb88e90396 0xc0a0a6c1170fe6 0x2a9406f80fd087a) (w 0x8ac47481cb044e 0x175c37d81170fe6 0x2a943a880830326 0x8ac47481cb044e)))) (q (q (q (w 0x5341b481170fe6 0x4b40a385d70df6 0x379c2eb87f30f26 0x212a0c9c7f308f6) (w 0xd94672835d12f6 0x72c4d9846f0f26 0x1fcc11585d711d2 0x64e0a68193022e)) (q (w 0x64c54188530979 0x8ac47481cb1366 0x64e0a681170fe6 0x12f418d818108f5) (w 0xd761b287f31506 0x2a943a88d970eed 0xc0c2eb87f3044e 0xd74672819308c2))) (q (q (w 0x97a0a6c117029a 0x8546d081938c1a 0x1fcc08b8227154a 0x8b426e425f8bae) (w 0x78c0f287af06f6 0x2a94043860b04be 0x8ac47481cb044e 0x1ddc17381170fe6)) (q (w 0x53467385d70ea2 0x1eba043c5d70f26 0x64c0f181e509be 0x1d4430683d506da) (w 0x20c28583a1042a 0x1fcc08b8227154a 0x367c2eb80870f26 0x33ca043c5d70fe6))))) (q (q (q (q (w 0x2a9464e881916ba 0x63c165880d117e 0x252c0c6836b069a 0x176c00580870c2a) (w 0x12f208bc0710696 0x21c407835512f6 0x6945ae414d8016 0x5346798c9d0bb6)) (q (w 0x2c1a682cb154a 0xd2c08b838d005e 0x2b2c0a941178bb6 0x11b45c7414d88f6) (w 0x176c6568aa482a7 0x323c660828e8327 0x2e3c201870502b6 0x21c2ed84811072))) (q (q (w 0x99405542278016 0x93c1bb80310056 0x22643388705101a 0x21c2ed83f70806) (w 0x2ae42f802f0016 0x1f6c0968191191d 0x1a5c055843f15ee 0x21ac1138d1300ee)) (q (w 0xbc366819310be 0x45c03885db0dce 0xc44039836a80ef 0x1ce21f8af7124a) (w 0x2e4c3798b6f0de9 0x141426c85ef0106 0x10d468287170a2e 0xe9404387db14f6)))) (q (q (q (w 0x20c32a40ab95ca 0x2ac22083770e1a 0x226440688bf1032 0x54c55288f900e6) (w 0x1dc08b80870692 0x6ec6a44073874a 0x54e03889430157 0x89e2f78083115d)) (q (w 0x8b64a687d70155 0x20340ad803102a5 0x145418d861506d6 0x2a9408b894308ce) (w 0x21c4d380730692 0xc4116424f80ee 0x253453d83f708d6 0x12f41bd897b0886))) (q (q (w 0x21c23389a7049e 0xd2455281171286 0x109c038807700e6 0x1ce03b807311d2) (w 0x1c3203bc8e9084d 0x143a127c655093a 0x24a46a9425f95a6 0xc3c44181bb17b2)) (q (w 0x1c45e2825f00de 0x53c1a480f70806 0x250c47c8839092a 0x1f9c1cd8d4884bf) (w 0x12f41ba81bb0876 0x20e4552894304be 0x3dc30a8349092a 0x93c0a788f90806)))))))) (q (q (q (q (q (q (q (w 0x21c5708077074a 0x1de1a5807300e2 0x1204127c457051d 0x3dc23c86e7191e) (w 0x1c1420180c501fe 0x1dc2ed800b19f2 0x174c113407780e6 0x29c1ca839315be)) (q (w 0x1c40a981bb07da 0x68c572806f1286 0x68e15e82b082a7 0xd24552801902a5) (w 0x1dc07e81470202 0x2904410422780e6 0x250c0dd80a7044e 0x3f40388349154a))) (q (q (w 0x1dc03981010032 0x29e40a3806f010e 0x14940e041bb810e 0x156c1168b208383) (w 0x7040dd848d08de 0x3f400c8005010e 0x4041a48aa51286 0x1c40398077004e)) (q (w 0x54a0ddc31b028e 0x3f400c80ab133e 0x4041a48aa51286 0x252c30a807100e6) (w 0xcf419f80770376 0x68c18f4227810e 0x11ec11386010a12 0x1dc04381bb000a)))) (q (q (q (w 0x149c28f81528347 0x2a9407e80190202 0x6ec4a580730692 0x21c0d1849500ee) (w 0x54c111831e845b 0x2ac2fe899f10b2 0x3f400c8005044e 0x4041a48aa51286)) (q (w 0x252c30a807100e6 0x68c24a80770376 0x64200cc22d010e 0x93a0a9c08f1712) (w 0xe0c0a9808f1896 0x1b3430a894b06d6 0x2d8443586e7191e 0x33e4381875b005e))) (q (q (w 0x40407e80190016 0x176c03980770022 0x4bc4fd4019810e 0xa1431888dd0c5a) (w 0x222c59c8237065a 0x21ac689819500fe 0x147c6798c9d0596 0x1b9c0c982290a22)) (q (w 0x641d48045010e 0x1d6c381800b19f2 0x23c2ed802f0d9a 0x12041a1823e80e7) (w 0x1cc08b80fb140e 0x6404385db0016 0x2f043968b5c80e7 0xadc57283dd11ca))))) (q (q (q (q (w 0xc7c64d8aa50562 0x147c2fc834b0692 0x119c0e085110a2e 0x1cc11581511422) (w 0x21c00c80090752 0x1ce1fd80d48033 0x1de60f84a30f89 0x1dda06ac4bb0b49)) (q (w 0xaac52f4117835e 0x1004221415386d6 0xfe421f419386f6 0x62a0a9c2ab02a6) (w 0x144c02f87a30aa2 0x54e25d819302a6 0x23c040807d0c59 0x1f2c40285648347))) (q (q (w 0x6d450241bb84a6 0x89e1a586f4836b 0x5600a85930fdd 0x29ca116ccbf0f2d) (w 0xdec1c34237917e 0x366a012c193004a 0x54433e419389e6 0x337c6c84151829e)) (q (w 0x1a0c3cc423f8dea 0x1bd41858770849f 0x33cc0a086d70292 0x1d2c0a7875f0546) (w 0xa3e679856484bf 0x33cc181c7c50ac9 0x8c20a7cd7f029e 0x1bd4096824f018a)))) (q (q (q (w 0x53e0a7874b0292 0x65e36b81970de9 0xba40a48141029e 0x16cc3a5414984be) (w 0x101c25d83b2829f 0x24002814f0b76 0x171c3cc424f9afe 0x93c0a7874b0b72)) (q (w 0x196c3d9414f9afe 0x1eca127c44508ba 0x1af43d982eb0fa6 0x93c42487c50536) (w 0x15fc2c1841f06d6 0x1e8c07b80c70d7a 0x52423c8931029e 0x30f45d440c7880e))) (q (q (w 0x53c175c56504bf 0x53c2b243118016 0xf2c3c643438016 0x120425886f51416) (w 0x52423c83110686 0x1d2c0638799080e 0x1bd40d087708687 0xc461a1831106bb)) (q (w 0x65e36b819712dd 0x1a641948d190f69 0x1bd43b881a11116 0x1ecc3af84070292) (w 0x11e424086c68687 0x1ecc3cc84070292 0x36ac188874b018e 0x31e20381491a32)))))) (q (q (q (q (q (w 0x1dc40638c6505d5 0x1d2c1888343029e 0x4741eb8166818f 0x9c448a803b0936) (w 0x66435e835d1412 0xdac19085f70ee2 0x107c37a831f11ca 0x2a943dc878d012a)) (q (w 0xd24439834b0a16 0xecc3a584791262 0x11fc06380050b76 0x2560048149080e) (w 0x282a063c1970de9 0x30d20b3c6f511ca 0xbae37a819791ca 0x1eca188c53f00c9))) (q (q (w 0xb946a043438ed6 0x8fe56d823e86bf 0x59a1b0c0f7171d 0x2a941a5874b0a8e) (w 0xe0e3cc87710692 0x100c57b85470f99 0x1bd455287710706 0x1e340a4834b0692)) (q (w 0xe0c0a7828e8707 0xf2c184428f812a 0x66c3a584b30972 0x1bd43c686bd19aa) (w 0x15a44a9419b8f32 0x324a1c6ca4d08f2 0x172c161849513c6 0xd9c27885d30bda)))) (q (q (q (w 0x1f1404a8149071a 0x128436b87c51386 0xe0c3af844519ee 0x12ca1cac79901e2) (w 0x6841d9c17f0796 0xf2426243d581e2 0xe541ea87708793 0x66c3cc86f50f1a)) (q (w 0xa3c04a838319e6 0xd0c12743958e96 0x29341ba843b08ba 0x1af43a5823f1a32) (w 0x1f1423c893106c2 0x5241ca8403051e 0x5261c18095029e 0x5260a4825f051d))) (q (q (w 0x10fa0a7c0ff02a5 0x23c000423f81ee 0x93e04786348003 0x1c421a1c08f0c6d) (w 0x23c5584383811e 0xf560478be0872b 0x23721eec08f17c9 0x23c45543f9811e)) (q (w 0x136047804c87f7 0x27fa036c08f00d9 0x5443d1408f811e 0x1004476847882a3) (w 0x109e0d0874d088a 0x1f6c55089d90f69 0x1b5c0c886bd02b6 0x1dc4213812d028e))))) (q (q (q (q (w 0x10043a5874d088a 0x151c01b4191844e 0x37c3c6834b0dea 0x5463b8819102a2) (w 0x260a0c8c5b90541 0x16ac330419f833e 0xa862dc82da844f 0x10ba16dc5a91951)) (q (w 0x14d413444278b56 0xce611803284d3 0xf9a1e9c53707a5 0x20a41be43e78b56) (w 0x10be184801686fb 0x1b1221ec5af0ac9 0x115e37486fb14ea 0x119e65283971919))) (q (q (w 0xf2235c40108f1 0x6843bb448d805a 0xb745a3449d8df6 0x12e667185648947) (w 0x15922a3c7ff0ac9 0x219c2b24551908a 0x15de69585648ab7 0x34122c0ca091ae5)) (q (w 0x21c22dbc109069a 0x21322dbc5b7035e 0x14fc34d45f7869a 0x21322fbc5f7154a) (w 0x14f455245f98866 0x6c42fc4605869a 0x6f436445f78bee 0x12ec0a785670856)))) (q (q (q (w 0x27404f88b4837b 0x14842758d110ac2 0x267c1b58a5300d2 0x27e06982371022) (w 0x9f2215c3650719 0x6fc15f809d0b22 0xe3204ecd1102d6 0x10ac04e809b1662)) (q (w 0x26e06981f1013e 0xe46388a9f0245 0x6d40de809b052e 0xd2c368813901a6) (w 0x3d41a68aa50a7e 0x27629f8ba88137 0x1cb45d7409f8e1a 0x2fe460c8bda837b))) (q (q (w 0x21ea0dec613037a 0x159c34e81f1133e 0x3ec3ab81bd0976 0x5a40b5834b01be) (w 0x4ec03185490a96 0x2a9402a853f0da2 0x27c042818f069a 0x26e25f818f0136)) (q (w 0x2a9429f813d0da1 0x6ac04d834d09fe 0x17dc2db84bf0866 0x12ec3c7409b831e) (w 0x26e04d825e813f 0x363209dc0f50369 0x14144a341b58116 0x8a413784d50aba))))))) (q (q (w 0x63c03180ad07d6 0xd741498c9b036a 0x345c29f8aa50a6e 0x2a945f3809b0bee) (w 0x347404d8d170a7e 0x112c1d641bd8136 0x9c44084e10242 0x137c48584db1302)) (q (w 0x36401686111b26 0x12fc0c78939133e 0x6f40f78c9b0b6e 0x17dc29b835d0526) (w 0x26c68b853f154a 0x4f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1787947744971800582),(3,98967590600839),(5,16711630971),(6,98967590600851),(7,1116972981198831736),(9,6862702249211806867479),(10,1117019715275235442),(11,14362820694),(12,118205755318287),(13,76473708761167726321467507),(14,1121520565586559090),(15,1753174),(16,9597501504),(18,127008022519922),(19,1040455768535326753),(23,102265118482547),(25,1035914781620101202),(26,307042076661072441721976324130),(27,842216563175317526),(30,7564079388915934544008),(31,9187428918740993122419),(32,9187564034978970435768),(35,626470504152995246122365100087),(36,14563565622),(37,20273059660432042119401636870020800558),(38,1837523629521952844),(39,66496823744058005826723980),(40,127004197142558),(41,14765187219),(42,442401),(43,111061009891360),(45,4464643552723061112888),(46,14429339702),(47,118208976740466),(48,139104395567159),(50,1531950),(53,9334975841487306236045),(54,15053106169081903046688),(57,64987621918987124745617555),(58,1139544862318108848),(59,1121522765012476015),(60,837743755846893657),(67,138552894513267),(70,1117019159613259840),(71,309515236398254127075517857826),(72,118207097659506),(73,1139547609688113266),(74,131951261270128),(76,67078128984143),(77,127004264226849),(78,10671218767),(79,1040446975126945906),(81,66498631664601462463430801),(82,9335174025161289031864),(85,4219246324853901826888904375091336),(88,616567892414910521141638258758),(89,56826413324833400894414988),(90,127006882013353),(92,139104396042354),(93,1080966172600033338),(95,1121523865060966552),(96,1139543212379472041),(97,139104395690160),(99,8855148809891132956694),(101,1049400842967154736),(102,7748326125779135619086),(103,116010557792371),(104,64987511238522682488291475),(106,9298276032862875959410),(110,136904768463029),(113,117657944973335),(114,1080966170586767418),(130,83567246057496),(131,544983938725314577),(133,67078128984118),(134,9335137935332045414432),(135,963853890725208153),(136,292766964819157017),(137,75264635322574959376261330),(138,120960037904541),(139,138546786869273),(140,6174736416),(141,1135009368598495286),(142,63472664173795650820104206),(143,544997683157917728),(146,136349911810081),(147,65287861012938631364616327),(157,5866771764703640297614),(164,16107331696),(166,8117477221822117413002),(167,1040449722094084210),(168,1080982120619196528),(169,127008022642802),(171,272377035219746770271618007110),(172,711652308303601686),(173,118210990121095),(174,66800826086393288456257672),(177,1117025211222253623),(178,9335174025160148033689),(179,72541378852456033413357600),(184,4353724365611158724633),(185,4300328926383309274431919636971656),(189,136349106503713),(190,17594266632206),(191,17594266599438),(192,76171514199764863985188979),(193,67078128984111),(197,124259243802738),(200,391845606865551379),(201,1121523315238051975),(203,72541378852456032876363807),(204,2914878327861612371993),(205,72543445094993610366935152),(206,292759816382890001),(207,43432789852177),(209,14351922699557398528015),(210,102265050841121),(211,292766414593564689),(212,10470162465),(214,10201727009),(217,534855080792732592693710151697),(218,6457072074813548388385),(221,1117024664419254319),(222,1040411787264909345),(224,16980222122),(225,7969808679346279465096),(226,65289410557456870878118033),(228,91819019944070),(229,94018043199622),(230,98416089710726),(231,124804368777350),(232,1349355716732019645531780241755542512803823650),(233,702641815480746017),(234,9187564043225508724850),(235,95117554827398),(236,99515601338502),(240,23757373539),(243,23757471843),(244,132503030833198),(248,95668787273862),(249,126455515512999),(250,1139547609419292786),(254,14563532854),(255,9187564045975429071022),(258,8855401027965624467488),(260,8117513250619136376978),(263,1135011022429913265),(264,136355549880457),(265,9335174016363585175666),(267,64469789108232476598198605441363394594),(269,139104395853993),(270,111611772813446),(274,1139543212379463849),(275,66528238821432),(278,1035945572240769113),(280,1035946121862733938),(283,1040449724912812182),(287,972895731106128019),(288,1085495068377948360),(289,1121522765482598514),(290,4464643554372395474999),(291,918831641232777354),(292,9187446934790850691186),(293,1139547609418915918),(294,139103053266977),(295,1823976541990764550),(296,463901001410535466),(298,34760712756848120325087279),(300,963800558974787598),(304,990910129146232986),(307,11879637135),(308,4464621029225151258671),(310,119304595562528),(320,131951596789784),(323,132505983983792),(324,2271877479334687806636249575604240),(325,360331405596942367),(327,131951261253742),(333,136901680873582),(335,355810211233259542),(336,391843407506751510),(338,9335133469124001595504),(340,102816485367922),(341,127008157302898),(342,9298194958724136550454),(343,102266662445202),(344,98968060182643),(346,37178785752499914044407826),(349,1121528813870227632),(350,139102986346675),(352,1085497266796888209),(354,66498890031615083761713286),(355,36876591438802726049742880),(356,126456320417847),(357,136351924568121),(359,131953543487662),(360,136903762043083),(361,1121528812863619241),(365,544992185599778838),(368,9335156013513370288242),(372,127003996086386),(373,8855148785700199325728),(376,1049405239469809719),(380,10470228001),(383,9187564043225642967215),(385,131956831371382),(387,132506655055986),(388,67077927714903),(389,4501298320399858393117),(390,139104932872306),(392,12550266959),(393,136905574072434),(394,783713200876290070),(395,72846304000439192292245639),(398,1135009371282956318),(405,562982392370028573),(417,1841990940500246534),(425,126454307012641),(426,1139547061341593715),(427,79168461332495),(428,1080950775276232734),(429,126458267345050),(430,131951999451169),(431,4243043903368260214809),(432,8154429269961918849171),(433,9187564043225575850098),(439,531472590087725078),(441,972895731106177177),(444,76171514199764864320847987),(446,1116976278189637663),(448,139104932995186),(449,1747451636638908488),(451,127006881923186),(452,968358042658750528),(454,7896107269795160940659),(455,124259243548786),(456,136353804386393),(458,15089702383366206349318),(459,124259243868274),(460,1135009370880303128),(462,126458199490670),(465,138550948626493),(469,1139534963089514610),(471,67078129066087),(472,963826950475472910),(473,4095573544563586097174),(474,1139531666433908850),(475,117651435413527),(476,139104932913266),(477,1135039055814598703),(478,67078330409070),(483,626472924366146531271154008233),(484,35667407252180525575168022),(486,292187400209862864409110765590),(487,76473745650164368942637170),(488,131946630225967),(489,508950743660150798),(490,1824026575273435208),(493,1121523315372531878),(494,1837537374155546696),(497,463919145969926223),(498,139102583890035),(499,36876702119266618551230496),(500,72845344589573134576918664),(505,118208037216370),(506,118211526918258),(508,14351814606019314769930),(509,14351832620417824284678),(510,14295916658),(511,1116940541712924704),(512,14430134386),(514,616566985314505793359047762065),(515,14161174642),(516,963886882650996851),(517,531487985532264507),(518,131957033410763),(519,68727396483131),(521,75264524642104469267742834),(525,4169459615997977174063),(528,66496713050082214595928203),(530,66526292607008),(531,544983939262595094),(534,70427898747188300177637512),(535,963872583026892910),(536,132507057684680),(539,73752592532275843088703636),(540,4685796232327918636607165634232434),(542,1117019159613300846),(551,1017924578943811722),(552,67078330392679),(554,1135033562417815654),(555,76168156509472597655945246),(556,117655932354615),(563,126459005321335),(564,75264524642103368145567896),(565,120960708722802),(574,1135009371148738588),(578,990911229396074611),(580,1116979573033271326),(582,61964938354003734032400519),(587,138550948356150),(590,138549069316129),(591,66525755678752),(592,32437673631766),(593,101709188136992),(594,391856601444900889),(595,544992736429408312),(596,1135009370343432208),(597,114907085987872),(598,6174736464),(599,1117024659184517152),(600,6174670880),(601,5906235424),(603,67128488540726146973396103713404551202),(604,1135033558257057910),(605,15504007282),(606,15436898419),(607,10200817688),(610,531473140380385302),(612,770172164820566063),(613,16106790976),(614,67077591982135),(615,72542411658439035810340896),(616,963836846080000032),(619,138550948356160),(627,1080930988496183343),(628,13282160193960348811304),(636,1035930177064779831),(637,508963937866866736),(639,5903674260600472608903),(640,9150670557827942711496),(641,4464621029226292191287),(649,15168282794),(652,8338838110571235770416),(653,98967590600758),(654,4612203968122623287322),(657,972895730703474823),(660,112713499254954),(663,67077927714871),(664,7859263322892843270280),(672,14905473675745324285998),(674,37783433377478933802876977),(675,1117019165787373678),(676,716158662482206859),(678,1044962122311319761),(679,508967238281003056),(680,1080950780175761438),(681,508967238012370992),(682,9335174030106943537182),(683,837755850273480814),(684,1139532215317143722),(685,1035914783902056478),(690,8188248174),(692,120960642031731),(693,616564265231199967617458257975),(697,134705409843314),(698,711631420736790558),(699,1035930177064845370),(700,124808731189362),(701,132506319487176),(702,134155586650226),(703,134154512908402),(704,1035888941217480736),(707,139104395854000),(708,117658348617751),(709,139104933027954),(710,136905641074802),(711,914291202797592593),(712,1139547611097301070),(713,139104664068210),(714,64878904459323),(718,9150548897406017519648),(719,9335169523759611019379),(720,1117027411990839411),(721,7379544394185233825939),(722,9298276030114096889970),(726,126452025442351),(727,136354877857907),(730,9187316283116616163359),(731,7449354265),(733,842271545871089778),(734,302093943761135730210118164512),(735,16107036726),(736,545000433883349048),(737,545000433077911608),(738,563017031416119388),(739,127008022937714),(740,127008022847602),(742,67078128787503),(744,76171477238713925323776114),(750,563017031416119356),(752,4169256924873861881881),(754,136347428741184),(757,118211057238130),(758,9298280537014675341427),(759,74962255937852418092818464),(760,136350113128503),(763,9664585761),(765,515036254908655010448426500232),(769,120960776331378),(770,10671218791),(771,1040455772226838663),(772,118208171524243),(775,139104932765884),(778,139102651064474),(779,292764215570325529),(780,563016478237302816),(781,1121524415823773900),(782,9187564043223227007144),(783,74051207988438006606815287),(785,124259109388402),(786,4538444013425616412704),(788,9150666051479267647654),(789,1121514514984001650),(791,85769491177500),(792,14315123789751604543522),(793,8855405545307201470523),(796,15089887040847405711394),(797,9298276030116244635762),(798,517962341498273814),(799,14794739135668052885538),(800,63475173277808086433841299),(801,1783493630414962746),(803,16174915754),(804,11031603344631304355874),(805,1139547611365736648),(806,968390481808662663),(807,62128581632032),(808,1139547610761887858),(809,121510330515570),(811,16644243513),(812,1801508028924444730),(813,4464643554371321651225),(814,9298276032865023705202),(817,1139547610560651485),(818,136347428249630),(819,1139547610761756872),(822,111064097464474),(823,1035908187906162790),(824,9335169523761758765171),(827,990909579994415219),(829,1121523315976626377),(830,1080944184179867760),(832,544971292731129894),(833,391843406298734618),(834,62127709175822),(835,508942495175229478),(836,43432789884945),(837,4464575984433388511263),(839,127558852591730),(849,124259109585010),(854,139104060350578),(855,76171514199764863985320051),(860,9187564043225642942578),(864,117657945448526),(867,66526628208672),(873,1139543212044009646),(876,1139547609486778482),(880,47833453879321),(881,1049465171511795922),(891,1135044009322422387),(894,123616834470152191827386402),(896,80273610948662),(898,837749804301860922),(900,80273610948672),(902,80273610948686),(903,1139526165050114081),(908,63229301415995),(909,562985691509030944),(911,1044962122311016622),(913,120956816351346),(916,124259243827314),(918,16643637305),(919,1139522869333803122),(920,1139547061341495411),(922,1121520566325100658),(923,9298280537015010918515),(924,1139547057717354611),(925,1044962121505898610),(934,118761685311602),(940,963872582959571002),(953,1139547610761625714),(960,1121511768487010418),(963,292764214429425678),(967,1017928976990093426),(970,1139547610761724018),(973,118211527385202),(974,124259176915059),(977,118207835979890),(981,1139547609419415666),(984,120958829617266),(990,292766964282286097),(991,131951059410991),(992,810742502201942131),(994,16108011631),(995,14832836817),(997,131956831797359),(1000,35667370426252419142180911),(1004,136347428741198),(1005,119311441690777),(1006,126458670014677),(1007,1139547608614084761),(1008,67078330368087),(1009,37178933357983199677308966),(1010,716134467521413152),(1011,119311240405195),(1012,67078129041473),(1013,62128313196576),(1014,4464575984431777832985),(1016,4612230989720387510304),(1017,138550948356211),(1018,4464621008333423632416),(1019,1080949679992578107),(1020,1121524415823773899),(1021,1040450275608043655),(1022,126458199482487),(1024,8707773033831969702026),(1025,16644751479),(1026,16644882551),(1027,968361341126533234),(1028,139104395927756),(1029,1139535512979595432),(1031,76473708761177622731669619),(1033,9150670508343744839794),(1035,562985691509096479),(1036,139104396050640),(1037,86869539233822),(1038,837756400364838942),(1039,139104396001482),(1044,16643973235),(1045,1139543211641249949),(1046,120960709116018),(1047,9297870661063897899023),(1048,1134987379708313724),(1049,4612194960923368480800),(1050,14362271808),(1051,1139547606533513330),(1052,16980353224),(1053,136353803870262),(1054,1121530462063755417),(1056,1117010367815278650),(1058,131951999442974),(1059,16107036736),(1060,8523368657785053610098),(1062,10604380193),(1063,136903359094898),(1064,1135043453391888462),(1065,76171514199764863649734771),(1066,1139547610493419634),(1067,9335137993614417010803),(1069,127558852329586),(1070,963881381267652723),(1071,112712425103475),(1072,1139531664151781490),(1073,136354006221005),(1074,623988277582909994478114914452),(1075,126454441304094),(1077,102262836715574),(1078,9187564043226314375342),(1079,7449608239),(1080,11677851712),(1081,134152969150578),(1082,833234654902837280),(1084,67078129066031),(1085,132505111175335),(1086,62128581509152),(1087,8486340030308973068315),(1088,136350046027809),(1089,1139543211306008777),(1092,136350045511710),(1093,544971293066715168),(1094,517946946456313882),(1095,16644513965),(1096,833263249520951440),(1098,45943350460833075751673888),(1099,1121515066619011186),(1102,65289669010057027776749704),(1103,136355548889145),(1105,118761685434482),(1106,9298275992726473170974),(1107,4353683833213707083801),(1108,139104395796656),(1110,9150666050924544786488),(1113,1044962122310992040),(1114,64986551913254707258335368),(1115,1116976274834137143),(1117,131949583581231),(1120,64987289796530653948436616),(1122,4353895502947090292758),(1123,15167873163),(1124,1085497266260017296),(1125,126452025417838),(1126,14026506272),(1127,3837386685927263756335),(1128,60148413452881787332517935),(1129,139104396001450),(1131,74959230496176796225241118),(1132,1040449725651321031),(1133,136347630067822),(1135,139104597450972),(1136,74962255964866867823378462),(1138,1080950779504091151),(1139,139102315430088),(1140,118211057508499),(1141,136354877866095),(1142,14831779872),(1143,4464643520833666670617),(1146,680108418677530662),(1147,139102986403957),(1149,139104060407989),(1151,1067415239395909679),(1155,16107307089),(1156,139102516641946),(1157,1121528813870399654),(1161,1139547609218121885),(1163,1035914782559625239),(1167,544971292731113504),(1168,1040450275608092807),(1170,118211594494102),(1174,86865042857999),(1176,14094540954),(1179,544997684567400496),(1180,62870636662092568835793031),(1183,13557440685),(1185,86871082655759),(1189,16980222106),(1190,968386083359498375),(1194,553978492321464352),(1195,553993337540182041),(1196,136905573990569),(1197,553960348433203222),(1199,35738087718941),(1200,127007620407462),(1203,544971293066723360),(1205,1121528813870252208),(1207,265729972281516054),(1208,127008761258150),(1210,16980394189),(1211,139102986543292),(1212,62129655578703),(1213,1040450275608019079),(1216,14362001441),(1217,355801964828868625),(1218,66524816048153),(1224,1121528813870252205),(1231,132505379938449),(1232,8117477182782809980970),(1233,1121528813869990061),(1235,16980222139),(1236,16106790966),(1238,1121530463808970968),(1239,508963937866612783),(1241,118761685926023),(1247,9187518995133734576262),(1249,1121523315305160857),(1252,1121531011081502901),(1253,1121528813869965457),(1254,1121523315976634537),(1256,1135039062660956314),(1257,9187577553474769576146),(1259,14027432106),(1260,139102315454664),(1261,14765670605),(1262,4611978784841914384401),(1265,139102986281117),(1268,1121530461929537689),(1270,14094393483),(1271,9187514494833447813320),(1272,1121528814205984976),(1275,73752592536779443454320793),(1277,17594266632214),(1283,14765252747),(1284,35738154827808),(1285,391843406298734606),(1287,67078129066063),(1288,14765482123),(1289,9298280541962477576307),(1291,1135039062661112010),(1295,1139547611097399465),(1296,1139547609419415733),(1301,4612230989720387518496),(1303,9335174031760506552529),(1307,139102986518701),(1308,14765670427),(1310,698105774689484831),(1311,72845455256526777952116878),(1312,139104395952309),(1316,1121528814004502732),(1317,50583440990237),(1318,14832697501),(1319,139103053611165),(1321,132506722082961),(1322,65288783476248604570755208),(1324,797232803033186448),(1325,1085494518957662409),(1326,8375371313497647243314),(1329,132506990485703),(1330,132506990485680),(1341,136903762043084),(1342,1139547609687875765),(1343,8338851670303486361755),(1345,16175087821),(1348,1044962122311344342),(1349,968389381894381703),(1351,136903761952921),(1357,116009685147786),(1358,716158662817660982),(1360,68725382848541),(1361,136349642924089),(1362,1425454),(1363,114912522731674),(1369,549504033107746847),(1371,122105197422654854925770786),(1373,15435948086),(1379,126458199072832),(1380,57128423418805974448898184),(1381,14765605011),(1382,1139544860908757149),(1384,139102315413658),(1387,972895730300936330),(1388,114912589840528),(1389,8855274911783164182555),(1394,86865713946639),(1401,1040455772025503878),(1402,1085497268072161425),(1406,837768498281513018),(1408,810742502202261534),(1410,98967590600768),(1412,1040455773099180166),(1417,139103388950701),(1419,139104396050608),(1426,132506319184045),(1427,120959836332171),(1428,14765236363),(1430,14295900304),(1433,1085494518957547689),(1434,8892141388778314014750),(1436,35737886392352),(1438,1121528814205984944),(1440,1139547610761617589),(1443,35738154893344),(1447,139104597450940),(1449,1121523315976298665),(1451,72846488431799445993488416),(1452,119311374590104),(1453,4612235521359776063548),(1454,508942495779250208),(1456,837756402579759239),(1457,1135033558256771143),(1459,9150666051479267508390),(1460,9298276032309361516649),(1461,1062973769357050028),(1464,1135039062660710570),(1465,1116991675178483832),(1467,128103306305670),(1469,1085495068780265643),(1471,995414279334748358),(1472,124806650757288),(1473,98967590600871),(1477,139098892509323),(1478,120959836577949),(1480,136903225057464),(1484,1035914781552861214),(1485,1040418383730794526),(1486,1085470326144606353),(1487,98967590625448),(1488,98967590600782),(1489,126449072070695),(1490,9187564043226314031272),(1492,1302574),(1494,1035926881885814886),(1495,517946396499173398),(1496,67078330433646),(1498,517946396499173414),(1499,1117019159478525991),(1504,508966136822898735),(1505,3800470679781707800623),(1506,139103389049005),(1511,355810761995763743),(1517,1121498023584800846),(1518,463918595744325646),(1521,90069032106221259437998118),(1523,15168037003),(1524,833228057832972320),(1527,1040455773099180175),(1528,111608014168078),(1530,1116978473857392668),(1535,562985691509096480),(1536,8154023897611037581372),(1537,950307905725718559),(1539,563014831989858363),(1541,1134992873239355453),(1544,9297717507334311501850),(1546,1121515067961442473),(1548,1121528813870096557),(1551,15435948079),(1552,1121523314097250473),(1554,9187577548526832779416),(1559,132506319282349),(1564,711616574175698976),(1565,545000433883217976),(1566,16107036719),(1568,8892285521011907362985),(1569,15839084683),(1571,1139543212379414673),(1576,355810761995796494),(1577,3209999211442194341917),(1579,1121528813870317752),(1580,35737886392351),(1581,37783470306985980824322080),(1586,1135039059975954544),(1588,7859033637662647066764),(1590,86322065752142),(1591,3800385093794521276447),(1593,74961886858856304440893471),(1596,62870046285209169762017416),(1597,508942496047685664),(1600,10604175390),(1606,15436791927),(1608,9187311809207024689182),(1609,1080962878159519856),(1610,10469621793),(1612,9187500967539676381337),(1613,10604478497),(1614,102262836715584),(1616,98967926169768),(1618,15436013683),(1622,837756396002205711),(1632,1116994972370542650),(1634,85214298890262),(1635,1117019163908300858),(1638,124258371461259),(1640,1135024762096869462),(1649,138553901154415),(1650,1135039055748030576),(1660,1116994970424639603),(1662,1117010367815032890),(1663,1135039057291722886),(1664,508963388580814862),(1666,10604445729),(1668,102264782405665),(1674,86871888109601),(1675,10603839521),(1676,139102315061402),(1677,126454441230369),(1678,711649014735487009),(1679,623996737628375285744263356448),(1680,1139547059998621724),(1684,9335137993064728445102),(1685,126456320352314),(1687,138548934844480),(1688,851282596570955932),(1693,8707773032182098280586),(1694,65289853522512868277403784),(1695,14765670539),(1697,1135039062661112013),(1699,74962256293718157952106630),(1703,9187564043226314383574),(1707,534854175943384603354314457224),(1710,74960263297668294092652576),(1711,118761685377159),(1713,4612230989720387510303),(1714,9664315425),(1715,9298275941595289616416),(1717,8892168412026620747834),(1718,508957340729876511),(1720,75264524538501884481355806),(1721,15435948096),(1724,15436013646),(1726,508957340729597977),(1730,1085494517279613073),(1733,131951999197214),(1737,1040455773166362759),(1742,85214298890254),(1747,2914833287466285522969),(1748,8854788471889406058528),(1749,1080949679992610849),(1752,139104395788476),(1753,4482848325663525781442146834940040),(1757,265729972281516046),(1759,896281202939060246),(1760,950324398467506198),(1763,4353895519991332724758),(1764,83015275634702),(1784,1139547609688113333),(1786,9335137963375833579550),(1790,1121498023584948377),(1793,8855274888140710928435)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x293423a83f1084d 0xac4c080df0896 0x2cf42698881129a 0x9c28585070aba) (w 0x7bc1f483eb04de 0x6d40de802d1272 0x14dc552835d0526 0x17dc0c78d170a7e)) (q (w 0x26c64d85b7097e 0x1d4c0d086e6804f 0xbd4547812a8243 0x6f60318d1c8257) (w 0x34140c780ad1272 0x2b642681b51936 0x2bc1378b7b0a99 0x6fe27781eb0522))) (q (q (w 0x7ae29d85ab081d 0x7be404842d162d 0xd2409081eb1a2d 0x7bc24e812b1102) (w 0xe464d83e901b2 0xa440c78d05109a 0x168c1a483468257 0x6d41b381db03ba)) (q (w 0xe41f480d903de 0x341442682911936 0x4ac68d41eb831e 0x63c4c081eb037e) (w 0x4ae682884d0072 0x6d407e81bd014d 0x4ac22d88c10246 0x341401c83e901b2)))) (q (q (q (w 0x63c42682911936 0x21344cf80ac8257 0x4ac4cf8c40815b 0x341464d803907d2) (w 0x4ae0c78291109a 0x4720dac5cd0e19 0x6fe04181bd87be 0x310a0f5c5d70b99)) (q (w 0x380c3a541ef8452 0x1ed429b87928453 0x9be3968b3884bf 0xa8c477427d8ed2) (w 0xd1e520851a857f 0x1d8c660865b0d65 0xeb603f817e8693 0xfa607e802d0385))) (q (q (w 0x155a056c2930159 0x15fa213c2fb0b66 0x13ea15bc2c3056e 0x12ec459442b89c6) (w 0x355c69e843e885b 0x135604385648867 0x1692285c5390b29 0x357a2a5c1cf039a)) (q (w 0x331c2b2455d88c2 0x14fc2ab87a28acf 0x1546b281a90cca 0x2242ae81890696) (w 0xd34552810102ea 0x1dbc0d8869e8313 0x63409e81a88abb 0x15fe0c781010312))))) (q (q (q (q (w 0x5cc053803d127d 0x10cc298815f06d6 0x141b981270252 0x15fc016815b031a) (w 0x63c0808189069a 0x307c27c8054824f 0xf04053415f954a 0xefc69d4173815e)) (q (w 0xf1441643738006 0x57c42f83730152 0x49c3ed803d02e6 0x15fc016834b069a) (w 0x54a093c18f0312 0x54c093415f90be 0x23dc1d143738202 0xa8c446856f0642))) (q (q (w 0xdcc237813d034a 0x110c2f883f102be 0x24841bd84610fb6 0x1541a5812d024e) (w 0x4040c78189031a 0x63409e82f8824f 0x2240d64189831e 0x49e08081270312)) (q (w 0x3414426848d0fb5 0x1d34093818f105a 0x117c68240918122 0x326c3a68091149a) (w 0x56c5264091824e 0x6260938d051936 0x155c09381151935 0x22c5528d170a7e)))) (q (q (q (w 0x220403485a70152 0x2440c784610fb6 0x21340168c9b0312 0x2272045c1271a0a) (w 0x19c1b5800706ee 0x357c054409180d2 0x48c09480d90122 0x3f4016808b07d2)) (q (w 0x63c6828c9b109a 0x49c426408b824e 0x2440168d048123 0xf42884091824e) (w 0x4a41038ca1077e 0x56c1b5817307d2 0x3f409180d91abe 0x22c64d8d050122))) (q (q (w 0xf6093818f109a 0x5cc68d82710855 0xf5c0c7802306f6 0x1f6c23088810122) (w 0x116c4cf835d1a2e 0x22c4268d05007a 0x2a2c6824023824e 0x217c2004091824e)) (q (w 0x118444087db08a2 0xf422d899f06ba 0x49c045884d1a0a 0x57c1de882c81b3) (w 0x8c04880d91a36 0x118444087c701fa 0xd7429b87db0fce 0xf422d8d17133e)))))) (q (q (q (q (q (w 0x49c045884d1a0a 0x1f9c3e38c9b171a 0x22c682803d08b6 0x50423b4023824e) (w 0x2c9c68e403d8806 0x22e64d8023007a 0x14fc1ae80ad1549 0x213409085950a6e)) (q (w 0x22c2f5848f1a2e 0x326c0118d1d028a 0x2442d980548123 0x8c68e81450bd6) (w 0x1f6c0e240919936 0x24407b80d3149a 0x326c682808b0926 0x1c3c24e408b909a))) (q (q (w 0x24664d84030282 0x8c04883a91a39 0x35c10740ad8116 0x2dfc031842102de) (w 0xec05480a70716 0xe9c63487db06d6 0x34140c7806300b2 0x29e2ef884d1936)) (q (w 0x124c526803b1181 0x5b415c886481b3 0x34c20180d101b2 0x8c0c780a71a3a) (w 0x177c4268c9b1a0a 0x5140a08d1c814f 0x326c04580ad014e 0x3fc304408b8046)))) (q (q (q (w 0xd340da8aa4814f 0x73c1cb80550b66 0x2b604580a70046 0x1546b285b30b99) (w 0x2a9407d87a30a92 0x16dc21340d1869a 0x342402a83f3097e 0x2b604580ad01a2)) (q (w 0x3ec0c6808503a5 0x8c05682f90352 0x216045818f014e 0x52c056c13d03a5) (w 0x8c04580a7010a 0x342409c804e810b 0xdaa027c18f0e0a 0x654373408b924a))) (q (q (w 0x26468d40d18d9a 0x3dc11840999a2e 0x48e1498aa481b3 0x17642358495022d) (w 0xbe4684813d005e 0x45e0428d05097e 0x29c3d188070159 0x29e08b80fb0046)) (q (w 0x29c01785db0349 0x34464e40a7810a 0x3472056c02f0bb6 0x4842ec809107e6) (w 0x21405380ad1936 0x16463c40858046 0x293468e803b0f36 0x11ac2f5893106c2))))) (q (q (q (q (w 0x8c0c781470802 0x2144268c9b1a0a 0x35c19b816880b3 0x29e158831e8123) (w 0x2cc68e81430442 0x63c0ef80670676 0x326c68280850046 0x29a059c059109a)) (q (w 0x3460c780850122 0x16cc68b83110ac9 0x34419f808700aa 0x326c0a1800900b2) (w 0x21411580851a0a 0x22d41038db280b3 0x2440b5800d0072 0x347409f80f701a6))) (q (q (w 0x214011818f00b2 0x2cc4268c9b1a0a 0x34153807280b3 0x34c0e2803906d6) (w 0x1f6c460813f01ee 0x16403180691a3a 0x341464d884d0166 0xd2c0428023031e)) (q (w 0x7642a5400d810a 0x73c01783968047 0x16629286508073 0x2ddc2e9820d017d) (w 0x13141c284b280c7 0x1a624383dd009a 0x8b2039c4e1094d 0x21d462b40858a76)))) (q (q (q (w 0x24c33188548123 0x3466108aa48167 0x89a06bc37d0dd1 0x2d743d941178bc6) (w 0x4e65cc86e0824f 0x1cd208ccc5b0231 0x14dc649413f87fa 0x12a0a1cba10c3a)) (q (w 0x41c34a404b86a2 0x18441e641078e86 0x33f41d98756828b 0xf24212415f81e2) (w 0x5ae37e871a82d3 0x2c020b7c5451411 0x14ec3a441739482 0x164c1a08b4e8313))) (q (q (w 0x20ec083874e832b 0x3c40098742820f 0x193c36387908027 0x2a3c29287948353) (w 0xd5c0bf41ad88ca 0x71621484b2836b 0x3c434a83e11566 0x79c1a1867483a7)) (q (w 0x77e28b85c483b3 0x5a103c48111f5 0x54c00b415f82be 0x1e4a106c0df01e2) (w 0x83e3c887430fe2 0x1cf2110c7690eae 0x345a113c763021a 0x30f42de422d82ea))))))) (q (q (q (q (q (q (w 0xa9e2d38a0e8463 0xae63ab8a0f0ebd 0x1fa2188ca0f0f65 0x283c3b443378a6e) (w 0x222c18089fa869b 0x12c21b0c01707ce 0x267a1b9c3d9090e 0x6e40338a3f18d2)) (q (w 0x1d420a8ad08373 0x1cc406188a906d6 0x1254596867080eb 0x1e4a00dc51f0036) (w 0x23c258437d93ba 0x19e2047cc3b08a6 0x9145ad84e907aa 0x114c59c8283011e))) (q (q (w 0x1fcc3b285851876 0x1c0c3ad8829098e 0xf84165873d0ec6 0x1cf434b810d0eae) (w 0x2902047c5430ec6 0x1a945b981a71a42 0x125408686ca834f 0x147c19083270c02)) (q (w 0xe16076824e848b 0xa340d382451411 0x2324138808f044a 0x1b42146c7310a3e) (w 0x6c2b2853f12be 0x2324138828d154a 0x176c41487310a3e 0x4d41c2401b811e)))) (q (q (q (w 0x205c2ed804a826b 0x1e943a787bb0097 0x93c09b8688851b 0xb5c07380ed096e) (w 0xa8c173827f0506 0x1d4439087a70d4e 0x1c02073c5db098e 0xdd42018a4d1652)) (q (w 0x41c220897b087e 0x260c6dd80df0d96 0x358c04780490d2a 0x359c146882901ce) (w 0x2eba073c08f0036 0x20bc173851d02f2 0xa340ba80e706ae 0x39e047801b1ace))) (q (q (w 0x2ebc2a081370269 0x1cb43c985650a3a 0x131c073870b0e86 0x23c2ed88290a86) (w 0x176c2e640e78036 0x3b41be869a81db 0x20a4047801b01ce 0x35ac0608afc8037)) (q (w 0x18457a88391482 0x1fcc46d408f8a3e 0x39e1ee84b08183 0x150c14481fb0b81) (w 0xcbc381875b012e 0x259c29f87650666 0x1d942c28d5d0182 0x1d8c39e82cb011e))))) (q (q (q (q (w 0x23e00d88290eae 0x184552822516e5 0x41e3c8874f0b9a 0x2c4c269843b0b39) (w 0x161c58b851b07ae 0x17345528293044a 0x4b4083888d0e86 0x180420a832108f2)) (q (w 0x20e41b588df1482 0x1cc428f835515ea 0x1c6a083c5db1052 0x1d3c3dd87a50096) (w 0x176c41487910b9a 0xf2c1ca80e68097 0x8e42ee40e780fe 0x1c6c5ff81f90512))) (q (q (w 0x1d4419485850c32 0x4d62ed87470dfe 0x2ed209bc2610cd9 0xc94191828903ee) (w 0x1c8417380970a86 0x205c48f888b0f4e 0x20a4076813505ce 0x25c04781070096)) (q (w 0x41c11085430036 0x1d8a00dc01b011e 0x554327404b854e 0xfe403d817c811f) (w 0xa14318808f13f6 0x222c59c8331065a 0x12c01786cd00f7 0x1c0c3ad873d0596)))) (q (q (q (w 0x6c3af87570ec6 0x176c19b87b28097 0x7842b8408f9052 0x19f400883950cea) (w 0x346424a8b2907e2 0x176c0ba812d15b6 0x2532008c1490e2a 0x2ca433e837b12ee)) (q (w 0x1fdc35e8017092a 0x223415f86830642 0x524114874b0022 0x283c263808f1052) (w 0x12c2ed801b1052 0x125463681368023 0x37c368897b046e 0x2ed45d7830b03c6))) (q (q (w 0x5c22282a30bb6 0x1d0c39683e7058e 0x443c687910fb2 0x4602585db0036) (w 0xc42047cd1f0f65 0x1ed204bc8290bb6 0x102c04b889f1456 0x44025801b1052)) (q (w 0x1b1a008c0110442 0xb2c0af856518b6 0x5c42087650e7a 0x1d8c00883070172) (w 0x9ec5f885188037 0xf7c0ba8cad0097 0x33f425940978a6e 0xf7c04b8aa50b92)))))) (q (q (q (q (q (w 0x4425d801b0ebe 0xfec077817e8037 0x5fc0738682812f 0x1c743a787bb081e) (w 0x1a0a073c36f0f4a 0x159424b888b0602 0x200c073844b028a 0x2e418380170026)) (q (w 0x12a076c01b0022 0x12e04187b307be 0x181c24a8723001d 0x4b4099872f0db6) (w 0x12c5528be70d06 0x1ecc073853712ea 0x27a025c4bb0e9e 0x112c40181491b82))) (q (q (w 0x1fac25d8397002e 0x5c401804b0896 0x5c00984bb072e 0x4425d80ed072e) (w 0x2e4107401b8036 0x8341b0404b8eae 0x12c3c68743072e 0x12ec00d87570f22)) (q (w 0x28f402b40118022 0x32742e687688037 0x98c532404b8bca 0x15e28f88390a22) (w 0x1b3c5268a5d14b5 0x15c3bb85850656 0x1d4c39f82a3193a 0x39e28f867080af)))) (q (q (q (w 0x2ca4323864d0e11 0xcac4d086cf042a 0x11d41fb80e70eee 0x17943ba80571596) (w 0x15e3a9873f0546 0x15c00b844b0035 0x12c552873f01ae 0x6e008877502ea)) (q (w 0xc5c21f84030e11 0xc22025c7db0712 0x5c22580f102d2 0xea439f80d70096) (w 0x32742f2801b074a 0x443b4877502ea 0xe0c04b86828037 0x10941b984830796))) (q (q (w 0x4c1b785650d8e 0x5c2ec85ab0e7e 0x6c05c83070eee 0x1dd43a9876d0e0e) (w 0x2ec200dc0110ed2 0x14dc3ba8c9d0bca 0x443b4801b0ee2 0xe5c1ff80168097)) (q (w 0x6c265804b0976 0xba404f40118022 0x6e25d862307fa 0x1592025ca0f0ee1) (w 0x6840084057993a 0x39e2d58594812f 0x21c414981df0abd 0x161427683eb01ce))))) (q (q (q (q (w 0x1254507877706ba 0x21342d58481149a 0x1da4006898102ea 0x20ac6238b0481cf) (w 0xec56440ed9482 0xe34432816d0192 0x9c0a080d308f2 0x26040c780ed0fc2)) (q (w 0x39c4268d05001a 0x1dd40ba8c9b015a 0x12c00880970ea6 0x344c085ab0ed2) (w 0x5d405680970eea 0x9c2b2404b8022 0x19743bb84070bb2 0x26042d5848f092a))) (q (q (w 0x27a013c775001a 0x9c39180551806 0x112c0ba8c9b0ea6 0x1dd4008800d1302) (w 0x1dc2008c04b012e 0x6a43d94027869a 0x130c4bc404b8d8e 0xf8408e40978982)) (q (w 0x7340e7818a813f 0x58c02e88028193 0x3b643c87b281cf 0x1cf42ed810b0e91) (w 0xd12083c0110b5e 0x267c2388b61058a 0x161c03a80c31192 0x1d8a03ac3550a3e)))) (q (q (q (w 0x1602085c107021a 0xa4c0d38565048a 0x5d403a82710522 0x41c03089750b5e) (w 0x147c286880f03de 0x42c2ed8011097a 0xa4402388ea80eb 0x12545208b9f0a5e)) (q (w 0x234c08585db00ea 0x442d784bd101e 0x10f2023c10700c2 0x33e42b240758022) (w 0x1ea085c5af020f 0xbc366873d0596 0x42c2d787570aca 0x11c3af87030eb6))) (q (q (w 0x442d785950022 0x11e02380110f8a 0x1d602387f300e9 0xca429d888b0e91) (w 0x34ac67188eb0442 0x11e023801100ea 0x24dc2a9823b0069 0x138c17682ef06a2)) (q (w 0x1d61488b04806b 0x11c0088c9d0879 0x11e00880471ae6 0x151a03dc0110acd) (w 0x1eec36d849508d6 0x21fa085c133025a 0x16a420087af1a32 0x42c2b2812d0ffa)))))))) (q (q (q (q (q (q (q (w 0x11c008817500f6 0x1d5c1d6800080f7 0x1b34098812f0c86 0x10043d18d1901be) (w 0x63b28703025a 0x1cf411385030ebd 0x1d943ae8001002e 0x1ec02380110ec6)) (q (w 0x252c454872e8003 0x18042b98d288217 0x255208ec51f11be 0x189424b412f97ea) (w 0x371c3c841318f76 0x182c3d6874f01e2 0x5064d48424826b 0x5c09a844b0065))) (q (q (w 0x125468c846b07e2 0x4cc180812f0262 0x5d4096807b0002 0x5a000c0470022) (w 0x220c280407b8d06 0x47423a412f8a3e 0x161c160883915b2 0x4c628f86ad1152)) (q (w 0xed209ac3f5025d 0x1004492812f1072 0x554009801682ab 0x1204301415581be) (w 0x57e3f5864f088a 0xe9428286ad06d5 0x27ec06f892511ce 0x27ea0b1c401072e)))) (q (q (q (w 0x40b180170026 0x23b44164013808e 0x228c22287db074a 0x3c407080170d86) (w 0x4c3a889fb01be 0xe2000c0470002 0x2612009c0fd01b2 0x4c1cc83490bc6)) (q (w 0x20142ef849b0aca 0xea41ad873d0ec6 0x1e8c2f5846b1262 0x11c00080110802) (w 0x178c4454013825a 0x33f42b280399876 0x201400080130ec6 0x4e165873d0022))) (q (q (w 0x124c366416393f6 0x1f6c1d28aa1105a 0x38445186b3088a 0x4023816301be) (w 0x1cf4009807b0e7a 0x440008805081e 0x40088d2a8003 0xb9c0c4872c8027)) (q (w 0x58e2558b5680f7 0x2d1a09ac4010269 0x4c475807b048a 0x43e280110002) (w 0x40088ce30022 0x1ee03d8bfe82d3 0x82432387dd0935 0x1004004805f07e6))))) (q (q (q (q (w 0x5a403d88ea80bf 0x600880010026 0x125408e882b00e9 0x4e0ca810b1a32) (w 0x1d600080110119 0x4b409980130d9d 0x5544fd40138ea6 0x1d42ec87770026)) (q (w 0x402380110ea6 0x10940af80168027 0x1da400987710996 0x35cc0008775008e) (w 0xf8a000c0110002 0x11ac1f880170896 0x151a009c4951a32 0x1ab44cf4047801a))) (q (q (w 0x1eea03ac51f0436 0x203dc7630bb2 0x1d4582408d8342 0x42e24a882b10c2) (w 0x4763b482db0edd 0x132c08e817707a5 0x176424e810b0ee2 0x1da45638047015a)) (q (w 0x21340088c9b0ea6 0x2604046877502ea 0x2346b98001001a 0x165c4cf40018022) (w 0x11e28f8819145e 0x25ac43d82650531 0xb4c209408d9322 0x2c297873c815b)))) (q (q (q (w 0x4761428b388217 0x1ada072c0e50ead 0xb8c08e41118222 0x148427a8248823b) (w 0x1ada099c5610ac6 0x267c0994155951e 0x5de00588ca82d3 0x1aba0b4c29302d1)) (q (w 0x214a0bcc18108ba 0x5e423c847b05a2 0x2ce13680b28313 0x5fa0d3c3f713dd) (w 0x13425941a9838a 0x274a026c07f072a 0x1fe200858b0db2 0x20e2c4eb008d))) (q (q (w 0x14b428d410b8216 0xbfc05f82f3167a 0x13ac0248a1f18ae 0x2c1a7852f039b) (w 0x124048875083bf 0x77c005852f0123 0x42e085800102ea 0x1062e980410dc5)) (q (w 0x77e25e84670ac9 0x42e000800b0216 0xdd421d83f10ad5 0x58469841e189e2) (w 0xfdc21185270b9e 0x199c2cb860f0c2a 0x1f020b0c83906d6 0x2b2c51b81cf0326)))))) (q (q (q (q (q (w 0x14941d281ef11f6 0x16cc024883902c2 0x2e0c29381ee8327 0x1374610859915ae) (w 0x64c27883750b96 0x64e2d98049069e 0x7de4ba867b02c1 0x42d980490326)) (q (w 0x29ea0c9c56502ea 0xfc4089845d13b2 0x12d42b685710b06 0x25d453d81f683f3) (w 0x4005819283ef 0x77c000800b085e 0x73a0c9c0010016 0x26cc20f80531a7e))) (q (q (w 0x44e1fb8113087e 0x44e089861b0bd9 0x12843658cc50cd9 0x17b4269844101be) (w 0x44c1b28369074a 0x2aa0fdc73d0092 0x24c40218a4d07da 0x1c406280f708f2)) (q (w 0x33fc20181bd087e 0x2d4c6c9817517ce 0x20cc55281fb0cf6 0x1d2c4d481b30d2a) (w 0x1d0c39e80490ea2 0x14bc00081930216 0x2c21780010016 0x400581df0002)))) (q (q (q (w 0x2ae31581ce8087 0x1cea062c0430b8d 0x6d207bc4eb1b0a 0x3dc266874303a6) (w 0x10c0058175069e 0x3de06280170002 0x1344fd84290fd5 0x1bfc3a3864f090e)) (q (w 0x1cf43a580b30ea2 0x1d0c4d480170352 0x1e3c1748478809b 0x2c02685648167) (w 0x31400b80f7099a 0x13600080430016 0x316005805d0739 0x10fc22083f711b1))) (q (q (w 0x27a20bac7db01ef 0x2ccc21641938b1a 0x2ec3ab41a989da 0x6ce43182aa8177) (w 0x2ba0dac30703a9 0x19b4016820b081a 0x2c245f784db16ce 0x12ec0d441d392e2)) (q (w 0x12ec00d857a8353 0x71e0e381d883bf 0x10c20ecc53d1195 0xb242bb41fb89ea) (w 0xdc404b81568413 0x112422383df0c9e 0x10653d8040812f 0x240a583a910b9))))) (q (q (q (q (w 0x52e201823e8013 0x14e2018053087d 0x15420abc5cd0dd9 0x2c27c420b8cca) (w 0x21604286c0841f 0x1af2110c2af0af9 0x351a113c7ed09c6 0x94c0f94229839e)) (q (w 0x7c612981f083e7 0x2a9210fc21f1549 0x94c14c42378522 0x8ee129834e8473) (w 0x1f2a11fc26b1549 0x98c552424584a6 0x93e12988908493 0x22ca130c2530d71))) (q (q (w 0x94c53f426384a6 0x9ae129886c84cb 0x2bca136c253089d 0x2c94552427f84a6) (w 0xa161298ba48507 0xc52146c25316d5 0x94c407429184a6 0xa6612986d28527)) (q (w 0x2a92153cbe71549 0x364c55242bf96a6 0xb1e6c28aa4858b 0x2a92168c25314b1) (w 0x2c4c55242d39272 0xb3e12982ce85af 0x7fa16dc6071549 0x94c21c41ff84a6)))) (q (q (q (w 0xc06129871e85d3 0x2a9217fc2ff1549 0x94c0ea430b8b92 0x7be0f78aa483ab) (w 0x2002188c2530859 0x4ac552431584a6 0x8961128aa48257 0x6d2098c2530261)) (q (w 0x94c0d441b584a6 0x7360e68aa48353 0x26020b4c1691549 0x192c2e74253801a) (w 0x1c64373431789e2 0x125436243238a6a 0x1bbc4458603064e 0x16c222844b04a6))) (q (q (w 0x1b9c16486f50646 0x222437486f30df2 0x219c38c43238002 0xc9600086f30dce) (w 0x21340ca8b350581 0x43428f86e91a2a 0xc9428f86e90d5a 0xc8e00086f90646)) (q (w 0xb24191831d0ab5 0xb2402b431d8002 0x6943f240578f8a 0x1d743af83af005e) (w 0x165402b82e70592 0x41c3e2831d0592 0x2ea2017c2c90f8a 0xc7401784bd0526))))))) (q (q (q (q (q (q (w 0x15e5d4831c805f 0x25e0af8097003d 0x132c3b4815f09a1 0x2d7402b41078ee2) (w 0x110c25a88d082bf 0x1d7c31983970202 0x1ea2080c1490cfa 0x1ac1234227844e)) (q (w 0x2a4057813d059e 0x3e401681b7031a 0xf5c4838089044e 0x40400f84b3094e) (w 0x1f14164867d00f2 0xb63d4814905ce 0x281c24a87f71115 0xc740af875f005a))) (q (q (w 0xbc08381bb05ce 0x2b1c134402d80ae 0x19ba035c76f0ee2 0x4f4503872309fe) (w 0x63c2ae8353092a 0x281c27f867c80f3 0x36ac3508495027a 0x41403c85030292)) (q (w 0x63c18e81b1035e 0xb4006825300d6 0x1faa016c02f00ae 0x1eb43c887c5012e) (w 0x13fc007406b8f66 0x4ec24a813d140e 0x6bc5ee810500e2 0x63c129817b024a)))) (q (q (q (w 0x1ecc3d683df00d6 0xc7401687750f22 0x267c097400f805e 0x147c35681350802) (w 0xb45e1801e805b 0xbc3b7876900d7 0x3c02b8299096a 0xdb406f84428113)) (q (w 0x224086800e812f 0x1eb403587908153 0xa6425a802f0152 0x2e82035c00f00ae) (w 0x32546b28195052e 0x2a612980611786 0x1e40548073162d 0xb9c0d7844b020a))) (q (q (w 0xc7414c84b504a6 0x1ac0078057005e 0x2f0c3c8402f8112 0x1ac129802f0f5a) (w 0x3c02b8299096a 0xbe5ae8c64801f 0x3c3bb85d909f1 0x1dbc18e86050ea6)) (q (w 0xe63ac803880d7 0x1fc400782c90971 0xe2039c06b0412 0x25c3e8403985ce) (w 0x2ea403cc1e505b2 0xe41cb8401096a 0xb9c18e82c90eca 0x11543f9860d00d6))))) (q (q (q (q (w 0x222a01cc00f00e6 0xe45d481e50fc6 0x3c18e807308aa 0xb242d6403980d6) (w 0x1902039c31d1752 0x15244188089880e 0x1a0416c829d01be 0x1c1204bc13d05ce)) (q (w 0x37c2ec85490112 0x1a0416c8097053a 0x12a40f2813d09fe 0x1cc3f9845508fa) (w 0x6c40d781051752 0xb2403582e70356 0xe40c7800f063a 0x1eb40c180568073))) (q (q (w 0xb24007803900f6 0x20dc44b8212801f 0x15e107800e8073 0x126402c406b8f8a) (w 0x7a01cc039151e 0x2c41894059947a 0x64c52485d280e7 0x34ac0854089951e)) (q (w 0x2d3a04bc7530dce 0x8dc65083210b32 0x199c10a88a9060a 0x2a6541851f11a6) (w 0x29ec50981a706d5 0x13dc2cd8ba0815f 0x173c50985d306d6 0x2eb2058c6b7151e)))) (q (q (q (w 0x174c1b584f70b36 0xecc22285cf1426 0x2ebc16e80b10a76 0x2bc00f835f01e2) (w 0x15946b988670152 0x2c16480970546 0x12f45418283001e 0x2c164809900d6)) (q (w 0x2aa04bcba9001e 0xe041cb805f01b2 0x15840968aa680bf 0x14841d2824913f6) (w 0x222054c3650c8e 0x7c07880a90946 0xca45d4886700be 0x25c035838119c6))) (q (q (w 0x15c6958d73001e 0x191c15b804080bf 0x4cc0f482491702 0x10040b483f500ee) (w 0x442020c243072e 0x7c0428589028a 0x338c194805f0082 0x219c6958d730702)) (q (w 0x1ac04b8ba900ae 0xb245d48099001e 0xb242d6800f0016 0xb02007c00f0016) (w 0x1a6c04481930a42 0x194c4fb40418d6e 0x15e2c683fd08c6 0x267c16081fb0ac5)))))) (q (q (q (q (q (w 0x445d486e680bf 0x3c008820a80d7 0x3c0358ba90bb6 0x1dc408f876880d7) (w 0x43437d40778eea 0x1ba437c881b1456 0x1841268172810b 0x25c4528c3a812f)) (q (w 0x214129812b0896 0x1b9c37c881b0cca 0x2ea4035800f0022 0x1bd440e887880d7) (w 0x1fd43af40858cca 0x25e03587630ea6 0x1ac332850b0ee1 0x26604b800f0022))) (q (q (w 0x176c59c82550a5d 0x25c054c06b05ce 0x4433280ed0132 0x25c2ed806b001e) (w 0x69429c8556812f 0x3c00886650ebe 0x165204cc09700d6 0x21433280990136)) (q (w 0x25c007801100d6 0x25e3328594810b 0x21bc00780110ea6 0x434060409980d6) (w 0x4433285950ec6 0x21604c8085001e 0x2643ab80a90f21 0x21603580850a7e)))) (q (q (q (w 0x4840d2809b0aad 0x2a604d86e88133 0x25c29f809b1a2d 0x1994042809900d6) (w 0x142035c00f0022 0x1ac00780111752 0x1d4c16584ce810b 0x1ac25d80850532)) (q (w 0x53c1744097801e 0x26625d802502a6 0x7c25d829900ed 0x4402880850132) (w 0x9fa055c00f00d6 0x3e4057c4c506da 0xbf44b340b181be 0x25c40f185650d02))) (q (q (w 0x199400d897506d6 0x3c03580110976 0x25e05582e7012e 0x1ac25d8299024d) (w 0x2ae3ba8085001e 0x85c0c881a304b9 0x1cb41b5897103c6 0x9ec055801b12ea)) (q (w 0x1dd438e87a50f66 0x26400f80970ec6 0xa6461e801100a2 0x3c03580850976) (w 0xb9c0178564812f 0x30f404c801f00ee 0x199403580511752 0xbe04b800f0022))))) (q (q (q (q (w 0xbc3b1808f0ee9 0x4402880971752 0x352017c00f00d6 0x101c13181dd055e) (w 0x6c0ef865d09da 0x440288ba90976 0x1ac04b802f00ef 0x11cc0c6402f801e)) (q (w 0x2cc503826d1536 0x1204256408f8976 0x132c1b58971011e 0x14400d89750042) (w 0x21414c818f0022 0x112c035800f0976 0x98a010c02f04a6 0x12ec108885b0406))) (q (q (w 0x860108774811f 0x70c44782011705 0x2ae05880978252 0x12fc05582f110b5) (w 0x63c25d81af0896 0x25a055c08f04a6 0x4433281e311ea 0xa64047802f031e)) (q (w 0x3c03580850976 0x3d417082208163 0x7740ed8129051a 0x1440588b670c52) (w 0x23c017818f0022 0x1ac04284bb0532 0x199405540b1801e 0xa6400880510157)))) (q (q (q (w 0x340d980850976 0x84035800f005e 0x3e45c582288183 0x2c416e812901ea) (w 0x30409281af097e 0x4402881b30042 0x23c017800d031e 0x1ac04284bb0532)) (q (w 0x2a42b24021801e 0x44010866509ae 0x2aa042c00f005e 0x214017800d0366) (w 0x1ac00880511752 0x1ec2b2402f801e 0x2ea43328c3d005e 0x3c00880510042))) (q (q (w 0x26c2b2401180d6 0x1ac03b8010805f 0x2b32008c021001e 0x7c62986cf092a) (w 0x16643a9800f03ee 0xafc16b8b050022 0x3462010c00f0022 0x314c34186cf025a)) (q (w 0x15c40fc83f1003e 0x3c2d980110016 0x8425a87530546 0x42010c23b0dd2) (w 0x2fa035c5b30b6a 0x5c203bcdf10cc6 0x81403dc6b70546 0x1f7c03b8445028a))))))))) (q (q (q (q (q (q (q (q (w 0x16cc078806b0286 0x8ec16b82bf0042 0x3c0fb801f12ea 0x21142ca40858022) (w 0x16cc04286e70137 0x16cc14d8010810b 0x29ec0f081608153 0x2ae00780110016)) (q (w 0x73c5c0837b01a1 0x23ec0a6803d146e 0x149424883a503de 0x44007823b0156) (w 0x187c05d403d896a 0x149c33384f10b96 0x2c3ef8a8f0286 0x2ae00780110b66))) (q (q (w 0x11141d9807b0175 0x1ee00f80f10b66 0x50c27885270ccd 0x2ac03d8077017e) (w 0xf403583e5096a 0x440078021010a 0x66c087863c80ef 0x3441b680a505ea)) (q (w 0xf94005807709e6 0xf400f806b01e2 0x3c11d8021010a 0x16cc04d40218022) (w 0x174a010c0210dce 0x17f201eca8f062e 0x16641a087df0a4a 0x18742cc8a2e80d7)))) (q (q (q (w 0x18428f82251032 0x4411d802109d6 0x281c18a4021801e 0x149424883a50c02) (w 0x13cc54489cc80ef 0x16cc00588ba80f7 0x21600880211752 0x93c62b80771011)) (q (w 0x13ac0308b17008e 0x440108ba9010a 0xbc11d4021801e 0x2c140d08b00805f) (w 0xb5c6828c9b00d6 0x3a023cba9057e 0x4400585b3005e 0x840078011008e))) (q (q (w 0xf44f18c98808f 0x1ac00683e5049a 0x445d48d051936 0x11c0178021001e) (w 0x16cc008800b001e 0xb4c58440218042 0x63c006884d1a0a 0x293440b86ce805f)) (q (w 0x2f421b82dd12de 0x3dc2e78cff01be 0xdac1538a7b058a 0x18f42268280808f) (w 0x309451c406b85e6 0x173c54784110d06 0x11c00f80f100d6 0x2a412f80bb108a))))) (q (q (q (q (w 0xdb41b5859b005e 0x136c26f8971081a 0xafc11f8249173e 0x14cc146850d1752) (w 0x3c010801116e2 0x14c46381c8805f 0xa40bc8a7b0312 0x13ac48584d906f2)) (q (w 0x3c0108011005e 0x99416281ca8053 0x274450b8acb118e 0x2a0c1d285130f3a) (w 0xa6010800f0052 0xbe3a980430dcd 0x11e0a587fb039d 0x2722029ca7b0225))) (q (q (w 0x174c2e78b8109e2 0xa0416e8a8f1386 0xca40d0835f168e 0x97c05d8847108a) (w 0x4401080291752 0x2a461e80a9001e 0x1bdc09183ee80d7 0xba042c9f1167a)) (q (w 0x1abc23a402f8242 0x2341ed409b90a6 0x121412087c7058e 0x13ac04285050136) (w 0x2824437408580a6 0x28c1d182f90aca 0x166c4d68a8f083a 0x6041b58b8101ba)))) (q (q (q (w 0x1bdc1f78271052e 0x16cc00589f1167a 0xa4035808509d6 0x23600780110042) (w 0x7c40ae800510b9 0x21ec11c82670936 0xa1c20c83db0736 0x26c24282410f8e)) (q (w 0x14c042808d0a0a 0x84008806b09d6 0x11a002c029001e 0x21141af828108c2) (w 0x2a45d480bb108e 0x31a023c00f0022 0x21140788c530c5e 0x2ea464d80a90176))) (q (q (w 0x11c00f85690926 0xa6002802903de 0x97c05d851d108d 0xf0c23d812d0152) (w 0x141d280210052 0xa461e80a88053 0x19dc21a80b48053 0x26c12482d113b6)) (q (w 0x191c15d8a530302 0xda41d2802909d6 0x3c008800506ca 0x1a40b740058042) (w 0x2ea4017402982d6 0xbcc30e402f8176 0x11e5478c571386 0x3ec034c853087d)))))) (q (q (q (q (q (w 0x16cc013406b88c2 0x23612f852e810b 0xa9c1d4852900a5 0x11840a587fb03ae) (w 0x2ea4422835f0502 0x22ec042821f0a5e 0x8400285b30572 0x26e00780110016)) (q (w 0x14dc3c4870b0051 0x2d1c16f80f10b66 0x67c14440298652 0x1c543d0878d0e36) (w 0x2d1c16f82e30052 0x2112014c32901e2 0x8bc29780291752 0x214046809b003e))) (q (q (w 0x8400285b30572 0x2c45d80110016 0xfba014c5b30022 0x1bdc14a823d0c8e) (w 0xa4042c9911346 0x14010800f0022 0x9e00580268053 0x1cda046c5b30022)) (q (w 0x13c270838d07b6 0x13ec03381f10e0a 0x4f413d869709fe 0x69401781b10012) (w 0x1d5c07281211a12 0x340c781db0ebe 0x12744228c068013 0x16cc45d81a11752)))) (q (q (q (w 0x44005808d0012 0x3c01480050042 0x840078011010a 0x2ec0264005800a) (w 0x20d420740098ea6 0x863bb88470616 0xa6008800b0fd1 0xbe1d28cc513a1)) (q (w 0x120438d85450129 0xb6c67f84070166 0x97c194802f06d6 0xa9c00f85b90052) (w 0x12ec005801b0616 0x14410680090042 0x3c00280110772 0x30f402682908013))) (q (q (w 0x14028820d0012 0x6e5d48009801e 0x6c04c8c3d08b1 0x44002800b0012) (w 0x16e40134009801e 0x684008800904a6 0x24007800500a2 0x4400588bb1752)) (q (w 0x2600482530b72 0xaac1b5838b0159 0xc4c3478a830b1a 0x1425d800909d6) (w 0x52a002c00f0022 0x34c204400988c2 0x125468c816d082e 0xc8447f8772801f))))) (q (q (q (q (w 0x1bd4376801198f6 0x29ec234401b8dd2 0x14ac50f8201007a 0x136c0ff82850602) (w 0x14372402189d6 0x10ba014c001004f 0x1439f402f8a72 0x19e002805c809f)) (q (w 0x10a042c71b0ea1 0x1439f86e50b7e 0x402680c4811b 0x1439f86e50b7e) (w 0x2365d48001811a 0xe7a03bc07701ed 0x24844df84f106ea 0x5b448980da812b))) (q (q (w 0xb743658a21149e 0x31ec5ae8321064e 0x6140c38063012a 0x248403b80ff01f6) (w 0x1d3c43c8ca50e7a 0x1439f804910d6 0x8c413d873d010a 0x1cfc3a589a910d6)) (q (w 0xbc0028001011a 0x234002874b10d6 0x1c6c00887508003 0xbe00080668023) (w 0x143a1883b0fd5 0x443a1402f805e 0x9ec00080050e7a 0x1d2c017808d009e)))) (q (q (q (w 0x60028055000a 0x312008c00500a9 0x2aea017c0050086 0x13c0178043800a) (w 0x1cf2013c0270052 0x140e6402f800a 0xbc02780910002 0x1d0a017c001000a)) (q (w 0xbc027804d0a7e 0xbe0138029000a 0x400281fd05fd 0xd8c25d854c80c7) (w 0x13c026806312d6 0xbc0da800109d6 0x1b9401380290002 0x9e0028055000a))) (q (q (w 0x21ac2e640299752 0xa400287431052 0x1404e8742805f 0x14fc0bb802e809b) (w 0x13e01480050e86 0x25846d8806b06fd 0x7c44c88c1909ba 0xb0c27589c30c3a)) (q (w 0x140248c57135a 0x4dc1bf40638002 0x80450986af09ba 0x315c03180bf143e) (w 0xa454e804f09d6 0x124000802f004e 0x24844654063800a 0x14fc024800b002e))))))) (q (q (q (q (q (q (w 0x18c18480050e86 0x2c00287430a7e 0x2e014802f004e 0x1b2c19384a318ad) (w 0x1439f873d0092 0x13c005802f0002 0x4f4009400b8022 0x2c01380050e86)) (q (w 0x46002874f0236 0xa545c082071495 0x4c428f829900ea 0x20ec25983e10d2a) (w 0xa43a1800100ba 0x1439f80110d96 0x10c002811b0016 0x460028749100a))) (q (q (w 0x13405c80050235 0x9c00080110016 0x1d0c04e80268023 0x39c0084013800a) (w 0x1402a80010016 0x7541c082ac8023 0x2ea4002805d0026 0x4013800b0022)) (q (w 0x5f2002c2fb0003 0xaa4000400b8032 0x4e19c80008023 0x200bc2230001) (w 0x16ec00040278456 0xbe0a380008053 0x2021c31f0001 0x194000404d867e)))) (q (q (q (w 0x18e1a58000809f 0x2032c3190001 0xc3c00040678636 0x1d619e800080d7) (w 0xad203bc33b0001 0x28440004085800a 0x2460028658811b 0x204ac9a70001)) (q (w 0x1ce4000409994fa 0x2765a080008137 0x2f8a051c9ed0001 0x1e040004005800a) (w 0x2a61d58000814b 0x2055c7b10001 0x2e3400040ad973a 0x2ce66680008163))) (q (q (w 0x205ac80b0001 0x30bc00040bb978a 0x2fe0b28000817b 0x2060c8730001) (w 0x23a400040c5822a 0x3461528000818f 0x2069c1510001 0x29c0004037806e)) (q (w 0x1ca42e8854a8003 0x16a053c401071e 0x1bcc37c88890896 0x1a2c3b7405b8dea) (w 0x3563ba873f0ed2 0x36e42e815b0395 0x36c06b8bc10bdd 0x31e013804f018e))))) (q (q (q (q (w 0x7a06bcc39003d 0x120412680c70096 0xdac28b85090bfe 0x252c484859f0b42) (w 0x1204257404b80d6 0xdac28485ff01b6 0x24242cf835d0b42 0x252c035804b051e)) (q (w 0x12e013804f048a 0x1e4a063cca50605 0x1d443d78b69119e 0x21c66885d719ca) (w 0x91465280db8aca 0x232a025c04b009e 0x24b412d40dd848a 0xdb41ef83d281cb))) (q (q (w 0x7c06f87db0882 0x369c467829f0d6a 0x1da4271804f0e7e 0x1dbc3ba8ae501cf) (w 0x12c02781c10dd2 0x3d63fa804e81db 0x3d45db8bcf0f21 0x3d6076804f04f6)) (q (w 0x1d3c27189a9135d 0x3b413d80f50e92 0x13c07688d7009e 0x1f6c291821c81db) (w 0x1af4068801f0a2a 0x23940cc80011416 0x1d2c14787710f1a 0x12f40e080ed0dea)))) (q (q (q (w 0x3b6025804f048a 0x33c021804d1935 0x36c02580ed0e1e 0x12e0278245194a) (w 0x1611986490009 0x36e00f8dfd078d 0x5fc07080f10d6a 0x12c00b8b0515ca)) (q (w 0x13c39f86e91296 0x1d401f8b0481db 0x185421f800106d6 0x1ad400f8a8f0012) (w 0x252c06f80e101e2 0x3b43b4829f0e7e 0x6025804f0dd2 0x92a01fc25d009d))) (q (q (w 0x178401f808302aa 0xfe027827b1296 0x20c5ae82cd02fd 0x12c122803f1746) (w 0xfe02780c70002 0xf1a076c0bb0a35 0x3404027801f17d2 0x1d243a1892d01da)) (q (w 0x252c02584bd007e 0x132201fc04f0002 0x1b94379800104f6 0x173a076c04f007e) (w 0x2a3c28784790be6 0xb9402186ab019e 0x28245ae832105ba 0x1b94027827b1296)))))) (q (q (q (q (q (w 0x12f4000803f01da 0x3c406d40018096 0x23940cc817f0d7a 0x12c00b8c930f1a) (w 0x252c3b8874b0dea 0x256201fc001009e 0x143c35e85f5151e 0x10c3c680d10332)) (q (w 0x252c14782b1007e 0x1bd40258245097a 0x43b8804f0e96 0x1ebc63787928003) (w 0x175c3a883bb0df6 0x6027800101ba 0x326c682804d001d 0x1274007c00d031e))) (q (q (w 0x4063803f8bae 0x12e60f804e8003 0x31e0278c1f1195 0x167a067c0830f15) (w 0x346469851f00d6 0x36e68d81d9009d 0x334206ec4bd01a1 0x374076c0871416)) (q (w 0x20c068879281eb 0x175c25e804f01ea 0x22a41388c5081eb 0x147c2c88667042a) (w 0x3b407cc04f11a6 0x16443c940fb9506 0x13c07a80fb0106 0x3d625e85d71506)))) (q (q (q (w 0x1d4449680f901b9 0x175c25e8a83009e 0x34206ec001018e 0x37407a86fb0aaa) (w 0x406380bd0bae 0x175c24e4001897a 0x31c01f800081a3 0x1aec27080be8003)) (q (w 0x32c2ea403f8836 0x1d3c04e85990a2e 0x1d1c37f85df006a 0x12c2b2403585ba) (w 0x5fc48b801e8097 0x1e2c53180830876 0x202440f883908da 0x1bcc027851f1482))) (q (q (w 0x1e1c01f40bf9296 0x13c04e876f0a2e 0x1fd43b7403f8f52 0x1ea4027803f0f5a) (w 0x32e067804e807f 0x1bcc06580bf007d 0x2f3c3c9403f8f5e 0x234a05fc5d7009e)) (q (w 0x79405f80cb8992 0x32c37d40cf809e 0x32e2eb804f019e 0x13c0f2860d04b9) (w 0x1cb4547824a819f 0x1da42f086b718b2 0x252c06780830f1a 0x2fe02781e5017e))))) (q (q (q (q (w 0x2d7444488ff0139 0x1bd437d86ed0dd2 0xfc02780cb017e 0x4063860d0bae) (w 0x20c3c940bf897a 0x175c02780cb81da 0x33c00980c2819f 0x32e2eb80ca819f)) (q (w 0x26604c848110f9 0x1dc404c80e70ee9 0x20f412c40999296 0x1e340cc86bd05e6) (w 0xe7a06ec04f0b32 0x19f41bb802b0142 0x117c01d81c3008a 0xa7c35e80df07f2))) (q (q (w 0x18541b5878d0332 0x37427e8a0b003e 0x1c543d0828f0c62 0x26413d827704e6) (w 0xfc0ee81f30566 0xae02787bf1296 0x32c015808307a1 0x31c30685d7019e)) (q (w 0x9c402784bd0002 0x30c1ac402b817e 0x9c401586fb0026 0x175c000804f017e) (w 0x9c4072402b818e 0x13c46980c3042a 0x2d7201fc0130c1a 0x1cfc3a58a09006a)))) (q (q (q (w 0x1d44024860d009e 0x9ec39f40358bae 0x1d4401f874b006a 0x31c2eb802b0e92) (w 0xae0278001097a 0xd601580d101b6 0x10a01fc0d10ac9 0x4c15e88fb0a12)) (q (w 0x401a824d08f6 0x304437d40018056 0x31c2eb808719a2 0x234a015c001025a) (w 0x164000403580ce 0x4063812d0016 0x1a1c0028c7a8017 0x2d7416f827b023a))) (q (q (w 0x79437480350dea 0x1b7c37886f30a7a 0x425e804f0016 0x24b40be40058056) (w 0x4b402780050dca 0x4346fa40018002 0x2384002c6e900c2 0x1aaa005c04f0dd2)) (q (w 0x2d7416e82e5007a 0x1437a800b012a 0x1602780010dd2 0x2e398835501ed) (w 0x1400082591b92 0x4c6238ba08057 0x20c4a18af51b62 0x14000804f0056)))))))) (q (q (q (q (q (q (w 0x275a015c51f00c2 0x215c5c8836b00d6 0x28bc11c824f0b2e 0x2cf44f884eb038a) (w 0x18428f802b0042 0x252a010c001009e 0x1af4015c1751b3a 0x13c06f80e116ba)) (q (w 0x37240ba403582fe 0x8401a88b7012a 0x1412c8001000a 0x38401586b4806b) (w 0xd4002817f01be 0xae00282590002 0x20c57283d104dd 0x13c01080050056))) (q (q (w 0xd66e480f68057 0x4002809514f6 0x11600282590056 0x225202cc4e7009d) (w 0x6412583e5151e 0x20c57288e500b2 0x13c010802b008a 0xf7c1454005800a)) (q (w 0xdc06f844106da 0xf200cc04f0092 0x2540bf80e317d2 0x13c3a1873f0032) (w 0x1a542c785108033 0x71450f809d1942 0x643a5851f167a 0x13c3a1892d0a7e)))) (q (q (q (w 0x400286e50092 0x8604a80348033 0x1240108141003d 0x37c00540218e9e) (w 0x86c1a3400b806e 0x109436383d70902 0x1d3c04d801f0057 0x1d0c49680210016)) (q (w 0x6400086e5009e 0x16cc26a4005800a 0x282c26a801e8017 0x13c61e80198b66) (w 0x2e6c2b24021800a 0x30f401080358df6 0x42d98005009e 0x1adc23080688043))) (q (q (w 0x14fc0bf80df01c2 0x2e12c804f0016 0x16cc3bb81eb0ed1 0x300201ec005009e) (w 0xe94336847b1816 0x21443c9817506ca 0x1adc1db817d025a 0x14fc0bf80df01c2)) (q (w 0x2c01e80190c1a 0x840028001009e 0x400280348017 0x2c376853f0b66) (w 0x175c273400b809e 0x1e4c2eb852e8033 0x13c00580050106 0x1adc4e580468043))))) (q (q (q (q (w 0x294c01082570c2e 0x43b4801909d6 0x13c04187931286 0x9f200cc0050016) (w 0x20c00c802104ae 0x1732005c04f0016 0x2c37d86ed1736 0x16cc0028001009e)) (q (w 0x120405886ca8017 0x1a14327848b0742 0x1d0c3a587510033 0x214c4ed80528043) (w 0x20a400f817904d6 0x1242e6804f0b62 0x13c3a885d70e86 0x643a140218042))) (q (q (w 0x13c49680208033 0x6002800b0002 0x4007802f1935 0x94c2d8803f000b) (w 0x13c000822d0a7e 0x5c03b80428017 0x175c00286fa801f 0x16c40ab40058016)) (q (w 0x4027800504a6 0x10a000c0630016 0xea404685790ab2 0x3040e780270146) (w 0x16000858b061a 0x341400d894302fd 0x12005c001009e 0x3414027801b198a)))) (q (q (q (w 0x41dc807f0b12 0x11fc2bc8042800b 0x162c2fe85050a0e 0xf3c1c985fa802f) (w 0x13405a821300de 0xc400b801300ea 0xc000894b0e5e 0x4b44ad85648007)) (q (w 0x162400580050006 0xee4186807f191a 0x13c682801b187a 0x11bc02140038002) (w 0x17f400880a50a0e 0x7d404980b505ee 0x16186858b0f56 0x140018b591011))) (q (q (w 0xe00083b900fe 0x12ec0a9838f0205 0x2e5ae88ac800b 0x195c00080d3000a) (w 0x460278d050006 0x13c00880250015 0x34c68280030cae 0x12ec057400b8002)) (q (w 0x200c00f8001009e 0x22b45ae82ea8023 0xe1a009cd050cae 0x2ec00381ed1b7e) (w 0x4c25d80110152 0x7c2c488030722 0xc000804f0016 0x4e000802c8017)))))) (q (q (q (w 0x4c002c0250009 0x405c40138002 0x1aac09c86e4802f 0x1ab44cf8b568037) (w 0x67414f869b0f22 0x162400b81590036 0x2c28f8013003e 0x195c000804f1a0a)) (q (w 0x369c3b440038006 0x2e35a86e90e7e 0x1ad2009cb5d032d 0x7a00dc769094a) (w 0xb943a140138026 0x4c01b80218d6e 0x7c028804f0036 0x341400080050b12))) (q (q (w 0x9c6a78260804f 0x400284bb009e 0x7c009801a804f 0xa4402740139a0a) (w 0x1c277873a8037 0x2f431d801506ce 0x440098dc10976 0x9c32b88030722)) (q (w 0x7c0288003009e 0x1600080050b12 0x1ec18887f90039 0x6c01b8da8800f) (w 0x460008051009e 0x34140278b5d0015 0x9c00101a6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,16979837080),(2,15503442072),(3,75264155684703897696223279),(4,136903627317395),(5,711652308303601696),(6,1761313),(7,97868145991834),(8,8855477573759684313110),(9,1080982118673350712),(11,16980517095),(12,563012079452422158),(15,1753174),(16,83568118734905),(17,9298275986130812846194),(18,127008022519922),(20,98415552807026),(21,76473450195954485504163872),(23,1286299),(25,1035914781620101202),(27,43432857034774),(28,1139547605459738738),(32,616566984133945673644469583888),(37,15436038262),(38,16980091037),(39,46),(40,127004197142558),(42,442401),(43,9187437913295058837618),(45,74962256289177173049925662),(46,14429339702),(47,1121528812594921617),(49,159),(50,1466523),(51,1400987),(54,15053106169081903046688),(57,616567892008640796557522559046),(60,4361238035268979427116534861324335),(66,4538425991329451671570),(68,9187564028380088311922),(69,968390482211733654),(71,9150666051473294377007),(72,219910648062066),(75,74961370561735960328061064),(79,63472664169266212602257422),(81,1720459),(83,9298276030116445372530),(84,139103388999794),(85,14765154418),(86,132502762266769),(89,15168258187),(90,139103456174248),(93,16980394157),(97,139104395690160),(98,14765629597),(100,968354193495605362),(102,7748326125779135619086),(105,131955824672880),(106,1117019157264072735),(107,963857185971232800),(108,1035946122064060530),(134,9335137935332045414432),(139,4612240027707846926392),(140,37783470306983232045252640),(159,136904366006386),(160,1080930436861313056),(177,72846488039967586714583072),(179,72541378852456033413357600),(197,124259243802738),(206,292759816382890001),(212,1085494517279113263),(214,1139547609486270578),(217,1117019715745267826),(220,72844163912380725442257038),(222,63472774989368081898528782),(223,63472774989368082905169951),(227,513464784553852934),(232,1349355716732019645531780241755542512803823650),(233,337599989511240735256803973677586723315857),(243,23757471843),(250,1139547609419292786),(265,9335174016363585175666),(289,1121522765482598514),(290,131956831281199),(294,139103053266977),(296,463901001410535466),(297,704545),(335,355810211233259542),(336,391843407506751510),(387,132506655055986),(390,139104932872306),(417,1841990940500246534),(430,131951999451169),(439,531472590087725078),(472,963826950475472910),(476,139104932913266),(490,1824026575273435208),(512,14430134386),(514,616566985314505793359047762065),(555,76168156509472597655945246),(565,120960708722802),(580,1116979573033271326),(591,66525755678752),(595,544992736429408312),(605,15504007282),(610,531473140380385302),(641,4464621029226292191287),(653,98967590600758),(679,508967238281003056),(690,8188248174),(698,711631420736790558),(708,117658348617751),(710,136905641074802),(737,545000433077911608),(769,120960776331378),(785,124259109388402),(789,1121514514984001650),(796,15089887040847405711394),(799,14794739135668052885538),(803,16174915754),(807,62128581632032),(814,9298276032865023705202),(832,544971292731129894),(849,124259109585010),(867,66526628208672),(902,80273610948686),(918,16643637305),(934,118761685311602),(953,1139547610761625714),(977,118207835979890),(990,292766964282286097),(1005,119311441690777),(1012,67078129041473),(1026,16644882551),(1033,9150670508343744839794),(1053,136353803870262),(1060,8523368657785053610098),(1062,10604380193),(1063,136903359094898),(1088,136350046027809),(1092,136350045511710),(1099,1121515066619011186),(1105,118761685434482),(1107,4353683833213707083801),(1122,4353895502947090292758),(1126,14026506272),(1128,60148413452881787332517935),(1139,139102315430088),(1163,1035914782559625239),(1174,86865042857999),(1176,14094540954),(1179,544997684567400496),(1185,86871082655759),(1195,553993337540182041),(1236,16106790966),(1284,35738154827808),(1285,391843406298734606),(1322,65288783476248604570755208),(1345,16175087821),(1351,136903761952921),(1357,116009685147786),(1360,68725382848541),(1361,136349642924089),(1371,122105197422654854925770786),(1394,86865713946639),(1408,810742502202261534),(1410,98967590600768),(1428,14765236363),(1443,35738154893344),(1457,1135033558256771143),(1489,126449072070695),(1505,3800470679781707800623),(1517,1121498023584800846),(1518,463918595744325646),(1541,1134992873239355453),(1546,1121515067961442473),(1551,15435948079),(1565,545000433883217976),(1580,35737886392351),(1593,74961886858856304440893471),(1597,508942496047685664),(1600,10604175390),(1606,15436791927),(1608,9187311809207024689182),(1613,10604478497),(1616,98967926169768),(1664,508963388580814862),(1666,10604445729),(1675,10603839521),(1677,126454441230369),(1678,711649014735487009),(1687,138548934844480),(1697,1135039062661112013),(1718,508957340729876511),(1720,75264524538501884481355806),(1724,15436013646),(1726,508957340729597977),(1733,131951999197214)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x1204697802f08d5 0x1ba43b486b51afa 0x6f200ac00101a6 0x13c04180010802) (w 0x13c00080d3183e 0xb94372401b8042 0x5400d801d8d56 0x341400280030026)) (q (w 0x2e682800a8027 0x11140178aa10d51 0x38436188a30f46 0x402e80df0002) (w 0x1a5200ac04f053e 0x13c138827900be 0x2e8c6bc88a68037 0x13c00a86b70e86))) (q (q (w 0x1e425a818a802b 0x416a8401053a 0x3204379804f03ca 0x13c60f80150dca) (w 0x22c0338646802b 0x37c013c4010f46 0x90c00e8001006e 0x4c00a8aa30042)) (q (w 0x140058d050002 0x255a009c04f0006 0x1e4c3f48b470bd2 0x13c60f829f0d6e) (w 0x1b9446286f2802b 0x7200ac04f002a 0x323400a8021006e 0x2c009801f0b12)))) (q (q (q (w 0x14001804f1a0a 0x1603e81c68007 0x1be2001c0630005 0x1e2a005c6e5021a) (w 0x4e02786f3037e 0x180c1838d431091 0x12ec09f800308c2 0xee409f80070002)) (q (w 0x1e00084bb009e 0x62c01280a30051 0x5600084bb0802 0x13c008829f0e59) (w 0x1a8a008c00100a2 0x1d3a00ec62300ca 0x14400880f10282 0x4600a801f0002))) (q (q (w 0x13c54181a906d5 0x5600084bb003a 0x1dca008c0070022 0x7d410980b50a4e) (w 0x6b40018001112e 0x860018001061a 0x96240864f0e19 0x2406986030146)) (q (w 0xc31584610802 0x115c37a40298002 0x34bc327402d81e2 0x302c63d40318ed2) (w 0x59c22b8031053e 0xb40274031809e 0x84014801f0062 0x1d0c2458d6c805b))))) (q (q (q (q (w 0x1cfc36587510e96 0xb6010802d0dca 0x31ea018c0d7009d 0xdc3c9854f0bce) (w 0x316416e85d309c2 0x13c025803104f6 0xd60088c8d0042 0x79c33983d50c9d)) (q (w 0x1bcc376836f1786 0x401a86f10df6 0x323400f804f048a 0xd600880210052) (w 0x362c5ee80051785 0x245c07580f30dda 0x13c000803501e2 0x16014801f0022))) (q (q (w 0x31201ac167009d 0x1401a403d8926 0xf45478029003e 0x62002c003005a) (w 0x143a8874b125a 0x322002c021009e 0x18ac20080090146 0x282a004c0010006)) (q (w 0xda00cc04f15ca 0x3284323402981e2 0xb740208089052e 0x302c3de8b470d36) (w 0xc08480010052 0xb6004801f009e 0x2f6c34d80710371 0x2240ce829f1416)))) (q (q (q (w 0x4027802f007a 0x2400f80f10006 0x2400f8019005a 0x9c44668d708033) (w 0x225c19a848b1412 0x332016c0010006 0x213c4a1869107c2 0xbd4580800f015a)) (q (w 0x1b14017803d0112 0x1ba437d86ed005a 0xc00088970032 0x13c0028c1f0042) (w 0xfc401940198022 0x2a3c32380671262 0x2400f8003088a 0x42c68072805b))) (q (q (w 0xcc00d8a088067 0x27c34a401b866a 0x146c00780ad109e 0xbc01e808905ea) (w 0x24b41b8801b0d96 0x1cfc3a187490ea2 0xb444b80190dca 0x307c004801f191a)) (q (w 0x40278021000a 0x180a002c0110006 0x1004051874d004a 0x234422140098002) (w 0x29c01184b501fa 0x1f6c22f83a511ce 0x36405180130012 0xc000840101a6)))))) (q (q (q (q (q (w 0x13c1228005100a 0xb9c63940098022 0xc413d8c590e5a 0x7c01a805b009e) (w 0x1400888050012 0x24b44d483b08013 0x2402e87430e92 0x260088001009e)) (q (w 0x1d3407e845b004d 0x100406c80a31026 0x1da2009c0030002 0xa400f4019853e) (w 0x30c2f18b628037 0x9c41908c3b098a 0x1e4462c8b470896 0x13c00c801b0e5a))) (q (q (w 0x4c00f80f10096 0x4400288050012 0x159408b84888033 0x222437c800b0df6) (w 0x307c40280190dd2 0x24009801f009e 0xaa005c011000a 0x1594048863f045e)) (q (w 0x147c0b182ef05da 0x1d1c37f80010bbe 0x2adc10c825a8033 0x1b41ea83430c72) (w 0xbbc176849f0d8e 0x643a885650232 0x24b414f80e901de 0x1cfc3a7883b0e86)))) (q (q (q (w 0x2c37286ff0e8e 0x13c60f8013003e 0x240028011100a 0x261d480b2800b) (w 0x2e00180010071 0x74c05581ed1a39 0xc01784951652 0x2c426800d031e)) (q (w 0x425d80051936 0x2ec0548b05002e 0x742008c0010976 0x7942e1853d0002) (w 0x942009c5b9009e 0x4c13a8937046a 0x4e027844b09c6 0x5e28f824d0c01))) (q (q (w 0x1db400880131a35 0x2c44082530e0e 0x326c026801706ba 0x1402a81a1000a) (w 0x14428186f28023 0x5c1ae80110dd2 0x326c026800b1102 0x1412980550002)) (q (w 0x197454d80968017 0xbc004801d03a6 0x23c0d984bb0006 0x340c78001009e) (w 0x1c005884d1936 0x3402003c015000a 0x94c0278d1715ca 0x2600280071a36))))) (q (q (q (w 0x420288971609 0xd74056802d0006 0x144268c9b0012 0x3541294009800e) (w 0x6840038009000a 0x30545804007800a 0x3c1b5803b14aa 0xf4547802f00ae)) (q (w 0x3c64880010006 0x79400182a1053a 0x144017804f0de6 0x71c5e140098002) (w 0x20400480eb0017 0x63c6c58bdd00fa 0x15402886f304a6 0x40028c9b009e))) (q (q (w 0x101444b8b008013 0x2a3c68b8009015a 0x464d8003007a 0xe0038005109a) (w 0x97413980851875 0x2602781e50b72 0x2e000800b009d 0x2c2b2807d0011)) (q (w 0x1a0416c80b701e6 0x16e468b84a709ca 0x1bcc0f286e90aea 0x13c02a800100a2) (w 0xc440844b1112 0x18c003800504a6 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h48 h91 h95 h96 h97 h103 h109 h112 h114 h117 h136
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z998 82),(R u109 Z2102 109),(R (R Z3227 u125 125) u128 128)⟩,⟨Z319,Z1197,Z2329,Z3854⟩,⟨Z556,Z1457,(R Z2697 u114 114),(R Z3984 u91 91)⟩,⟨(R (R Z750 u31 31) u143 143),(R (R Z1795 u97 97) u103 103),(R (R Z2964 u123 123) u125 125),Z4097⟩⟩,⟨⟨(R u65 Z126 65),Z1057,(R u98 Z2163 98),(R u63 Z3269 63)⟩,⟨Z388,Z1247,(R u63 (R u48 Z2392 48) 63),Z3914⟩,⟨Z612,Z1500,(R u117 Z2782 117),Z4015⟩,⟨(R u48 Z787 48),Z1852,(R Z3015 u114 114),Z4145⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1108 82),(R (R Z2221 u111 111) u123 123),Z3493⟩,⟨(R u65 Z440 65),(R u82 Z1328 82),(R u34 (R u18 Z2557 18) 34),Z3938⟩,⟨(R u109 Z651 109),Z1545,(R Z2829 u53 53),(R Z4036 u91 91)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1944 98),(R Z3093 u188 188),(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨Z244,Z1156,Z2259,Z3641⟩,⟨Z518,Z1398,Z2647,Z3962⟩,⟨Z703,(R u34 (R u1 Z1669 1) 34),(R (R Z2909 u119 119) u128 128),Z4062⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u48 Z2020 48),Z3183,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1008 82),(R Z2114 u97 97),(R u63 Z3235 63)⟩,⟨Z331,Z1205,(R u48 Z2344 48),Z3870⟩,⟨Z565,(R (R Z1471 u31 31) u157 157),(R u117 Z2736 117),(R Z3988 u96 96)⟩,⟨(R u95 Z764 95),(R u34 Z1813 34),Z2977,(R Z4106 u103 103)⟩⟩,⟨⟨(R u65 Z130 65),(R u117 Z1065 117),Z2180,(R u63 Z3273 63)⟩,⟨Z401,Z1268,(R u48 Z2446 48),Z3918⟩,⟨Z616,Z1504,(R u117 Z2789 117),(R Z4019 u96 96)⟩,⟨(R u48 Z792 48),(R u117 (R u109 Z1898 109) 117),(R u63 Z3023 63),Z4154⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1115 82),(R u48 Z2228 48),Z3517⟩,⟨(R u65 Z447 65),(R u82 Z1334 82),Z2607,Z3943⟩,⟨(R u109 Z657 109),(R u127 (R u95 Z1594 95) 127),Z2866,(R Z4044 u91 91)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1964,Z3113,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨Z288,(R u95 Z1163 95),(R Z2271 u112 112),Z3670⟩,⟨Z525,Z1403,Z2670,(R Z3966 u96 96)⟩,⟨Z718,(R u98 Z1739 98),Z2919,(R (R Z4067 u96 96) u103 103)⟩,⟨Z949,Z2053,Z3187,Z949⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1012 82),(R u98 Z2145 98),(R u63 Z3241 63)⟩,⟨Z343,Z1215,(R u109 Z2363 109),Z3897⟩,⟨Z597,(R u95 Z1476 95),(R (R (R u117 Z2750 117) u119 119) u125 125),Z3996⟩,⟨Z778,(R u98 Z1829 98),Z2997,(R Z4112 u103 103)⟩⟩,⟨⟨Z174,(R u18 Z1077 18),(R Z2195 u171 171),Z3321⟩,⟨Z405,(R Z1285 u91 91),(R (R u48 Z2459 48) u176 176),(R Z3923 u91 91)⟩,⟨Z620,Z1514,Z2799,Z4026⟩,⟨(R u48 Z797 48),(R u34 Z1917 34),(R u63 Z3030 63),Z4162⟩⟩,⟨⟨(R u65 Z226 65),Z1126,(R u48 Z2236 48),Z3553⟩,⟨Z455,Z1351,(R Z2620 u179 179),(R Z3949 u103 103)⟩,⟨(R u109 Z664 109),Z1617,(R Z2883 u184 184),(R Z4049 u91 91)⟩,⟨(R u18 Z890 18),(R Z1982 u167 167),(R Z3121 u123 123),(R u18 Z890 18)⟩⟩,⟨⟨Z300,Z1182,(R u109 Z2311 109),Z3756⟩,⟨Z531,Z1413,Z2681,Z3973⟩,⟨Z722,Z1763,(R Z2938 u185 185),(R Z4075 u96 96)⟩,⟨(R Z964 u91 91),Z2064,(R Z3201 u190 190),(R Z964 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1026,(R u98 Z2154 98),(R u63 Z3265 63)⟩,⟨Z380,(R Z1229 u96 96),Z2375,(R Z3903 u96 96)⟩,⟨Z606,(R u95 Z1485 95),Z2767,Z4011⟩,⟨Z783,(R u98 Z1839 98),Z3004,Z4120⟩⟩,⟨⟨Z184,(R u18 Z1089 18),Z2211,Z3328⟩,⟨(R u1 Z421 1),(R u82 Z1319 82),(R Z2513 u53 53),Z3929⟩,⟨Z645,Z1533,(R u63 Z2815 63),Z4032⟩,⟨Z814,(R u98 Z1937 98),(R u63 Z3037 63),Z4166⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1151 u31 31) u151 151),Z2252,Z3633⟩,⟨Z498,(R (R Z1366 u31 31) u155 155),(R (R Z2641 u119 119) u123 123),Z3958⟩,⟨Z699,(R (R Z1631 u31 31) u160 160),Z2901,Z4054⟩,⟨(R u82 Z903 82),(R u48 Z2013 48),(R u63 Z3128 63),(R u82 Z903 82)⟩⟩,⟨⟨Z310,Z1190,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3799⟩,⟨Z543,(R (R Z1442 u91 91) u96 96),Z2692,Z3979⟩,⟨Z735,Z1782,Z2958,(R Z4079 u103 103)⟩,⟨(R u18 Z981 18),Z2093,Z3223,(R u18 Z981 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z999 82),(R u109 Z2103 109),(R u63 Z3232 63)⟩,⟨Z320,Z1199,(R u48 Z2341 48),Z3866⟩,⟨(R Z559 u91 91),(R (R Z1468 u31 31) u157 157),(R Z2699 u114 114),Z3985⟩,⟨(R u95 Z753 95),Z1799,Z2965,Z4099⟩⟩,⟨⟨(R u65 Z127 65),(R u117 Z1058 117),Z2166,(R u63 (R u48 Z3270 48) 63)⟩,⟨Z395,Z1248,(R u63 Z2399 63),Z3915⟩,⟨Z613,Z1501,(R u117 Z2783 117),Z4016⟩,⟨Z789,(R (R Z1877 u45 45) u53 53),(R Z3016 u114 114),Z4147⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1109 82),(R (R Z2222 u111 111) u123 123),Z3495⟩,⟨(R u65 Z441 65),(R u82 Z1329 82),(R u34 (R u18 Z2560 18) 34),Z3939⟩,⟨Z652,Z1546,Z2859,(R (R Z4038 u91 91) u103 103)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1948 98),(R Z3094 u188 188),(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨Z275,(R u95 Z1157 95),Z2265,Z3651⟩,⟨Z519,Z1399,Z2652,Z3963⟩,⟨Z705,(R u34 (R Z1729 u2 2) 34),(R (R Z2910 u119 119) u128 128),Z4063⟩,⟨Z917,Z2021,Z3184,Z917⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1009 82),Z2117,(R u63 Z3237 63)⟩,⟨Z332,Z1211,(R u48 Z2345 48),Z3871⟩,⟨Z593,(R (R Z1473 u31 31) u157 157),(R u117 Z2745 117),(R Z3993 u103 103)⟩,⟨(R u95 Z767 95),(R u98 Z1826 98),Z2992,(R Z4108 u103 103)⟩⟩,⟨⟨Z139,(R u117 Z1069 117),Z2190,(R u63 (R u48 Z3274 48) 63)⟩,⟨Z402,Z1271,(R u48 Z2453 48),Z3919⟩,⟨Z617,Z1510,Z2793,Z4020⟩,⟨(R u48 Z793 48),Z1905,(R u63 Z3024 63),Z4155⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1119 82),(R u48 Z2229 48),Z3521⟩,⟨(R u65 Z449 65),Z1337,(R Z2615 u179 179),(R Z3944 u91 91)⟩,⟨(R u109 Z659 109),(R u127 (R u95 Z1595 95) 127),Z2869,(R Z4046 u91 91)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1968,(R (R Z3118 u123 123) u128 128),(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z289,(R u95 Z1166 95),(R Z2275 u112 112),Z3697⟩,⟨Z528,Z1404,Z2678,Z3967⟩,⟨Z719,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2933 u185 185),(R Z4068 u96 96)⟩,⟨Z950,Z2056,(R Z3198 u190 190),Z950⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1021,(R u98 Z2148 98),(R u63 Z3242 63)⟩,⟨(R Z349 u103 103),Z1218,(R u109 Z2364 109),Z3900⟩,⟨Z599,Z1478,(R (R u117 Z2751 117) u125 125),Z4006⟩,⟨Z779,(R u98 Z1836 98),Z2998,(R Z4113 u103 103)⟩⟩,⟨⟨Z175,(R u18 Z1081 18),(R Z2196 u171 171),Z3324⟩,⟨Z406,Z1288,(R (R u48 Z2460 48) u176 176),Z3924⟩,⟨Z621,Z1515,(R Z2805 u114 114),Z4028⟩,⟨Z804,(R u34 Z1922 34),(R u63 Z3031 63),Z4163⟩⟩,⟨⟨(R u65 Z227 65),Z1129,(R u48 Z2240 48),Z3559⟩,⟨Z486,Z1356,Z2623,Z3950⟩,⟨Z665,(R (R Z1628 u31 31) u160 160),(R Z2884 u184 184),(R Z4050 u96 96)⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1983 u167 167),(R (R Z3122 u123 123) u128 128),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z305,Z1184,(R u109 Z2320 109),Z3773⟩,⟨Z532,Z1436,Z2682,Z3975⟩,⟨Z723,Z1770,Z2946,(R Z4076 u96 96)⟩,⟨(R Z965 u91 91),Z2067,Z3220,(R Z965 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1046 u53 53),(R u98 Z2157 98),(R u63 Z3266 63)⟩,⟨Z382,(R Z1230 u96 96),(R Z2381 u112 112),(R Z3906 u103 103)⟩,⟨Z607,(R u95 Z1487 95),(R Z2776 u53 53),Z4012⟩,⟨(R u48 Z784 48),(R u98 Z1840 98),Z3007,Z4121⟩⟩,⟨⟨Z185,(R u18 Z1094 18),(R (R Z2217 u111 111) u123 123),Z3488⟩,⟨(R u1 Z423 1),(R u82 Z1322 82),(R u117 Z2525 117),Z3934⟩,⟨Z646,Z1534,(R u63 Z2823 63),Z4033⟩,⟨(R (R Z826 u96 96) u112 112),(R u98 Z1938 98),Z3071,Z4167⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1153 u31 31) u151 151),Z2253,Z3635⟩,⟨(R Z509 u66 66),(R (R Z1367 u31 31) u155 155),(R (R Z2642 u119 119) u123 123),Z3959⟩,⟨Z700,(R u34 (R u1 Z1663 1) 34),(R (R Z2906 u119 119) u128 128),Z4057⟩,⟨(R u82 Z906 82),Z2014,(R u63 Z3137 63),(R u82 Z906 82)⟩⟩,⟨⟨Z315,Z1191,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3813⟩,⟨Z545,Z1447,Z2693,Z3980⟩,⟨(R (R Z747 u31 31) u143 143),Z1792,(R (R Z2959 u123 123) u125 125),Z4081⟩,⟨(R u18 Z983 18),Z2094,(R (R Z3224 u125 125) u128 128),(R u18 Z983 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1000 82),Z2106,(R u63 Z3233 63)⟩,⟨Z328,Z1200,(R u48 Z2342 48),Z3868⟩,⟨(R Z562 u91 91),(R (R Z1469 u31 31) u157 157),(R u117 Z2732 117),Z3986⟩,⟨(R u95 Z756 95),(R u34 Z1800 34),Z2966,Z4101⟩⟩,⟨⟨(R u65 Z128 65),(R u117 Z1059 117),Z2170,(R u63 Z3271 63)⟩,⟨Z399,Z1260,(R u63 Z2401 63),Z3916⟩,⟨Z614,Z1502,(R u117 Z2787 117),(R Z4017 u91 91)⟩,⟨(R u48 Z790 48),(R u117 (R u109 Z1886 109) 117),(R Z3017 u114 114),Z4149⟩⟩,⟨⟨Z194,(R u82 Z1113 82),Z2223,Z3496⟩,⟨(R u65 Z443 65),(R u82 Z1331 82),(R u34 (R u18 Z2561 18) 34),Z3940⟩,⟨(R u109 Z653 109),(R Z1547 u96 96),Z2863,(R Z4039 u91 91)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1949 98),(R Z3096 u188 188),(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨Z281,(R u95 Z1160 95),Z2269,Z3661⟩,⟨Z522,Z1400,Z2656,(R Z3964 u91 91)⟩,⟨Z706,(R u98 Z1735 98),(R Z2911 u128 128),Z4064⟩,⟨Z935,(R u48 Z2028 48),Z3185,Z935⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1010 82),(R u34 Z2119 34),(R u63 Z3238 63)⟩,⟨Z334,Z1212,(R u109 Z2361 109),Z3895⟩,⟨Z594,(R u95 Z1474 95),(R (R (R u117 Z2747 117) u119 119) u125 125),(R Z3994 u103 103)⟩,⟨(R Z772 u111 111),(R u98 Z1827 98),Z2994,(R Z4110 u103 103)⟩⟩,⟨⟨Z172,Z1070,(R Z2191 u171 171),Z3317⟩,⟨Z403,Z1280,(R (R u48 Z2456 48) u176 176),Z3921⟩,⟨Z618,Z1512,Z2794,(R Z4022 u103 103)⟩,⟨(R u48 Z795 48),(R u34 Z1910 34),(R u63 Z3025 63),Z4156⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1120 82),(R u48 Z2230 48),Z3524⟩,⟨(R u65 Z450 65),Z1349,(R Z2616 u179 179),Z3945⟩,⟨(R u109 Z660 109),(R u127 (R u95 Z1599 95) 127),(R Z2880 u184 184),(R Z4047 u91 91)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1977,(R (R Z3119 u123 123) u128 128),(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u95 Z1169 95),(R u109 Z2307 109),Z3703⟩,⟨Z529,Z1407,Z2679,(R Z3969 u103 103)⟩,⟨Z720,Z1746,(R Z2934 u185 185),(R Z4071 u96 96)⟩,⟨Z953,(R (R Z2058 u103 103) u112 112),(R Z3199 u190 190),Z953⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1023,(R u98 Z2151 98),(R u63 Z3244 63)⟩,⟨(R Z352 u103 103),Z1224,(R u109 Z2365 109),(R Z3901 u91 91)⟩,⟨Z601,Z1481,(R (R (R u117 Z2752 117) u119 119) u125 125),Z4009⟩,⟨Z780,(R u98 Z1837 98),Z3001,Z4116⟩⟩,⟨⟨Z176,(R u18 Z1083 18),Z2198,Z3325⟩,⟨(R u1 Z417 1),(R u18 Z1297 18),Z2488,(R Z3925 u96 96)⟩,⟨Z630,Z1516,(R u63 Z2811 63),Z4030⟩,⟨Z805,(R u98 Z1932 98),(R u63 Z3035 63),Z4164⟩⟩,⟨⟨(R u65 Z231 65),Z1136,(R u48 Z2241 48),Z3613⟩,⟨Z489,(R (R Z1363 u31 31) u155 155),Z2624,Z3955⟩,⟨Z681,(R (R Z1629 u31 31) u160 160),Z2897,Z4051⟩,⟨(R u82 Z901 82),(R Z1984 u167 167),(R Z3123 u128 128),(R u82 Z901 82)⟩⟩,⟨⟨Z308,Z1186,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3774⟩,⟨Z539,Z1440,Z2690,Z3977⟩,⟨Z724,Z1780,Z2947,(R Z4077 u96 96)⟩,⟨(R Z967 u91 91),(R Z2089 u45 45),Z3221,(R Z967 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1048 u53 53),(R u98 Z2158 98),(R u63 (R u48 Z3267 48) 63)⟩,⟨Z383,Z1235,(R u63 (R u48 Z2388 48) 63),Z3907⟩,⟨Z608,Z1490,(R Z2778 u53 53),Z4013⟩,⟨Z785,(R u98 Z1841 98),Z3010,Z4122⟩⟩,⟨⟨Z186,(R u82 Z1103 82),(R Z2218 u111 111),Z3489⟩,⟨(R u65 Z434 65),(R u82 Z1323 82),(R (R Z2538 u97 97) u114 114),Z3936⟩,⟨(R u109 Z648 109),Z1535,(R u63 Z2824 63),(R Z4034 u91 91)⟩,⟨(R (R Z827 u96 96) u112 112),(R u98 Z1942 98),Z3079,(R (R Z827 u96 96) u112 112)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1154 u31 31) u151 151),Z2257,Z3637⟩,⟨(R Z510 u66 66),Z1394,(R (R Z2645 u119 119) u123 123),Z3960⟩,⟨Z701,(R u34 (R u1 Z1666 1) 34),(R (R Z2907 u119 119) u128 128),Z4059⟩,⟨(R u82 Z907 82),(R u48 Z2016 48),(R (R Z3149 u45 45) u53 53),(R u82 Z907 82)⟩⟩,⟨⟨Z316,Z1192,(R (R u109 Z2327 109) u125 125),Z3823⟩,⟨Z547,Z1454,(R Z2695 u114 114),Z3982⟩,⟨(R (R Z748 u31 31) u143 143),(R (R Z1793 u97 97) u103 103),(R (R Z2960 u123 123) u125 125),Z4091⟩,⟨(R u18 Z985 18),(R u109 Z2096 109),(R (R Z3225 u125 125) u128 128),(R u18 Z985 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1007 82),(R u109 Z2109 109),(R u63 Z3234 63)⟩,⟨Z329,Z1202,(R u48 Z2343 48),Z3869⟩,⟨(R Z564 u91 91),(R (R Z1470 u31 31) u157 157),(R u117 Z2733 117),(R Z3987 u96 96)⟩,⟨(R u95 Z762 95),(R u34 Z1801 34),Z2969,(R Z4103 u103 103)⟩⟩,⟨⟨(R u65 Z129 65),(R u117 Z1064 117),Z2179,(R u63 (R u48 Z3272 48) 63)⟩,⟨Z400,Z1267,(R u63 Z2402 63),Z3917⟩,⟨Z615,Z1503,(R u117 Z2788 117),Z4018⟩,⟨Z791,(R u109 Z1887 109),(R u63 Z3019 63),Z4151⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1114 82),(R u48 Z2224 48),Z3505⟩,⟨(R u65 Z446 65),(R u82 Z1332 82),Z2594,Z3942⟩,⟨(R u109 Z654 109),(R Z1548 u96 96),Z2865,(R Z4042 u91 91)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1950 98),Z3111,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨Z287,Z1161,(R Z2270 u112 112),Z3665⟩,⟨Z524,Z1401,Z2664,Z3965⟩,⟨Z711,(R u98 Z1736 98),Z2912,(R Z4065 u96 96)⟩,⟨Z940,(R u48 Z2031 48),Z3186,Z940⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1011 82),(R u34 Z2128 34),(R u63 Z3239 63)⟩,⟨Z340,Z1214,(R u109 Z2362 109),Z3896⟩,⟨Z595,(R u95 Z1475 95),(R (R (R u117 Z2748 117) u119 119) u125 125),Z3995⟩,⟨Z777,(R u98 Z1828 98),Z2995,(R Z4111 u103 103)⟩⟩,⟨⟨Z173,Z1076,(R Z2193 u171 171),Z3318⟩,⟨Z404,(R Z1282 u91 91),(R (R u48 Z2458 48) u176 176),Z3922⟩,⟨Z619,Z1513,Z2795,Z4023⟩,⟨(R u48 Z796 48),(R u34 Z1916 34),(R u63 Z3029 63),Z4157⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1121 82),(R u48 Z2235 48),Z3546⟩,⟨(R u65 Z452 65),Z1350,(R Z2619 u179 179),(R Z3946 u96 96)⟩,⟨(R u109 Z663 109),(R (R u95 (R Z1600 u91 91) 95) u96 96),(R Z2881 u184 184),(R Z4048 u91 91)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1979 u167 167),(R (R Z3120 u123 123) u128 128),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R Z298 u66 66),(R Z1178 u119 119),(R u109 Z2309 109),Z3704⟩,⟨Z530,Z1412,Z2680,Z3970⟩,⟨Z721,Z1751,(R Z2935 u185 185),(R Z4073 u96 96)⟩,⟨Z962,(R (R Z2059 u103 103) u112 112),(R Z3200 u190 190),Z962⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1025,(R u98 Z2152 98),(R (R u63 (R Z3247 u31 31) 63) u191 191)⟩,⟨Z353,Z1227,Z2374,Z3902⟩,⟨Z605,(R u95 Z1484 95),Z2753,Z4010⟩,⟨(R u48 Z781 48),(R u98 Z1838 98),Z3003,Z4118⟩⟩,⟨⟨Z177,(R u18 Z1087 18),Z2205,Z3327⟩,⟨(R u1 Z420 1),(R u82 Z1316 82),(R Z2511 u53 53),(R Z3928 u103 103)⟩,⟨Z632,Z1532,(R u63 Z2814 63),Z4031⟩,⟨Z808,(R u98 Z1936 98),(R u63 Z3036 63),Z4165⟩⟩,⟨⟨(R u65 Z232 65),Z1139,(R u48 Z2242 48),Z3632⟩,⟨Z497,(R (R Z1364 u31 31) u155 155),Z2630,Z3957⟩,⟨Z698,(R (R Z1630 u31 31) u160 160),Z2898,(R Z4053 u103 103)⟩,⟨(R u82 Z902 82),Z2011,(R u63 Z3125 63),(R u82 Z902 82)⟩⟩,⟨⟨Z309,Z1187,(R (R u109 Z2324 109) u111 111),Z3794⟩,⟨Z542,(R (R Z1441 u91 91) u96 96),Z2691,Z3978⟩,⟨Z729,Z1781,Z2948,(R Z4078 u96 96)⟩,⟨(R u18 Z971 18),(R u109 Z2091 109),Z3222,(R u18 Z971 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u117 Z1053 117),(R u98 Z2160 98),(R u63 Z3268 63)⟩,⟨Z385,Z1236,(R u63 (R u48 Z2390 48) 63),Z3912⟩,⟨Z609,(R Z1498 u125 125),(R u117 Z2781 117),Z4014⟩,⟨(R u48 Z786 48),Z1850,(R Z3013 u114 114),Z4123⟩⟩,⟨⟨Z187,(R u82 Z1107 82),(R (R Z2219 u111 111) u123 123),Z3491⟩,⟨(R u65 Z437 65),(R u82 Z1325 82),(R u34 (R u18 Z2551 18) 34),Z3937⟩,⟨Z650,Z1536,(R u63 Z2826 63),(R (R Z4035 u91 91) u96 96)⟩,⟨(R (R Z828 u96 96) u112 112),(R u98 Z1943 98),(R Z3092 u188 188),(R (R Z828 u96 96) u112 112)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1155 u31 31) u151 151),Z2258,Z3639⟩,⟨Z512,Z1395,(R (R Z2646 u119 119) u123 123),Z3961⟩,⟨Z702,(R u34 (R u1 Z1668 1) 34),(R Z2908 u119 119),Z4061⟩,⟨(R u82 Z910 82),(R u48 Z2019 48),Z3177,(R u82 Z910 82)⟩⟩,⟨⟨Z318,Z1196,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3824⟩,⟨Z551,Z1456,(R Z2696 u114 114),(R Z3983 u91 91)⟩,⟨(R (R Z749 u31 31) u143 143),(R (R Z1794 u97 97) u103 103),(R (R Z2961 u123 123) u125 125),Z4095⟩,⟨(R u82 Z997 82),(R u109 Z2097 109),(R (R Z3226 u125 125) u128 128),(R u82 Z997 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
