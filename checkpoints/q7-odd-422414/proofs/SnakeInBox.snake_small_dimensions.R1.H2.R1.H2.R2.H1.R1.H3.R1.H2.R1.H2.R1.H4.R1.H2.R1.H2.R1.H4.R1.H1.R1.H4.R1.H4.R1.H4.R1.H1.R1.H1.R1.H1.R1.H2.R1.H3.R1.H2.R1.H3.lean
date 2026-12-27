import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2082588 : Store4 := (node (node (node (node (node (lf 155655) (lf 7852171315) (lf 1657386792527921232) (lf 12214681654)) (node (lf 3422773267) (lf 1532077) (lf 3359007) (lf 131956831289446)) (node (lf 53328528793629) (lf 15906513101) (lf 3539297) (lf 53328528793629)) (node (lf 15637815465) (lf 53332555767837) (lf 126454307012636) (lf 15637815465))) (node (node (lf 4764852231) (lf 101717107859607) (lf 134156727894226) (lf 12885450816)) (node (lf 47830836387863) (lf 12953526433) (lf 3522863) (lf 47830836387863)) (node (lf 88521223381137) (lf 53331750363153) (lf 3424633) (lf 88521223381137)) (node (lf 1360113478899417102) (lf 1876069) (lf 15435874334) (lf 1360113478899417102))) (node (node (lf 9597722763) (lf 106115288719541) (lf 1693419988130136120) (lf 1876163)) (node (lf 101715631349911) (lf 1876181) (lf 3178821) (lf 101715631349911)) (node (lf 1417385) (lf 6241820755) (lf 9664225296) (lf 1417385)) (node (lf 35737416572945) (lf 1044962122311188646) (lf 1335392) (lf 35737416572945))) (node (node (lf 2080497675) (lf 7084382990303170461848) (lf 3187075) (lf 16241279062)) (node (lf 102814874558603) (lf 15638012103) (lf 3277139) (lf 102814874558603)) (node (lf 127004935774343) (lf 53332287348809) (lf 10201251864) (lf 127004935774343)) (node (lf 8855301943827363070096) (lf 132506789159081) (lf 11677769774) (lf 8855301943827363070096)))) (node (node (node (lf 1335431) (lf 1482931) (lf 132506990739664) (lf 105565599039546)) (node (lf 10403111059) (lf 12953428125) (lf 3490079) (lf 16241279082)) (node (lf 35736342749201) (lf 183623811153990) (lf 3211625) (lf 35736342749201)) (node (lf 102816082665643) (lf 1810637) (lf 136349911810076) (lf 102816082665643))) (node (node (lf 11208351879) (lf 101167352037526) (lf 133605831098546) (lf 12885729344)) (node (lf 30238650327047) (lf 614467) (lf 3359031) (lf 30238650327047)) (node (lf 105563922071696) (lf 131955422757064) (lf 3219847) (lf 105563922071696)) (node (lf 96768768688294) (lf 1908965) (lf 16643981342) (lf 96768768688294))) (node (node (lf 11476787339) (lf 106115288719513) (lf 136905574121688) (lf 1597546)) (node (lf 119307817394313) (lf 6912925767) (lf 3293509) (lf 119307817394313)) (node (lf 1876141) (lf 14564368595) (lf 15369109520) (lf 1876141)) (node (lf 132503030849709) (lf 66528037642343) (lf 16107044899) (lf 132503030849709))) (node (node (lf 96216999387271) (lf 3959775259) (lf 3326211) (lf 868448)) (node (lf 12550627467) (lf 14564270217) (lf 3473751) (lf 12550627467)) (node (lf 127005875298439) (lf 66526963769429) (lf 133051108442136) (lf 127005875298439)) (node (lf 92487031319405306755432466) (lf 9150666052578913616040) (lf 131953073193006) (lf 92487031319405306755432466)))) (node (node (node (lf 1597579) (lf 2007221) (lf 1085497268139327664) (lf 12483035194)) (node (lf 29139004497941) (lf 1417373) (lf 3260709) (lf 136355683172466)) (node (lf 53328528777241) (lf 1712209) (lf 3482023) (lf 53328528777241)) (node (lf 837764100167843978) (lf 53332555800657) (lf 12214255646) (lf 837764100167843978))) (node (node (lf 13356032135) (lf 66524279136309) (lf 136905641320661) (lf 131954281152576)) (node (lf 100615582834823) (lf 1663171) (lf 3391803) (lf 100615582834823)) (node (lf 1368227) (lf 1728595) (lf 85771570872336) (lf 1368227)) (node (lf 1450033) (lf 57731273252903) (lf 12215148598) (lf 1450033))) (node (node (lf 112710479093899) (lf 136901614297241) (lf 942187) (lf 16241942642)) (node (lf 7969822190145161576584) (lf 109964519030918) (lf 3162443) (lf 7969822190145161576584)) (node (lf 30239724216359) (lf 14564368533) (lf 133050571571216) (lf 30239724216359)) (node (lf 106114751783057) (lf 136905372803303) (lf 16644333688) (lf 106114751783057))) (node (node (lf 7674638247921714299016) (lf 12550758555) (lf 3514795) (lf 15436914790)) (node (lf 17044242358287) (lf 12175328511995280900106) (lf 3244381) (lf 17044242358287)) (node (lf 8486322024707295297670) (lf 136903762026649) (lf 95667980976156) (lf 8486322024707295297670)) (node (lf 102816619585683) (lf 1941613) (lf 105565330604086) (lf 102816619585683)))) (node (node (node (lf 1105927) (lf 1396146674501828630) (lf 7718199347) (lf 12483117114)) (node (lf 954862087519248530) (lf 175926222979104) (lf 3326247) (lf 954862087519248530)) (node (lf 35736342700049) (lf 6510223377) (lf 3309941) (lf 35736342700049)) (node (lf 1417357) (lf 1585320401054597152) (lf 1597470) (lf 1417357))) (node (node (lf 2885787659) (lf 66524279136281) (lf 16712114357) (lf 1597526)) (node (lf 84628054252200188107210772) (lf 11953940565911115726914) (lf 3473729) (lf 84628054252200188107210772)) (node (lf 434217) (lf 12470512450370236071954) (lf 95667175669776) (lf 434217)) (node (lf 62126769446959) (lf 1612345298024710182) (lf 12886237248) (lf 62126769446959))) (node (node (lf 17043571204103) (lf 106115288604825) (lf 2007261) (lf 1876054)) (node (lf 17044376608779) (lf 4899528713) (lf 3457359) (lf 17044376608779)) (node (lf 96218610196615) (lf 1540279456911376406) (lf 95667712540696) (lf 96218610196615)) (node (lf 106114751733905) (lf 136904835915945) (lf 11677491246) (lf 106114751733905))) (node (node (lf 1812111379) (lf 12953542829) (lf 3522841) (lf 16241279077)) (node (lf 1318945) (lf 7315628109) (lf 3440993) (lf 1318945)) (node (lf 12416524455) (lf 1728667) (lf 13087506460) (lf 12416524455)) (node (lf 6863008549520194945170) (lf 15906480301) (lf 12214599734) (lf 6863008549520194945170))))) (node (node (node (node (lf 9518817198302440800262) (lf 7852204085) (lf 1657386792527724592) (lf 131953610063926)) (node (lf 5570256915) (lf 1532061) (lf 3408159) (lf 133056342933606)) (node (lf 18144022437905) (lf 15906480269) (lf 3424615) (lf 18144022437905)) (node (lf 15637881001) (lf 53332555702301) (lf 10469851164) (lf 15637881001))) (node (node (lf 2617434119) (lf 100617327796375) (lf 134156727894194) (lf 13087801408)) (node (lf 47832447000599) (lf 12953460897) (lf 3277107) (lf 47832447000599)) (node (lf 106113677893785) (lf 62128917192721) (lf 3449251) (lf 106113677893785)) (node (lf 1360113478899384334) (lf 860261) (lf 868382) (lf 1360113478899384334))) (node (node (lf 11476770955) (lf 101717107974297) (lf 1693419987324829752) (lf 15435874371)) (node (lf 119307817394327) (lf 1026937276964864194) (lf 3195205) (lf 119307817394327)) (node (lf 1482921) (lf 6241853525) (lf 13087408144) (lf 1482921)) (node (lf 62126769446953) (lf 127558852591782) (lf 1876003) (lf 62126769446953))) (node (node (lf 2080497671) (lf 9150449853405299277976) (lf 3227907) (lf 16643981398)) (node (lf 10537361547) (lf 14564335817) (lf 3342675) (lf 10537361547)) (node (lf 100617059360903) (lf 66526963769431) (lf 10201333784) (lf 100617059360903)) (node (lf 1466419) (lf 136904835670185) (lf 15369355310) (lf 1466419)))) (node (node (node (lf 1597575) (lf 12148170901) (lf 132506990739632) (lf 12482797626)) (node (lf 12013723795) (lf 1581229) (lf 3522847) (lf 16643981418)) (node (lf 53328528793617) (lf 183623811153934) (lf 3309929) (lf 53328528793617)) (node (lf 96218878664843) (lf 14832738461) (lf 286750) (lf 96218878664843))) (node (node (lf 13355835527) (lf 100617260679318) (lf 2007157) (lf 15369502784)) (node (lf 47830836371463) (lf 680003) (lf 3424567) (lf 47830836371463)) (node (lf 319523) (lf 114912656949392) (lf 3416479) (lf 319523)) (node (lf 96768768688270) (lf 1941733) (lf 11677319203) (lf 96768768688270))) (node (node (lf 13624270987) (lf 136902151184567) (lf 136905574121656) (lf 16107044931)) (node (lf 119309428072601) (lf 5839052807) (lf 3342661) (lf 119309428072601)) (node (lf 1876149) (lf 16443416787) (lf 126453501706256) (lf 1876149)) (node (lf 106114751783081) (lf 66528037642313) (lf 16107462768) (lf 106114751783081))) (node (node (lf 79174434898054) (lf 1414162721943142426) (lf 3350935) (lf 16107044960)) (node (lf 51129237069845) (lf 15638012041) (lf 3490135) (lf 51129237069845)) (node (lf 6715398561535624495238) (lf 66526963769417) (lf 136349643374616) (lf 6715398561535624495238)) (node (lf 102816619602099) (lf 7315742795) (lf 133052584837166) (lf 102816619602099)))) (node (node (node (lf 1335443) (lf 1499191) (lf 1990771) (lf 12483076154)) (node (lf 46731190542357) (lf 864793395117523100) (lf 3309861) (lf 46731190542357)) (node (lf 35736342732817) (lf 6510223437) (lf 3506545) (lf 35736342732817)) (node (lf 11879686315) (lf 1585320401323098192) (lf 12482723870) (lf 11879686315))) (node (node (lf 92919001391241) (lf 35737953558553) (lf 16443662549) (lf 133053792796736)) (node (lf 83573018345606) (lf 1728707) (lf 3350935) (lf 83573018345606)) (node (lf 1400995) (lf 63227757764691) (lf 9663922192) (lf 1400995)) (node (lf 35737416622125) (lf 1612345848116297798) (lf 12482723875) (lf 35737416622125))) (node (node (lf 112710479126669) (lf 106115288703129) (lf 942139) (lf 16644595832)) (node (lf 7969822190145161560200) (lf 5436416071) (lf 3342667) (lf 7969822190145161560200)) (node (lf 56628540203047) (lf 48934106488855) (lf 136349106503696) (lf 56628540203047)) (node (lf 132503030849681) (lf 132506789404873) (lf 100067235512366) (lf 132503030849681))) (node (node (lf 7674638256168252850312) (lf 102816351084699) (lf 3547567) (lf 868453)) (node (lf 1288047087694594070) (lf 13758980235) (lf 3293533) (lf 1288047087694594070)) (node (lf 1384489) (lf 136903761928345) (lf 100066027552796) (lf 1384489)) (node (lf 133603213631667) (lf 16175177933) (lf 12214362166) (lf 133603213631667)))) (node (node (node (lf 4764803079) (lf 1396146674501730326) (lf 134706483716307) (lf 131953878499386)) (node (lf 1237015) (lf 175926222913568) (lf 3359023) (lf 1237015)) (node (lf 53328528744465) (lf 7583965201) (lf 3342709) (lf 53328528744465)) (node (lf 1941677) (lf 1859683) (lf 704542) (lf 1941677))) (node (node (lf 1812062219) (lf 66524816023605) (lf 2039929) (lf 786499)) (node (lf 84628054252200188107210760) (lf 1745091) (lf 3506497) (lf 84628054252200188107210760)) (node (lf 10773348927599370633250) (lf 16309199059) (lf 100065222246416) (lf 10773348927599370633250)) (node (lf 62125695688721) (lf 128108608643239) (lf 1597603) (lf 62125695688721))) (node (node (lf 25840603766799) (lf 136902151184553) (lf 1941725) (lf 15435874390)) (node (lf 32437673631771) (lf 7047028745) (lf 3490127) (lf 32437673631771)) (node (lf 127005338443943) (lf 1540278906820018198) (lf 100065759117336) (lf 127005338443943)) (node (lf 132504104607913) (lf 128108608430249) (lf 13087653934) (lf 132504104607913))) (node (node (lf 3422724115) (lf 12953542813) (lf 3244315) (lf 16242221170)) (node (lf 18144022470681) (lf 14027432139) (lf 3473761) (lf 18144022470681)) (node (lf 11342766217) (lf 1663131) (lf 10469687324) (lf 11342766217)) (node (lf 8929043885775664726162) (lf 1080994217999302828) (lf 12214640694) (lf 8929043885775664726162))))) (node (node (node (node (lf 1138823) (lf 7852171285) (lf 1657386792259289136) (lf 133053121708086)) (node (lf 5570453523) (lf 12953493661) (lf 3440927) (lf 136354877866086)) (node (lf 35736342749209) (lf 8707854109071898132620) (lf 3457383) (lf 35736342749209)) (node (lf 8560118009301034123400) (lf 1567303803253391388) (lf 131951865233436) (lf 8560118009301034123400))) (node (node (lf 11208302727) (lf 101167352135846) (lf 134156727763122) (lf 12885606464)) (node (lf 30238650327059) (lf 106115221553312) (lf 3309875) (lf 30238650327059)) (node (lf 106113677861009) (lf 132505178579089) (lf 3539321) (lf 106113677861009)) (node (lf 1360112928808026126) (lf 958565) (lf 16107044894) (lf 1360112928808026126))) (node (node (lf 13624254603) (lf 136901614297269) (lf 136905641238745) (lf 15436636262)) (node (lf 119307280507017) (lf 1630279) (lf 3227973) (lf 119307280507017)) (node (lf 1876137) (lf 7852499029) (lf 9664380944) (lf 1876137)) (node (lf 62126769446929) (lf 127008761233574) (lf 868387) (lf 62126769446929))) (node (node (lf 3154370575) (lf 1531963) (lf 3285391) (lf 1876064)) (node (lf 12550643867) (lf 15638077641) (lf 3359063) (lf 12550643867)) (node (lf 127005875364007) (lf 53332287348761) (lf 10201415704) (lf 127005875364007)) (node (lf 63225878470707) (lf 8855486620552901755048) (lf 126455514972206) (lf 63225878470707)))) (node (node (node (lf 1204363) (lf 16443154611) (lf 132506990543024) (lf 13087752250)) (node (lf 14161207443) (lf 1581213) (lf 3178789) (lf 133057014022256)) (node (lf 53330676293663) (lf 183623811121166) (lf 3285391) (lf 53330676293663)) (node (lf 102816082649227) (lf 1810589) (lf 1335326) (lf 102816082649227))) (node (node (lf 11208417415) (lf 1515577) (lf 13724904574675183108148) (lf 126456722931776)) (node (lf 47832447049751) (lf 811075) (lf 3506487) (lf 47832447049751)) (node (lf 352291) (lf 131955422757008) (lf 3383707) (lf 352291)) (node (lf 96768768655502) (lf 2007269) (lf 11678277678) (lf 96768768655502))) (node (node (lf 13624500363) (lf 101717107875993) (lf 136905573990584) (lf 16107724912)) (node (lf 6789122479188201341064) (lf 98531217821732469624815622) (lf 3162439) (lf 6789122479188201341064)) (node (lf 1026919682631073954) (lf 14832836821) (lf 9664544784) (lf 1026919682631073954)) (node (lf 97318524493969) (lf 108807456308923179341512744) (lf 16241279011) (lf 97318524493969))) (node (node (lf 95667109314694) (lf 12550824107) (lf 3449251) (lf 16241279072)) (node (lf 10478164982626875817996) (lf 1663051) (lf 3539287) (lf 10478164982626875817996)) (node (lf 8486285992611741450374) (lf 66526963769369) (lf 10469228572) (lf 8486285992611741450374)) (node (lf 133602945179827) (lf 7181459531) (lf 136351119769646) (lf 133602945179827)))) (node (node (node (lf 1597587) (lf 31339772698647) (lf 7852679251) (lf 15369453626)) (node (lf 86321931657363) (lf 1581121) (lf 3326245) (lf 86321931657363)) (node (lf 53328528777233) (lf 6510223433) (lf 3539313) (lf 53328528777233)) (node (lf 1417387) (lf 1585320401323098144) (lf 12885426206) (lf 1417387))) (node (node (lf 110511187435657) (lf 66524816023607) (lf 16443662517) (lf 136352327729216)) (node (lf 100065692762246) (lf 1859779) (lf 3375425) (lf 100065692762246)) (node (lf 1466531) (lf 47834460741651) (lf 9663963152) (lf 1466531)) (node (lf 35737416622121) (lf 1612345848116297766) (lf 12483584058) (lf 35737416622121))) (node (node (lf 918828892453707914) (lf 136902151184565) (lf 876603) (lf 786518)) (node (lf 1269787) (lf 5973286983) (lf 3359055) (lf 1269787)) (node (lf 88859811084653856798556166) (lf 1540279456911474758) (lf 85772107743256) (lf 88859811084653856798556166)) (node (lf 106114751766673) (lf 132506789404841) (lf 102266258800686) (lf 106114751766673))) (node (node (lf 7674638256168252833928) (lf 102816283967642) (lf 3424537) (lf 1876074)) (node (lf 1288047087694594062) (lf 112163810721930) (lf 3318163) (lf 1288047087694594062)) (node (lf 7046897705) (lf 119311240331416) (lf 102265050841116) (lf 7046897705)) (node (lf 133602945163411) (lf 16175177901) (lf 13087719478) (lf 133602945163411)))) (node (node (node (lf 1543626759) (lf 1396146124410372118) (lf 134706483716275) (lf 133053390143546)) (node (lf 17044108140563) (lf 1441187618644951072) (lf 3457327) (lf 17044108140563)) (node (lf 53330676293657) (lf 62128917192781) (lf 3252619) (lf 53330676293657)) (node (lf 1433647) (lf 1035953273856082082) (lf 786462) (lf 1433647))) (node (node (lf 5033287691) (lf 66524816023593) (lf 1693419988130267224) (lf 1597536)) (node (lf 119307280507029) (lf 1679561) (lf 3522881) (lf 119307280507029)) (node (lf 1384611) (lf 16309182611) (lf 102264245534736) (lf 1384611)) (node (lf 35737416605713) (lf 127558852821190) (lf 704547) (lf 35737416605713))) (node (node (lf 2080514063) (lf 136902151184537) (lf 16376496348) (lf 868438)) (node (lf 10404224881745549475850) (lf 14027399367) (lf 3539279) (lf 10404224881745549475850)) (node (lf 100616656707719) (lf 1777753) (lf 102264782405656) (lf 100616656707719)) (node (lf 132503030800529) (lf 136905372803273) (lf 11677646894) (lf 132503030800529))) (node (node (lf 1812127763) (lf 1581243) (lf 3326235) (lf 16644874360)) (node (lf 18144022470673) (lf 15906480331) (lf 3490145) (lf 18144022470673)) (node (lf 15637749927) (lf 120960373571738) (lf 10469769244) (lf 15637749927)) (node (lf 8929061900174174208146) (lf 1974385) (lf 15369420854) (lf 8929061900174174208146))))) (node (node (node (node (lf 1204359) (lf 12416622771) (lf 132507057856721) (lf 136351656640566)) (node (lf 12013707411) (lf 1581237) (lf 3473695) (lf 16107044970)) (node (lf 53328528793625) (lf 5436399631) (lf 3506535) (lf 53328528793625)) (node (lf 1400875) (lf 1810645) (lf 133051376877596) (lf 1400875))) (node (node (lf 10134610055) (lf 101167352135830) (lf 1099011914909499570) (lf 12885688384)) (node (lf 47830836371475) (lf 581699) (lf 3326259) (lf 47830836371475)) (node (lf 88521156264080) (lf 132505178546321) (lf 3187075) (lf 88521156264080)) (node (lf 97318524510375) (lf 1876195) (lf 16241279006) (lf 97318524510375))) (node (node (lf 10403045515) (lf 106115288719529) (lf 136904835801273) (lf 868419)) (node (lf 119307280490633) (lf 5839069255) (lf 3260741) (lf 119307280490633)) (node (lf 1482925) (lf 7852433429) (lf 9664462864) (lf 1482925)) (node (lf 97318524526737) (lf 1908841) (lf 1335402) (lf 97318524526737))) (node (node (lf 96216999387275) (lf 3959840795) (lf 3293443) (lf 15435874400)) (node (lf 12550627475) (lf 15638143177) (lf 3424599) (lf 12550627475)) (node (lf 127005338427527) (lf 66526426882073) (lf 131951596797976) (lf 127005338427527)) (node (lf 63225610002451) (lf 9150634525732254580904) (lf 11677810734) (lf 63225610002451)))) (node (node (node (lf 1335435) (lf 1515701) (lf 132506722107568) (lf 12482953274)) (node (lf 14161436819) (lf 1482909) (lf 3195173) (lf 136355548954736)) (node (lf 35736342732825) (lf 183623408467982) (lf 3457393) (lf 35736342732825)) (node (lf 783720904639398026) (lf 14832738461) (lf 11677319198) (lf 783720904639398026))) (node (node (lf 13355901063) (lf 35737953558581) (lf 16712114419) (lf 12885770304)) (node (lf 100615582834835) (lf 1630403) (lf 3522871) (lf 100615582834835)) (node (lf 417827) (lf 131955422724240) (lf 83572547584016) (lf 417827)) (node (lf 96218677297294) (lf 1892455) (lf 12214255651) (lf 96218677297294))) (node (node (lf 86321394720907) (lf 136901614297257) (lf 136904768684216) (lf 16241279043)) (node (lf 7969822186296669536392) (lf 127007083520135) (lf 3342663) (lf 7969822186296669536392)) (node (lf 1368103) (lf 16443449557) (lf 131951059927056) (lf 1368103)) (node (lf 132503030849705) (lf 108807751456828358694338600) (lf 16241680498) (lf 132503030849705))) (node (node (lf 6493974569610265067656) (lf 12550824091) (lf 3482023) (lf 16643981408)) (node (lf 8117288054694580748428) (lf 7181262859) (lf 3211609) (lf 8117288054694580748428)) (node (lf 8486322021408760414342) (lf 103972048106303450790821912) (lf 10940022812) (lf 8486322021408760414342)) (node (lf 133603213615283) (lf 7181262891) (lf 102266795671606) (lf 133603213615283)))) (node (node (node (lf 873787397950750854) (lf 1396146674501828646) (lf 7852679219) (lf 126456320278586)) (node (lf 99516339658901) (lf 35737953509409) (lf 3309863) (lf 99516339658901)) (node (lf 53330676293661) (lf 7584096337) (lf 3277173) (lf 53330676293661)) (node (lf 1450157) (lf 1585320401323032608) (lf 548894) (lf 1450157))) (node (node (lf 900803498022609030) (lf 66524279136297) (lf 16712114389) (lf 704579)) (node (lf 1253401) (lf 696397) (lf 3440961) (lf 1253401)) (node (lf 1859747) (lf 63227757748243) (lf 10939924496) (lf 1859747)) (node (lf 35737416622097) (lf 1612345848116068390) (lf 12885426211) (lf 35737416622097))) (node (node (lf 1171471) (lf 136901614280857) (lf 2007277) (lf 827478)) (node (lf 17044376608787) (lf 7047028807) (lf 3440975) (lf 17044376608787)) (node (lf 100617059377319) (lf 1540279456911474710) (lf 10200793112) (lf 100617059377319)) (node (lf 132503030833297) (lf 136904835915977) (lf 105564793733166) (lf 132503030833297))) (node (node (lf 1204243) (lf 12953542837) (lf 3490073) (lf 16107044965)) (node (lf 1288047087694561294) (lf 6241787981) (lf 3375457) (lf 1288047087694561294)) (node (lf 11879653543) (lf 1810643) (lf 105563585773596) (lf 11879653543)) (node (lf 133603213598867) (lf 132507057627309) (lf 12214517814) (lf 133603213598867)))) (node (node (node (lf 2617368583) (lf 101717107957911) (lf 133605898215603) (lf 136351925076026)) (node (lf 30238650343447) (lf 12953526449) (lf 3506479) (lf 30238650343447)) (node (lf 53330676293649) (lf 53331750395921) (lf 3375481) (lf 53330676293649)) (node (lf 26941189316623) (lf 1089996469384528034) (lf 1875998) (lf 26941189316623))) (node (node (lf 2885902347) (lf 66524816023577) (lf 1693419988130267192) (lf 1876035)) (node (lf 88520954929289) (lf 1876169) (lf 3547567) (lf 88520954929289)) (node (lf 1417379) (lf 5973385299) (lf 105562780467216) (lf 1417379)) (node (lf 62126769446957) (lf 127558852821158) (lf 1335382) (lf 62126769446957))) (node (node (lf 3154255887) (lf 136901614182553) (lf 3162371) (lf 16107044950)) (node (lf 10537361555) (lf 14564270279) (lf 3162451) (lf 10537361555)) (node (lf 127005875314855) (lf 53332287348821) (lf 105563317338136) (lf 127005875314855)) (node (lf 132504104607889) (lf 136905372803241) (lf 11677728814) (lf 132504104607889))) (node (node (lf 5570224147) (lf 1532085) (lf 3391773) (lf 15435907174)) (node (lf 35736342749213) (lf 14832771277) (lf 3514795) (lf 35736342749213)) (node (lf 12416589993) (lf 1810525) (lf 15369207836) (lf 12416589993)) (node (lf 1482805) (lf 62129454063665) (lf 126456051843126) (lf 1482805))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a4e0dd81c50bad 0x1a4c29c81b90a7d 0x1a5618b83088d27 0x120234bc2e30585) (w 0x1a6625a84818a5a 0xf24337469b81e6 0x14b425a469d8cce 0x12f623984bc8d3f)) (q (w 0x122414e84710975 0x1a8e29185208d43 0x14b424d46a5896e 0x148429184f88d4f) (w 0x1aa622083990a43 0x13da355c10d0731 0x1abe07b86ad8902 0x12da358c52d0a3d))) (q (q (w 0x11bc28246b38a46 0x126e34f849a8a0b 0xfa234fc6b10951 0xbec34b46b182fa) (w 0x122e239848a8d6b 0x121a35bc1b90539 0x151a35cc49d0a22 0x5a35dc10d0212)) (q (w 0x85a35ec13503ee 0x27c07b46bf846a 0x81c0fc46c1820e 0x1b1621784248d87) (w 0xa6c363c69901ed 0x1b2e129814c8d93 0x1b3614682830c11 0x1b3e31c85bf002d)))) (q (q (q (w 0x12ec368c4ff09f9 0x136236ac3970da7 0x13fc26d46d78a22 0x11b623684aa89b7) (w 0x5a36cc6ad072d 0x12c236dc0df01c6 0xa0c30844b18a56 0x18342da86da8dbb)) (q (w 0x16e400b46db81ca 0x18f400b45b98c46 0x16d400b45c18b82 0x96436545b58c1a) (w 0x1b2e0b281a88c1b 0x68c24ec46f0939 0x52c14946df8972 0x14b425446e18292))) (q (q (w 0x1b8e34f821a8953 0x12d2372c6a50881 0x11c425646e78952 0x1bae244821b0dd3) (w 0x1bb61d583ad08b9 0x1214273c52309cd 0x1392378c3590ddf 0x1bce28f84e58a5a)) (q (w 0x87237ac46d0909 0x2d2374c4890dd2 0x16c400b46f78112 0x11cc25045b18bea) (w 0x128627384d688e7 0x18942fb82350cc5 0x1be60b2822a89af 0x181a37dc3890585))))) (q (q (q (q (w 0x1bf62fc85f706c6 0x122237fc4e509ed 0x8d4337447188e2 0x128a244c5f90c4e) (w 0x119624881e908ca 0x124632c85bf0299 0x1252251c4c10571 0x1132235c13b08d6)) (q (w 0xeb42114495885e 0xa6a380c3a70b7f 0x10bc21147038da6 0x1b7e36f829a8e0b) (w 0x13dc26ac52d09a9 0x1122383c30d0a5b 0x1b5c2434709885e 0x1c361f9840c8e17))) (q (q (w 0x1c3e0ad83d50785 0x1964388c6f101ed 0x5941e147138b3e 0x1c5e0b281ae8e2b) (w 0x1c6615782b50789 0x5a350c6a101ed 0x26238dc5ad0bb6 0xe2c077420b8416)) (q (w 0xe9c1d684208717 0x1c7e0c681aa8e3b 0x1c860d186b901ed 0xf9a0b6c13102d9) (w 0x1c8e206840b05ca 0x1c960ab81cb0359 0x185c2d080db0b01 0xea41d6844a8b03)))) (q (q (q (w 0x2bc0f882268e4f 0x1cae237850e8e53 0x1cb62ee83630bd9 0x1ba397c1b70539) (w 0xa62398c0430092 0x149c22f4733896a 0x1cde1e3843e8e6b 0xa6a39cc1b10819)) (q (w 0x126c14d473b896a 0x117c001473d8342 0x1a7c221445f88c2 0x64c0c844618436) (w 0x8cc11a856a8d3f 0x174c11a85d68e7f 0x1d0e11c84408e83 0x12e23a2c2350539))) (q (q (w 0x1652237c50f08de 0x8d4329450f846a 0xe1c37d47478c46 0xa6437382188df7) (w 0x6540cb81aa8e93 0x1d360e681ac8e97 0x12ae25586b30531 0x130426fc52709bd)) (q (w 0x134629384d08d67 0x153a3a7c3c70885 0x1a4e34985e9036e 0x140a3a8c2390c69) (w 0x1b8c21f45038a46 0x10340c083e68dc7 0xba416143e78812 0x5041314753869e)))))) (q (q (q (q (q (w 0x1d5e1b384408eab 0x113a3acc1e304e9 0x83c152475b878e 0xc39a84c08ebb) (w 0x8240fc44c18572 0x4f609e80168e6b 0x8aa3afc39b0845 0x7cc13a476183e6)) (q (w 0xe761d3839c8ec7 0xe523b2c2df05a1 0xc8c1cc47678e06 0x1da627f85128647) (w 0x11323b5c3650729 0xa723b6c4490306 0x17b43a082190dce 0x4ea373c5d30bae))) (q (q (w 0x1196100841708ca 0x1dbe07986ef06ad 0x117417e819b07f5 0x1dce0f984288ee3) (w 0x1dd617282dd0785 0x1dde10c86f501ed 0x103a372c6e50531 0x1bfc1cc477987a2)) (q (w 0xf1c20746ff86b2 0xa7422181b10ef7 0x1ab41cc477d847e 0xc643bfc0f50d5b) (w 0x36c079478180ba 0x13f63b484fc8f07 0x100a3b4c1f30845 0xc5c1cb4785862e)))) (q (q (q (w 0xe6429683088f0f 0x1e2e38580f68f13 0x8623c6c1e30431 0x3ca37ac0f30dea) (w 0xc5c200478f8d5a 0x1bc637880f28f23 0xf541df4793815a 0xc541cc479582be)) (q (w 0x1e660ec82a48f2f 0x15c23cdc3170bd1 0x934114479d8202 0xae23d0c15d0f3f) (w 0x1e8e18984cb8996 0x354072879d01e5 0x28c08e86fe8f4b 0x13ae27f84ea8f4f))) (q (q (w 0xa62306c60d0549 0x1eae28087a9897a 0xe4a257c4bf095d 0x113a3d6c40109fa) (w 0xb40b647af849e 0x3ca3d8c225044e 0xcec16147b3815a 0x40407785708f6b)) (q (w 0x13d428c47b781f2 0x1ee615c842d0992 0x14e42ac81df0c19 0x43408581070bae) (w 0x77e2f185ad01f2 0xb42262c4c50571 0xc61de83bf0062 0x16b61de86b10789))))) (q (q (q (q (w 0x1172306c3d10891 0x1eee37d86b1885e 0xae23dec17d07c9 0x148421e44c98992) (w 0x144424380f48f7f 0x136602e830d09b2 0x144619c86b30571 0x862359c28b0bad)) (q (w 0xe1c22e47c1815a 0x1f0e3d58394870f 0xe623e2c6a50531 0x17407a47c78622) (w 0x89c01682248f93 0x21e043820a8f97 0x7f2105c1370739 0x4c40b541fd826a))) (q (q (w 0x5c6098817082d7 0xb421cec137073d 0x4d40fd42d1855e 0x646099819083f7) (w 0x5ba0c7c133031d 0x4d40fc416f8262 0xe7e1d583fa83f3 0x1ad217ac2b105e9)) (q (w 0xea41f243fb8562 0xfa61d483e887cb 0x1a4a35ac1350d85 0xeb43a94295852a) (w 0x1a7e099869e8d27 0xf32361c2af0ec9 0xe9421643cd8746 0xb3615382cc885b)))) (q (q (q (w 0xf3a178c2a905e1 0x4bc0f443cf8746 0xce6155833883d3 0x1e82095c12b02a9) (w 0x4d439a41558162 0x11961d284648e6b 0xa3a9c3650f4d 0x11a4001446788ce)) (q (w 0xe231800288d3 0x4ea231c48d0275 0x124c09d448d891e 0x123e26182b88277) (w 0x11fa15cc4c70571 0x148c23a447f8a56 0x11de27f847688eb 0x133223cc4bf08f1))) (q (q (w 0x14a424644938a4e 0x123e294848e891b 0x1312001c51d0005 0x143415c44bf8a3a) (w 0x130e27a84f28573 0x1322233c4f508cd 0x12cc23e44c589ea 0x1266259849888fb)) (q (w 0x11a2253c4b3094d 0x4c400b44698966 0x4de09b80168263 0x5a099c133002d) (w 0x4fc00b4135826a 0x12ce2c68016827f 0x5a263c5cf002d 0x15bc00b44c98b96))))))) (q (q (q (q (q (q (w 0x13ce2e88016899b 0x5a27ac5c7002d 0x240a640178a6e 0x3e007814c8013) (w 0x532009c0130299 0xad4105414d8b76 0xe761d3839c89ff 0x53209bc2b5026d)) (q (w 0x1664259414d8c82 0x131e32884c68967 0x1332264c64d0991 0x194c27944cd8af2) (w 0x13d632484f489e7 0x119200bc543002d 0x42c3c04465825e 0x3c00481348a1b))) (q (q (w 0x9d40ca818e8a3b 0x129623384a48a47 0x149e22086f306ad 0xd2e211834b0851) (w 0x11a2294c19b073d 0x14ae07b80ab014e 0x100a218c4310c19 0x5a411445378e56)) (q (w 0x15be18384028a87 0x110a2bcc1b10535 0x6c41e3829d0d4a 0x1c6a2c6c40d0812) (w 0x16ee00780130012 0x171e0f183310849 0x172e1e3814f0785 0x8922e7c1e30ebd)))) (q (q (q (w 0x5a438d43bb8776 0x17460f980e9044a 0x149a306c0a10edd 0x96c2dd45278146) (w 0xa62320c5e304aa 0x16b42f2464d8d32 0x1a6605183568b5b 0x1a9622e83f10801)) (q (w 0x149a3afc0290261 0x131428545278472 0x1e063d484ec8ecb 0x178c16282c90b59) (w 0x1e8622885e68b5b 0x120435184b50ef9 0x8b414c47a7890a 0x14a6294845c8f9b))) (q (q (w 0x11723d0c7a10bd5 0x11bc20247cf886e 0xa342eb446f853a 0x16ee2f185ba8fa3) (w 0xf323e9c0210599 0x1f442b847d582ea 0x1f5e080810d0fa3 0x163a3cfc15f0f3d)) (q (w 0x4443e841df83be 0xb9420547d9823a 0x1f4c18447db881a 0x80c21647d38616) (w 0x108a101c43d0886 0x7423447dd886a 0x761868309007a 0xd541ac807f0671))))) (q (q (q (q (w 0xce400e84e28fbf 0x1fe1aa835900fe 0x1f5621e87d50881 0x16ea3f0c48f0a12) (w 0xa2c152828703b2 0x45c08a85d70a72 0x13c41c247e381f2 0xf417844bf897e)) (q (w 0xe5201ec30d0612 0x7426942f18da6 0x125c095401d807a 0x13c620a835689a7) (w 0xe6435581010fa1 0xf1417083be8fa3 0xdee1bd852285c3 0x149404d848b01e5))) (q (q (w 0x8b40b484410ec2 0x35407385d10e36 0x1094215837b06fa 0x17462c781f30fae) (w 0x103413e81b10dcd 0xdec17d81e30fae 0x1b9e2c782f505fa 0x1f84215826f0849)) (q (w 0xe5418a83130682 0x1a8c27b876f0f1e 0x15c424284810202 0xdf406a80e50f4a) (w 0x17442e980ad0dce 0x17541d785d90bc2 0x1e842c785e708aa 0xff42f685dd0e5a)))) (q (q (q (w 0x1d0405687488bc3 0x9f42e981df0bae 0x9d40f181f30502 0x1784074837d009a) (w 0x163c2f384550baa 0x77e2f685dd0f42 0x10743eb85ad0f11 0xbd41bd8771057a)) (q (w 0x1cb42ee85e305da 0xdee2f483170b1e 0x354072879d0f1d 0x174c056837b06fa) (w 0x179c22a85d50ba2 0x177439687a10b1e 0x77c2f483170bda 0x1d043db86e486f7))) (q (q (w 0xa0c13e80990bae 0x10ac219843503e6 0x134022877104ea 0xdec00680e906fa) (w 0x17b42f1858f03be 0x11542ea87a10e5a 0x4343c040458bce 0x9f40efc5d70e82)) (q (w 0x16b6056835706f7 0x1d84112824d0165 0x63c2dd800502be 0x7cc13a828104fe) (w 0x17442d685d28ba3 0xcc419e83790b1e 0x1cb42ee85ed008a 0x179c22a85d50f42)))))) (q (q (q (q (q (w 0x16b602682f4808b 0x134a2e8c4590849 0x35c11b806308ce 0x86407b821d01b2) (w 0x7cc2e980ad0f66 0x122c25785d103c6 0x163c08083950a02 0x17742f685ab0bb2)) (q (w 0x17543d083af0e5a 0xe342b8837f08aa 0x1141bb85e7008a 0x175422a85e6808b) (w 0x176c105877289a7 0x16ae3d0804509a6 0x174c056837b06b1 0x17b4269858f0b56))) (q (q (w 0x1142f282c90e5a 0xf84204437b8bba 0x115c18885bb07ce 0x108c1cc828104fe) (w 0x1e6c2f181f30fae 0x175413e81df0fa2 0x163c2f3820b08aa 0x13e43d085ed0bb6)) (q (w 0xdec198835509ce 0x1142f282c90e5a 0x1b6407940458bba 0xdee257878c83bf) (w 0xf9e21a81ef0845 0x892269c33106a9 0x16b413a45ab83e6 0x11602285de8b5b)))) (q (q (q (w 0xf601e84d10945 0x11721e7c765079d 0xf7416144d187e6 0xef416f80308bc3) (w 0xdcc1b882c28063 0xd3417f86968bdb 0x1a5e10785ba85ff 0x1b661e384450d49)) (q (w 0x1bfa373c6c70531 0x7c4115471b8142 0x156405185d28e5b 0x16ea3a0c24f04be) (w 0x10a23b2c28f0522 0x1b4c1cc4771867a 0xa2c08b85d68da7 0x83c3b285bb0ae2))) (q (q (w 0xc5c1f887ac8f1b 0xf4437d85e90d62 0x178c2ed83c705ce 0x2c42a1479b86ba) (w 0xbd617a837c8a87 0x144c3f186d10731 0x1d9418b86d90ae2 0x111c1e883d90bd2)) (q (w 0xa042dd444786ba 0x7cc2e982190e82 0x81e11681e3040e 0x1ac413f83f90b75) (w 0x178c2ed86fb0586 0x1564050858e87f3 0xd5c3a083f906e6 0x81c21283310692))))) (q (q (q (q (w 0x140427b84af09ca 0xfe62ee842f06ba 0xfd40ee82570b75 0x1f64204840f0ab2) (w 0xc5c18c85e90a72 0xfe41c983950622 0x1e6c22584550baa 0x1e84217835d0bbe)) (q (w 0xd5a1fcc5e7008a 0x12a427282190b8e 0x174c08e8299096a 0x97c3a0824f0ab2) (w 0x83c32085bb0bae 0x66c223844b045a 0x177c1fc837f0d62 0x1e842ee842f06ba))) (q (q (w 0x1a542f443f9808a 0xb0c1f686b107e6 0xf1c17383b30df6 0x11542ea82070896) (w 0x13a425786d70a0a 0xcc41a4835509da 0x82c16484210846 0x179c2ee83f90bca)) (q (w 0x178c2ed835d085e 0x81e2ef80450f42 0x83c14c86b30b75 0xe4c28084bd0f1a) (w 0x1b5414c4393845a 0x9742eb822d0f1a 0x17741c983650ab2 0x11343b685df062e)))) (q (q (q (w 0x1143d08207085e 0xb0c1f986b08727 0x10841f6c33b0df6 0x17a41e883dd0416) (w 0x11242f185db0726 0x1143d08207085e 0x1ac40cd86968417 0x1db4226820b06fe)) (q (w 0x1143d08207085e 0x81e0c083e4808b 0x82e1ef83d102d9 0x1a621c9c4370585) (w 0x1f3c16143f986ca 0x36429544478df6 0x13941aa451381ea 0x148629083948a57))) (q (q (w 0x14e60df81c308d5 0x14622acc0ad01ed 0x13f41cc4519898a 0xd8c1cc44fd8802) (w 0x163e3df83988ae3 0xf642ddc25f089d 0x174e21586a48b8f 0xbfe22e82ff0891)) (q (w 0x10222eac09f0eed 0x176e1f9845d088a 0xed22efc72b0f09 0xf1c202439b8736) (w 0xb404681308bc7 0x179e11f86068bcb 0xc322f4c501072d 0x126c0d0464189aa)))))))) (q (q (q (q (q (q (q (w 0x6cc0da84628937 0x1a66192870c8d2f 0x1a960d981b50275 0x17f4009800f0b61) (w 0x1b5618c853a8d67 0x1082359c0090d65 0x6b236cc34f0692 0x56c1e1470d80d2)) (q (w 0x6b434f81ae8e83 0x1c4605087108d3f 0xc2a3b2c1d30359 0x1464101478d8a5a) (w 0x14662fe86b28407 0x1ace0ec82590549 0x1dc23cdc17d02dd 0x1dc62fa85b10d7a))) (q (q (w 0x10323cec15b0351 0x4542b647a1832e 0x1eb60a781a28f4b 0x53c23047b788e6) (w 0x11861de83c5078e 0x1c8e0a081c90e45 0x7e23dfc08b0269 0x1f3e2148421041a)) (q (w 0x6ba3e8c1650451 0x5aa3ebc1330262 0x5ae1de83c502fa 0x1d6610e81870eb1) (w 0xf123ecc7270cf9 0x1dea3f0c0290056 0x194299477b8622 0xb2418647e380be)))) (q (q (q (w 0x1f9e18d84048fcb 0x151a27ec31709f9 0x1e341cc47e98636 0x1fae16487108f1b) (w 0x14fa3f6c0ad06ad 0x1fbe31385950216 0x186c2d280db0b09 0x1fce0bf844a8fe3)) (q (w 0xc2a3fac0ad0eed 0x1942ca47f7862e 0x3c00484c68ff3 0x242da47fb8cf6) (w 0x6a23fec615001e 0x3c00481330262 0x11c3af47ff829a 0x1ff2023c1ab0352))) (q (q (w 0x4c3ff475f8026 0x1ffe16485a08ffb 0x167c004800f0965 0x16e2400c59f0026) (w 0x63400488038026 0x200a402c62b0312 0x200e3158009001e 0x201e0b180b10455)) (q (w 0x9d2290c5210881 0xb841684809832a 0x18b416486249017 0x5fc0bc81a8901b) (w 0x204616283c4901f 0x1172296c52d0731 0xb2429548138336 0x1c8e1fa87228a57))))) (q (q (q (q (w 0x2240ac3170731 0x1bfa40bc25504b6 0x6b240cc3110592 0x1c3240dc7e102ce) (w 0x101c194481d82b2 0x6b2194c30105ca 0x1efc203c027005a 0x207e11482250f7f)) (q (w 0x112c22682e70f79 0xcb415e832e8f7b 0x6b40248190865b 0x5e40a0880f065f) (w 0x774400482182fe 0x12f414d482383ae 0x1c0e3818398904b 0x168a413c3d10815))) (q (q (w 0x20ae2c9882988aa 0x11442d3482d8502 0x1db4417c5a3085e 0x20ce22885a29063) (w 0x1b441cc8311081d 0x155c08e82990976 0x96c12f817f0b2a 0xd741ef844b045a)) (q (w 0x20ce41985a6906b 0x20c42ce882f1069 0x20be415827f1002 0xb0a418c25b0895) (w 0xf641df4835864e 0x149e1b38526906f 0xd741b1844f0b51 0x187c1b3855c9073)))) (q (q (q (w 0x19941b187d89077 0xd8c1b38562907b 0x15ac1b2866e907f 0xdb42b0483f907e) (w 0xb241db48418caa 0x20fc4208662876f 0x19a41b28564907f 0x15a41b2866c9083)) (q (w 0x211602481a89087 0x8a4112808b03f9 0x211642281ac908f 0x21260c0817d0359) (w 0x205c007801309e9 0x205e12d82550cea 0xe9c27f815b0ff9 0xea41ba84489097))) (q (q (w 0xafc1d682c18582 0xa9c16383ce909b 0x47c2ce43cf8746 0x3da35dc6bb0a66) (w 0x19407a484f80ca 0x19418b877e90a3 0xe7615a839c90a7 0x1fba2f2c2b30bc9)) (q (w 0x49435946bb8d76 0xe1e21983868fdf 0x1c8a28ec0130a39 0xacc1f647238292) (w 0x1ef639387bc87db 0x14721e7c2c9079d 0x17c186451d829a 0x1d7a42ac2c90632)))))) (q (q (q (q (q (w 0xbbc22f46158c2a 0x215e18c85308ebf 0x21661d483ab0815 0xfa242dc0270451) (w 0x1f5a1f4c3bf05c2 0x4c279485d8026 0x217e33e8009001e 0x1902405c80b0789)) (q (w 0x152320c4f70592 0x9dc3fe40558606 0x542da486184f2 0x3c009813690c7) (w 0x1472432c3a70012 0x4c098486783d6 0x21ae0a6800f10d3 0x2182436c31b0aa1))) (q (q (w 0x35c234486f82ae 0x13ac1ad487181b2 0x7540ec886690e7 0x16ac016822683ab) (w 0x219c113487583e6 0x216a016c02d02ba 0x58c0d7485b8052 0x21e60b2822490ef)) (q (w 0x11a43dc15f1015 0xb2403f404781ce 0x20c412a886480ff 0x93c43248318896) (w 0x120439d4245848a 0x3c00484f490fb 0x8a243fc6750026 0x4ca440c24d02ae)))) (q (q (q (w 0xcaa441c0130012 0xcae205840f07e6 0x221630a845510fd 0x1852443c45110fd) (w 0x1fec13e888988a6 0x4c432851d0e0a 0xa1c145843b0fb2 0x2236217844a9117)) (q (w 0x223e22a84510c39 0x223c34484530c31 0x2234448c27d111f 0x131a445c88b07be) (w 0x221e0098009110e 0x1c143fd8451102d 0x2194125827d0d6a 0x92e445825504b6))) (q (q (w 0xeb412e82bf0581 0x95412d824b0026 0x114430c424b9116 0x2b404f856084ab) (w 0x92e145824a8583 0x3c00980090b81 0x454088852e8d6b 0x156c05085f6902f)) (q (w 0x41c2a342c18582 0x3c00b41038206 0x1ad633286b49127 0x1a1244ac0130ff5) (w 0xc3a44bc60702a6 0x226e164889980ca 0x173a44ec0ad0435 0x10fc35f83b50856))))) (q (q (q (q (w 0xed6351846d0a06 0x68c2ac82970435 0x1374239848b095e 0x54c05680651136) (w 0x140e0dc829a852f 0x173e11981050531 0x1c8235fc02d0451 0x2b432a472180ca)) (q (w 0x129c28d489b8b3a 0xeb41d48448894f 0x11260f984248753 0x6b228dc1470ea9) (w 0x734248475582b2 0xdac3cb489f838e 0x2286032859a8f2f 0xb422efc5df0971))) (q (q (w 0xb8617083c50fc2 0x112a38fc0670e3d 0x56c41b48a387a2 0x229606d857a906f) (w 0x229e0e781c90921 0x11341e3835d09f9 0x1f9e0e287e69153 0x1e72455c0570359)) (q (w 0x2a422f48ad865e 0x17b421882c2915f 0x10c63bc8325064e 0x1de630784550cb9) (w 0x1092458c3690995 0xa43cd48b386ee 0x22d624080f48f37 0x22de240826701e5)))) (q (q (q (w 0x22a444648b9896a 0x22ee22986609153 0xfcc1ef85ed089d 0xe242f648bd84be) (w 0x1f2245fc42f089a 0x1f261cb85010916 0x1cda460c3d91119 0x85407b48c38d46)) (q (w 0x8dc0a88216842b 0x29605288ae82a3 0x68a10bc5170859 0xf6441848af8362) (w 0x231e04781f8918b 0x7e2464c2c10b35 0xdba465c421067a 0x17821b7c48f09de))) (q (q (w 0xfde206840f07ee 0xfdc277c3251069 0x1a9c3d6822887ef 0xa6c36484b50136) (w 0x89442287be8bc3 0x17823d6c1650fa2 0x211440f47bf80ca 0x90c12684908fa3)) (q (w 0x22341738206903f 0xd743ad4207892a 0x20d60f687dc8eb7 0xc9e1e98327081d) (w 0x9441eb8373089d 0x233e1ae8494919b 0x2346104820f0449 0x1d9a469c2350531))))))) (q (q (q (q (q (q (w 0x12940f448d5836e 0x235e02e8558894b 0x1d1246cc64d0ab1 0x2b43644745836e) (w 0xe6246dc1b700b6 0x58c3e846af8d5e 0x4c411541638016 0x5340098009001e)) (q (w 0x19c2d848dd90ce 0x29c06c846691bf 0x238607b80f50156 0xe001847b01b9) (w 0x69223dc0650ab1 0x26c0c380f70d72 0x8941138275029e 0x112619884488d73))) (q (q (w 0xb1c3cb83150e0d 0x238e03286b88e0f 0x180a472c4510d15 0x138a473c51907be) (w 0x20c19c80dd08fa 0xa9c155835a81bb 0x67c0d680448557 0x67e0d88057029e)) (q (w 0x11f609780810949 0xbb427284d306f9 0x12961cc878909ee 0x1eca269c05b0d91) (w 0x8bc23144e38916 0x23a60e6881c8f13 0xb1c1b083150dfd 0x53c01f81a4858f)))) (q (q (q (w 0x134e0db84d291d7 0x15c2476c3630729 0x153a2c4c58910ae 0xc3242bc319062e) (w 0xf6435a48ef86a6 0x23ce1ec83c291e3 0x23d611980a30e91 0x112c1a682e706e9)) (q (w 0x71c0d5434d889a 0xa5c30148f78312 0x156a14bc6310d02 0x157a2f3c73f0bce) (w 0x155a39fc73f0ea2 0x213a3a8c2c10146 0x55c0d648f98142 0x3c44148fb839a))) (q (q (w 0x95c2264883829a 0x22c06742578872 0x125421b81fb010e 0x95c019825f0eda) (w 0x22e1d482570a3a 0x10bc382876d10c9 0x10e60dc8602819f 0x1ad247ec281001d)) (q (w 0x147235ac28104fe 0x20920ebc1d703ba 0x80423e48ff836e 0x93412188dc9203) (w 0x1c7433d4903844e 0x241e1418128920b 0x22a621783f11151 0x1fb4484c6ef0ab1))))) (q (q (q (q (w 0x1c402b88a90c06 0xe7c21083030662 0xf641ef818109fe 0x324065844b0652) (w 0xa04045851d06ba 0x48407c842f03de 0x11442c343038756 0x23c1be48a98b06)) (q (w 0x116c1cf81fb05fa 0xbf6140827f04de 0x543248451098d 0x22c2f6800b0022) (w 0xc0c17e83f307ea 0x17b217ec3ab0242 0x22c38e8421056a 0x1ac414083770712))) (q (q (w 0xc5c3814303885e 0x6140d882970e07 0x1141ce816b02e2 0xbb41fd8409000e) (w 0x1bec22e837d088a 0x32c36187270a3a 0xd741b983710192 0x39c04782810116)) (q (w 0xc0c0fd8007002a 0x48407c82fd04fe 0x230427f408b920e 0x9fc06788650196) (w 0xa6a047c2810e0a 0x1a32064c1b90bbe 0x532065c68708a2 0x113422585ed07be)))) (q (q (q (w 0x97c47e8886819f 0x32406583f3019e 0xeac022827f08ae 0x23c0b8c28107e2) (w 0x1ac20fdc08b01f2 0x180214bc42f1166 0x15643fb840307d6 0x13543958065062e)) (q (w 0xa6c25a84b90902 0x77420542fd8372 0x19ec44a430387be 0x177e43f845107f7) (w 0xbf617e80cb0606 0x3dc18683530731 0x13543688065062e 0xa6c25a84bb0902))) (q (q (w 0xa5c17e46c38372 0x22c0fd827f0502 0x22e022890701f2 0x223414083d91005) (w 0x114431741fb83de 0x18b40fd871d8c66 0x1fd410e822d02a6 0x121423680ad03c6)) (q (w 0x1c72443c5f10ab2 0x1fe407c8887011e 0x23c2045c0450116 0x221e0f7888d0502) (w 0x225633684510cd1 0x8b40a98667110e 0x226c0f187f5043a 0x17e42ac848508da)))))) (q (q (q (q (q (w 0x23c44a488780ca 0x11404580f9110e 0x23e0dc87028117 0x10141cc83c71071) (w 0x12ec39586d10e07 0x6e418b829b0972 0x20bc40085a504be 0x16742ca827f0502)) (q (w 0x22e02280f90116 0x1d1241cc8bd0605 0x1b4e1b183190da6 0x1d162a982350a75) (w 0x221e303847b0b51 0x6e418b8537090d 0x169229bc68f110e 0x12d424087b3011e))) (q (q (w 0x22ce1b182350532 0x22cc460c08f0c05 0x1692459c36301aa 0x12d4240808f08f6) (w 0x23c61b182350532 0x14dc460c3631182 0xf540c2453787e2 0x53c44b803303ba)) (q (w 0x86410e885f045a 0x225e30381e303de 0xcec27f83270585 0x1b2421284230362) (w 0x1144348889708ae 0x194056848508da 0x181c2d4868b110e 0xfd41d580450ca6)))) (q (q (q (w 0x11ec411489787e6 0xe641e38311081e 0x120435186d10886 0xa6425a84b70976) (w 0x181223dc363046a 0xde4137842508a2 0x108415987b49047 0x1ed61f083d509fe)) (q (w 0x1a9406c80d708cd 0xa6414d80f50476 0x140416584bd0916 0x103c18886ab094a) (w 0x208c22886050f6a 0x180428c806503ba 0x16bc2f985910ae6 0x115c22d847b0bf6))) (q (q (w 0xfcc44b836304fe 0x1141d5853707ea 0x6e436443ab8506 0x16a43478065015a) (w 0xdfc17845378c0e 0x230429b42f18532 0xf543f286848a6f 0x6c4206840b0622)) (q (w 0xa0413f86c910be 0x19405684870dae 0x208e30385a9110e 0x17fa443c27f08f5) (w 0xc441ea86ab0c82 0x774320c40d0816 0x194140827f0a32 0x208c1b188870b22))))) (q (q (q (q (w 0x11407c83ab0a6e 0x80c09c83cc912f 0x14243ea8415085a 0xc4c15c848f0a2e) (w 0xe541a082c9062e 0x13dc3f683590732 0x121424086a309ce 0x2b42ac870706c6)) (q (w 0x16543fc86350be2 0x3e444b86290c42 0x19446c4517808a 0x189c2fc8489112f) (w 0xa0c09485170b3a 0x22e02280f90116 0x237228bc1b90f09 0x112c061822902fa))) (q (q (w 0xa0413f8457089a 0x13d23c2c2510e4e 0xe62460c4c708a2 0x1cac36884050eb6) (w 0xc5c14d84b90976 0x1f2c264475b8372 0x32a46cc0e904de 0x19446c86b903e6)) (q (w 0x236612887290b4a 0x3c47ec1310449 0x219c0a6890b8012 0xa043ad88d90606) (w 0x1c9c07c878504fe 0x1e1602282510e52 0x1afa486c1f30e39 0x1afe12887270162)))) (q (q (q (w 0x1ae2487c3170c61 0x1afc2dc80e9121a 0x1e142ca87f90502 0x114128872901f2) (w 0x1e160f988948d7f 0x20e433581b90bc1 0x167431380650d6a 0x1c9c07c86bf0c7a)) (q (w 0x22c12882830252 0x22f420546bf808a 0x4dc3b988c0912b 0x3a413787cb117b) (w 0x20642d0490d86f2 0x1240bb815f00e2 0x12cc40083630086 0x26c05f88e30b52))) (q (q (w 0x16ac43a822704ea 0x10e39480f903e6 0x1fec024c4510ce9 0x2394348407191ba) (w 0x1a0c228867e9033 0xc4425282c911cb 0x20641b180cb081e 0x32622d83f10192)) (q (w 0x20641b1808f0195 0x57c0be80c90816 0x1ca4114807102ee 0x19c2038c27f0502) (w 0x20f4389880b0592 0x2004433886500ca 0xb2420a8682811f 0xd8c21e835906ae))))))))) (q (q (q (q (q (q (q (q (w 0x139c0c283c71032 0x1b2424281b10d46 0x21ec419806501ee 0x88c04780c9873a) (w 0x1c404d80bf0162 0x1ca4486827f0502 0x238c419441581f2 0x9fc4868043082a)) (q (w 0x1ca402280f90502 0x2434021871c882b 0x11420a828104fe 0x1ca435f82830252) (w 0x1e1447140438116 0x10c2ce8415921a 0x22c02280f90e52 0x1bb41b182f08087))) (q (q (w 0x1ad446e885f1006 0x30412682430502 0x22c35f8043045a 0x220c13a404381f2) (w 0x8540d1408b8a3a 0x12f4239848b0e5e 0xb541b740c1836e 0xc6406085e8842b)) (q (w 0xbc6140849085ab 0x196431c827f1072 0xf1c1e1865a86df 0x10140a78153058a) (w 0x135439581a3061a 0xa6c25a84b90d4e 0xdbc32f83170372 0x18942fb859b00ca)))) (q (q (q (w 0x129632a80f906df 0x132a2f4c3131161 0xe52338c3830702 0x21c433883970bd2) (w 0x3dc07a87970152 0x12d425d84810da2 0x166c2bd80650532 0x18942fb866309ae)) (q (w 0x18dc32b85bd0caa 0x48425285e9808a 0x10c07c8045120e 0x14043db8228894b) (w 0x1984228865c8d7f 0x1ae4397c1f30e27 0x55439486cf01d2 0xa0413f8491049a))) (q (q (w 0x1142cd806501f2 0x8c23486708f0b 0x68c3cb807d01b2 0x120435386d101ea) (w 0xa6c36484b50976 0x1e1425247b780ca 0x219c48140438086 0x15640db887c894b)) (q (w 0x1e163f185ef0a7a 0x2b422a84d30a99 0x20f622a86009033 0x3e43c2c7851032) (w 0x10c022882b0ef2 0xe5c1af87a290fb 0x8bc2358671072a 0x1b2414c81b3036a))))) (q (q (q (q (w 0xb1c24084b509ee 0x15d403280ad0ab2 0x164c2d9860b0c26 0x233c34448b18bde) (w 0x19fa3c9c2c90f26 0x192434386890862 0x1c9c2c180db0f26 0xa640d881b9045a)) (q (w 0x114c24084b50d92 0x2b4032855908aa 0x1694416882e8863 0x10c441447938372) (w 0x22c4416c83d0863 0x233e090804501f2 0x233c2fc84310c21 0x21f4090804501f2))) (q (q (w 0x1672218c0430ef2 0x1b4e2d485330da6 0x1f0e1b182350f85 0x11043f6808508c9) (w 0x6cc0da86a309ce 0x156435087f5090a 0x187c0328363046a 0x8d434548cf815a)) (q (w 0x115424084b50532 0x240e46780650ab2 0x1943fa88b70e65 0x2b448184890c22) (w 0x6cc2358670916f 0xa6c1ca823d0476 0x120425a84f70532 0x19406d870701ea)))) (q (q (q (w 0x17bc30386fd0ae6 0x17ec2d785f30bf2 0x4844158779116e 0x11407c843110fa) (w 0x1154317423d8086 0x10c11e84318c12 0x30c35f86aa847b 0x95430e46bf86ba)) (q (w 0x1afc226842f04ab 0x17c18c81b704a2 0x10c022853d047a 0x1e8a02fc0430b26) (w 0x11c426d830d0a26 0x68c390849f06a6 0x127e1af836100ca 0x186c105800b07ed))) (q (q (w 0x185424f81b10372 0x10dc423814f02fa 0x113c226849504ae 0x944393804506ba) (w 0x82e309860b0b66 0x1aac1ca83150ce1 0xfde23886d10a26 0xeda24fc4bb0535)) (q (w 0xf444238617029e 0x113c24a8257078e 0xe6c30b43b784a2 0xfb445183c70842) (w 0x954393842f111a 0x30c1b98229029e 0x127c0dc861b076e 0x3e410583f70a0e)))))) (q (q (q (q (q (w 0x184c30585b304a2 0x164c03281210aea 0x10c3bc805f008a 0xa4428e405f847a) (w 0x95c1ef83d10f62 0x9561288727089e 0x14721cdc7e30bc1 0xf7c2228813051e)) (q (w 0x30c1b982270656 0xe6c0d8829504aa 0x1c9c07c8129071a 0x4a611e804504a2) (w 0x147212ac2510f7d 0x5f40f6837f1026 0x13dc1148227072a 0x2234240835d0186))) (q (q (w 0x1a3407a8495085e 0x94439380f90fe2 0x176c40980ce8737 0x89c188837f03da) (w 0xd7406186ab072a 0x1c9c07c8495085e 0x120427b868904a2 0x3d406d85828187)) (q (w 0x11541cd80c3019f 0x9540dc806508a6 0x11407c81290242 0x20a402f823d0086) (w 0x1154334405f80be 0x17c094c6110187 0x9a445a405f8086 0x8f614d873d096a)))) (q (q (q (w 0x1402134c48b11c1 0x14f418c86ab11fe 0x9a4280439b81f2 0x1a942358671072a) (w 0x6cc0da82990476 0x15d41fb84bb0536 0x194383839b0242 0x16cc305861306c6)) (q (w 0x9a63bc80f90c3e 0xe6e3f180f90479 0x6dc1dbc4550a99 0x11402f82690736) (w 0x19411e439b8086 0xf4622a8582847b 0x1f7a1f6c4550d15 0x1a9426f84c5054e))) (q (q (w 0xe8c21e44458d2e 0x36c13543a3874a 0xe8c222812d025e 0xbdc38385830702) (w 0xa641ca86ab0476 0x1a8c27384b509ee 0x120c24284810962 0x114c22a80cf06c6)) (q (w 0x48411e806507da 0x11407c82690736 0x4a402f80430ef2 0x10c4021882b0086) (w 0x4342f040438086 0x33e02d81b700bf 0x48615a82af0779 0xd741c885e3089d))))) (q (q (q (q (w 0x3341a8808684d3 0x9fc007408781a2 0x9d40bb873084d7 0x1aaa1a8c1f30b56) (w 0x154a10ac30d042a 0xe46086860711b6 0x6141ec83df0d01 0x6921cdc14f02a6)) (q (w 0x6c40dc839b0eb2 0x11b424e84b50536 0x156424284870902 0xa1d2c10d015a) (w 0x12d424080f5007e 0x1b2414d80ab014e 0x17a258c10d0e7a 0x6dc00b405f80ca))) (q (q (w 0x9fc140829b0012 0x39c07a8481096a 0x43403280d501d2 0xa0428c45db8e4e) (w 0x2b413a82090bc3 0x43439e86c9030e 0x240098892830f 0x6dc13f82810bc7)) (q (w 0x1c9c03285db030e 0x5c420545db808a 0x6c414a83df111a 0x3d424084b50536) (w 0x114032810d01aa 0x113c174832a8c3b 0xa5429d83df074a 0xfda195c1b1036e)))) (q (q (q (w 0x17cc2b986d511de 0x4b405684d50bf6 0x1cf436484b50976 0x176c30e832b0536) (w 0xcae086804500ca 0x43406a864d01e9 0x156230ec0650bb7 0x6dc25a853b0902)) (q (w 0x97c30e81870532 0x194086832b045a 0xe0410a4187808a 0xb5426e85010706) (w 0x17dc2bd83190182 0x61c31b86570a8a 0x114032810d016e 0xbf205bc43b0506))) (q (q (w 0xa04432870502e2 0x9bc086804504fe 0x19c401c80ec8183 0x4ec23581e708ce) (w 0x6441c86770d1a 0x6609681730016 0x4f406682bb0131 0x87201cc1430dee)) (q (w 0x20e432582c70032 0x8bc1cd81a50016 0x2c41c8603015a 0x6cc36288a90072) (w 0xa6c14c81b10372 0x12d4060803304de 0x120423f846d093a 0x3d42418485090e))))))) (q (q (q (q (q (q (w 0x3541bc80e901ce 0x114032810d0086 0x6639380b70506 0xe613f82810115) (w 0x239c181888d02e1 0xcc1d286c30c06 0x6413f82810072 0x114032810d0e4e)) (q (w 0x17f401c4019816e 0xa6425a84810ab2 0x8b412f85db021a 0xdbc02280650032) (w 0x66022810d016e 0xe42045c20d0a39 0x120425a810d11a6 0x19406a80f5016f))) (q (q (w 0x1432060c10d008a 0x354060853b0dfa 0x14dc44388228183 0x3b608680450756) (w 0x1edc18883ab0e71 0x181c1ca86ab1166 0x16bc2f985730dfa 0x13dc06080ed0bf6)) (q (w 0x43406a80f50902 0x64141804500ca 0x43405b85588183 0x235205bc04500ca) (w 0x1bf430381b70f6e 0x16bc2f985730a76 0x43402280b70bf6 0x6c43208038816f)))) (q (q (q (w 0x12ec1d5829b0a6e 0x17cc2b986fd07ee 0x3b42fe85fb0b5e 0x19408680c1016e) (w 0x17a400c8283008a 0x66141810d0032 0x2de00b81b7093d 0x1f2c1148025010d)) (q (w 0x11c405b40878162 0x43406a80e901ea 0xf7c00888948183 0x17c00b81b1052a) (w 0x238c1408867019e 0x114032810d0182 0x94404387270e52 0x30602182830032))) (q (q (w 0x1ca41bc80e91179 0x1bc02a830281db 0x2362036c06d0992 0x6c403680111072) (w 0xe402f875b0066 0x21c06080ed0502 0x10c12887290e4e 0x641418045021a)) (q (w 0x1f3404380ec80bf 0x35407a8481096a 0x1140328043021a 0x1544228854c80db) (w 0x238c0f980cf00df 0x322060c10d008a 0x26c111808f0066 0x7ac14080c100e2))))) (q (q (q (q (w 0x43404388e303e6 0xfdc25d4071808a 0x18fc2bf8363011f 0x217c14c83a10b86) (w 0x93412182810072 0x17c0368071045a 0x114032810d0086 0x129202fc0190506)) (q (w 0x1b3c05881550502 0x1b632c80e901ce 0x1b4086872f11c5 0x1b4140881e80db) (w 0x66022801900be 0xf8c06880090169 0x113421b82c3006a 0x113a01ac5ed089e))) (q (q (w 0x156421c405f87be 0x43425e848b0536 0x543e788c080db 0xad400582b30022) (w 0x2d6086878480e3 0x3061f885170195 0x302064c10d05f9 0x114c3fd40c187e6)) (q (w 0x30401a825f0c2a 0x7e436282910192 0xde407a84870e56 0x19408680d501be) (w 0x1bb4038828f008a 0x60403a40c9871a 0xa5c19480c710ca 0x31e44684950e0a)))) (q (q (q (w 0x145406380c105f9 0xd4029838b00da 0xa3c032810d03f2 0x1b61c682910dda) (w 0xcc02985ed01a5 0x14e04a801301de 0xaf41f987bb05f9 0x434029803500da)) (q (w 0xe3414886ed051e 0x1c140f284c6806b 0x3c00480ad0eee 0x146443280130a3a) (w 0xd4116825f0c2a 0x2d414780c90522 0x194038838d0dda 0x1de408680450086))) (q (q (w 0x14743d840358032 0x94439388cd07c6 0x1b604b80cc80a7 0x113c22680530725) (w 0x94439385ed04ae 0x12540be884680a7 0x240984097889e 0x125404b8847001e)) (q (w 0x147448540b58e4e 0x7f40be888c8183 0x3bc05e82270452 0x3040aa813d00a2) (w 0xe3c1288727016a 0x8a40bd80cc80a3 0x14404a80af0026 0x24012806c80a3)))))) (q (q (q (q (q (w 0x1b605881550452 0x37c04ac13511f9 0x1c9c02840b581c6 0x1b405a828f04a2) (w 0x944393829100a6 0x16d422a84f480a3 0x2c008801500db 0x10c01a80510017)) (q (w 0xd4c26c40358032 0x1b5406d84d30a1a 0x43440c85730a76 0x43402288b1105a) (w 0x14601a80190ef2 0x211a05ac0cf0a79 0x1f6c41387bb02da 0x1c9c0a3814107ea))) (q (q (w 0x11741088292817b 0x2f4029838907e6 0x5405b405384a2 0x3d423880530022) (w 0x6dc14a853101b6 0x1f8c05a82550362 0x2d6128810d008a 0x186c029801110c5)) (q (w 0xfdc24f81b10372 0x184c2ba80650416 0x2d408685b30c16 0x7fc14940b5808a) (w 0xdfc1c084451026 0x1aac1ca8313062a 0x12041ae84e709ee 0x3d42178495090a)))) (q (q (q (w 0x161434686770b92 0x2de0dc810d0fe2 0x115405b864900a5 0x9540d8806508a6) (w 0x1441288087016a 0x4340228043006a 0x17ba01ac0190ef2 0x1d22028c10d119e)) (q (w 0x1a2c11a82991172 0x20f408680ad08aa 0x1463bc804500a2 0xd8c258808f0535) (w 0x182c309810d00ca 0x23ac23340538b66 0x26c05580a70452 0x11cc24580f501ee))) (q (q (w 0xf1c1a2843c810f 0xc44189840f098a 0x140429283950d56 0x8b411d86a5010e) (w 0x434032870706c6 0x1dec355408f8362 0x12ec35186d10886 0x186c0478299096e)) (q (w 0xd8c02981b10372 0x16cc30586130c3e 0x43411e4053821a 0xfb4029408f808a) (w 0xd1425f40b5808a 0xb243ea40b78626 0xe141a0834506aa 0x1aac1ca83130ce2))))) (q (q (q (q (w 0x142427685010a4a 0x123423584c3010e 0xd8c116823b0d4a 0x1c1c0da81b30372) (w 0xe52043c10d00ca 0x1b441fb86ab016e 0x21c14c86e50976 0x434032870706c6)) (q (w 0x11542e286470ce6 0x14402980b5011e 0x11400c8779006a 0xd616982cc8033) (w 0x1ec2028c3d5081d 0x14e0a181eb0486 0x1b72043c24d0d71 0x20e435a408f84ca))) (q (q (w 0x12d433582990912 0x1b2424085470372 0x17e4056855909a6 0x2d6032863d0cca) (w 0x1ad412687290829 0x6432a8045016a 0x3fc047857c816b 0x640948019016a)) (q (w 0x60c0bc83be8033 0x2d61f7830a811f 0x2de08b811f0a61 0x2f627f8169026d) (w 0x1fa02fc25f00bd 0x1c0a03fc4d509ca 0x16a439586d104be 0xa6c47884b90976)))) (q (q (q (w 0x15b42d28117062e 0x9fc2cd85911002 0x20ba063c2810506 0x11ec36940c98502) (w 0x16442b685a9022e 0x31c06480cb8b36 0xa0c13f8019008a 0x3260dc85a4818f)) (q (w 0x1d4039804100a9 0x1e4c0654055881a 0x9fc14180c70192 0x642c98019008a) (w 0x3261ec844a818f 0x934417875b0b49 0x32e2b681171002 0x16940ee803300a9))) (q (q (w 0xc4418c83170a66 0xa6c25d86d10732 0x20ca02ac56d022e 0x14cc019890d06a2) (w 0x16a41b18055036e 0x55439484b30196 0x9fc2cd8801049a 0x6402282810506)) (q (w 0x1852019c0c70086 0x164a02ac291051e 0x20a2019c0190066 0x108a019c0330032) (w 0x1672063c421118e 0x223200cc0330032 0x21cc256403387be 0x78c210821d0662)))))))) (q (q (q (q (q (q (q (w 0x2422065c705085e 0xd8c2bb83590202 0x203406586350506 0x18cc31287f9015a) (w 0x13fc22a84510c12 0x18b40a985950c5e 0xa0c2bb40cb8bae 0x189a066c0f70202)) (q (w 0x32e00c85f10196 0xde401c808f03f5 0x18cc21787050842 0x18ac22a84510c12) (w 0x200a067c0190196 0x9fc451828104be 0x189405680cc81a3 0x172c3c840cd8c12))) (q (q (w 0xfbc1f582c5034a 0x127436b87f7061a 0xc5c06684870e56 0x115430480d10c62) (w 0x189c067839d085e 0x18bc06585950be2 0x33600c85d70ff2 0x940a788af00e5)) (q (w 0x14fc0b583c50fc2 0xe6416283110632 0x139c24e84f706b2 0x156424284870902) (w 0x182414185770202 0x2b42eb87f908aa 0x18941b185f10b2a 0x542012c6270c6a)))) (q (q (q (w 0x142419c83cd010a 0xae4247820309c2 0xc5c189838100e7 0x13dc1ab8399072a) (w 0x1204351846d09ce 0x4041638559090a 0x115430482830aee 0xd8c012839d0826)) (q (w 0x33431a8625015a 0x189c31086290086 0x32c1d785950be2 0x642eb87f90c5e) (w 0xbb41bf837c804b 0x32e0a788108087 0x1302066c7f90bad 0x21c40140cf8666))) (q (q (w 0xde42bb82810202 0x14c0f987730506 0x3342ca84550c12 0x13fc31384510c66) (w 0x642eb862f004a 0x21e080857680a7 0xe2066c0190e39 0x18242d580e902be)) (q (w 0x18ac05785b908aa 0x115430440d18a86 0x334068822703e6 0x643178053004a) (w 0x1154140860880a7 0x14c12682431006 0x6600c862f004a 0x1682012c1931105))))) (q (q (q (q (w 0x224400c40538fca 0x40406d80f4819b 0x31c0a183e481a3 0x1254217888d06e6) (w 0x342069c25d0496 0x18642d1858300ca 0xa1c0ed888481a3 0x221206fc2a50516)) (q (w 0x96412980ed8516 0x15642c9412d81be 0x4d606884550bde 0x4ee33f88550a99) (w 0x115430b88550a79 0x121c36b813b8276 0x4943f18779026a 0x546146812d01f2))) (q (q (w 0xd8c08080db0f1d 0x168c2c180ad062e 0x186430086870d16 0xc5c1b186fe82d3) (w 0x164c05682c90202 0x185c2ba861b0c3e 0xa340b484550bde 0x34c02281510ef2)) (q (w 0x34e00c80cd09fe 0x546145828710c9 0xa940c08177077d 0xa1c442416984b2) (w 0x5a60b4816d8516 0x12520b8c3ed0c3d 0xd741b1817104ba 0x404085853082f7)))) (q (q (q (w 0x61c3568134830f 0x69641587e310ae 0x5a40d286b302a1 0x5ec1468045025a) (w 0xd641698072825b 0xe0405687ed0556 0xe542c486d505ee 0x139c27b83a30732)) (q (w 0x12040b886a308da 0x4d41fe824b090a 0x3e409287e3034a 0x1de40bd882b025a) (w 0x104c0228019051a 0x1ce06983af019a 0x11cc26a80b50341 0x166a05ac50109ee))) (q (q (w 0x122c26a80f500a6 0x1ca029c50109ee 0x1f72039c01904fa 0x2d41cc40cd8412) (w 0x4b622a86cc81a7 0x17ba09ac3b70a79 0x11543084169907a 0x1ce0398128834b)) (q (w 0x1cc0d9c27d0031 0x37e12480de80e7 0x160c1b180db0a19 0x1a2c2d1854d0cba) (w 0x5ec19141b58c32 0x186c29e860f016a 0x6d44158455030e 0x215c423888d0fc6)))))) (q (q (q (q (q (w 0x5b4359818102ee 0xa9414381b101be 0x30205ac249051a 0x612009c14d0026) (w 0x57c3cf83d5017e 0x5ec296813a817f 0x115429e860f0632 0xa1c00980bf111e)) (q (w 0x92c0da88590516 0x11405a80f9024a 0x640398249051a 0x11403980b50546) (w 0x9a43c340bf8032 0x1204286872b09ee 0x6d40dd80db090e 0x168c2a6858301a2))) (q (q (w 0x34a060c6190d0e 0x14f430781bb02f6 0x30444784550c36 0x1f8c05f885701f2) (w 0xa3402280b5024a 0x6603980190492 0x1ce0c387a50a65 0x6cc09481b30031)) (q (w 0x2d607e857c8033 0x8943e580af0261 0x229430740bf844e 0xa2c14380128183) (w 0x434083855e81a7 0x43408e855681bf 0x32612780c881fb 0x57c1ec888d108d)))) (q (q (q (w 0x41c08085548277 0x155c088856c82f7 0xc5c356417b82f6 0x11542ae418791f2) (w 0x61c22a861a8367 0x67400c883f0366 0x6de0c38686836b 0x19418b80db0efd)) (q (w 0x6ee2aa85670aba 0x20fc0dd81b5036d 0x214a0dac19d0032 0x20fc0da865f0182) (w 0x185a0dac19d0032 0xe64164831100a2 0x115427384f706b2 0x28447c84850902))) (q (q (w 0x67400c883f0366 0x1ed442341b383b6 0x1034207845702fa 0x76c0a2828704fa) (w 0x6cc0608850836f 0xe64280848b01a2 0x49c34c81b70622 0x20fc0da81db054a)) (q (w 0x221413e819d0032 0x34613e828b050e 0x61c38882c90d01 0x67400c81bb00ca) (w 0xc5c0298398824f 0x49c32f80c100ca 0x34c04b813b06ba 0x2134445827d050e))))) (q (q (q (q (w 0x14e0ce801901a2 0x1a1a04bc27d01d9 0x25a060c61b08aa 0x14c04bc241048e) (w 0x14c13e882a80a7 0xa340ce801902f6 0x3462a485e280a7 0x205c2aa811b0a61)) (q (w 0x6000833881a7 0x3b6085811b0aad 0x3b429981070a5d 0x46e28e870481db) (w 0x10bc409828702a2 0x1b641f18374824f 0x1d8209dc88d092a 0x1943f54151804e))) (q (q (w 0x185c22a867e830f 0x6d618c85508367 0x6de03283170d5d 0x3c0a6800910d1) (w 0x79621787bc8377 0x1a420f3c88907f5 0xc5c2d241f988a6 0x157422a856483f7)) (q (w 0x7e60fc861e83fb 0x7fe0af8181077d 0x1592101c1250f31 0x1972105c56908a2) (w 0x84c3a8420d9082 0x15614180548423 0x20e20b6c27d02d9 0xc641854215828a)))) (q (q (q (w 0x90618c87e4847b 0x1842129c4ff0275 0x114c2c9425588a6 0xa56032871084d3) (w 0x1f9214bc4530a79 0xacc21042a38dae 0xb3641d860e8577 0x18da12ac2550cd9)) (q (w 0xd9c2b242ab8556 0x5941f442d38cba 0x183c1b1861085ab 0x59438c87ac85fb) (w 0x151c05a859c8607 0x3ec2be407380e6 0xc5619781a8816b 0x1a3c32f83630cd5))) (q (q (w 0xd8c45d82fc8647 0x1ff20fcc25503f2 0xbf430f4255848e 0x5c422a82d285fb) (w 0x72c15242cd859a 0x11402981288653 0x624441432b84fa 0xcce0ab8844865f)) (q (w 0xd4606f80fd0b29 0x2012135c28104d5 0x19ea1a9c27504fe 0x7c429140498092) (w 0x21e043859486df 0x220a1c2c52b09ed 0x2341d6872d02ae 0x15b21c5c7730ed2))))))) (q (q (q (q (q (q (w 0x21e0438117021a 0x6a2199c1cf0665 0x15421c7c1cf02ae 0x474297439188a2) (w 0x45429f4393823e 0x33a05bc0b70aee 0xf1c3f340cf866e 0x6bc0bf832e866f)) (q (w 0x63413a432f835a 0x84610888c88737 0xad415980150f9d 0xe8e39f85f08743) (w 0x3b42b181030b39 0x19a4086862e874b 0x16521dbc5a30757 0x3ee2bb855f01f6))) (q (q (w 0x1a6a1f1c1050aa9 0x151a1f2c5cf013e 0x4661c985630232 0x1eba1c9c3190f91) (w 0x3fc1f143ed87be 0xca612c832887c7 0x48c142828910ca 0x15f407f859c87ef)) (q (w 0x118a043c0870c4e 0x6a400c423b8476 0x155c087856c882b 0x11ba07dc0fb07c6) (w 0x9b421143e38636 0x10e60b3870c886f 0xed2222c15b11e5 0x1bac42743b5846a)))) (q (q (q (w 0x1740e286a0889b 0x11ae23a84b688c7 0x13f208dc8650235 0x83c113446f878e) (w 0x8a2239c8dd10ce 0x11ce2398157101e 0xfea23ac02710ed 0xcbc022447b82fe)) (q (w 0xaee15a82ba88ff 0x1ac421783f30586 0x8442c844838dda 0x1bbc1ad42118582) (w 0x5be014816e891b 0x6aa247c0570fc9 0x1f9224ec1a90f36 0x1a0c436805d0f16))) (q (q (w 0x169c2a886610d1a 0x129602e80f6893f 0x1b22027c04f01dd 0xf12077c05d038a) (w 0x15c35044b1873a 0x130638587f6897f 0x2ca23dc19308f5 0x2e2261c005001a)) (q (w 0x11a2235c6b708d6 0x68403e8023007e 0x1a9c42780f50346 0x1e82011c0650902) (w 0x1e4079403f87ea 0x223a03cc09d0172 0x193203ec63304f6 0xc743dc409d847e))))) (q (q (q (q (w 0xe541e58345040a 0x1b4422184410732 0x11ac25b84bb0d46 0x7a20d0c23f0d6e) (w 0x1a420d1c42d094e 0xd74421836304ae 0x9fc1fd41e98cda 0x1f440e6849e840b)) (q (w 0x55c407838f10f6 0x11cc102809b08ea 0x4041ce86510cf6 0x169c33682830b0e) (w 0x11ec11242578502 0x95c0d388d104da 0x6d4164871a834f 0x1a0c2b480ed1086))) (q (q (w 0x6b440d815500d2 0x219c0f881570266 0x6240c686510cf6 0x1c42076c66d0b4e) (w 0xa0c2b4817b1086 0x131c34180af0592 0x8ac02b802705c2 0x19b42d38661035a)) (q (w 0x6d40ab8204836b 0x62433081a701da 0x3b612b839d031a 0x404086807d0b0d) (w 0x3b6076888e80fb 0x1a0c1ce87950409 0x1c4434682c907ea 0x210c06f80a1036e)))) (q (q (q (w 0x6403280530ad2 0x17ac33085a70cda 0x23da029c88f01da 0x22413a41a780ce) (w 0x10ac224408983e2 0x89a102c357036b 0x19423f42578486 0x1fcc207434580ae)) (q (w 0x17b402f43cb87be 0x65c0cc807480bf 0x10340c0885e80eb 0x12420ccc03f0812) (w 0x2172204c77904fe 0xe8a216c00f0012 0x97c2ef43a38bce 0x1b4435583650416))) (q (q (w 0x1c7438982990976 0x4643134449845a 0x4141f240d381a6 0x93c0ab87d08233) (w 0x11a62e9843e87cb 0x11ae1b380a106ad 0xfa41708849077d 0xfa608287a8877f)) (q (w 0x1de2239c3970ca9 0x44432a447b84ee 0x9ec12c857b0ac2 0x11ec24881d9054a) (w 0x76607c877904f2 0x76431281170ca9 0x15ec141877883b3 0x9ec3bc41d983b2)))))) (q (q (q (w 0x47c31281150af6 0x4560ec86550a8a 0xe6208fc27d0ef1 0x13dc221829d07fe) (w 0x121424086a3096a 0xf2c1ae87c683b3 0xa0421784090e12 0xac16843cb822a)) (q (w 0xa6402b86c687ff 0x9fc3bc440991ee 0xb7c1ff832e88f7 0x1114384888d08ff) (w 0x196417883d902b6 0xbc224fc47b0ef2 0xf6438442f18282 0x131e28b8654894f))) (q (w 0x1ac41bf87670ca9 0x12e439584c707e2 0x9f431281b90a06 0xbc424884a706ba) (w 0x1de408a849f0bba 0x19424d42f188f6 0x23dc1b90d6e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1522279351851835399),(1,163425615864559321056148537350),(4,1026919682631073927),(5,1597626),(7,1026919682631073931),(9,8412544060560386654376),(11,657604719695413264),(12,1425561),(14,6774587275089307034896707971375122),(17,1022662087549966119252370128927),(18,1026919682966642856),(22,68915671629080378624761991),(24,1044962122311344322),(25,1121529914052772009),(26,12027736550505055838214),(28,125356876300442),(30,6774587281134231325916529580097602),(31,16174940333),(33,115459056443467),(34,1425454),(35,7158178970498392998043),(36,1982693),(39,66496823744058005491163275),(40,1085494517749383337),(41,133056813260914),(42,11275575354),(47,75264524628587072376348825),(54,102264380407942),(55,16241524752),(56,13087752374),(57,10470162465),(58,936843840987472008),(60,708186330525489717430808944659),(62,1089933788496273439),(63,8376917447770183825685918350065698),(67,12886179873),(68,842273747041968275),(69,1103507265045233832),(71,127008761127081),(74,7158165463545855164550),(75,12953526455),(78,1292599617871151129),(82,117570471175457090184601610),(90,702614320642777113),(91,864776900026572833),(94,1022417731935420554),(95,7158165463548002771082),(96,16107651184),(97,786491),(99,9003105606937009897652),(100,1121530463137489065),(101,127008760193063),(102,16309305525),(103,19109680895795185690677187267669344262),(104,810742502202146832),(105,864776900563828769),(110,34457485285851971472023562),(111,864774697848676383),(118,133053189316722),(119,4169256912228404346897),(125,105563586494497),(126,83569393803297),(129,79167052046361),(138,704545),(140,292764214429433881),(141,9187573048773214306472),(143,1581142),(144,15571148995),(147,9187573048775898833064),(148,1523808),(149,10847144907794660253702),(150,10536968256),(152,873790146729820294),(153,873792345753075846),(154,12483428368),(155,124804368777350),(157,9187573047673971089560),(158,873791246241448070),(159,873793445264703622),(166,107214464712872),(168,8965959893569615552647),(170,100616656593031),(177,828762948562706567),(180,12483739702),(181,8523413684433464967302),(182,1581224),(183,1035927981128999055),(184,16644522104),(189,85772108308513),(195,31133086873872682381991961),(199,95669055742090),(200,102266125508746),(204,9150670557826466087032),(207,3288653839),(208,1349350272047792569611518550783156927389179926),(209,35365286459710967164330002),(210,12483125344),(211,842269349196734603),(217,15436562534),(218,1094477526070108243),(219,34155733468806181718056982),(221,1026919682631073959),(234,68915893003520062491336849),(235,8892357563211104788625),(236,710614156725252678529719926816),(239,29319845686869884500394006),(242,9187573055373639614631),(243,1089973376486047912),(244,1089970623277113431),(252,136355683713113),(253,131947905556510),(254,12483493912),(255,1040455771018895529),(257,869295894494912657),(258,846824436014648203379881992214),(259,9187573055373639614641),(261,16241590296),(262,10201415769),(264,12215058455),(266,9187564022881523540113),(267,1801504180029521972),(285,960678044181140015910979174434),(286,1504255606821888014),(288,12322888965331752198158),(290,1121521114201645228),(293,16712081601),(297,9187573049872994345112),(298,564558995411049376183882211500),(299,824258249557745814),(308,12483190814),(309,125356876300427),(330,26599578080268481892442137),(331,102264246001680),(337,1914086472320417806),(341,22951780374),(348,14794739153262386675778),(349,16376553667),(352,100065758928919),(355,436896997509955606),(358,136351925338201),(360,13423403142),(361,83571004751961),(362,74962256293718160435437736),(368,127008760971407),(376,1121529913381101654),(378,990907380433895562),(382,136351924822074),(383,75264635345095707097440450),(385,1040432681274704047),(394,837766299459616934),(401,136355548889177),(403,1085494517279621265),(404,869290946692645017),(405,12953510062),(406,16107839632),(407,68915671633582329186009230),(409,1085468127255666827),(411,1657452763560812561),(412,1522279351851835410),(418,68915671633582328580923407),(421,133605831123122),(422,1121530462466408600),(424,105563317608481),(425,58035339225522719973130304),(439,6899906537967028691082),(445,1950157048700657686),(450,1589827299216908370),(451,16309387477),(453,4929185139109147290962479818301587),(455,1085468127255675049),(456,133050571513872),(457,3579082699059637731345),(461,842270998598467723),(462,1982691),(463,131957301805228),(464,133603750527158),(465,1116998272919207993),(466,10201727009),(468,16711983320),(469,105560230076447),(474,1042418959786412277015595376678),(475,12885770273),(477,8597223194669492920498),(479,9150666051479267565734),(485,871585052255381839084046262358),(486,13282160193960348811304),(487,36271648796553706417479720),(488,10469466140),(497,34155991619645371098333201),(498,9187352347652193116329),(499,133605830910133),(500,1950094376537677849),(502,1121528812863414441),(507,1022423230030520473),(508,12618009843415447429145),(509,1089970077414260850),(511,13423403151),(515,96768768532615),(516,3793243927188003799253202512371734),(522,96768433111193),(534,68915929865478614002499726),(536,12886425664),(539,1099011914909311147),(540,1040428282691068039),(546,1121523314097250473),(547,9187541523577433555138),(548,41377130187354484794719331149660028959),(550,16926990828142991851642902),(559,14351864145614343323654),(560,571996609764109550677930729494),(561,34154552733062029826506769),(562,4316799350066922192914),(563,14942159955973048975366),(564,931042138835122902724715872312),(565,12618117929806504124441),(566,3449143),(567,8596691704486682099744),(568,3514655),(569,1585317652141309984),(570,824254950485975175),(571,3514649),(572,3547417),(573,34154552733070276901994527),(574,282270278373146871828672757766),(575,564566249482493915170354880678),(576,3383583),(577,9187573055922724569288),(580,1116998272918749241),(581,3547423),(582,1292580927314640918),(583,1504280897536057424),(584,98967590600790),(585,3187015),(586,136905506881720),(588,3350823),(590,8597218666330316988586),(592,2810191),(593,14315123807345938333762),(594,1288047087694561297),(596,3383607),(597,170978420654112),(599,3547447),(600,133056410730662),(601,80273610948638),(606,3547457),(607,43221496380180544797007894),(608,1292595221972467726),(609,10201784459),(610,14942313105852063088706),(613,15052993570294320398402),(614,702641815480746012),(616,134156593627341),(618,3383631),(619,1116998272918667321),(621,3514703),(623,3187027),(625,15975272211238770434074),(626,3383639),(627,3449175),(629,3514711),(631,8892357580805304238225),(632,12618099930801560543254),(633,1116972981198831736),(639,1884387),(642,3481959),(646,436897544447148049),(647,864757652734271518),(648,282280555201983913344918634514),(649,8296213655892576140887563882962958),(652,819754099772031030),(653,1116998273120706712),(654,1026919683100868776),(656,36574286124867380446691360),(657,842270998531358858),(659,4464634531228745654297),(660,134156526518476),(668,123616834470152191827386402),(684,10551929453568162258958),(695,13577312604386515877903),(696,12987052816778589241376),(700,175933739245600),(704,1035930179346415643),(710,596758433233301074223644999712),(711,36574286156395326617550880),(725,1094477526137757862),(726,918845936964616346),(728,819735405792378934),(732,864771402066083904),(733,1121523865060974745),(735,133606032556210),(736,80273610948704),(739,1121523315305160857),(744,133605495554226),(746,16926990841650492131713038),(752,842273197957382198),(754,116009685147786),(755,1116992773347090489),(758,9187505488733100589209),(774,26599578134303431016529945),(806,157784281120800),(824,123314123386407213708361757),(841,1103501219409182857),(842,1504264404458881094),(845,1445673074652561430),(846,1117019159009239136),(847,837765749099577482),(848,19647110820264355939139598),(849,3449209),(852,36574286124865180886564896),(853,12986944725439260139551),(854,1292586425275514912),(856,136905507045596),(858,12550733920),(861,12886081569),(862,8965991420966902775942),(864,10551974489564368805902),(866,136905506832562),(868,2398292919958622093326),(869,1040432131049119914),(871,80273610948694),(872,3514721),(875,3481935),(877,86322065752122),(879,2398292928205429145614),(880,125906967806108),(881,36574286156372784414244886),(882,4464634531777360625696),(883,2398328948755641057294),(884,1292563332980850710),(886,1876188),(888,26599578080260235488083990),(889,3088727),(890,16926990841650492131721238),(892,1040432131183337622),(893,125359158264002),(894,136351656386614),(895,29319698144468883111936022),(896,16309330098),(898,136905506963634),(900,136905507012824),(903,1085494517078286505),(904,26599578080260235488075790),(905,1982550),(906,1044962120432017583),(907,1040432130981970062),(908,15503745190),(910,16241918016),(911,842269899086766219),(912,1771099121151472033814),(913,1117025214175502509),(914,869295345141883022),(915,16711983288),(917,3481969),(918,842273746773524627),(921,226503757856800),(922,102266796662930),(923,1693481561117065272),(925,226503757791264),(928,1044962120431952041),(929,13872496542762075086873),(930,9150404794861318774800),(931,1116999922856960055),(932,2398328961401299927062),(933,11745468558),(934,788222854663643278),(935,1693481561116835896),(937,29319661219450040407744537),(938,792729753027199111),(939,13872496542762007986201),(942,106115020226720),(943,117571983898560719302574086),(944,1094477526070509718),(945,1094477526070542490),(946,1085463728604979342),(948,1099011914909311159),(949,12986944727638752886809),(950,136905573990569),(951,26599578134303431016529942),(952,73450582312183234219262006),(953,1094498968359362743),(954,127007620407462),(955,16926990841650492131688462),(956,1523798),(958,7626978365443625745080110658355225),(959,29319698112917294823981070),(960,188570606698528),(961,10551803340134145040406),(963,1585329197751697440),(964,960671696029278924051612762146),(966,3579064711052293046286),(967,29319698112917294823981078),(971,1585333595798052896),(974,1040428282691272873),(979,710650428004830577800832614425),(981,194068164837408),(985,10551929453568162258970),(989,9187573053174482272450),(992,11437373169657520209951),(993,36573585126071831024295968),(994,207262304370720),(1000,7158165463547868733606),(1001,100957333674372041076719688),(1003,7158124910807975280774),(1004,15369437304),(1005,132506990485680),(1010,1504258906229702670),(1012,79172421288017),(1013,31133086873864435977625614),(1014,12617969311018801094687),(1015,106114214731921),(1016,1080966175620202523),(1018,26296202859679909463449614),(1020,105557411618831),(1022,8412526042313250930856),(1023,126449676247070),(1024,98967590600734),(1025,864790096045736000),(1027,824256600088977543),(1028,102816283992218),(1029,127008760971398),(1030,126456722677824),(1031,101716571013289),(1033,16376365229),(1034,1585329197751664672),(1038,792729753027223687),(1040,102266997956777),(1042,238048629882912),(1043,1121528814205984944),(1045,1523742),(1047,136905372303390),(1048,9187577554575019221164),(1049,1982494),(1050,133605830877365),(1051,1121523315976298665),(1055,16644243545),(1056,83569997979735),(1057,1089954680358510679),(1058,96768768655499),(1060,128104850071694),(1061,8375632554165831827623),(1062,16711983256),(1063,1288055334098952214),(1067,131951059804241),(1069,101167351849095),(1071,1116991675178483832),(1072,8412584595155787833512),(1074,124806650757288),(1077,8412526040113757872262),(1079,68915893003520062289993895),(1080,123615100178952994481725446),(1082,1094477526137757831),(1084,1040432681274720431),(1085,1040455771018829958),(1087,98967590600810),(1088,824254950418882710),(1089,1026919682631098536),(1090,102266662387880),(1092,837768498281513075),(1094,136905507012792),(1095,1982650),(1096,1982657),(1099,26296534905579585648459807),(1100,1504242962169978911),(1101,6442901527),(1102,11437373169657520111647),(1103,810745251450986582),(1104,5771747343),(1105,1121530463808970936),(1107,1085466478122491990),(1109,96768768655375),(1110,69822329064270008021229734),(1119,75264598415572713063514265),(1120,133050705985670),(1121,1896143544348737592),(1122,75264635322574957832405161),(1123,950361788171845811),(1125,73753441132027985081565363),(1129,1441218405574565920),(1131,10551929453568162258961),(1135,55012581810496695578968118),(1138,16242229350),(1140,96218610016391),(1142,12987052816778924843040),(1146,3210026233041166532633),(1147,842269349196734606),(1148,10551929449170115747865),(1149,824254950418817166),(1152,289712426013869455805281026054),(1154,15369650290),(1159,1080969470195408960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082588,get4 s2082588 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082588 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a418780350615 0x8c42783ef099e 0x12040dc806508f6 0x67c10d402389aa) (w 0xfac18680a50806 0xf0c3e982c505de 0x11a425183c70926 0x1e5c1bf83830702)) (q (w 0x56c32a83170f0e 0x1cac3688023008a 0x12ec25484d50d46 0x15ec25a84b70972) (w 0xa0414182990922 0x18dc2de865704fe 0xebc3bc85f7022a 0x135c312865d0cc6))) (q (q (w 0x8e2cd82f1023e 0x53c0d6827f113d 0x12a407b821b00ae 0xf8a01ac1150902) (w 0x45433184d70792 0x5fc2a282070c4a 0xff40d8889f0396 0x1d543eb42078cb6)) (q (w 0x10ac21b81a885e3 0x1a8c1da843f029e 0x135c1e48299096e 0x18942fb81150cc6) (w 0x1de40668207023e 0x6a21d7c0230cb6 0x1c14136880f03ca 0x8c0668207075e)))) (q (q (q (w 0x6a20f2c77907fa 0x6240cb81ab02de 0x1de406681e50922 0x5be01184ff0046) (w 0x1b7a0d5c8a10bb9 0x54c08a86250372 0x1de413e85dd0bee 0x8c38941ab8356)) (q (w 0x10fa011c1ab0cb6 0x70c0df84650f8a 0x8c0b787128357 0x5be16e83fe8047) (w 0x56c02881ad0782 0x230c25b41e587aa 0x19543d583ca840f 0x4541ef888d045a))) (q (q (w 0x2a443842dd8c4a 0xd2054c0f501ee 0x1740308545014a 0x132c251859b0152) (w 0xe641c1838106d6 0x18dc2de8657072e 0xd2a01ac481022a 0x127427f82c304da)) (q (w 0x296207805107c2 0x29418880350ca9 0x1c4c32c85f70c72 0x9fc45382830af6) (w 0x198c011865f0ef2 0xa6425d86d1096a 0x47c312811509ae 0x197c38982dd09a2))))) (q (q (q (q (w 0xd608f87790046 0x116c206831108e5 0x12ec368803506fe 0x45416e84d70532) (w 0x229c08f86250e26 0x8c32f877904fe 0x102c1038298806b 0x10bc22b866309ae)) (q (w 0x124445380350856 0x197c08a877904fe 0x47c31287130046 0x1943608560806b) (w 0x17742cd86550032 0x17dc14c84b50902 0x3d608f8625022a 0x3d4116803309ad))) (q (q (w 0x1c4c011865f0922 0x1de413f8035023e 0xffa011c7790502 0x212c38781ad0eea) (w 0xd8426540338ffa 0x147c3be403586be 0x114c2f740f5896a 0xadc19a801c822b)) (q (w 0x1354272807f06aa 0xb241cc84f708aa 0x6f40e0823a803b 0x128a03fc29b0532) (w 0x95208fc31f0642 0xa620dec7d104f2 0x37c31341c18d36 0x81e437884481bf)))) (q (q (q (w 0x21840a181570379 0x15241038017002a 0x72c123872510b6 0x34613b827901a2) (w 0x6f60ab85ab00dd 0x153420387610721 0x14cc08286e6840f 0x81c00b872d0136)) (q (w 0xcbc297818d00ae 0x8b4126880f02fe 0x152406881bd0a7e 0xce200bc1570286) (w 0x3461ac835b067e 0x6f620b84190a4d 0x86a103c4e507f1 0x11211dc09f0466))) (q (q (w 0x12342ac425580ca 0x4240774277815a 0x9e60e4851c81df 0xade0f881f31181) (w 0x1faa16ec0190165 0x2394389820b00ba 0x113c1ae83a51066 0x7fc47d8181002e)) (q (w 0x58c23a839d004a 0x2c442d81eb03e6 0x5e10f8727056e 0xb24012c1070529) (w 0x15a433085eb1086 0x58e34185a70cda 0x37a0eac1d50549 0xd442b1859d020a)))))) (q (q (q (q (q (w 0x3e41d281d501bf 0x82c420818683ab 0x114441988e50e26 0x75400b8163008a) (w 0xadc10f80b10e4e 0x88c0f984b103e6 0x2200bc2b7005e 0x504135402f8502)) (q (w 0x1c9c00b882f02c7 0x1c9c0b141d5843e 0x120439d871c82c7 0x92c35d41ff81ee) (w 0x7fc02d806e852b 0x92c0d881dd052a 0xfcc192841080df 0xba40628693006e))) (q (q (w 0x1bc0224037830a 0xfb42258037039e 0x7cc0b1851d07be 0x14111809b03d6) (w 0x87c39380170022 0x17b4059403783aa 0x5c0c681ae80df 0x10418240b38446)) (q (w 0x116422b80b30096 0x113c225832d00de 0x140f88181039a 0x1c9c13580370022) (w 0xf940228017043e 0x87c393801104d6 0xb72008c045002e 0x5c008819d000a)))) (q (q (q (w 0x384027401183e2 0x5e07c80870d76 0xde42b87e90cd5 0x1f42020c3770841) (w 0x21940e58157048e 0xa2c22c82bb0082 0x55c18a404b850e 0x4a037c1cb009f)) (q (w 0x79a009c7fd053e 0xa1c00986ed0096 0x9f4145806f0516 0x12e0f682568027) (w 0xc32009c0130655 0x17429d406f8636 0x5e410788828167 0xd940518358818b))) (q (q (w 0x13e02787fc81c3 0x542008c0110451 0x65404440298052 0x58e43285be82a3) (w 0x7cc3b18195018a 0x1dca062c20f02f2 0x61609981370566 0xa6431a87570abd)) (q (w 0x121424086a3096a 0x89c062822a83ab 0x6d423540c583e6 0x82c421802483cf) (w 0x19b400c82c91066 0x9f43194025808a 0x3dc242846d0476 0x7c6138804683d7))))) (q (q (q (q (w 0xb2402f87530415 0x102c47283110602 0x73c41b83df081e 0x1c4c336860507f6) (w 0x1c7413f80ed0502 0x223c024839d0496 0x1e041ac405f8ca2 0x2b411a82c903ff)) (q (w 0x20cc302836311ca 0xe74076871303ca 0xfec0e7805f0d22 0xa0c2c381170502) (w 0x17e447827d0e3a 0x19b20f2c1cf03c9 0x17e447827f00be 0x82c38e809d11f1))) (q (q (w 0x6400987131066 0x239204ec05f008a 0x14c3898827004a 0x4c043405380be) (w 0x61c105421f8506 0x1a4410f809c8447 0x1c42029c88f00a6 0x1f40f588e50196)) (q (w 0x82c108802500ca 0x1c4c419866d1086 0xe7402986050032 0x14e02f8045111e) (w 0x239438880cb0e41 0x9403281070142 0x20cc33688430416 0x1141ce80190e26)))) (q (q (q (w 0x17c02981b1004b 0x17e073836e80a7 0x1a3402281b90049 0x96448871d00a6) (w 0x20c22f87891139 0x15643f68061033e 0xb2c24584af09ca 0x1bfc3c7850109ee)) (q (w 0x19e432785cd0732 0x11f203ec0ad021a 0x67c44e821d045e 0x12bc2ac806100c6) (w 0x1002041c0ad0916 0x14e41e3803505f2 0xd74116822f089e 0x23942478848813b))) (q (q (w 0xfec12f8837089e 0x14541cb809d0812 0x223c1ce84dd0a02 0x43433c864f0b9a) (w 0xd740e28551015a 0xd8c348884303d2 0x18140e181bf00fa 0x224438e802501da)) (q (w 0x20cc029868d062e 0x1eca03ec66d0e26 0x99403e848b0106 0x434389864f111e) (w 0x20cc33688910e3a 0x9601280ed0c0a 0x224438e810d1049 0x1f601288330cda))))))) (q (q (q (q (q (q (w 0x1a4422782810891 0xd740f48363078e 0x140428a8399080a 0x1c74086802500fa) (w 0x20cc33683171122 0x223c029868d0e26 0xd841e7803c804b 0xe6420283430706)) (q (w 0x140426e83170f0e 0xa0c2c186690a2a 0x11443238673111e 0x1144343843b004a) (w 0x16ec106403d804a 0x103a029c3df06ba 0xc4418c854d03ba 0x9422880530732))) (q (q (w 0xf433483df0a02 0x94228887f02e6 0x14e140888e807b 0x223c029827f0079) (w 0x14e0e9840e807b 0x18c18380cf06a9 0xc4c338851300c2 0x1e5c1b18399072a)) (q (w 0x160c25a84810cd2 0x19cc44782830536 0x140427686470b8a 0x94228803d0d16) (w 0x171c106403d904a 0x1f941cc88e506ba 0x121c24086d709ee 0x9422886690ab2)))) (q (q (q (w 0x46008822480c3 0x88a02fc00d00bd 0x643898833002e 0x116402f8099012a) (w 0x113c225835d069e 0xb40be804511ca 0x93c008815702be 0xa0c13e86490092)) (q (w 0x94228828110fe 0x2392008c88f04fe 0x21c10582d3030e 0x64389887b1066) (w 0x21fc141827d073a 0x1a2c447827f0502 0x11401284510022 0x13942784017800a))) (q (q (w 0x1c4c16984b50dca 0x8fc087809b0532 0x5540ae820b0452 0x1c743248017027a) (w 0x9fc140887f04fa 0x4434582830b06 0x223c02f802508a2 0x1c4c47c8832802f)) (q (w 0xa6425a8481005b 0x8b4126820b021e 0x9f438e8045002e 0x160c13f828110fe) (w 0x94228888f0506 0x82c3f588e4802f 0x1f44126808f068a 0x21c01e83630362))))) (q (q (q (q (w 0x55c38988330cd2 0xe74008868b002e 0x1c7414186490092 0x1144140887f04fa) (w 0x46447827f004a 0x1a2c164883711c9 0x28c20c81bd06b6 0x21fc1ce871311ea)) (q (w 0x12d4272827f0502 0x4430082330532 0x11441418583021e 0x223c13e871d004a) (w 0x5c0168044802f 0x43c14c84b50902 0x160c13e871d0466 0x44300888f0506))) (q (q (w 0x19a200bc02508a2 0x2b4011402d822e 0x1b9420b88330e92 0x1c743458235005a) (w 0x223c141858304fa 0x9422880110c02 0x1a1c10a854c807b 0xb2437f83170632)) (q (w 0x20dc41988e5015a 0x21fc324839d0e26 0x44300827f0502 0x45c01e80170aca) (w 0x9422882830b06 0x64447827d0e3a 0x9422880170aca 0xf601284510cd2)))) (q (q (q (w 0x19c4265831f072d 0x12ec24086d10152 0xdac1b48299096a 0xc640304049846a) (w 0x19a4024868b0e26 0x191c2e286730a9a 0xa0443f827d0e3a 0x223c141858304fe)) (q (w 0x9422880110c02 0xf7c2074049807a 0x14e418e803480bf 0x19cc188805f0d0e) (w 0x8bc03086470b8a 0x1b2424084b50532 0x1c7438980ad0ab2 0x9fc140887f04fa))) (q (q (w 0xf40088601111e 0xd601284510cd2 0x19c42658313072d 0x12ec24086d10152) (w 0xdac1b48299096a 0x19a401a868b046a 0x1c7432385c50ce6 0x1804141858304fa)) (q (w 0x21fc0e6803d0022 0x9fc01284510502 0x16ea01ac049111e 0x9fc140887f1092) (w 0xf41ae80170aca 0x114401a8057111e 0xd8c0114035804a 0xf400880350d16)))))) (q (q (q (q (q (w 0x1144334802508a2 0x160a008c833004a 0x4400c402d805a 0x1c7400b8565005a) (w 0x1144447828304fa 0x5440c74011804a 0x13fc09b81650112 0x5e00885e50ee6)) (q (w 0x5c0c6800d05b9 0x4443a82270b56 0x940748762804b 0x21d42d58227002e) (w 0x3fc0e040178022 0x12cc266827d0b72 0x35413286db01d2 0x7540f38634804b))) (q (q (w 0x200c2af8625049e 0x120427384b50532 0xb611680f3090a 0x139435182050881) (w 0x16a425a84b706ce 0x166c2ca824f0532 0x3ec01685571002 0x44116827d0502)) (q (w 0x9405880e5002e 0x1d8c107808901aa 0x26c00b822d0022 0x5fc0b1832e804b) (w 0xd61388024805b 0x6b201ec05d0aa5 0x83c2918195005a 0x440028029006a)))) (q (q (q (w 0xb601280170442 0x1c5416882bd05e9 0x13fc43285d10306 0x6340c2838b011a) (w 0x6541388017041e 0xb60128011005a 0x9c401684c30a45 0x58c441402d804a)) (q (w 0xd4126802c806b 0x44012820f032a 0xbc0984025802e 0x108c1f382b3075a) (w 0x3a407380bd0ee6 0x943b08179018a 0xbf200bc0170022 0x10ec3bc83630186))) (q (q (w 0xb63c08356804b 0x5c2017c0a1020a 0x1094215842f0dca 0x414008802f0662) (w 0x1de401ac0171056 0x8b400b81fd0862 0x204c1eb86fa8093 0x1c241d482b509fe)) (q (w 0xb34382842f048a 0x4404b804906ba 0xeec27f4049802e 0x4402fc88d0e0a) (w 0x8fc01a40498092 0x5c40fe8779059a 0x5c02480130862 0x44128805e806b))))) (q (q (q (q (w 0x21e400c4049806a 0x18627f803500bf 0x10c41d5810d0349 0x6c425f81ae80fb) (w 0x2bc09f88450316 0x59437c88070136 0x10c4442807d0032 0x8b4124824d0486)) (q (w 0x20ac15a84ff00c2 0x103a030c017006a 0xf1c199886b0392 0x2fc11283110182) (w 0x8b41cc8815087a 0x13943c084f70a3e 0xacc21183ad0856 0x5c401281290852))) (q (q (w 0xd400c88070092 0x18441a80130862 0x6ca041c0170022 0xd5404d82c90df2) (w 0x64012808306ae 0xcc40248171006a 0x4403087790852 0x4c03e4035802e)) (q (w 0x5e00b882b006a 0xa3401ac3d10ae9 0x4a4415807d0202 0xa0c13e80868093) (w 0x10bc21040618092 0xc6090803080fb 0x10b2041c10b0725 0xdb40d04089829a)))) (q (q (q (w 0x23e0848462811b 0xec409581b70799 0x138419c8085043a 0x131415c84990a16) (w 0xe541c183410ce2 0x7c480408585ae 0xec44e87c10882 0xc01d8558803f)) (q (w 0x73412a86c88007 0x17413b40958362 0x1ec0d140978592 0x2e410c8201068e) (w 0xd9c05182390e86 0x147c27684af08f2 0x1eac40a409989ca 0x19cc22a8612813b))) (q (q (w 0xd8c11a802c8153 0x2f622a860a8163 0x204c46240bf8c8e 0x1c14217812709fe) (w 0x1442061c6ed0022 0x86407082d900f6 0x12bc27280bb0172 0xd04292851f08f2)) (q (w 0x1aa4290844105ee 0x5c421282390856 0x2a403080110826 0x5c0b480a3017e) (w 0x22fa03dc33106ca 0x97406183a10e02 0x5b2062c0170022 0x12bc3e040cb84b2)))))))) (q (q (q (q (q (q (q (w 0x1834276809904ce 0x44209807b0fda 0x20ac00b816900c2 0x32c0fe40998876) (w 0x32e11681290132 0x32a067c25b02d9 0x4a4067817106c6 0x30c062834c8197)) (q (w 0x112062c011085e 0x76c0e580c1036e 0x2b41b182a502da 0x8e404c40cf9056) (w 0x31406781708133 0x5c0b481290196 0x1482065c27d00c2 0xa8406540cf86c6))) (q (q (w 0xec402d812a81c3 0x125c10e843d026a 0x119c23e842b024a 0x8c411b842503fa) (w 0x16cc198807b0042 0xd6406c80d7003e 0x1ecc2ac87830fda 0x122c25784e50d46)) (q (w 0xe5428084f709f2 0x384062817106c6 0xdfc1c68129006a 0x32c03080110826) (w 0x5a441580ad017e 0x212010c01704fa 0x137c22081750002 0xe541cc8381023e)))) (q (q (q (w 0x13dc21e87ed06b2 0x1204351846d09ce 0x4d401a88d7090a 0x4420981250246) (w 0xd8c05680bf0152 0x5c04c81688003 0x84061817106c6 0x117c08f405b84fa)) (q (w 0xe541cc80590702 0x16cc24584f70ab2 0x36406b84ed09ca 0x2b43b7835701b6) (w 0x1094215800080b3 0x4d401a80590662 0x16c0fe81250246 0x32c030801106c6))) (q (q (w 0x2fc054801702d2 0x8406181711056 0x613e812904fa 0x4a2010c367005d) (w 0x2b403083310162 0x10c400b81691056 0x94372402f8002 0x8d401784250856)) (q (w 0x421880610022 0x302017c01702d2 0x8b44518129102a 0x139425e84f70532) (w 0x10bc056835709da 0x66c44240358022 0x1db41eb87bb041e 0xd41ae84950e12))))) (q (q (q (q (w 0x1c0421284ff0662 0x5c4382842f0742 0x5a44158431005e 0x403080170022) (w 0xa0413f8864805f 0x1c14217876d006b 0x29202cc02f0022 0x20fc00c81cf0066)) (q (w 0x19f429484ff0566 0xce01a827f0502 0x1394395856f06b5 0xa6c36484b50972) (w 0x1a4099405b815a 0x56c3ce818d035a 0x6e40e280450aa6 0x1344347805b0362))) (q (q (w 0xacc1f8845b0066 0x13fc19e86070662 0xddc22e4033806a 0x18400884230066) (w 0x16a40008635005e 0xce00b835d00b2 0x9dc2a980570e99 0xe6a02dc2c9012e)) (q (w 0x7941df407b81d2 0xe40ac805b0d0a 0x13cc33e833106f2 0x16e20d833d00f6) (w 0x5ac0b082810375 0xb141648685078a 0x19f4198806504ee 0x106c02d80450c0e)))) (q (q (q (w 0x16a43038033086a 0x5c008835d00b2 0x1d52019c02f00c2 0x9fc279885f0af2) (w 0x213c022807b0e96 0x12f4245855900ae 0x2b43f6833d09da 0x442d486070c6a)) (q (w 0xbc0008061002e 0x1fb2019c0330662 0xf6401a405b8f02 0xf0c16f8374810b) (w 0x223401a817904be 0x16427f8349010a 0xbc00880330e0a 0xa6c0d881f08067))) (q (q (w 0x12042b584b50032 0x194c06a87b30232 0x21626080f680b3 0xbcc0c7884b1155) (w 0x3bc2a98095010a 0xbb417d81990d1e 0x115c02c837d04ea 0xbc0308281006a)) (q (w 0x181c05680010c6a 0x109421a85a9002e 0x4401986c50cde 0x194c33e82c30df6) (w 0x10a436284250866 0xdf2042c0110066 0x116402c80958b5a 0x181c2d4802f00c2)))))) (q (q (q (q (q (w 0x10940008635002e 0xaf400880330d8a 0x20244254033810a 0x16c416880e70786) (w 0x6c40e2853b0872 0x163c25e83c70536 0x5c40a83170a02 0x109421a842b00c2)) (q (w 0xd8c008842909fe 0x166017807b0066 0x21941ea81cf0815 0x180c042c3f30502) (w 0x13fc11a801900b2 0x12241d182b50586 0x10d421984290002 0x440178425075a))) (q (q (w 0x166019843b002e 0x354162874106a5 0x163c3c786ff078e 0xd8c0428631062e) (w 0x17c40568019012f 0x13fc215806100b2 0x12241d182b50586 0x10d421984290002)) (q (w 0x440178425075a 0x166019843b002e 0x16404cc50f0b21 0x1660198001002e) (w 0x114292848b109d 0x2b41b180970882 0x6aa04bc5f10c4e 0x1fd41e18077078e)))) (q (q (q (w 0x15c16881370d42 0x56c0e681ad0872 0x23c2a3840910ca 0x10ec13283630646) (w 0x1ec04286e5015a 0x163203bc897008a 0xc5c301808587e6 0x1bf42fc86a90622)) (q (w 0x1de21d809700ee 0x1aa4188808503f5 0x1dc2ca859d06c6 0x18400b82c300b2) (w 0x13fc15a842b0002 0xeb421a84330852 0x440178033084a 0x16741b186e480b3))) (q (q (w 0xcc00080610b2a 0x10ac03086e480ef 0x2160198011084a 0x59c35187370785) (w 0x20fc3d98019090a 0x17c204bc43b0dfa 0x1104042852509c6 0x18400b8077012e)) (q (w 0xcc212842b0002 0x39c09b82cf01aa 0xbc15e809501d2 0x164008842909fe) (w 0xf0c1ed803480ef 0x1dc1d1801902ce 0x3a40738137059e 0x5c02c82bd012a))))) (q (q (q (q (w 0xcc21d802f0002 0x1744008842909fe 0x1de1bb80598022 0x1562042c3630c4d) (w 0x122c257851f003e 0xd5c3b784ed09ca 0x442098621010a 0x4aa042c0ad04ca)) (q (w 0x22741ad84970592 0x12a427284670272 0x12d4097808108fa 0xec03182990e92) (w 0x99442785590f66 0x18ec3268081815a 0x104c042805b06c6 0xcc017800100c2))) (q (q (w 0x21600880590662 0x163421583110d51 0x27430184d107e6 0x10ec37e85f90be2) (w 0x5c04285fd0586 0xacc019800100c2 0x1dc00880590676 0x2743878602810b)) (q (w 0xde400c85f90072 0xd5416282c90bfe 0x18401687810582 0xafc02c8331005e) (w 0x400b85f1010a 0xcc21d80170dfa 0xefc34e8322805b 0x147c44e843f029e)))) (q (q (q (w 0x13b42728045095e 0x18413b835b00ca 0x2b402c83310876 0x2560198363005a) (w 0x10ec19183bd0d39 0x25e16283c706c6 0x122c1e280811019 0x10fc3718525029e)) (q (w 0x25415382c5012e 0x104c294842b0836 0xbc00080610022 0x1dc02c83310066) (w 0xb40568085057a 0x1ad4387804480ef 0xf4c1e1814f089a 0x2b416282c90cce))) (q (q (w 0x13b42458080812b 0x189c04a863b06b6 0x4030841300ee 0x4402c8331005e) (w 0xd8c01680ad010a 0x16c31040778066 0x12bc28f8559003e 0x1dbc27684e50916)) (q (w 0xb405680770fda 0x403080110826 0xcc4019802f04ca 0x2742ce401f80b2) (w 0xd2016c5950b4a 0xf4c19383bd03ba 0x13bc2c683f30586 0x1eac1cc405b8566))))))) (q (q (q (q (q (q (w 0x167402d85330632 0xd5416287ff005a 0xcec198873309ca 0x1672016c5950b3e) (w 0x18400f802d06c6 0x164019802f0002 0x8d437e401f8022 0x29c3af402d8876)) (q (w 0x129403f830b0156 0x13dc25e848b09aa 0x17418c86ab0a02 0x10ec3a2802d0bf2) (w 0x8d42fd85af0be6 0xe44748132805b 0xde400c827500f6 0x264300802d067a))) (q (q (w 0x17f40088061005e 0xacc000843b0746 0xcc00f823500b2 0x74c178402d802e) (w 0x114318807b06a6 0x1564427881500ae 0x139406a848b09ee 0xd8c3f6876f09da)) (q (w 0x122201cc0ad0c4e 0x121427387ed06c6 0x2b401c853f094a 0x7c04c802d0be2) (w 0x1641598331067a 0x403080170022 0x6019843b005e 0x8a00fc1b11155)))) (q (q (q (w 0x158a000c0170002 0x1aa00bc17b016a 0x1472016c007001a 0xbe38286b10336) (w 0x17c42af87f90ba9 0x66c35840338b2a 0x13fc42588ac8073 0x12942a340598282)) (q (w 0x9e2030c10300b7 0x2b42d04077839e 0x1eac3b5407b8bfe 0x4a40fe8779023a) (w 0x1c2411683730862 0xdfc008888d0496 0x1b8437d408187ba 0x10bc12582bb071a))) (q (q (w 0xa4a040c0110102 0x52442687d904ba 0x10ec1c686fb0296 0x216008842f0576) (w 0x46c12d838d0525 0x4a204ac20f0022 0xd7425d86d1072a 0xc5c00e8358812f)) (q (w 0x25c14c84308133 0x1d40694097845a 0xa2c04b807581f2 0xb8c17480950522) (w 0x21415f837f06e6 0x1b443b58128812b 0x26204bc2990976 0xd9427b880d09ca))))) (q (q (q (q (w 0x18242db862d0ed6 0x25c31886210c4e 0xdfc209807503fa 0xb941eb822d0102) (w 0x46c145829105d6 0xafc107842f0eda 0x25438480850ef2 0x13fc46540758022)) (q (w 0x151a040c0110002 0x2dc2be86270226 0x1d41288080812f 0x10bc04a870907ae) (w 0x1d60088085041e 0x1d444682e70929 0x203ac011010a 0x20c421840858412))) (q (q (w 0x5a406383d911ea 0x46c3bc842f0102 0x1d43768039010a 0x40f180490022) (w 0x93c06482528103 0x46c21781fd0102 0x1d43768039010a 0x11bc06040818022)) (q (w 0xdc412f8483111a 0x124094808106e6 0x21408d876d06ba 0xfc4376842f0072) (w 0x1d603a80110d62 0xd5c1aa82c900f5 0x2061c2881480f7 0x204ac42f0ed9)))) (q (q (q (w 0xb2c068409983c6 0x440f78000813b 0xea4107811a814b 0x121a04ac495012a) (w 0x129418c805d0546 0xd7424a86348163 0x8b427b839511da 0x2d62ac87f50902)) (q (w 0x1af204ac0390129 0x4405281bb103a 0x1c7c47b81ad0002 0x30e04a8634816f) (w 0x3160a281491109 0x326164836306b1 0x64409f80af0a35 0x90c26140cb8026))) (q (q (w 0x1ac42281c9001e 0x9e00980270c56 0x60c01387610861 0x4c2eb81650022) (w 0x90c26186f8804f 0x21140e4800f03da 0x1c54015806b0666 0x594008862b004e)) (q (w 0x1da007c0130bae 0x9e43c830303da 0x442eb862b001e 0x654027400f8026) (w 0x6a442285b90052 0x442eb81650c56 0x65c0f0402b8026 0x3e009800f02fe)))))) (q (q (q (q (q (w 0x16e40a380290321 0x3c0d488450056 0x175c0b28011005a 0x16ac218400f8026) (w 0x175c0b2800f0053 0xa2007c0130022 0x64c00881e102fe 0x59400781ad0e2e)) (q (w 0x2014c0130bae 0x73c015c80303da 0x6b438b81930052 0x175c0088165001e) (w 0x734015400f8026 0x4400985d7038e 0x7d40004029801e 0xa442284390b72))) (q (q (w 0x175c0b28011001e 0xc079400f8026 0xa607e85628007 0x16a42a9810b0cdd) (w 0x19603287768057 0x1ae16483190dfd 0x1292045c3ad0115 0x1af400840d18dd2)) (q (w 0x34003800101a7 0x19c27940078ca6 0x107c021400d80d2 0x13dc170823d072e) (w 0x1204342814f0dae 0x156405880d1090e 0x78c0f98607015a 0xc6433180570002)))) (q (q (q (w 0x9bc00040438cde 0xac2a985a90086 0x1e003800d0022 0x243c02281d7016d) (w 0x2d40ef80570ff2 0x78c0f985f1015a 0x14fc21880a50002 0x18ac31185950106)) (q (w 0x2dc0e68802801b 0x174022853f11ee 0x17c405a80570ff2 0x29400081e303e6) (w 0x182431586230b2a 0x362ca800d01b6 0x3c443882c70ce1 0x274438402b80c6))) (q (q (w 0xd8c061404381ae 0x14428e406386ba 0xc44406828103ae 0xe6437886310a7e) (w 0x13dc02188150a1a 0x16dc242848109ce 0x10e312862b0c42 0x10c3d9802b0ab1)) (q (w 0x19c425184df00c6 0x7cc2f880ad058e 0xe0c21880a50002 0x104c006837f0702) (w 0x16dc2bb8595010e 0x189c31286290c42 0xae1408074801b 0x25401783d90061))))) (q (q (q (q (w 0x29421780410dda 0xb140ff403180ea 0x37c0bc80330786 0x11400c821104c2) (w 0x112c116835d0046 0x56c23f84448067 0x112c13e8033006a 0x1d40f981e3014a)) (q (w 0x4018841d074e 0xae01588648067 0x1d4052803307b2 0x3ac06e40338062) (w 0xcc3b6802a806b 0xc420e8075014a 0x5f420a402b8002 0x8b40d8888d0276))) (q (q (w 0x13b425e82990536 0xd74006808700f6 0x254017828304da 0x1f402083310dda) (w 0x7cc011827d085e 0x1d4052802b09fe 0x71c044402b8002 0x6d43ab402f839a)) (q (w 0xfa4276852508d6 0x7b400840318022 0x10621080108067 0x42021c4250021) (w 0x10740084063884e 0x20e20d801080f7 0x42044c42f0021 0x7dc008409583e6)))) (q (q (q (w 0x2d60fa8010813b 0x42061c3870021 0x1da400840d58ee2 0x36641a801081af) (w 0x42063c0c70021 0x104c0fc40cd819a 0x1f603e801081bb 0x42070c2bb0021)) (q (w 0x104c00840e5830a 0x3a6380801081cf 0x4201cc0390021 0x12c0084027804e) (w 0x3600680108097 0x168a008c02b0021 0x1ab2015c5830202 0x102075c8f906ca))) (q (q (w 0x65c3ed40ed8662 0x3be0a486fb07ea 0xad403182810e69 0x33a00ac0150566) (w 0x9f4031c747010e 0x8c00a842b0016 0xe3407786530c7a 0x163a005c21306fe)) (q (w 0x560b88129004a 0xc4427783c7012e 0x10ac038803f0816 0xa04409828b032e) (w 0x524109800b0522 0x1042005c3f50186 0x65c22383dd05fe 0xe4044838901c2))))))))) (q (q (q (q (q (q (q (w 0x2e1fa81490016 0x1bb201cc17b0b39 0x15fc08b87c306fe 0x19d422a866500aa) (w 0x200c33e85fd0922 0x52c00880c501ae 0x5140a483a7075a 0x3a44638904807f)) (q (w 0x4c13e88890296 0x5140a58149007e 0x15639a8000807f 0x1ff2004c03f0011) (w 0xfc2774089807e 0x13e01f804e812f 0x1da062c03f0375 0xfc05b4077807e))) (q (q (w 0xbe01f802e816f 0xaaa013c03f004d 0x2fa01fc637015a 0x5bc0d640d784fa) (w 0x2240ad870f00a2 0x405280770016 0x37c032400b817e 0x642cb83a30422)) (q (w 0x11400081e30022 0x2e06b82130016 0xc441e380530a81 0xc3c18483b300ba) (w 0xaac27486d70a0a 0xab415482a7015a 0x14600586430c6e 0x136c15488990b2d)))) (q (q (q (w 0x17640a983b90a0e 0x2c32182a7055a 0x2c02885968017 0xfe01f85968017) (w 0x18ec01f84a10d29 0x2c32582a9054e 0xfe04a80008017 0x191c00585f3017a)) (q (w 0xa7400f80f68017 0x103200fc4bd0916 0x26410c4051812e 0xd8c3bf405388da) (w 0x5c2032c6850b02 0x25e26a84f70ae2 0x1bc2032c7e500c9 0xd8c16480db003a))) (q (q (w 0x152c29e85350a62 0x2c032805d007a 0xdc0398779012e 0xd8c00e806a807b) (w 0x164c2d4858b0a66 0x1cc3bc803d0b42 0xa5a00ec00b006e 0xf6134806500ba)) (q (w 0x1ae3f8850d0a9d 0x3e38a8337001d 0x1bc2ac82c5022a 0x1cac035829700ba) (w 0xe6428084fb0916 0xf413480dd033a 0x25c3bc8073006e 0x4a400c80730ef2))))) (q (q (q (q (w 0x3c0b4403d806e 0x1cac0378559058a 0x13ec02e80970916 0x4d441580c10a02) (w 0x640ce83630732 0x4a401b803d003a 0x3e0b8877900e6 0x9c38a822d0e9d)) (q (w 0x19418682c502d2 0x1354280848b0ab2 0xe6427c86a309ee 0x17409a401d86c6) (w 0x64039882b003a 0x1de40b88129001e 0x3c18c8134801f 0x302007c0750252))) (q (q (w 0xae200ec001012a 0x2c22f40378016 0x176005808c807b 0x10a001c00b0005) (w 0x2e215850106f6 0x16200bc0170071 0x41c07540398286 0x1660b2801e8087)) (q (w 0x1d92032c05309f1 0x10ac076406b80d2 0xd6400d800280df 0x11c427580bb00f2) (w 0x27c3e084ad08ee 0x6e37984408007 0x18a039c3630d59 0xe34367827d0856)))) (q (q (q (w 0x17041be804106fe 0x1f413985b10ca6 0x4dc036800101ca 0x18e09982b10566) (w 0x1b611c809f0de9 0x4a203cc3110f4d 0xac334407d84f6 0xa143f7887e8057)) (q (w 0x41c2a685650512 0xedc2d1802b0216 0x5dc0c083c28057 0xa2c194887e811b) (w 0x25e14381230032 0x266143828b10fd 0x26412c8203001d 0x1d204bc27d012e))) (q (q (w 0x2c067409984fa 0xa342c1400b872a 0x1804051865c813f 0x28e04b85650026) (w 0xb6c17b8037042d 0x1d0c22180930122 0x2e405d8399072a 0x12a423b86d10a3e)) (q (w 0x39c0f18219095a 0xde1b682390002 0x264345809f0146 0x4c30080970aca) (w 0x234a015c02b0ce6 0x2461cc8501097a 0xc2049c011107d 0xfc0b84031847e)))))) (q (q (q (q (q (w 0x26601f8778812f 0x4c013882104c5 0x10a019c0950066 0x114021c8f900f2) (w 0x112019c0930066 0x205402e850100b2 0x8fc04980330182 0x28400080950152)) (q (w 0x324215801a8067 0xcc27f81b30082 0x20ac05080210662 0x24c11f8001012a) (w 0x34096862e8037 0x39c04b80990036 0xc4094401b8026 0x189c33786550b3a))) (q (q (w 0x4c06f80130036 0x13dc19882068037 0x3d2005c3950016 0x32437f84e50622) (w 0x78c3a440218592 0x9f42f840318002 0x10600d81688067 0x10410885e70061)) (q (w 0x16cc00140318036 0xdc01581e308aa 0x10c441580010152 0x1040b880310472) (w 0x6c10880230126 0xae38785e08007 0x1c4402b80b70165 0x11403b802b058a)))) (q (q (q (w 0xcc2fa80230086 0xbe01780b68057 0x3dc29d804500ae 0x17ec0ec808f00ba) (w 0xac2ff40318bea 0xe8c01886030042 0x294000827d0066 0x39c04986070b22)) (q (w 0xc00d82110046 0x78c47a86348043 0xae011800104fa 0xfe43a183470069) (w 0x11dc275851f0172 0x86401d84ad0952 0x40f1806d0eee 0x24c01582390016))) (q (q (w 0x6c108802301ce 0x2e010800304ca 0x9f410c84ab0b29 0x16a411c800103c6) (w 0x84400180210016 0x8e402940038036 0x4a4052802e8017 0x15644278057008a)) (q (w 0x18f4005848500c2 0xc2fc866f0b3a 0xe00d80230422 0x41c2b6828d01bd) (w 0x5a005c0030222 0xc00580df00fa 0xe8c10887488007 0x40f180950ab6))))) (q (q (q (q (w 0xc2af802903fa 0x2c13e81fc8017 0x86a001c0110006 0x902005c01f029e) (w 0x202a00bc53b0166 0x18a004c009018a 0x554199838f015e 0x2a00dc0031102)) (q (w 0xe40f2400b895e 0x74c028401f839e 0x32c05a86f88043 0x21143658029827e) (w 0x9c0e9806b009e 0xa2013c1650e32 0x21143e886cb0872 0x9c16a8865038e))) (q (q (w 0x82013c1650e32 0xc00c83f50186 0xc00c81d30112 0x2643280088043) (w 0x2b411a80651029 0x5c4060802502d2 0x9c03880211056 0xc00787790032)) (q (w 0x1d4042800d010e 0x56c0e68314801b 0x8600180190282 0x3c010800d0251) (w 0x96147800d8006 0x3401282910011 0x9601680548013 0xaf41cf838d08b9)))) (q (q (q (w 0xc0c03d808d05a2 0x55400d887b00be 0xc00c8141049a 0xaf40418528804f) (w 0x38c02682d106fa 0x9434f81af000a 0x340108027071a 0xc54046801f077e)) (q (w 0xc00c815b0282 0x154a002c0750012 0x242004c6850162 0x16542d4859106c6) (w 0x6c3918884801b 0x36437f8317003a 0x5c40d983630592 0x13fc3bc80030032))) (q (q (w 0x20403780148037 0x1c8c06083170792 0x5c40d9888506c6 0x6c04d88810096) (w 0x13fc3bc80030032 0x560248129000a 0x2e00584ed0191 0x6cc0b48235015a)) (q (w 0xc00c843102e2 0x20ac00a80050ef2 0x1603a80490252 0x3440a7826d035d) (w 0xbc00ac55303c6 0x1bf41b18653000e 0xfc01180030032 0x129200dc001014a))))))) (q (q (q (q (w 0x14ec00ec31900e6 0x1c00a401f8c0e 0x1d143a440158002 0x7400081e30a7e) (w 0xc00c801f002a 0x56002803f0046 0x17d4017806911bd 0x194c003802e803f)) (q (w 0x1a403380d2800f 0x1d1c2304021805e 0x1c01082b5055e 0x6400d8015003e) (w 0x274052803f0006 0x1fa00ac0050002 0x140417784bd007a 0x2cc18c85710f1a))) (q (q (w 0x181c300801f0a76 0x17c42fd85af0dfa 0x5405380ad0156 0x640528001013a) (w 0x1401f80230006 0x14cc18c800c802b 0x166405280010042 0xc00c8015001b)) (q (w 0x56002803f0046 0x4242802100b5 0x122444d8053014a 0x6e31e859d0bf2) (w 0xfc0018019002a 0x34c4044015800a 0x23dc0e38069008e 0xc00c8189034e)))) (q (q (q (w 0x560088014803f 0x135418c84f70ae1 0x35200bc0170a76 0x14640e688e90e3e) (w 0x5c00f84ff019a 0x6430385ff0bea 0x1401f80230006 0x1d140054017802a)) (q (w 0x2400e854b0a7e 0x2a004c023015a 0x8431186450e8e 0x3340008009000e) (w 0x6400b80ad09fe 0xfc00a80230006 0xc00c800d000a 0x6c002803f0046))) (q (q (w 0x1401f80030032 0xa0c04340078022 0x222002c005000e 0x1fbc092875d0516) (w 0xc00c800f03a2 0x22c0004007800a 0x48c1fb80c70652 0xc00c82850512)) (w 0x9f400380050026 0xa 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h39 h55 h59 h61 h94 h95 h109 h111 h117 h123 h126 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u47 := (R u111 Z2382 111)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have good : Claims4 f s2082588 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u18 Z1297 18),(R (R Z2880 u55 55) u64 64),(R Z4045 u117 117)⟩,⟨(R u1 Z423 1),(R u126 (R u94 Z1535 94) 126),Z3460,Z4154⟩,⟨Z781,(R u98 Z1943 98),Z3764,Z781⟩,⟨(R u82 Z1009 82),Z2342,Z3955,(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z101 1),Z1375,(R (R Z2959 u123 123) u125 125),Z4065⟩,⟨Z519,(R u94 Z1644 94),Z3543,Z519⟩,⟨Z814,Z2029,Z3860,Z814⟩,⟨(R (R Z1153 u31 31) u55 55),Z2541,(R Z3975 u79 79),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z221 65),Z1421,(R (R Z3094 u59 59) u64 64),Z4090⟩,⟨Z597,(R u98 Z1742 98),Z3632,Z597⟩,⟨(R u82 Z906 82),(R u34 Z2122 34),Z3904,(R u82 Z906 82)⟩,⟨Z1199,(R Z2643 u119 119),(R Z4000 u112 112),Z1199⟩⟩,⟨⟨(R u39 Z315 39),Z1441,Z3318,(R Z4121 u107 107)⟩,⟨Z652,(R u98 Z1828 98),Z3703,Z652⟩,⟨Z953,Z2228,(R Z3929 u107 107),Z953⟩,⟨Z1234,Z2692,Z4026,Z1234⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u94 (R u82 Z1319 82) 94),(R (R Z2906 u119 119) u128 128),Z4050⟩,⟨(R u65 Z443 65),(R u94 Z1540 94),Z3465,(R Z4159 u117 117)⟩,⟨Z785,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3794,Z785⟩,⟨Z1051,(R u126 (R u109 Z2363 109) 126),Z3959,Z1051⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1392 u95 95) u123 123),(R (R Z2964 u123 123) u125 125),Z4071⟩,⟨Z529,(R u34 (R u1 Z1666 1) 34),Z3572,Z529⟩,⟨(R (R Z827 u79 79) u112 112),(R (R Z2058 u103 103) u112 112),Z3868,(R (R Z827 u79 79) u112 112)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 (R u82 Z2583 82) 98),(R Z3979 u79 79),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z232 65),Z1426,(R (R Z3118 u123 123) u128 128),(R Z4094 u117 117)⟩,⟨Z609,(R u39 Z1763 39),Z3639,Z609⟩,⟨(R u82 Z912 82),(R u98 Z2145 98),Z3911,(R u82 Z912 82)⟩,⟨Z1212,Z2652,Z4009,Z1212⟩⟩,⟨⟨Z332,(R u61 Z1467 61),Z3327,(R (R Z4136 u112 112) u117 117)⟩,⟨(R u109 Z664 109),(R u98 Z1840 98),Z3721,(R u109 Z664 109)⟩,⟨Z963,Z2235,Z3937,Z963⟩,⟨Z1260,Z2699,Z4030,Z1260⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u94 (R u82 Z1332 82) 94),(R Z2911 u128 128),(R Z4056 u112 112)⟩,⟨Z471,(R u126 (R u94 Z1546 94) 126),Z3493,Z4165⟩,⟨Z790,Z2011,Z3830,Z790⟩,⟨(R Z1074 u117 117),Z2446,(R Z3964 u79 79),(R Z1074 u117 117)⟩⟩,⟨⟨(R u65 Z130 65),Z1398,Z2994,Z4075⟩,⟨Z546,(R u98 (R u65 Z1692 65) 98),Z3591,Z546⟩,⟨(R u82 (R u65 Z859 65) 82),Z2064,Z3896,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1182,Z2604,Z3984,Z1182⟩⟩,⟨⟨Z282,Z1430,(R u63 (R u61 Z3135 61) 63),Z4098⟩,⟨Z616,(R (R Z1794 u103 103) u107 107),Z3661,Z616⟩,⟨Z922,(R u98 Z2158 98),Z3915,Z922⟩,⟨Z1216,Z2678,Z4014,Z1216⟩⟩,⟨⟨Z402,(R u94 Z1481 94),Z3337,Z4142⟩,⟨Z735,(R Z1877 u45 45),Z3745,Z735⟩,⟨Z969,Z2265,Z3943,Z969⟩,⟨Z1273,Z2753,Z4035,Z1273⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1364 u31 31) u59 59),(R u61 Z2931 61),(R Z4060 u117 117)⟩,⟨(R Z510 u66 66),(R (R (R Z1629 u30 30) u31 31) u64 64),Z3506,(R Z510 u66 66)⟩,⟨Z794,(R u39 Z2020 39),Z3848,Z794⟩,⟨(R u94 (R u82 Z1119 82) 94),(R (R Z2460 u47 47) u64 64),(R Z3968 u79 79),(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨(R u1 Z200 1),Z1404,(R u126 Z3004 126),(R Z4082 u107 107)⟩,⟨Z588,(R u34 (R Z1729 u2 2) 34),Z3617,Z588⟩,⟨(R u18 Z891 18),(R Z2089 u45 45),Z3900,(R u18 Z891 18)⟩,⟨Z1191,(R (R Z2620 u55 55) u59 59),Z3988,Z1191⟩⟩,⟨⟨Z305,Z1437,(R u126 (R u94 Z3222 94) 126),(R Z4117 u107 107)⟩,⟨Z620,(R u34 Z1803 34),Z3684,Z620⟩,⟨Z949,(R (R Z2195 u47 47) u59 59),Z3922,Z949⟩,⟨Z1225,Z2682,Z4020,Z1225⟩⟩,⟨⟨(R u1 Z411 1),(R u94 Z1528 94),Z3439,Z4147⟩,⟨Z777,(R u34 Z1922 34),Z3760,Z777⟩,⟨(R u82 Z998 82),(R u111 (R u109 Z2315 109) 111),Z3948,(R u82 Z998 82)⟩,⟨Z1282,(R u126 Z2799 126),(R Z4041 u112 112),Z1282⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1303 18),(R (R Z2883 u55 55) u64 64),Z4046⟩,⟨(R u1 Z424 1),(R u126 (R u94 Z1536 94) 126),Z3462,Z4155⟩,⟨Z782,(R u98 Z1950 98),Z3787,Z782⟩,⟨(R u82 Z1011 82),Z2344,(R Z3956 u117 117),(R u82 Z1011 82)⟩⟩,⟨⟨(R u1 Z102 1),Z1381,(R (R Z2960 u123 123) u125 125),Z4066⟩,⟨Z522,(R u94 Z1646 94),Z3559,Z522⟩,⟨Z815,Z2031,Z3861,Z815⟩,⟨(R (R Z1154 u31 31) u55 55),(R u34 (R u18 Z2557 18) 34),(R (R Z3976 u79 79) u117 117),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z226 65),Z1423,(R (R Z3096 u59 59) u64 64),Z4091⟩,⟨Z598,(R u98 (R Z1745 u66 66) 98),Z3633,Z598⟩,⟨(R u82 Z907 82),(R u34 Z2128 34),Z3905,(R u82 Z907 82)⟩,⟨Z1200,(R (R Z2645 u119 119) u123 123),Z4002,Z1200⟩⟩,⟨⟨(R u39 Z318 39),Z1446,Z3321,(R Z4122 u107 107)⟩,⟨(R u109 Z653 109),(R u98 Z1836 98),Z3706,(R u109 Z653 109)⟩,⟨Z960,Z2229,(R Z3931 u112 112),Z960⟩,⟨Z1235,Z2693,Z4027,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z1322 82),(R (R Z2907 u119 119) u128 128),Z4051⟩,⟨(R u65 Z446 65),(R u126 (R u94 Z1541 94) 126),Z3467,(R Z4160 u117 117)⟩,⟨Z786,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3799,Z786⟩,⟨Z1052,(R u109 Z2364 109),(R Z3961 u79 79),Z1052⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1393 u95 95) u123 123),Z2965,Z4072⟩,⟨Z530,(R u34 (R u1 Z1668 1) 34),Z3575,Z530⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2059 u103 103) u112 112),Z3875,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 (R u82 Z2586 82) 98),Z3981,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),Z1427,(R (R Z3119 u123 123) u128 128),Z4095⟩,⟨Z610,(R u39 Z1764 39),Z3641,Z610⟩,⟨(R u82 Z914 82),(R u98 Z2151 98),Z3912,(R u82 Z914 82)⟩,⟨Z1213,Z2664,Z4010,Z1213⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z1468 u30 30) u31 31),Z3328,(R Z4137 u112 112)⟩,⟨Z678,(R u98 Z1841 98),Z3722,Z678⟩,⟨Z964,Z2240,Z3938,Z964⟩,⟨Z1262,(R u61 Z2708 61),Z4031,Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1341,Z2912,Z4057⟩,⟨Z472,(R u94 Z1547 94),Z3495,Z472⟩,⟨Z791,(R u39 Z2013 39),Z3831,Z791⟩,⟨(R u82 Z1103 82),(R (R Z2456 u47 47) u64 64),(R Z3965 u79 79),(R u82 Z1103 82)⟩⟩,⟨⟨Z184,Z1400,(R u126 Z2997 126),Z4076⟩,⟨(R (R Z560 u79 79) u107 107),(R u98 (R u65 Z1694 65) 98),Z3613,(R (R Z560 u79 79) u107 107)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2067,(R Z3897 u79 79),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1184,(R (R Z2615 u55 55) u59 59),Z3985,Z1184⟩⟩,⟨⟨Z288,Z1432,(R u63 (R u61 Z3137 61) 63),Z4100⟩,⟨Z617,(R u34 Z1800 34),Z3670,Z617⟩,⟨Z935,Z2179,Z3916,Z935⟩,⟨Z1218,Z2679,Z4017,Z1218⟩⟩,⟨⟨Z404,Z1490,Z3339,(R Z4143 u117 117)⟩,⟨(R (R Z747 u31 31) u47 47),(R u109 Z1887 109),Z3747,(R (R Z747 u31 31) u47 47)⟩,⟨Z970,Z2269,Z3944,Z970⟩,⟨Z1274,(R u126 Z2793 126),Z4036,Z1274⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z1366 u31 31) u59 59),Z2946,Z4061⟩,⟨Z512,(R (R (R Z1630 u30 30) u31 31) u64 64),Z3536,Z512⟩,⟨Z795,(R u39 Z2021 39),Z3849,Z795⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2488,(R (R Z3970 u79 79) u107 107),(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨(R u1 Z205 1),Z1407,Z3071,(R Z4085 u112 112)⟩,⟨Z590,(R u98 Z1732 98),Z3618,Z590⟩,⟨(R u18 (R Z900 u2 2) 18),(R u109 Z2096 109),Z3901,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1192,Z2624,Z3992,Z1192⟩⟩,⟨⟨Z308,Z1438,(R u126 (R u94 Z3223 94) 126),(R Z4118 u107 107)⟩,⟨Z621,(R u34 Z1815 34),Z3686,Z621⟩,⟨Z950,(R (R Z2196 u47 47) u59 59),Z3923,Z950⟩,⟨Z1226,Z2683,Z4021,Z1226⟩⟩,⟨⟨(R u1 Z414 1),(R u94 Z1529 94),Z3445,Z4148⟩,⟨Z778,(R u98 Z1932 98),Z3761,Z778⟩,⟨(R u82 Z999 82),(R u111 (R u109 Z2317 109) 111),(R Z3950 u107 107),(R u82 Z999 82)⟩,⟨Z1285,(R Z2802 u117 117),Z4042,Z1285⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1308 18),(R (R Z2884 u55 55) u64 64),Z4047⟩,⟨(R u1 Z426 1),(R u94 Z1538 94),Z3463,Z4156⟩,⟨Z783,Z1955,Z3789,Z783⟩,⟨Z1021,(R (R Z2354 u45 45) u62 62),Z3957,Z1021⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1389 u95 95) u123 123),(R (R Z2961 u123 123) u125 125),(R Z4068 u107 107)⟩,⟨Z524,(R (R Z1657 u95 95) u128 128),Z3560,Z524⟩,⟨Z820,Z2053,Z3864,Z820⟩,⟨(R (R Z1155 u31 31) u55 55),(R u34 (R u18 Z2561 18) 34),(R Z3977 u79 79),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z227 65),Z1424,Z3111,Z4092⟩,⟨Z600,Z1746,Z3635,Z600⟩,⟨(R u82 Z909 82),(R u34 Z2134 34),(R Z3907 u107 107),(R u82 Z909 82)⟩,⟨Z1202,(R (R Z2646 u119 119) u123 123),(R Z4007 u117 117),Z1202⟩⟩,⟨⟨(R u39 Z320 39),Z1447,Z3324,(R Z4134 u112 112)⟩,⟨(R u109 Z654 109),(R u98 Z1837 98),Z3716,(R u109 Z654 109)⟩,⟨Z961,Z2230,(R Z3935 u117 117),Z961⟩,⟨Z1248,Z2696,Z4028,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1323 82),(R (R Z2909 u119 119) u128 128),Z4052⟩,⟨(R u65 Z447 65),(R u126 (R u94 Z1542 94) 126),Z3488,Z4162⟩,⟨Z787,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3823,Z787⟩,⟨Z1063,(R u126 (R u109 Z2365 109) 126),(R Z3962 u79 79),Z1063⟩⟩,⟨⟨(R u65 Z128 65),Z1394,(R Z2990 u62 62),Z4073⟩,⟨Z531,(R u34 (R u1 Z1669 1) 34),Z3578,Z531⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2061 u103 103) u112 112),Z3881,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 (R u82 Z2587 82) 98),Z3982,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z239 65),Z1428,(R (R Z3120 u123 123) u128 128),Z4096⟩,⟨Z612,Z1770,Z3642,Z612⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2154 98),(R Z3913 u117 117),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1214,Z2670,Z4011,Z1214⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u94 Z1478 94),Z3333,(R Z4138 u112 112)⟩,⟨(R Z695 u30 30),Z1852,Z3724,(R Z695 u30 30)⟩,⟨Z966,Z2242,(R Z3940 u79 79),Z966⟩,⟨Z1265,(R u61 Z2717 61),Z4032,Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1349,(R u61 Z2918 61),Z4058⟩,⟨Z486,Z1606,Z3496,Z486⟩,⟨Z792,(R u39 Z2016 39),Z3832,Z792⟩,⟨(R u94 (R u82 Z1107 82) 94),(R (R Z2458 u47 47) u64 64),(R Z3966 u79 79),(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨Z185,Z1401,(R u126 Z2998 126),Z4077⟩,⟨(R (R Z564 u79 79) u107 107),(R u98 (R u65 Z1695 65) 98),Z3614,(R (R Z564 u79 79) u107 107)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2068,Z3898,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1187,(R (R Z2616 u55 55) u59 59),Z3986,Z1187⟩⟩,⟨⟨(R Z298 u66 66),Z1433,(R u63 (R u61 Z3139 61) 63),(R (R Z4115 u107 107) u112 112)⟩,⟨Z618,(R u34 Z1801 34),Z3680,Z618⟩,⟨Z940,(R (R Z2191 u47 47) u59 59),Z3918,Z940⟩,⟨Z1222,Z2680,Z4018,Z1222⟩⟩,⟨⟨Z405,(R (R Z1499 u95 95) u125 125),Z3434,(R Z4144 u117 117)⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1901 u103 103) u117 117),Z3756,(R (R Z748 u31 31) u47 47)⟩,⟨(R u18 Z985 18),(R (R Z2271 u107 107) u112 112),Z3945,(R u18 Z985 18)⟩,⟨Z1277,(R u126 Z2794 126),Z4037,Z1277⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1367 u31 31) u59 59),Z2947,Z4062⟩,⟨Z513,(R (R Z1631 u31 31) u64 64),Z3540,Z513⟩,⟨Z796,Z2025,Z3854,Z796⟩,⟨Z1129,(R Z2537 u117 117),(R (R Z3972 u79 79) u112 112),Z1129⟩⟩,⟨⟨(R u1 Z207 1),Z1412,(R (R Z3092 u59 59) u64 64),(R Z4086 u112 112)⟩,⟨Z595,(R u98 Z1735 98),Z3619,Z595⟩,⟨(R u82 Z901 82),(R u109 Z2109 109),Z3902,(R u82 Z901 82)⟩,⟨Z1196,(R (R Z2641 u119 119) u123 123),(R Z3995 u107 107),Z1196⟩⟩,⟨⟨(R u39 Z309 39),Z1439,(R (R u126 (R Z3224 u125 125) 126) u128 128),(R (R Z4119 u107 107) u117 117)⟩,⟨(R Z643 u45 45),(R u98 Z1826 98),Z3688,(R Z643 u45 45)⟩,⟨Z951,Z2223,Z3924,Z951⟩,⟨Z1227,Z2690,(R Z4023 u107 107),Z1227⟩⟩,⟨⟨(R u1 Z417 1),(R u126 (R u94 Z1530 94) 126),Z3449,Z4150⟩,⟨Z779,(R u98 Z1937 98),Z3762,Z779⟩,⟨(R u82 Z1000 82),(R (R u109 Z2327 109) u125 125),(R Z3952 u112 112),(R u82 Z1000 82)⟩,⟨Z1286,Z2859,Z4043,Z1286⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1316 82),Z2897,Z4048⟩,⟨(R u65 Z440 65),(R u126 (R u94 Z1539 94) 126),Z3464,(R Z4158 u117 117)⟩,⟨Z784,(R u39 Z1965 39),Z3791,Z784⟩,⟨Z1023,(R u126 (R u109 Z2361 109) 126),Z3958,Z1023⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1390 u95 95) u123 123),(R Z2963 u125 125),(R Z4070 u112 112)⟩,⟨Z525,(R u34 (R u1 Z1663 1) 34),Z3561,Z525⟩,⟨(R (R Z825 u79 79) u112 112),Z2056,Z3866,(R (R Z825 u79 79) u112 112)⟩,⟨Z1156,(R u98 (R u82 Z2577 82) 98),(R Z3978 u79 79),Z1156⟩⟩,⟨⟨(R u65 Z231 65),Z1425,Z3117,(R Z4093 u117 117)⟩,⟨Z606,(R u39 Z1751 39),Z3637,Z606⟩,⟨(R u82 Z910 82),(R u34 Z2137 34),(R Z3909 u112 112),(R u82 Z910 82)⟩,⟨Z1211,Z2647,(R Z4008 u117 117),Z1211⟩⟩,⟨⟨Z329,(R u61 Z1466 61),Z3325,(R Z4135 u112 112)⟩,⟨(R u109 Z663 109),(R u98 Z1839 98),Z3719,(R u109 Z663 109)⟩,⟨Z962,Z2233,Z3936,Z962⟩,⟨Z1251,Z2697,(R Z4029 u117 117),Z1251⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u94 (R u82 Z1325 82) 94),(R (R Z2910 u119 119) u128 128),(R Z4054 u107 107)⟩,⟨(R u65 Z452 65),(R u126 (R u94 Z1545 94) 126),Z3489,Z4163⟩,⟨Z789,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3829,Z789⟩,⟨(R Z1072 u117 117),(R u126 Z2375 126),(R Z3963 u79 79),(R Z1072 u117 117)⟩⟩,⟨⟨(R u65 Z129 65),Z1395,(R u126 Z2992 126),(R Z4074 u117 117)⟩,⟨Z541,(R u98 (R u65 Z1689 65) 98),Z3579,Z541⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2062 u103 103) u112 112),Z3895,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2594,Z3983,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z275,Z1429,(R (R Z3122 u123 123) u128 128),Z4097⟩,⟨Z615,Z1782,Z3651,Z615⟩,⟨Z917,(R u98 Z2157 98),Z3914,Z917⟩,⟨Z1215,Z2671,Z4012,Z1215⟩⟩,⟨⟨Z400,(R u94 Z1479 94),Z3335,(R Z4139 u112 112)⟩,⟨Z719,(R u39 Z1868 39),Z3726,Z719⟩,⟨Z967,Z2247,Z3942,Z967⟩,⟨Z1268,(R u61 Z2720 61),Z4034,Z1268⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z1363 u31 31) u59 59),(R u61 Z2919 61),Z4059⟩,⟨Z497,Z1623,Z3505,Z497⟩,⟨Z793,(R u39 Z2019 39),Z3847,Z793⟩,⟨(R u94 (R u82 Z1113 82) 94),(R (R Z2459 u47 47) u64 64),(R Z3967 u79 79),(R u94 (R u82 Z1113 82) 94)⟩⟩,⟨⟨(R Z189 u66 66),Z1403,(R u126 Z3003 126),(R Z4081 u107 107)⟩,⟨Z565,(R u34 Z1723 34),Z3616,Z565⟩,⟨(R u82 (R u65 Z866 65) 82),Z2080,Z3899,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1190,(R (R Z2619 u55 55) u59 59),Z3987,Z1190⟩⟩,⟨⟨Z300,Z1436,(R u126 (R u94 Z3221 94) 126),(R Z4116 u107 107)⟩,⟨Z619,(R u34 Z1802 34),Z3683,Z619⟩,⟨Z948,(R (R Z2193 u47 47) u59 59),(R Z3919 u79 79),Z948⟩,⟨Z1224,Z2681,Z4019,Z1224⟩⟩,⟨⟨Z406,(R u94 Z1527 94),Z3437,Z4145⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1916 34),Z3758,(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z997 82),(R u111 (R u109 Z2303 109) 111),Z3946,(R u82 Z997 82)⟩,⟨Z1280,Z2795,(R Z4039 u107 107),Z1280⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1370,Z2958,Z4063⟩,⟨Z518,(R u94 Z1643 94),Z3542,Z518⟩,⟨Z797,Z2026,Z3858,Z797⟩,⟨Z1135,(R Z2539 u117 117),(R Z3974 u79 79),Z1135⟩⟩,⟨⟨(R u1 Z211 1),Z1413,(R (R Z3093 u59 59) u64 64),Z4088⟩,⟨Z596,(R u98 Z1737 98),Z3620,Z596⟩,⟨(R u82 Z902 82),(R u34 Z2119 34),Z3903,(R u82 Z902 82)⟩,⟨Z1197,(R (R Z2642 u119 119) u123 123),(R Z3996 u107 107),Z1197⟩⟩,⟨⟨(R u39 Z310 39),Z1440,Z3317,(R Z4120 u107 107)⟩,⟨(R u109 Z651 109),(R u98 Z1827 98),Z3697,(R u109 Z651 109)⟩,⟨Z952,Z2224,Z3925,Z952⟩,⟨Z1228,Z2691,(R Z4025 u112 112),Z1228⟩⟩,⟨⟨(R u1 Z421 1),(R u126 (R u94 Z1533 94) 126),Z3452,(R Z4153 u117 117)⟩,⟨Z780,(R u98 Z1942 98),Z3763,Z780⟩,⟨(R u82 Z1007 82),Z2329,Z3954,(R u82 Z1007 82)⟩,⟨Z1288,Z2878,Z4044,Z1288⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
