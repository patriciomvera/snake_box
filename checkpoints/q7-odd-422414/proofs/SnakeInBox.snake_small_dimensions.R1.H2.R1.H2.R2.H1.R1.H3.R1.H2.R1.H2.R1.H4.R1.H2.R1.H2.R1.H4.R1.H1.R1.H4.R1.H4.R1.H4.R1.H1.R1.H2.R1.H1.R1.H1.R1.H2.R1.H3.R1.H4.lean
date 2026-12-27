import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16644874360) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827831877675) (lf 133055538421906) (lf 3350935)) (node (lf 79724190736521) (lf 1080961229026328744) (lf 106994141352965631956762658) (lf 3506545)) (node (lf 1269787) (lf 1548349) (lf 13429734148748914294828) (lf 102265050841116)) (node (lf 53328528777241) (lf 1663051) (lf 3162371) (lf 102266795671606))) (node (node (lf 13355786375) (lf 3288703019) (lf 16711868569) (lf 3277139)) (node (lf 5570453523) (lf 133603213615283) (lf 57731273482279) (lf 3383707)) (node (lf 85232590831888008332066826) (lf 1499311) (lf 13577380161132188794928) (lf 102265185058846)) (node (lf 352291) (lf 15906480331) (lf 3293463) (lf 12483076154))) (node (node (lf 5033287691) (lf 15906218125) (lf 14698569883) (lf 3440993)) (node (lf 17044108140551) (lf 9002857885867424759956) (lf 66527500754985) (lf 119856431841296)) (node (lf 10478020867438799962132) (lf 11953940565911115726914) (lf 134156727763122) (lf 12482723875)) (node (lf 1026919682631073954) (lf 1504253957554880526) (lf 3309861) (lf 119861129461846))) (node (node (lf 17043571204107) (lf 3288719405) (lf 6510338079) (lf 3342697)) (node (lf 118207768879251) (lf 1116994424628740248) (lf 59930564976683) (lf 10201096216)) (node (lf 10805829783) (lf 127007083520135) (lf 206716776947828) (lf 16241680498)) (node (lf 6715398561535624495238) (lf 1008921229187940496) (lf 3162419) (lf 15033213024)))) (node (node (node (node (lf 1204363) (lf 131957099724906) (lf 1204363) (lf 1204363)) (lf 58827831861259) (lf 1540282755446358086) (lf 3506497)) (node (lf 6493974569610265067656) (lf 32439284441139) (lf 1089997568963535010) (lf 3228021)) (node (lf 32437539397651) (lf 4094074909) (lf 15906726093) (lf 123155772080156)) (node (lf 2214797329) (lf 7181262859) (lf 3260675) (lf 123157516910646))) (node (node (lf 11208417415) (lf 7315267629) (lf 16711753881) (lf 3424599)) (node (lf 14161207443) (lf 6863008549520194945170) (lf 1612345848116068390) (lf 3506559)) (node (lf 120407194837147) (lf 4094042145) (lf 132506990543024) (lf 123155906297886)) (node (lf 1400995) (lf 14027432077) (lf 3359007) (lf 131953878499386))) (node (node (lf 13624270987) (lf 26941189349391) (lf 15101288605) (lf 3162467)) (node (lf 47832447000599) (lf 170427993702422) (lf 136905372803303) (lf 126453501706256)) (node (lf 10537312397) (lf 15302492360) (lf 66528306159669) (lf 14630469667)) (node (lf 56628540153895) (lf 6510223433) (lf 3309863) (lf 126458199326806))) (node (node (lf 25840603750411) (lf 62125695688721) (lf 778327) (lf 3457387)) (node (lf 118207768879239) (lf 33539064487963) (lf 1630362445917274154) (lf 10201374744)) (node (lf 1318945) (lf 1646665) (lf 2007277) (lf 102266258800686)) (node (lf 7046832169) (lf 63227623530515) (lf 3408183) (lf 131956428636256)))) (node (node (node (node (lf 1105927) (lf 136355683172466) (lf 1105927) (lf 1105927)) (lf 129204361732267) (lf 14430134423) (lf 3227973)) (node (lf 7674638256168252850312) (lf 32439284424723) (lf 860261) (lf 3375481)) (node (lf 32437673615379) (lf 12685107373) (lf 132507057627309) (lf 128653330300956)) (node (lf 87046200935750735069642768) (lf 128656552321162) (lf 3350935) (lf 128655075131446))) (node (node (lf 84122371432583) (lf 12684992683) (lf 136354475868312) (lf 3359067)) (node (lf 7748434236364146507923) (lf 4094074931) (lf 127558852821158) (lf 86871082516496)) (node (lf 120409073885339) (lf 1441222253529661472) (lf 64329148555347) (lf 128653464518686)) (node (lf 434217) (lf 5436432399) (lf 3490079) (lf 14630469699))) (node (node (lf 7453250302387237781643) (lf 1360113478899417102) (lf 1843405) (lf 3408231)) (node (lf 30238650327047) (lf 12282290327) (lf 136904835915945) (lf 136349106503696)) (node (lf 18144022454287) (lf 56630687899719) (lf 16712114419) (lf 1876003)) (node (lf 56628540137479) (lf 7583965201) (lf 3457325) (lf 136353804124246))) (node (node (lf 2080497671) (lf 7583703057) (lf 1585337444088922192) (lf 3244397)) (node (lf 118208171532423) (lf 1414163272303001626) (lf 129758144512202) (lf 131951596797976)) (node (lf 53328528793629) (lf 1646791) (lf 1056863) (lf 123156980039726)) (node (lf 11879653513) (lf 63228026183699) (lf 3522871) (lf 15436914790)))) (node (node (node (lf 2617434119) (lf 6862972516324592599178) (lf 16711950551) (lf 3359055)) (node (lf 3422740499) (lf 92484965266054652776169490) (lf 1908965) (lf 3187075)) (node (lf 50031738740763) (lf 851282596235411612) (lf 62129722695729) (lf 10603487262)) (node (lf 88521223381137) (lf 5167996941) (lf 3547567) (lf 12482797626))) (node (node (lf 900812294652502150) (lf 11879686285) (lf 1558297154224275482) (lf 3490139)) (node (lf 99516339626131) (lf 12685058227) (lf 1908841) (lf 100065222246416)) (node (lf 120409073868939) (lf 680003) (lf 1666395641519685682) (lf 11677319203)) (node (lf 1876137) (lf 1504253957957566534) (lf 3178789) (lf 15704342595))) (node (node (lf 95118293082253) (lf 11879702695) (lf 123159933714588) (lf 3539303)) (node (lf 84022336846697872777953286) (lf 136901614297257) (lf 8855486620552901755048) (lf 10939990040)) (node (lf 10551960966121102983182) (lf 56630687883271) (lf 1117027414004498612) (lf 15704809578)) (node (lf 127005875314855) (lf 132506252353737) (lf 3457327) (lf 126458467762266))) (node (node (lf 87420906365063) (lf 132503030849681) (lf 1843409) (lf 3375473)) (node (lf 1253401) (lf 12685107371) (lf 129207784521898) (lf 10469269532)) (node (lf 2214846481) (lf 15638077641) (lf 1056889) (lf 128654538260526)) (node (lf 15637749897) (lf 120410953375891) (lf 3473723) (lf 16108003440))))) (node (node (node (node (node (lf 1138823) (lf 128658296356966) (lf 1138823) (lf 1138823)) (lf 32438747488267) (lf 7852433491) (lf 3375425)) (node (lf 97316511015053) (lf 1080961229026328720) (lf 106994141370980030466244642) (lf 3359091)) (node (lf 17044376608779) (lf 4094124085) (lf 16175177963) (lf 10469531676)) (node (lf 2214830097) (lf 6107537483) (lf 3187075) (lf 12214362166))) (node (node (lf 10134610055) (lf 4094009387) (lf 16711950537) (lf 3293523)) (node (lf 12013707411) (lf 133602810945683) (lf 57731273252903) (lf 3408255)) (node (lf 85232590957988797898440714) (lf 1499295) (lf 13577380161131920359472) (lf 10603749406)) (node (lf 417827) (lf 13758980237) (lf 3424537) (lf 15369453626))) (node (node (lf 2885902347) (lf 8707709976289488486540) (lf 120410617757850) (lf 3490145)) (node (lf 30238650343447) (lf 1499191) (lf 66528037642281) (lf 123154966773776)) (node (lf 10478020867438799962124) (lf 1679561) (lf 133605831098546) (lf 12483584058)) (node (lf 1368103) (lf 1712209) (lf 3326245) (lf 123159664394326))) (node (node (lf 17043571204103) (lf 3288719401) (lf 6376087639) (lf 3359083)) (node (lf 87421443301511) (lf 1116994424628641944) (lf 58830516477995) (lf 117657945423896)) (node (lf 10671579287) (lf 127008023044231) (lf 206716776947816) (lf 16643981347)) (node (lf 1384489) (lf 1728595) (lf 3277107) (lf 15369764960)))) (node (node (node (node (lf 1335435) (lf 136355146301546) (lf 1335435) (lf 1335435)) (lf 90067113590792198824411146) (lf 1540282755446358038) (lf 3522881)) (node (lf 7674566190327676371080) (lf 63225610018867) (lf 1089999767986790562) (lf 3309941)) (node (lf 50029725442067) (lf 11658617006051033448476) (lf 15906726061) (lf 10469810204)) (node (lf 53328528744465) (lf 129207314784459) (lf 3285391) (lf 12214640694))) (node (node (lf 13355901063) (lf 7315365933) (lf 136354475983048) (lf 3473751)) (node (lf 12013756563) (lf 8929061901273753084066) (lf 1612345298024710182) (lf 3539327)) (node (lf 102814874558611) (lf 175925887369248) (lf 132506722107568) (lf 10604027934)) (node (lf 1466531) (lf 1941709) (lf 3408159) (lf 133053390143546))) (node (node (lf 11476885643) (lf 26941189316623) (lf 1794253) (lf 3309923)) (node (lf 30238650327059) (lf 170427993604118) (lf 132506789404873) (lf 128652524994576)) (node (lf 6936696433977169445004) (lf 1630279) (lf 66528305913909) (lf 14631067738)) (node (lf 30239724199943) (lf 7583965257) (lf 3162411) (lf 128657222615126))) (node (node (lf 2080497675) (lf 7583703085) (lf 6376054815) (lf 3506539)) (node (lf 118209782161559) (lf 33539064422427) (lf 1630361895557480490) (lf 15369175064)) (node (lf 18144022470681) (lf 7047028807) (lf 2007229) (lf 11677491246)) (node (lf 11879653543) (lf 63228026216531) (lf 3424567) (lf 133055940280416)))) (node (node (node (lf 1543626759) (lf 129205167038635) (lf 118211661586583) (lf 3293509)) (node (lf 7674638256168252833928) (lf 63225878470707) (lf 893029) (lf 3424633)) (node (lf 50029859659795) (lf 12685107357) (lf 15906480301) (lf 131951865233436)) (node (lf 88521357631641) (lf 1679437) (lf 3449251) (lf 131953610063926))) (node (node (lf 92919001391241) (lf 11611234445) (lf 1794139) (lf 3391835)) (node (lf 15944596496403) (lf 7852171315) (lf 1044962122311188646) (lf 9663963152)) (node (lf 120407194820755) (lf 175930450772000) (lf 64329148424243) (lf 131951999451166)) (node (lf 10773348927599370633250) (lf 5436399631) (lf 3522847) (lf 15033172035))) (node (node (lf 1155085) (lf 1360113478899384334) (lf 15101173917) (lf 3424615)) (node (lf 47830836371463) (lf 101717107974297) (lf 136905372803273) (lf 85772107743256)) (node (lf 18144022421519) (lf 6912925767) (lf 136905641320629) (lf 15435874339)) (node (lf 88859811084653856798556166) (lf 132506252353741) (lf 3359023) (lf 123159932829786))) (node (node (lf 3154239495) (lf 91882494582086001678942224) (lf 1585337444088922144) (lf 3309933)) (node (lf 118209782210711) (lf 1414163272302936090) (lf 129758144512170) (lf 133051108442136)) (node (lf 18144022437905) (lf 15638012103) (lf 25636634718) (lf 11677769774)) (node (lf 15637815465) (lf 102157552558725185994768402) (lf 3359035) (lf 15704342629)))) (node (node (node (lf 4764917767) (lf 8633859947400709554314) (lf 15101255833) (lf 3457359)) (node (lf 5570224147) (lf 92487031301390908245950482) (lf 1941733) (lf 3219847)) (node (lf 50031738707987) (lf 1532087) (lf 62129454063665) (lf 10940039198)) (node (lf 1008894837821505688) (lf 7315529805) (lf 3383707) (lf 117660227125306))) (node (node (lf 1138699) (lf 15906250925) (lf 1558297154224209946) (lf 3539291)) (node (lf 99516339658901) (lf 16443154611) (lf 66528037642343) (lf 102264245534736)) (node (lf 8043618171440365453450) (lf 811075) (lf 1666395090623021106) (lf 11678277678)) (node (lf 1482925) (lf 12322848423588385046542) (lf 3195173) (lf 16107044931))) (node (node (lf 112710479126669) (lf 97318524477583) (lf 6510338139) (lf 3178857)) (node (lf 84023517438318590189256710) (lf 136901614280857) (lf 9150634525732254580904) (lf 95667712540696)) (node (lf 10551960966121102950414) (lf 98531217821732469624815622) (lf 2039929) (lf 16107044899)) (node (lf 127005875364007) (lf 123709085524113) (lf 3506479) (lf 128657491050586))) (node (node (lf 783705509597364358) (lf 132503030833297) (lf 1859683) (lf 3441009)) (node (lf 1261025489527685128) (lf 103916399648939) (lf 1941613) (lf 10940022812)) (node (lf 53328528793617) (lf 1908937) (lf 8657969249) (lf 131953073193006)) (node (lf 1400875) (lf 133605092909203) (lf 3506491) (lf 16241279077))))) (node (node (node (node (node (lf 1204359) (lf 131956831289446) (lf 1204359) (lf 1204359)) (lf 58827831894059) (lf 1761367) (lf 3440961)) (node (lf 114908697059469) (lf 1080961229026295952) (lf 133606435250403) (lf 3391859)) (node (lf 32437673631771) (lf 4094124077) (lf 132507057873101) (lf 117658213859356)) (node (lf 53328528777233) (lf 7181393995) (lf 3195139) (lf 117659958689846))) (node (node (lf 11208351879) (lf 7315234859) (lf 15101141145) (lf 3359063)) (node (lf 14161191059) (lf 133602945163411) (lf 1612345848116297798) (lf 3441023)) (node (lf 87421711769747) (lf 1433759) (lf 132506990739664) (lf 117658348077086)) (node (lf 811043) (lf 1712333) (lf 3244315) (lf 126456320278586))) (node (node (lf 5033385995) (lf 1433647) (lf 15101288653) (lf 3514795)) (node (lf 47830836387863) (lf 30239992635415) (lf 108807456308923179341512744) (lf 9664503824)) (node (lf 10805813403) (lf 1876169) (lf 2007157) (lf 14362001443)) (node (lf 30239724216359) (lf 6510223437) (lf 3162407) (lf 14362124374))) (node (node (lf 2080514063) (lf 3288719377) (lf 778331) (lf 3391851)) (node (lf 100615985504407) (lf 1531963) (lf 1630362445917470794) (lf 119856968712216)) (node (lf 10671546511) (lf 117661167575174) (lf 16712114409) (lf 16644333688)) (node (lf 3288670247) (lf 50033618231379) (lf 3309875) (lf 126458870415456)))) (node (node (node (node (lf 1335443) (lf 133057014022256) (lf 1335443) (lf 1335443)) (lf 90068884478223274941366282) (lf 1540282755446259734) (lf 3547567)) (node (lf 7674638247921714299016) (lf 63225878454323) (lf 1876069) (lf 3342709)) (node (lf 32437539397643) (lf 103916399665309) (lf 16175177933) (lf 15369207836)) (node (lf 6509830169) (lf 129207314768011) (lf 3293443) (lf 15369420854))) (node (node (lf 13356032135) (lf 90673421238059478307651596) (lf 123159665246360) (lf 3490135)) (node (lf 14161240211) (lf 8929061901273685835922) (lf 128108608643271) (lf 83572547584016)) (node (lf 120407060603027) (lf 175930450870320) (lf 1085497268139327664) (lf 15369224222)) (node (lf 1859747) (lf 1679501) (lf 3440927) (lf 136351925076026))) (node (node (lf 13624369291) (lf 25841409253391) (lf 14698520733) (lf 3342691)) (node (lf 47830836371475) (lf 1396146124410372118) (lf 132506789404841) (lf 131951059927056)) (node (lf 1302559) (lf 5839069255) (lf 13724904574675183108148) (lf 15033172003)) (node (lf 56628540203047) (lf 7584096337) (lf 3244331) (lf 131955757547606))) (node (node (lf 3154239499) (lf 3288670225) (lf 778271) (lf 3539307)) (node (lf 118208171532435) (lf 32439015923739) (lf 130307900137643) (lf 126454038577176)) (node (lf 18144022470673) (lf 7047094345) (lf 1941693) (lf 117659421818926)) (node (lf 15637749927) (lf 50033618214931) (lf 3473719) (lf 136354475212896)))) (node (node (node (lf 2617368583) (lf 129204227498123) (lf 118211594469526) (lf 3342661)) (node (lf 1204243) (lf 63225610002451) (lf 958565) (lf 3449251)) (node (lf 32437673615371) (lf 12685058205) (lf 8855504637150434525356) (lf 133051376877596)) (node (lf 88521357631633) (lf 5436448843) (lf 3482023) (lf 133053121708086))) (node (node (lf 110511187435657) (lf 15906218155) (lf 50033349713947) (lf 3440987)) (node (lf 46731190542357) (lf 7852236853) (lf 127558852591782) (lf 10939924496)) (node (lf 120407194820747) (lf 581699) (lf 1666395641519816786) (lf 133051511095326)) (node (lf 1417385) (lf 5033746447) (lf 3178785) (lf 1876035))) (node (node (lf 86321394720907) (lf 1360112928808026126) (lf 1843357) (lf 3457383)) (node (lf 47832447049751) (lf 136901614297269) (lf 136905372803241) (lf 86871619387416)) (node (lf 17044242358287) (lf 5839052807) (lf 16443662517) (lf 15436374118)) (node (lf 88859811120682653817520134) (lf 123709085556881) (lf 3408175) (lf 14630559834))) (node (node (lf 3154370575) (lf 132503030849709) (lf 12987084341976450596896) (lf 3342701)) (node (lf 118209782145159) (lf 1414162721943142426) (lf 129758144315562) (lf 136349643374616)) (node (lf 2214846489) (lf 13490512009) (lf 8658034801) (lf 15369355310)) (node (lf 12416524425) (lf 102158438002440724053245970) (lf 3391803) (lf 15705350250)))) (node (node (node (lf 4765048839) (lf 8633913991695749628042) (lf 16711868617) (lf 3490127)) (node (lf 3422773267) (lf 92487031319405306755432466) (lf 2007269) (lf 3416479)) (node (lf 50031738707979) (lf 1532079) (lf 13577380161132188991568) (lf 95668115193886)) (node (lf 1335331) (lf 14027432139) (lf 3162391) (lf 119859250413626))) (node (node (lf 1812062219) (lf 12684992653) (lf 12765570287405265141786) (lf 3318163)) (node (lf 1237015) (lf 12685090997) (lf 62129454243913) (lf 9664225296)) (node (lf 8043618172539877081226) (lf 827469) (lf 134156727894226) (lf 12214255651)) (node (lf 1876141) (lf 1504253957957566478) (lf 3227941) (lf 16241279043))) (node (node (lf 112711552868493) (lf 792729753094504590) (lf 6510338135) (lf 3211625)) (node (lf 87421443301523) (lf 136901614182553) (lf 9150666052578913616040) (lf 100065759117336)) (node (lf 10551960965571011592206) (lf 127008023060679) (lf 1693423836756607080) (lf 16107462768)) (node (lf 127005338427527) (lf 132505178546321) (lf 3522863) (lf 131956025983066))) (node (node (lf 783713206178758790) (lf 132503030800529) (lf 63229100089443) (lf 3457393)) (node (lf 10268893321) (lf 12550824107) (lf 62129722712141) (lf 95667980976156)) (node (lf 6509830175) (lf 1646729) (lf 1056881) (lf 133052584837166)) (node (lf 32438747504683) (lf 133605361344659) (lf 3522875) (lf 16242221170))))) (node (node (node (node (node (lf 1335431) (lf 136354877866086) (lf 1335431) (lf 1335431)) (lf 58827026554891) (lf 47834326425623) (lf 3473729)) (node (lf 114908697059465) (lf 1466419) (lf 1053968771944571042) (lf 3424627)) (node (lf 50029859676187) (lf 4094124061) (lf 132507057873069) (lf 119857237147676)) (node (lf 6509830173) (lf 6107521035) (lf 3227907) (lf 119858981978166))) (node (node (lf 13355835527) (lf 4094042157) (lf 16711950489) (lf 3408215)) (node (lf 12013723795) (lf 133603213598867) (lf 1612345848116297766) (lf 3473791)) (node (lf 87421711769739) (lf 102266796621982) (lf 132506990739632) (lf 119857371365406)) (node (lf 1368227) (lf 15906513101) (lf 3391773) (lf 128655343566906))) (node (node (lf 5033517067) (lf 26941189349415) (lf 1843419) (lf 3539297)) (node (lf 30238247673863) (lf 170427993702438) (lf 108807751488355205353373736) (lf 15369109520)) (node (lf 10537361549) (lf 1876173) (lf 66528306159701) (lf 14362632278)) (node (lf 56628003282983) (lf 7583965261) (lf 3211559) (lf 15369683030))) (node (node (lf 3154255887) (lf 7583703087) (lf 6376087583) (lf 3441003)) (node (lf 118208171548823) (lf 33539064487979) (lf 1630362445917470762) (lf 123155503644696)) (node (lf 720663361889681550) (lf 126457260597382) (lf 136905574121656) (lf 100067235512366)) (node (lf 7046766631) (lf 63228026200147) (lf 3359031) (lf 128657893703776)))) (node (node (node (node (lf 89070240874630) (lf 136355548954736) (lf 89070240874630) (lf 89070240874630)) (lf 90068884532266470469812234) (lf 12617996332616565440534) (lf 3178821)) (node (lf 7674638256168252850316) (lf 63225475784723) (lf 827491) (lf 3252619)) (node (lf 50031738724379) (lf 12685107381) (lf 16175177901) (lf 126454307012636)) (node (lf 6509830161) (lf 119860459298954) (lf 3326211) (lf 126456051843126))) (node (node (lf 7305658333200028598407) (lf 11879686315) (lf 136353804779672) (lf 3539287)) (node (lf 14161436819) (lf 1482805) (lf 127558852821190) (lf 85771570872336)) (node (lf 102814874558603) (lf 175930450870304) (lf 1990771) (lf 126454441230366)) (node (lf 368681) (lf 5436432455) (lf 3473695) (lf 14362001475))) (node (node (lf 13624500363) (lf 1360113478899417126) (lf 1794205) (lf 3359079)) (node (lf 47832446984211) (lf 12416639155) (lf 136904835915977) (lf 133050571571216)) (node (lf 18144022454295) (lf 6912811079) (lf 13724918087123332661300) (lf 15033720928)) (node (lf 56628003266567) (lf 6510223377) (lf 3309867) (lf 133055269191766))) (node (node (lf 25840603750407) (lf 7583703081) (lf 1843297) (lf 3178861)) (node (lf 118209782145171) (lf 1414163272303001642) (lf 129207851638955) (lf 128653061865496)) (node (lf 2214846493) (lf 14027399367) (lf 16376496316) (lf 119858445107246)) (node (lf 12416589993) (lf 63227757748243) (lf 3506487) (lf 15435874405)))) (node (node (node (lf 4764852231) (lf 129204361715851) (lf 15101255881) (lf 3162439)) (node (lf 1812127763) (lf 63225878437907) (lf 1876195) (lf 3506553)) (node (lf 50029859659787) (lf 12684992669) (lf 1974385) (lf 136349911810076)) (node (lf 88521357598865) (lf 7315497035) (lf 3514795) (lf 136351656640566))) (node (node (lf 900812294115631238) (lf 12685025453) (lf 1558297154224275530) (lf 3473755)) (node (lf 86321931657363) (lf 12416622771) (lf 127008761233574) (lf 95667175669776)) (node (lf 120409073868947) (lf 614467) (lf 1666395641519816754) (lf 136350046027806)) (node (lf 1482921) (lf 6375956495) (lf 3244321) (lf 15435874371))) (node (node (lf 95117487743115) (lf 11879702699) (lf 1679517) (lf 3506535)) (node (lf 47832446984199) (lf 101717107875993) (lf 132506789159081) (lf 10200834072)) (node (lf 10551960966121102983190) (lf 6912794631) (lf 16712114357) (lf 15704342563)) (node (lf 127005338443943) (lf 132505178579089) (lf 3440943) (lf 15369715802))) (node (node (lf 87420906365067) (lf 132503030849705) (lf 12987084341976450596896) (lf 3285391)) (node (lf 7896026202252887867526) (lf 12685107379) (lf 1062978719843958954) (lf 86871887822876)) (node (lf 53328528793625) (lf 1712329) (lf 8658034785) (lf 126455514972206)) (node (lf 15637881001) (lf 133605361377491) (lf 3440955) (lf 16107044965)))) (node (node (node (lf 9597689991) (lf 1417261) (lf 14430052505) (lf 3162451)) (node (lf 5570256915) (lf 133602945179827) (lf 1892455) (lf 3359103)) (node (lf 85231410240267290920763402) (lf 1532063) (lf 13577380161132188991536) (lf 100066161770526)) (node (lf 319523) (lf 1679563) (lf 3277079) (lf 123157785346106))) (node (node (lf 2885804043) (lf 15906349229) (lf 14698569931) (lf 3375457)) (node (lf 17044108140563) (lf 16443187381) (lf 62129454243881) (lf 117657408552976)) (node (lf 1286173) (lf 827477) (lf 134156727894194) (lf 12215148598)) (node (lf 1876149) (lf 1504253957957533710) (lf 3260709) (lf 16643981379))) (node (node (lf 1171471) (lf 1450033) (lf 794719) (lf 3309929)) (node (lf 100615582834835) (lf 833265998702641304) (lf 1925227) (lf 102264782405656)) (node (lf 10805829787) (lf 118210990497927) (lf 1693423836756607080) (lf 16241279011)) (node (lf 127005875298439) (lf 132506252353681) (lf 3211569) (lf 136354072559706))) (node (node (lf 44533509398537) (lf 797232803100295312) (lf 106993846205060452603936802) (lf 3482023)) (node (lf 6789122479188201341064) (lf 846779546229620890) (lf 62129722712109) (lf 100066027552796)) (node (lf 2214830105) (lf 15638012041) (lf 1056865) (lf 136351119769646)) (node (lf 58827026571307) (lf 119861130453138) (lf 3277117) (lf 16643981413))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x204e13882670d6d 0x20561e6845f0771 0x205e19a833b0949 0x20660cf81a5094d) (w 0x193a40dc3770691 0x1a842d4464f8d42 0x55c40ec6030b53 0x208634a85d6903f)) (q (w 0x208e3f284bb0fd9 0x55a412c6a10c05 0x166430548278232 0x1822414c3330c17) (w 0x20ae2d883330b2e 0x1814349c6950d25 0x20be199855f105b 0x12ba418c1190f3d))) (q (q (w 0x107c1a44833890a 0x20de35085d2906b 0x11da320c6950c81 0x157241cc17d08c2) (w 0x16a431f483b8976 0x166c34f8572907b 0x2106350869e907f 0x11dc421c5730c7e)) (q (w 0x211e3278690908b 0x19522f9c6a10be5 0x212e25588498b2a 0x15cc420c8410d21) (w 0x174e41285d2909b 0x19e2427c1ed09b9 0x16642d948518d42 0x21560e6824e90a7)))) (q (q (q (w 0x15ca42bc2670665 0x166435548598d52 0x16ba2d9c5b30ae6 0x1c4a42dc5d90cfe) (w 0xc1c383485d860e 0x4640ac485f865e 0x218e102825090c3 0x21960be81790d85)) (q (w 0x219e0d582a7001d 0xa6c2dc86990bc1 0xe9c29345e18366 0xadc15448698a56) (w 0x8c411a856e90d7 0x21be2f9860290db 0x14922ebc5d704a5 0x140c27a48718a06))) (q (q (w 0x21d62a8854090e7 0x182443bc6450c85 0x186e33f861a90f3 0x187243dc57f0e51) (w 0x176e2ed861d8c8a 0x17aa43ec57f0e11 0x20f423a45938b26 0x21fe2318726907b)) (q (w 0x18fc318c6a10c61 0x220e2cb85fa9103 0x18e22fac69d0be9 0x15fc3cf48839106) (w 0x221e2bf87d2910b 0x3a3a5c74b001d 0x1d0c007474f8e9e 0x1a9635285728e87))))) (q (q (q (q (w 0xcc2444c4510691 0x16542ec488b90f2 0x223e3038253111b 0x126c24e83190add) (w 0x1f0a448c1bd037e 0x1c92449c45f08d2 0x179a44ac46d08d2 0x165c2f745e78d42)) (q (w 0x18a22f7c5b10596 0x1a8431248978d2a 0x226e2c985ac9133 0x1a9a39fc73f001d) (w 0x17662b985d90cfe 0x16642ee489d84a6 0x227e22583488bbb 0x16c244cc8990c7d))) (q (q (w 0x162c2f145978b2e 0x70214ec5bf053a 0xd022c5c7c70e8e 0x12742b745b18c1e) (w 0x16442e147478936 0x127429f45918366 0x20dc31f45c3892e 0x17d42f448a184a6)) (q (w 0x22962a8853e9147 0xcc2453c48509e5 0x1a8430c48a9911e 0x22b61ec88889157) (w 0x189c457c69d0c65 0x22ce2bc87369163 0x16ba45ac5790fa1 0x15ec3f648b78c36)))) (q (q (q (w 0x143429448b98aea 0x15fc2bc87ec9177 0x17ae41085ea917b 0x1c92410c4cb1111) (w 0x119c3e0487f90fe 0x12d243fc87f08d6 0x209434f41db83b6 0x1c3a45fc5730662)) (q (w 0x1eaa460c7a5060e 0x56a461c715060e 0x1cec007482b9056 0x231e23e8730918b) (w 0x11f43f348c98e6a 0x125c24e853c9197 0x7ac0f6852a919b 0x1cbc082870e919f))) (q (q (w 0x191435448d18f4a 0x234e2d9815a8d53 0x22e43f48577101d 0x126424e85669173) (w 0xddc1bd852a91ab 0x23662ca867c91af 0x236e118823f09e9 0xb8246ec6a10cc5)) (q (w 0xcca170c2e3036e 0x223c19942e384ca 0x1ca246fc57104ca 0x1a5434348e188da) (w 0x238e23287d28d0f 0x198a341c6a10d05 0x237a331c32f104a 0x1a442b14825839a)))))) (q (q (q (q (q (w 0x21bc178459b8b36 0x239e2f5825491cb 0x16e4474c6990b01 0x81c475c1b30002) (w 0x117c3f348ed83fe 0x1a1634e868491df 0x14a2470c45f11c1 0x81412a48f184be)) (q (w 0xde1be803691e7 0x16062c185810001 0x17522c1c1330e9d 0x8143bf45d58d3a) (w 0x117c3f548f58f5a 0x23e622f878891ef 0x17f2471c45f11c5 0x73425545998b32))) (q (q (w 0x6b424b84888bfb 0x23ee2ca85ec8913 0x23f6025804d09f1 0x149c294837907c1) (w 0x240625d856291ff 0x1862481c50309e5 0x1654303485190a2 0x228c16345958cfa)) (q (w 0x2416149853a8cfb 0x19a2451c8a305dd 0x23ec32a49078cfe 0x23ee25582c70cab) (w 0x1992484c29305e1 0x24362f4890b8d3a 0xbba487c45f0e9d 0x132c29249118b32)))) (q (q (q (w 0x17562ea86649227 0xb1a332c45f0fc9 0x1a6430f4915839a 0x994366461f8c1e) (w 0x91413389178ef6 0x204e40989169233 0x194a48bc3f70885 0x11141a446538d2a)) (q (w 0xa401684149237 0x206e1d2881a923b 0x136a1b3c37106cd 0x136e292852903e6) (w 0x93a48fc4170691 0x108c1a445eb8bd6 0x248e1b883489243 0xa0e14281b50505))) (q (q (w 0xa1625486550595 0x3a32ac90709d1 0x11943eb46d98db2 0x4474860e924b) (w 0xa44475460f8682 0x11ec29f48e98512 0x24a612f852c924f 0x99c0e685eb0599)) (q (w 0x17ae3b887e90f12 0x1dc2243c497090d 0xdc41b2492b88be 0x222e4458472925b) (w 0x1052340c6450d01 0xa740d9492f86e2 0x24c61cf8442853b 0x203a499c69d0b55))))) (q (q (q (q (w 0x15fc2bc87e90832 0x15cc4208560926b 0x210e42184729083 0x10dc49bc8af0d45) (w 0xe1c30749398ae6 0xdbc25a493b8706 0x15142ae493d86f2 0xdd401c493f8972)) (q (w 0x132429543758042 0x103444c84769283 0x209c49986329133 0x183a319c1190876) (w 0x15ca307c3ed07ca 0x10941a446a78d4e 0x250e25c852a9267 0x2516199856304be))) (q (q (w 0x251e1c281070875 0x10dc334867f0c6d 0xe231bc38509d6 0x7e049808f003e) (w 0x19a621c888108e5 0x190a440c50909e1 0xf3429046818d02 0x252e1e684749293)) (q (w 0x25362a282870a81 0x1dea4a7c89b0591 0x190423949518a06 0xf3428e46298c52) (w 0x254e1e484768c83 0x255632584830949 0x1aa62b986a90c59 0x16cc4134957881a)))) (q (q (q (w 0x1a8e351857292b3 0x18b230ac6150681 0x3544ab462d8c8a 0x256e2cc86aa92af) (w 0x1c724aec57305ea 0x18342f8495f863e 0x15cc16486ab0be3 0x210a4b0c0c90c1b)) (q (w 0x18fc2384963831a 0x15cc34f86a112cb 0x15cc2cd869e92cf 0x20ea34fc4bb0b37) (w 0x14241a4484d909a 0x10224b5c77512d3 0x3540ab496d86a6 0x25c625d84a492df))) (q (q (w 0x25ce26881d90961 0x259a308c6110681 0xb41b24967879a 0x12da4bac4af0962) (w 0x210a427c4af109e 0x1b6c22b86fd0302 0x1dd41a4845b0842 0x25dc44f876e92ef)) (q (w 0x10643b849778eea 0x22243b8497792ee 0x25524bcc7750af6 0x183c2c684bd0c7a) (w 0xe1c1f680130002 0x20541df8409081a 0x1a8432b86190c4a 0x11c4321863f0c8a))))))) (q (q (q (q (q (q (w 0x1dc41e6835308ba 0x1dac44f84510ede 0x137c29787730e72 0x1dd41a483930eee) (w 0x1dec4bc89770eda 0x186608c843a897b 0x2592309c6130681 0x116c1e6883f0aea)) (q (w 0x12f43bf85750ee2 0x1dbc3ba88890ef6 0x70225ec775113e 0xae446d852509aa) (w 0x15042b7839f074a 0xe9426d46258aa2 0xd244b5873b0c4a 0xd0225ec4bd0eea))) (q (q (w 0x191431c43418c3e 0x4e609c84428c3f 0x15ca312c95f0ed1 0x354164463992b6) (w 0x41c08786248c87 0x18e631c82f08c4b 0x13cc278804f071d 0x15cc49b84388c8b)) (q (w 0x1dd41cf83488d43 0x25ac25e848509e2 0x1cee2648524897b 0x56249bc06511a5) (w 0x6b4243495580ca 0x7860d381e0890f 0x122a2acc49d0ab1 0x6a410c448b835a)))) (q (q (q (w 0x86e0d4821a8433 0xaaa156c1ab0559 0x6ac15442ab8356 0x8760d4821c8553) (w 0x136228ac49b0a29 0x126426e44d98932 0x21ae0d5886a89bb 0x83249ac57d1269)) (q (w 0x1244262420d8342 0x153624a854c898b 0xd6a41cc57f1071 0x684107435b866a) (w 0x131e24884c6841f 0xa6a2a7c4950a9d 0x68c14c429b8346 0x140624985008533))) (q (q (w 0xfd21f9c33907e5 0x68410543f58672 0x7560cf81d48417 0x12020e9c19f03a5) (w 0x69423f4481834a 0x120e0d2848288ff 0x1782413c467104d 0x68447645e18346)) (q (w 0x226622e889891db 0x222a49dc3371275 0xce4307488b8afe 0x19a622d86688c1f) (w 0x22c6c58d0001 0x1614000458f8b1e 0x161e2c380008b0b 0x6ca000c5890001))))) (q (q (q (q (w 0x16ec0d945898b72 0x16ee2de81b28b73 0x6ca2dec5bf0365 0x174411641b38b82) (w 0x15ce3558572845b 0x168a2d3c69d0b4d 0x19fc11645a38d2a 0x16fe34c8648845b)) (q (w 0x16722e0c6990c2d 0x1a642e2459d8d32 0x172e34c85ca8b8b 0x16e22c2c69b0b09) (w 0x1a3c34445b98d36 0x161e34785868ba3 0x18422ddc68f0b75 0x19dc00046118d1e))) (q (q (w 0x16f633b85bc8003 0x188a2d0c63d0b41 0x18f42c646178c7a 0x184e31e86128b1b) (w 0x3a2c7c6010b1d 0x6b400741a7834e 0x6760ce800e835b 0x3a0d4c1a9001d)) (q (w 0x1c6c00741ab8356 0x188e3aa800e8c03 0x3a31ec761001d 0x1bec00746498eba) (w 0x19fe3b2800e8cef 0x3a344c759001d 0x1c0e0400f8d6a 0x2e00581c0800f)))) (q (q (q (w 0x1202006c00d0381 0xcec23f41c18676 0x120619d848288ff 0x11fa0e0c48f0381) (w 0x123c240447f891e 0x120e24b848a8903 0x18ca245c46b12dd 0x11ac4ab463388ce)) (q (w 0x1a563ba88888d1f 0x1a8234cc8af0d45 0x77c154469b8c4a 0x1aae2bc877e8d3b) (w 0x6aa35ac5f505e1 0x10f237dc00b000e 0xc1c197471b870a 0x1d661c289388eab))) (q (q (w 0x1d761ff80af0a7d 0x1d9a3b0c83f0c05 0x314064871d0646 0x1b6c42c862d0816) (w 0xc1c08282f08ecb 0x1ad635a85aa9273 0x5624abc50d09b5 0x256e1e088b7916e)) (q (w 0x216430f86250875 0xffa312c779070a 0x11ec2a1495f8152 0x25ae2c7864c92cb) (w 0x55a4b7c7610665 0x20b42b145b38b66 0x149412f84b90666 0x1c46249778a52)))))) (q (q (q (q (q (w 0x1502462c00b001a 0xcca4bcc28707c6 0xf44290497b8c06 0x22de45b83bc8a43) (w 0x22da4bec5451081 0x259245bc06507a2 0x249a4b2c28707c6 0x14342924927850e)) (q (w 0x1a6a4c0c4c912ff 0xfc449d469b87d6 0x26161a583b89307 0x24ea4c3c761065d) (w 0x197a4c4c355069a 0x1974262465f8c26 0x25ac23f44c58b72 0x1394483862a8cbb))) (q (q (w 0xe141a9847d0812 0x1654291496b87d6 0x1a1c31a45958666 0x262e01384148c6b) (w 0x15744c6c4b90a49 0x26461cf84f0931f 0x89627282250a01 0x1dd4462499389d6)) (q (w 0x26560c3888a918b 0xc0429486fd04be 0x14342b783a508ae 0xd061a083f4932f) (w 0x102421b83af08e1 0x216444b88af10ee 0x21021fac6a50d46 0x184433889930a62)))) (q (q (q (w 0x242c1c2875907ce 0xa4c3b345318d46 0xfd23b4c3230ed2 0x115c1a4499387d6) (w 0x13c41c084369333 0x266e25e848507c6 0x15ba4cec5910ce9 0x61c2a286fd062a)) (q (w 0x9ec25c88c50aba 0x1adc294852504fa 0x1a4c23883c3079e 0x2164352884310ee) (w 0x267e0c684728d6f 0x266e3ba899b09b5 0x11c41e483c50a61 0x26860c6832e8a63))) (q (q (w 0x268e1ae84cb095d 0x1de235bc5030d6d 0x216443b86b70a62 0x1dec3bf876b0ee6) (w 0xd0c322453192ce 0xdcc1b785248d6f 0x14a41bc8526934b 0x26a62868348934f)) (q (w 0x107c36d49ab8eea 0x26ae42189ab031a 0x21dc23883c31335 0x26ac3518859115e) (w 0x259c3bd85310efa 0xf0c1bd85249337 0x266c42c887708e2 0x266e4b3877b1356))))) (q (q (q (q (w 0xf141a08403131d 0x11c404f83c30792 0x1a4c45788770876 0x1d6435286a310b2) (w 0x26ac4cd8779070a 0x1dfc3b58773080a 0x263e4b3877b0a62 0x160421d803d0781)) (q (w 0x103425580191276 0x184c2d8864b0902 0x187443b8471078a 0x216444b8653115e) (w 0xf941f686a50d46 0x25424cdc35307ea 0x4c1e0495192ce 0x183c1aac355081a))) (q (q (w 0x11c402183c9078a 0x187443b843b09d2 0x216444b88af1216 0x1de41c286a50d46) (w 0x1ce43b984fb12a2 0x25464c7876d07ea 0x19144cd84850eed 0x137c25e834306d2)) (q (w 0x10cc39c876b0ee6 0x12f61fa83e30efa 0xf0427583530381 0xd542c0803d0086) (w 0xf1430985b10c96 0x21dc21d84710792 0x225c457890b0c3a 0xe1435286a310b2)))) (q (q (q (w 0xf944a884bd0ef2 0x263c3b683f507da 0x14c439c876b0ee6 0xfd624284f086ab) (w 0x12d225ec3c31251 0x155429f453186ba 0x12e42b14739853e 0x15cc30589448ee7)) (q (w 0x24a61e186a50d26 0xfca4a8c47b095d 0x28629b85350142 0x13c24c7c64b08fd) (w 0x22a4cdc5050716 0x61c37e43a38746 0x1dbc4d5c843089e 0x15a4292435586aa))) (q (q (w 0x24bc16884b4935b 0xef2168c35d0996 0xdcc25849af8702 0x263425249b1896e) (w 0x26561838994931b 0x12141fa839f0c89 0x26d641e81569367 0xddc4dbc37b10e1)) (q (w 0x26ee14382c89373 0x26f62aa82a10a7d 0xffa4dfc3711065 0x1db24e0c38f0012) (w 0x1bf43b7869b082e 0x1dd44448455088e 0x1a6e3be83550ee2 0x115437e89b90c49)))))))) (q (q (q (q (q (q (q (w 0x1dc434a84470ede 0x24043bb49c386aa 0x1a4c34d877f1066 0xdec312877b0d4a) (w 0x1dbc22a86fd06e2 0xd543b88695088e 0x97c46b43559386 0x1a6e1e688448c4b)) (q (w 0x83237ec44d0691 0x782480c5bb0b9a 0xc7c3b4402d805a 0x12c401684ae8ed3) (w 0x1dbc4d58770805b 0x14141eb85249357 0xfbc066840e9387 0x271e2698348938b))) (q (q (w 0x25d24e4c41d0691 0xd224e5c4af06e2 0x273e36d89cd8852 0xf3442c88771071) (w 0x155c16a85669073 0x22061c5888093a3 0x172e2c485cb0415 0x274e35286870a69)) (q (w 0x1dbc4d584451241 0x9fa222c3550eea 0xf0c4c249ab845e 0x26163bd8525095e) (w 0x1dea4c1c3e71305 0x27561aa84c912ce 0x1dec4ebc81b10e1 0x20e64ea87751072)))) (q (q (q (w 0xf0c1e688710ef5 0x1b6c0c6884493b3 0x27664ec83550842 0x11144ec89930ed9) (w 0x26124c9c9d50efa 0xd2c46288150a26 0x27244e884af12e6 0x18744ea83550eea)) (q (w 0x27544e5451390b2 0x14aa462c9930906 0x20541dc877b0786 0x12c4016834b03d6) (w 0x18744628513095e 0x27544c9848310b2 0x14ec34286a28a27 0x1db44e583eb08f6))) (q (q (w 0x20e438e876913b2 0x111428983850ef2 0x144e3b889d50efa 0x1dc4210899f0db5) (w 0x25b23b4c83f0c7e 0x1da43b6477987d6 0x1ddc42c862d0ef2 0xd543be84450a26)) (q (w 0xfac21387648a27 0xd5428984190eda 0x1de2222c4450efa 0xf0c29445138d52) (w 0x1d9613d852c8d53 0xd223b4c0c302ad 0x265c3bd4777874a 0xd542a8877112ce))))) (q (q (q (q (w 0x112c4e44445888a 0x210c0c689ce8ef7 0xd543b88775088a 0x1dd602c8088888b) (w 0x14f241cc50f0add 0x25c2c6475d8eba 0x1a562118694918b 0x13621aac355088a)) (q (w 0x8d410c444583e6 0x9cc2dc85de89b3 0x177e4dc842a84e7 0x261626081c9094d) (w 0x12d24c9c0d502b5 0x26e41a449978972 0x273e4148646933f 0x10aa4eac1ef0a55))) (q (q (w 0x354413442b8686 0x276e2a2854093b3 0x213a4eec36d0949 0x782427c4af06f6) (w 0x146c19949df83d6 0x1a4c30184770ac6 0x2164352883f10ee 0x278634085228a37)) (q (w 0x59a4f1c3eb0815 0x220c17949e5824a 0x27a6061863293cf 0x22224f5c57f0ee1) (w 0x1a544f549ed8846 0x27ae2aa856e8d2b 0xd561aa86950d55 0xb2a34ac59905e5)))) (q (q (q (w 0x25fc1a446ab8be2 0x27be11d856e92ff 0x10e24f8c3cd0a45 0x49439f49f3821e) (w 0x27de1c2843a93eb 0x16224fac12713e9 0x16324fcc26104c6 0xd224fdc113022e)) (q (w 0xe6c28049fd88a6 0x27fe181832e8737 0x6ca500c3d71175 0x1cfa501c26104c6) (w 0x28163c6800d0016 0x96e012825b13bd 0xf824efc0071409 0x13ec3544a0584f2))) (q (q (w 0x281e1c284ea8d53 0x282627983a1071d 0x21624efc78d13bd 0x7c41ba4a0b8afe) (w 0x12a21bac08b011e 0x7a423c563108e 0x7e04981f906fe 0x14a20fcc37b0691)) (q (w 0x119c0ac4a0d846e 0x21244c64a0f820e 0x28462ee8250931b 0x284e47187e3113d) (w 0x6aa50ac0f10e9d 0xaec15441ab814e 0x105250bc5430a7a 0xfdc2a1436786ce)))))) (q (q (q (q (q (w 0xa1c14987eb1433 0x14f415d85429437 0x88c47542bb87ee 0xaec1548542943b) (w 0xc9447042bb87ee 0x4d4099890e943f 0x782510c8e311c2 0x288e25784b703da)) (q (w 0xcc2512c18d0dc9 0x160a513c3070306 0x11ec2754583826a 0x28ae497889e9453) (w 0x1e403b874f07f2 0x23840b288930fc6 0xf8c23d890482cb 0x245c22184f911ee))) (q (q (w 0x7e425a4a2d9126 0x1241c5807b004e 0x7ec10287e7145a 0x1f9441b868304a2) (w 0xccc41281c30c06 0x1f8c2b8818911be 0xc7c3cf832311f2 0x1b0c13288e100be)) (q (w 0x12650f877102ca 0x1f8c41a83431425 0x238c02486e71126 0x28b410288ee8093) (w 0x7ec28185ea80f7 0x1f9c1c684f1145a 0x11ec511866508fa 0xb242f486850a76)))) (q (q (q (w 0xfdc20988f70526 0xc7c3cf8a1f07c6 0x3c4076890f017a 0x238419188f91126) (w 0x1f941ae8a2282cb 0x241c275847d1426 0x120c14982c90bda 0xc8c47c889311ee)) (q (w 0x287c3b888ef040a 0x104e470831f0f3e 0x280c0d983050659 0x72c14882890b1a) (w 0x17c416582c9038a 0x11ec275866d0c16 0x23bc10284130576 0x5942218381071a))) (q (q (w 0x3c4076890f0076 0x15c40248167017a 0x1d343f087b311c6 0x23e44498a1f0ee2) (w 0x238418f879f0646 0x280c101858c8093 0x182c2cc832d05e6 0x23ec32c82910512)) (q (w 0x5960e685710956 0x11ec50d867d05e1 0xd8c33281cd02ca 0x1f843d984150696) (w 0x224c50f87710e9a 0x12da0b2c01111f2 0x70c0e687e506c6 0x1a1c29d847b058e))))) (q (q (q (q (w 0xa4c17885f70b26 0x5941f183f711ee 0x28840b18709060e 0x1e7c02481010252) (w 0x2384191831f11f2 0x224c50f877111c6 0x13e426c84f08093 0x12622f804882c7)) (q (w 0x1b620b2c37b0969 0x23aa209c6e301da 0x116226cc1cf038e 0x17de2b785eb8756) (w 0x93a29cc6850a71 0xa4c16346598bba 0x1dc62e9824e8cfb 0x209619d848f11d5))) (q (q (w 0xb1a46fc45f0fc5 0x238a477c6030bce 0x1ea47dc8df113e 0x20dc341824f03f6) (w 0x57c50f892b11c6 0x238419188f90092 0x11ec258866480f7 0x199629d81c3039a)) (q (w 0xccc301868300f6 0x23ec1bd852b04be 0x117c3f4879f0526 0x110c47b83e31036) (w 0x238c0b48571122e 0xc7c46f8a1f1256 0xc8c47c804902be 0x1994163407b91c2)))) (q (q (q (w 0xccc30185e70d06 0x24ac02481690ae2 0xc7c3cf8293143e 0x57e470832311f2) (w 0x238c46f843f1455 0x199612382ee8ae3 0x227a03dc57100f5 0x99c22f815f06f6)) (q (w 0xf8c1fb88f700f6 0x287c49588e31456 0x584024407b91be 0x12da024c8e100f6) (w 0x227a03dc025004e 0xd220afc41506ba 0x2407b416191ae 0x12444940f78006))) (q (q (w 0x15c60e687e48093 0x250a449c4c90961 0x2cc0a048df8786 0x134c29240b38216) (w 0x10fc4e4875c8217 0xbf427984f90936 0x10fe2a8853d0a7e 0x21ac0df81f90acd)) (q (w 0x14f4057843f0552 0xaa20fcc5510a7e 0xe7c15c84f705f6 0x2bc0fc85090ade) (w 0x7e62a8853f0a7a 0xbee27983a109f1 0xe8603380750d61 0x234a21fc3d10a45))))))) (q (q (q (q (q (q (w 0x15c43c444f780ea 0x23861e886c28ae3 0x1c4a471c91506a9 0x23de3d48733020a) (w 0x20aa47cc1050e11 0x141c27948fb8186 0x24561e683bc921f 0x15ca320c57b0c81)) (q (w 0x16342e749119222 0x1c3a149178416 0x24ae00687a30016 0x10024a1c3530e5d) (w 0x2c3004a138882 0x1cb4006872d000e 0x287e4d883649437 0x12da510c485096d))) (q (q (w 0x24c41c84a2d8696 0x142c27943918886 0x22b429549318422 0x28c645583bc945f) (w 0xee2519c5030a4d 0xfec1b34a35870a 0x28e62a8856e946f 0x1e3a314c62913c5)) (q (w 0xe0c3074a3b88fa 0xeac28a4383870e 0x23bc19645158ade 0xe1427a873091df) (w 0x19c12883bd03f6 0xf6c1a44a3d8e3a 0x84448743d587aa 0x28fe25d851e87b7)))) (q (q (q (w 0x12c4257836f119d 0x9f450d4a4189ae 0x17042c44a4384f6 0x291e2648526948b) (w 0x28f2524c50f1419 0x18fc2ee88ab135e 0x63c2bf84750c8e 0x97c13a871d0742)) (q (w 0xf6439480490786 0x143c4d383dd0d62 0x6142bf8844935f 0x26bc393844f0dee) (w 0xf6439480490786 0x1cb43bb83dd0d62 0x155c187856e935f 0x292e343853a947b))) (q (q (w 0x4fc237843308b1 0x29344448728949b 0x227c4cc87270dee 0xeac396852b09a6) (w 0x1cb440d4a4d947a 0x258e2bf8962949f 0x15fc0c689cf08e5 0x1244e686d5139f)) (q (w 0x1ca2528c72d08de 0x293412f8a5113da 0x1cb451e83ab149e 0x293e0f7852c949b) (w 0x1cb440d84d513a9 0x27544d6856693ab 0x286c26a872d1036 0x140c2b749d5949a))))) (q (q (q (q (w 0x294e3968888949b 0xd2428688f11329 0x1ca44cc881b0dee 0x1cb42698a530092) (w 0x2942478c9d50e42 0x2484394852b04be 0x1494396881b0a1a 0x23c6478872d1036)) (q (w 0x275635188af13ed 0xd22528c3850e4d 0x6c414d4a5587ba 0x16342e485e503aa) (w 0xbbc1798015013a 0x20dc2f9824f04a2 0x6c6102832d0c06 0x17cc128803d05e5))) (q (q (w 0x6c4301829b906e 0xa6a0d8c205065a 0x814273429b840a 0x26fe1bd89be8bcb) (w 0x220439384651081 0x14f42a287370aea 0x13442584a57890a 0x10cc52b838e94b3)) (q (w 0x295c0af872694af 0x26c426683650e66 0x286c10c81d70962 0x295e02784850e5a) (w 0xdcc1b2815f1365 0x295c0da8211005a 0x2bc15182a5014e 0x13b4242872d000a)))) (q (q (q (w 0xdce27689b282bf 0xd841b9838b0691 0x13c396815f0c02 0x141ff415f85fa) (w 0xfec30042fd86ca 0xe2c17e437386c6 0xff430042fd8692 0xbf41a183610c8a)) (q (w 0x13c0af854306e6 0x57e242872d09da 0x27041fe838d0c01 0xdce2ed825285fb) (w 0xd8417e85690a79 0x57c17d84f306ba 0x57c17d8349090a 0x25a20afc4850e5a))) (q (q (w 0xdc40af83f50e5a 0x14fc14f81f882bf 0x142c43688a685fb 0x14fc14f89731436) (w 0xa7e242855103f2 0x1ce450d415f82be 0xc10b82151446 0x20cc24284b703da)) (q (w 0x77410c421582be 0x14fc05782a10c02 0x286c0eec5550a7a 0x121425b81ed046a) (w 0x85e10a815f1066 0x121425b81bb03b9 0x18020eec21502be 0xa9451143618d3a)))))) (q (q (q (q (q (w 0xd8625b8361000a 0x154410b86b709b9 0xd842a183fd0a7e 0x286c10982150422) (w 0x121425b81ed03ba 0x14a2276c15f1066 0x19e421f450b935e 0x1ac4134824f106e)) (q (w 0xdfc300807b011a 0x1374276857506f2 0x154439b850b0e66 0x84c38e83610a7e) (w 0x286c11782330422 0x7ec10a821703ba 0x12dc0f681c30972 0x1ee0af8833090a))) (q (q (w 0x1cb414f8503109d 0x121403d84f302be 0x136026813c80f7 0x1a9a046c57f12dd) (w 0x27ca09ec47d1096 0x1cd20afc3e30c3e 0x5ac3b441dd80f6 0x1ac40c7872883db)) (q (w 0xf343c9421190ca 0x20fc33c89f0842b 0x8ce03a815a842f 0x1cfa134c4171235) (w 0x257a14fc0dd01c6 0x2b450943618822 0x396072829e86f3 0x1bea14fc4670c31)))) (q (q (q (w 0x118c4f1437f801a 0x10fe23289468823 0x218226ec46d12a9 0x11943bc446788ce) (w 0x142e23589c489db 0x282a235c46b1325 0x694412461988c2 0x1ade2bd894a8d3b)) (q (w 0xd0237dc57f1341 0x119428943418672 0x1c760d089168a27 0x18da3b4c5751099) (w 0x15ec4b3463788ca 0x209623688b68ef3 0x25da26cc19f09b1 0x15e44a248338af2))) (q (q (w 0x213622f89149097 0x265235bc45f0d6d 0x15f442b484f88b6 0x1de622f877890c3) (w 0x25aa3acc4650eb1 0x19c1df486588d2 0x117622e8353079e 0x262a436c7a31255)) (q (w 0x11f425340238046 0x245643b8472916f 0xe3a48bc64d0901 0x126c322492b873a) (w 0x126424d8526928b 0x13c40278218928f 0x3433f494b89e6 0x19fe40080070016))))) (q (q (q (q (w 0x14d225bca1f096d 0x156441c453587d6 0x2c00681ac92ab 0x69a4afc497000e) (w 0x16f42ff4967801a 0x4e61c681388b7b 0x10521c6c5590add 0xd4c25545ff9246)) (q (w 0x1cd403d873092d3 0x25ae14982c880f7 0x25de16a82d912bd 0x262e20280f10825) (w 0x1b62447c88f0659 0x1c375800b001a 0x174c19649938dd6 0x1c0d445d384a2))) (q (q (w 0x41438349a1801a 0x27160ac84671383 0x175612785d50bc9 0x159a4f1c4c90059) (w 0x11f43ec49f18aa2 0x284e1c287d29417 0xb1a4e0c1191381 0x11f40e685e5121a)) (q (w 0x100c32f490d8526 0xdac0f484c7072e 0x12ac275853b0a6e 0x814486824f094e) (w 0x241c424888d08fa 0xb1c2f486850bda 0x1b8a2f4c1cd0526 0xa122f6c0d50186)))) (q (q (q (w 0x15dc4224285839a 0x1e7c2bb88428cbf 0x1c3a7490d8092 0x1ab250fc00b001a) (w 0x1bda0c2c1850302 0x28d252bc10f0232 0x119438d4a3588ca 0x296e08387008e37)) (q (w 0x1b7c39080c50f35 0x1b74062878494bb 0x216c2334a5f8bda 0x2c007485b84a2) (w 0x287e3f18a1e801f 0x2c00680070c45 0x19642b94a618fe2 0x1e5c0e688068cb3))) (q (q (w 0x29961fb8a2a94c7 0xb2a4adc46d12b5 0xfc50e4a6781aa 0x7b250ec253049e) (w 0x1dc419641ed820a 0x129c2a289268ee3 0x164c329855f058e 0x1d439449278d26)) (q (w 0x29ae133833094d3 0xb32536c175065d 0x29c604b8a6f8522 0xbbc17880430419) (w 0x1f042278704841b 0x1e440e6880294e7 0xa0253ac25310c6 0x15e4407428183de))))))))) (q (q (q (q (q (q (q (q (w 0x5d43974a778afa 0xd4c1df4a798dda 0x29f64f3843a94f7 0xcb253fc60b0df5) (w 0xdbc4ba482d905a 0x540ea4a81895e 0x74a0eac24f04a2 0x17140ea4a838032)) (q (w 0x241c27341d58b12 0x2a1e0f5802c950b 0x159a544c1150b01 0x11844c34a8b8992) (w 0xf0c4224a8d82fa 0x75e0eb8a58951f 0x20fa34ac6950ae5 0xf7c2954a59912a))) (q (q (w 0x24ce22989329523 0x5f40b787c30e0a 0x2a4e0ba86e30f8e 0x10fa54ac3ff0a85) (w 0x1f4254bc8590c3e 0x2a663e180490cbe 0x97254dc0d10b01 0x1334519425d83f6)) (q (w 0x143c4d38998953b 0x1f0c12f808c953f 0x236227845510fe 0x28e42b7897d0fa1) (w 0x1244c3497d8afa 0x227a550c7c30afe 0x207437d4aa3934e 0xc1c02487c303da)))) (q (q (q (w 0x2a9e02f825c954b 0x180a554c0350121 0x19a252cc32f14b2 0x1f0c08c83e30afe) (w 0x15ac22a87c10a82 0x1a82334c725089e 0x1f32555c54107c6 0x2aac2b489a712fa)) (q (w 0x21fc3e181190afe 0x113c4cc84550f82 0x1e6c3e3808d0cd2 0x18fc239408d8e4a) (w 0x209c2bf86698b52 0xc1c550497d8f86 0x2962550c79b0e0a 0x2343cd8705060e))) (q (q (w 0x2a8421387d10af2 0x24543044a59811a 0x2222555c32f1543 0x2d41a04aad884a) (w 0x50405989f30732 0x16ac2d388af0286 0x1f0443f88270c66 0x2a94444844706d2)) (q (w 0x41452c86e314be 0x14bc0468705060e 0x1e143cd87c70f8a 0x100c2a7408d8e4a) (w 0x2d62e285888167 0x1f3a0a0c64d08fd 0x1e6c1438293011a 0x1ad40f6408d8f0a))))) (q (q (q (q (w 0x24542fd4143820a 0x1f0c08c857f05e2 0x225422784550f82 0x41447241ed8e4a) (w 0xcae12f832a8683 0x1f3444484d3145d 0x15e42be87c30fa2 0xd04195832f0afe)) (q (w 0x1c943e381ed0e0a 0xbd4441829e83db 0x3442c0803f0082 0x4640ab81590196) (w 0x6641ee8aa885eb 0x9b413786bf0f9a 0x56417a805f0b12 0x4643a287c50f5e))) (q (q (w 0x2a84199866904be 0x11543e087c30afe 0xc0c382844f1332 0x1f1c0f68305060e) (w 0x7b644a87250f0a 0x113c22a897d0f81 0x1c14183814284db 0x7b43718a5f04da)) (q (w 0x1e143cd808d112a 0x2363928a930e4a 0x2320a1c11d12b9 0x17cc484408d864a) (w 0x11ec2f241ed8c06 0x12ac102848084db 0x36c009801b04aa 0xa444fc85bf0b3a)))) (q (q (q (w 0xb1c165867d0512 0xdac26342f5839a 0x18e2195c4a70956 0x15cc2f8829114e2) (w 0x235c1d583488683 0x228c16343998a52 0x153e0e282c6898f 0x2a222cec2050f95)) (q (w 0x169e2c481118222 0x23a22d5c0cb1535 0x7f410181cb038a 0x18ce10289108b8b) (w 0x1ad60e581c511d5 0x23a42c789171309 0x114c490487f8522 0x16242df847e9107))) (q (q (w 0x23962bf8a8c9147 0x194c37d82f50659 0x1a9430585dd0be2 0x2a8a475c57f0ae6) (w 0x97c13387cd0a06 0x24462bf87c7065a 0x1d143e288e511d5 0x23ae3c287c30092)) (q (w 0x1e6a4beca330f99 0x23ae046876d11d6 0x8143e58503114d 0x36c009825503f6) (w 0xa243e681b30b42 0xb2c133826304c2 0x17c437d832d058e 0x2a341a0860b0bba)))))) (q (q (q (q (q (w 0x1e6c3a287c50ae6 0x124046876d0f0a 0x15ca1a0c7c30afe 0xd043e7867d0be2) (w 0x15fc02487850f36 0x13ac3e543418f86 0x16fc3e081c11222 0x23a44fc811d008a)) (q (w 0x91c17782f30512 0x242c305832d04c2 0x14bc35185730bea 0x1e6c3a287c50f5e) (w 0x72c3e1857f0092 0x2343b68785038a 0xbbc123832c8df7 0x1a8c2b985f50c16))) (q (q (w 0xd0437d87cf0526 0x2343b687850f36 0x1f243e1857f0092 0x2cc29d434191d6) (w 0x1a3423f80b38a6e 0x1bee2c485910b7e 0xbd2475c48503f1 0x98c474806912c6)) (q (w 0xb9c12a824f0026 0x17c432982c70596 0x7342b986a50bba 0x23a217ac3050afe) (w 0x93c009826300da 0xb1c16582e704aa 0xc143a287c50f5e 0x14fc49f84b09223)))) (q (q (q (w 0x99c431493f890a 0x139c1cb80410a02 0x23a449f87cb09d6 0x19d43d7828705ce) (w 0x1d1418287c50b22 0x1dcc25849638606 0x1f443e1857f090a 0x257402288c48ee7)) (q (w 0x1dcc3e5820509d6 0x16fc0e089630c1a 0x72c0e281b30b12 0x17c434989110386) (w 0x15cc352890b0bba 0xc142bf852f0d46 0x1f4417a87c90606 0x1db402487c30682))) (q (q (w 0x1d143cd8785011a 0x50a3b9c7af0f8a 0x26c1f9858d0406 0x1a1429b853b0a8e) (w 0x13a20a1c6170d46 0x11454c88610736 0x25c06d858d031a 0x11fc102895d0222)) (q (w 0x16842df86750286 0x72c0d985890b22 0x182c2f8867d0a9e 0x1a8c2b9860d1216) (w 0xbd43b987cf0526 0x1e143a287c50f5e 0x15fc024808d0eda 0xd0418183050f86))))) (q (q (q (q (w 0x1b8a0a1c7d10f36 0x1f3413389cd139e 0x113c3ae84870a06 0x1f1c2a88a3908ae) (w 0xbd624f87c30092 0x17c417a867d0f9d 0x15fc02481cd0ae6 0xc1c38283010f86)) (q (w 0x63448a866a85eb 0x27343e586e30bca 0x113c3ae847b090a 0x154451c84fb08ae) (w 0x1f0c2bf80490f8e 0x113c3e0439b8f92 0x46c53945a1823a 0x8144ae85a10b1a))) (q (q (w 0x16fc34680b308fe 0x7140d985890b22 0x1a142f8867d0396 0x1f3c14986a30ae6) (w 0x1f143d782f50736 0x1f0c2bf80490e8a 0x1c1418183050602 0xd040a1855b060e)) (q (w 0x2343b687850f36 0x12e425d897c8287 0x6c12984a904be 0x13fc2f242f58026) (w 0x12a649e89128683 0x13ec25c851f0f99 0x121445384b11206 0x11fc2a485368b43)))) (q (q (q (w 0x23a23b9c64b0366 0x1a42c648c58026 0x2bc154406f80de 0x245628185289223) (w 0x9943e686bf07be 0xb2a4b1c25f04ce 0x179c327887f05ea 0x180c10181fd106e)) (q (w 0x1f2c4b1832d0ee2 0x15e43a287c50f5e 0xf7c1cc42f5839a 0x99c13287cd0d7e) (w 0xbd4102877104be 0xbd60e685790f8e 0x23bc26389630b39 0x131c14982f4898f))) (q (q (w 0x1c1217ac1cd0af2 0xbd42cec30708aa 0x1f3426188c485eb 0x1a4c481855f0596) (w 0x80c0fe85450bce 0x14fc301860503f6 0x1214196888f0ee2 0x1d143e287af12c6)) (q (w 0xa4c3e782870af2 0xf7c410852a8c9f 0x99c13287cd0d7e 0x8143b8882184be) (w 0x15e43e3864f0f96 0x50c3e882f50f92 0x1e6c3c2808d0eda 0x258c416893e8c9f))))))) (q (q (q (q (q (q (w 0xedc27547718af2 0x20fc2c6864b0382 0x174c30188dd0536 0x20841488293065a) (w 0x72c2e287710f96 0xa4c3e7864f0386 0x1f1c3e287af050e 0xbd43e485790e8a)) (q (w 0x2343b681430fa2 0x1f3a14dc79b0f0a 0x7f42c687730b42 0xbbc04b81fb0406) (w 0x1a0c46c82c905e2 0x180c30385e70be6 0x1ebc3e58963065a 0xbd43e487450f8a))) (q (q (w 0x131c0e281cb0386 0x208419643b78af2 0x81417785f30c06 0x15e43e3829b076e) (w 0x50c3e882f50f92 0x1e6c3c2808d0eda 0xa6e4df8348811b 0x23217aca5f0e49)) (q (w 0x2360a1879b0b3a 0x14921dbc7c713d9 0x129c28184b908f2 0x2341db8142898f) (w 0x1c920a1c321011b 0x121425b459d8646 0xb5416c858a8b43 0x8bc11d84f485b3)))) (q (q (q (w 0x14ac28889c68b8b 0xf5c52a45118a52 0xbba288c5110ba7 0xc843b64607840a) (w 0x5f42ce464b811a 0xafc15e856e8c9f 0x1f44547884a857f 0x15fc41f86910c06)) (q (w 0x14ea3b8c0490f86 0x227c1ff482188fa 0x14fc29e82a511ae 0x1112416c7c70aa2) (w 0x2662222c9f106f6 0x244a425c9f106f6 0x180c42b487f87ba 0x2674280488f907e))) (q (q (w 0x1dc442b87cc918b 0x15fc024883f0c06 0xe5c28047718f86 0x24fe2f284eb11df) (w 0x4242f0497d9216 0x24fa4cec2ef05e6 0x19d44ce85f9120e 0xc542c8847b0e0a)) (q (w 0x1d143e282af0e72 0x1e6c102808d0586 0x198c2f245f98a5e 0x149c25884fb08f6) (w 0x14aa0ecc4cd03b2 0x15ba293c4cb07ba 0x162c2aa85f91352 0x2343cd87c703b2))))) (q (q (q (q (w 0x1c122fcc5270a2e 0x198e3e383071332 0x17e428787770a51 0x149c3cd87c70cc6) (w 0x198e3b8864a8bf3 0x140c51c83011115 0x1c141178a9e8ee3 0x22fc02783070432)) (q (w 0x1dc4244890309e2 0x140c2bf879b0f8e 0x1afc1eb899e8ee3 0x1dc412f8265122a) (w 0xb623b8c2450f8e 0x1f1c2a8884b1072 0xe5c0e388c485b3 0x22342f284eb049e))) (q (q (w 0x11f435186a71216 0xc0c38282d90f9e 0x22fc1808305060e 0x145c04687450f8a) (w 0x232425c79b040a 0x19d4280482d905a 0x17942758591072e 0x18cc485828d127f)) (q (w 0x20b43e7847d0d46 0x81428b87450f8a 0x984131825f0f36 0x25f4351482d9096) (w 0xb6433a87cf08fa 0xc1c18187050b22 0x98c130882d0602 0x1f2c24382051096)))) (q (q (q (w 0x1d143e287c90ee2 0x145c2bf808d0f36 0x13243e389d685b3 0x7642c5477185b2) (w 0x22fc12f8a470a1e 0x23426489d10f36 0x26944ba41d98f96 0x25cc257858b0a1e)) (q (w 0xc1c382839b0906 0x27443b881d90602 0x1e6c16c849f0992 0x2343e1857f0092) (w 0x76444787cc83b3 0x15fc024864b0cc6 0x1f0c046864f0f86 0x234c00c811083b3))) (q (q (w 0x165c03a825502b2 0xb66353888d10b2 0xe6e2c886610655 0x234325c3231129) (w 0x198603a84668c9f 0x1982331c5790665 0x198c301859d0b52 0x1f440ec808d12c6)) (q (w 0x1c163cd81430eda 0x280a3b8c579107d 0xa5c233866300de 0x21644ae8597051a) (w 0x15e43a287c50f5e 0x216a146c119040a 0x135c1a4466380ea 0x143c24387390b16)))))) (q (q (q (q (q (w 0x14a42958a010bf2 0x9843e686bf07be 0x97c133826504c6 0x1f1c14687cf0cc6) (w 0x8142bc81d9011a 0x1f2c3b886030f36 0x1f440a1876d0e0a 0x1f020a1c08d0b3a)) (q (w 0x50e0ec8143088e 0x193c0a183b703b1 0x50c549859c8287 0x19c1284143811a) (w 0xa361a584b483b3 0x48e2c385a50245 0x122a1dbca110ae5 0xc2a2cec0d5129e))) (q (q (w 0xd4c2fe430b8b7a 0x8fc11b8a468b7b 0xd341e48898847f 0xf3c1e686cc8bf3) (w 0x159c1bd842c8c9f 0x1c1603a871e8cc7 0x1b52146c1c30519 0x1ce62028a5f0192)) (q (w 0x8ca3a2c213121d 0x2c4d04771818a 0x20b62a8875c8f37 0x212e188830f143d) (w 0xdfa42dc1cd1139 0x1ff244cc27b04fa 0xd4c09e489d919a 0x135c295490f839a)))) (q (q (q (w 0x25261338948929f 0x1a064a486810d6d 0x258e1e689e10d6d 0x215e35b887910ad) (w 0x1ee24b9c5810cdd 0x25d619c87b10eb2 0x283a4bec57f0f85 0x27c2c0499d90a6)) (q (w 0x1b41d8843b086e 0xdcc53d409f80e6 0x165c30c4373839a 0x56417583b69343) (w 0x12442ae43b79342 0x3543c349a1892a 0xe5421d47c18f82 0xe563518845115e))) (q (q (w 0x3e003800d001d 0x3fa4d4c1190f01 0x23d440549c78176 0x5f42bf83b691eb) (w 0x56417582d8876f 0x18641db859713f2 0xc0c03a817d0afe 0xcd419b895a85b3)) (q (w 0x18662bc888e876f 0x28b2447c8e70599 0xa4c31c48e788f6 0x161c2d2811e92b7) (w 0x61c0c786ae823f 0x10ec4c1843893af 0x27862bf85629307 0x1922508c205140d))))) (q (q (q (q (w 0x28b60058007001a 0x28ce14983eb0a75 0x163252ac27b0da1 0x183a52cc11b023a) (w 0x10e2538c3c50792 0x29ce1f58411029e 0x22da544c22f0f35 0x267431d4a8d839a)) (q (w 0x20924cec43f02e2 0x1eb2412c385020e 0x20ee3d287a91076 0x2a3e3d682051015) (w 0x1d6241ec83d141d 0x8144044a0f87c6 0x1d43904a998f52 0x2a7e1e6883c9537))) (q (q (w 0x1b52550c18d0de1 0x28b2551c17d031a 0xd4c4024a2d8ff2 0x2a7e03a8a9e954b) (w 0x1aba007c6c7001d 0x6160c286d30316 0x252a0c5c4b50f49 0xf3c5184aa98a06)) (q (w 0x1c4b34a318c7e 0x12e42cd40078016 0x259e4f785148017 0x203c3ef8a9f0e2d) (w 0x10541b8843093df 0x2abe1e68732953f 0x2ac638081070f39 0x1eb2559c4d90cb1)))) (q (q (q (w 0x39c4c54ab5921a 0x1ce616187389317 0x254a53dc46914f5 0x15d451f445f88be) (w 0x25560dd895492a7 0x1dc22e5c1a10b95 0x5b4412477188d2 0x231624988c4904b)) (q (w 0x23a2230c4611369 0x6f428848e98346 0x215e2bf88568a23 0x18a227bc46d09ed) (w 0x11a4487462988b6 0x116e22d883c921f 0x27a231c46314e5 0x15dc22f409f88ca))) (q (q (w 0x20f623289f688bf 0x25224b1c57b12c5 0x15e417149498afa 0x25be2bc896e936b) (w 0x14421ccc9470731 0x15f4340451184f6 0x116e0b8845a8d03 0x8a4c1c4651305)) (q (w 0x254c3ee49f78802 0x8d611a879a92a7 0x1c4251fc1bf113d 0x5ac3894a73821e) (w 0x43c3ec416b8e66 0x5ac3784ab78e1e 0x2ae6087883c82d7 0x18c4178897913e5)))))))) (q (q (q (q (q (q (q (w 0x254c3ef4abb8be6 0x198439449538fb2 0x2afe50984e8957b 0x1b7a560c267049d) (w 0xc8c3994ac3831a 0x1cba563c17d158b 0x12ec10b4ac98646 0x146c133817d1592)) (q (w 0x66407f421786aa 0xd44cc4ac9816e 0x85c56388429597 0x2b1e0cc814a842f) (w 0x2b360c3817d0ded 0x3fa567c17d0e5d 0x5f43004037806e 0x4ae566812b0c03))) (q (q (w 0x85a568c0350115 0x198439b42178642 0xc8c3ef87ad0efe 0x1c5c22788590b2e) (w 0x203c3bf8267132a 0x2b4e10b831b0f5a 0x2b4a56ac44f0e2d 0xc8c39b4ad38642)) (q (w 0x85e10b8ad302fa 0x14ea171c76105c5 0x20823b0c1a3034a 0x24a432f482187d6) (w 0x255c1a44929842e 0x240c118895495a7 0x6a448149559552 0xe7c1c74ad7835a)))) (q (q (q (w 0x240c1188aa895b3 0x2ac05685428463 0x63c0c686ac95b7 0x2b7e41e873095bb) (w 0x23243988a110e41 0x5f4351890b0e4e 0xc8c567831b12aa 0x1224494821706aa)) (q (w 0x2b34097812a9193 0xc141818ab28257 0x2574319811b0652 0x1cc454a8205050e) (w 0x177c3918727090e 0x11bc4d0817d0e42 0xec567883f0d22 0x1cc45078366825f))) (q (q (w 0x26dc56945df8e4e 0x5f439685df0ba6 0x85c300812f01d6 0xc8c23782111546) (w 0x25b40a149b79252 0x2dc05883e307f6 0x225c4db82a501be 0x2b34567831b0d4a)) (q (w 0x24a419183551546 0x21cc2ef42a59192 0x12c09780eb02fa 0x2a8c10b8601009a) (w 0x1582026c9290256 0x13405580ad13b6 0xc8c1aa883f0d22 0x19da026c8c9054a))))) (q (q (q (q (w 0x113c56640ab830e 0xc84494804d0646 0x3ae0be872c809b 0x1efc3b182d911c9) (w 0xc6c3d6877f0ffe 0xc8402683230e6e 0x119423687268257 0x1cb210bc323025f)) (q (w 0x144fb42a588da 0xa94134804885b3 0x126424d8524854b 0xc8c152864a88cb) (w 0x1ce417a4217842e 0x4bc152889485eb 0xa960c186ac825f 0x2222236c4470091))) (q (q (w 0x11b62368049124a 0x2322efc28b058d 0x624357446988d2 0xa94369460182fe) (w 0x11b420b8048854b 0x85c18f84688093 0x1482024c049025e 0xb7c46a412f84e2)) (q (w 0x272a10bc1bf0372 0x1fe41a442718992 0x11a6281864485bf 0xa92236c33b0cb9) (w 0x5fc38042a58c02 0x1244c345218dbe 0x5e40b786ae8c03 0x1e3406186ea8c8b)))) (q (q (q (w 0x1c9c3ac87308c97 0x12408c84388cbb 0x284c4f487288cef 0x1ce63c487e70dce) (w 0x1b2a3bfc17d0fcd 0x5f439347bf831e 0x22563bf873090e7 0x2326372817f0e0d)) (q (w 0x2356393816f0e0d 0x1bba472c1750da5 0x1244214925831a 0x29b4061881e9253) (w 0x125c4a2481f8092 0x13ac4b28436928b 0x17cc1c282050c0e 0x237602488dd0c62))) (q (q (w 0x11d23dfc7bf0fcd 0x1241e780671462 0x1b9c0c486c292cb 0x176412a496d95ba) (w 0x1f4a2ecc049039a 0x141c50d498790e6 0x141e295852909aa 0x19da45dc3a51175)) (q (w 0x1f9a33bc11913ce 0x255a4dbc04913aa 0x171445d4957874a 0x1a644f945c5873e) (w 0x23960b788e493ab 0x1243ef800b0a49 0x276e19187888017 0x210a4f3c7791541)))))) (q (q (q (q (q (w 0xf343ee49e99546 0x284655e87d293ef 0x1243ac89f30e21 0x28c602486a3115e) (w 0x20fa536c5790fbd 0x210c3e94ab38092 0x24943f34abd8092 0x1f9c55c8708924b)) (q (w 0x43c1838a7c9573 0x1f9c3848a13040a 0x289455e4add8092 0x1c240b78728944b) (w 0xa7c3944abd959a 0x150a14fc7e71426 0x1cc2570ca17014e 0x11d441e83b1138a))) (q (q (w 0x165c43b829f0876 0x295c3518859115e 0x1a6414f44758092 0x9e4293429f8092) (w 0x2b8e28189a68d33 0x11622f5c5eb1365 0x27543844ae58686 0x61c38349d58092)) (q (w 0x2ba6133832c95cf 0x1fa42be88e10b29 0x2bae4a2899e8b2b 0xbc2576c77709b5) (w 0x105c4444aef94ae 0x2af445e847495e3 0x11d441987de88eb 0xc9455e8ad31366)))) (q (q (q (w 0x2b9417288911036 0xdfa23ac4590756 0x15142aa855d14aa 0x1334256853d0a86) (w 0xe6456985250972 0xf3c1f184151036 0x21dc34884711462 0xeac45e8859107e)) (q (w 0x11d41aa8add08b2 0x2bc4572843101ce 0x2af402482e51122 0xd5456e88bd1086) (w 0xb944488af108ea 0x17ac4ab44318092 0x10c4005447595ca 0x22f422c83ab08ea))) (q (q (w 0xb94448881b15e2 0x14f41028a288017 0xc941f1854506aa 0xa7c3ac88411216) (w 0x1243f38a130d46 0x2c22a88bd0fda 0x11ec57085fe8863 0xe143ac84eb07c6)) (q (w 0xb9441a8925040a 0x124351890b1086 0x233450787f48abb 0xd54191855c907f) (w 0x12445e883f064a 0x115c41f883513d2 0x10c40248455117a 0x20d451244318016))))) (q (q (q (q (w 0x10c42aec7d70fa6 0x115422b88bd15d6 0x22bc55c400b8016 0x12441f86a315e2) (w 0x22464488af08863 0x210c3bc81870e25 0x99c42749578092 0x10c2427c7111012)) (q (w 0x10c60058a7712ae 0xf8c3b4894d0c71 0x27543f2810f060e 0x29dc3f687090fd2) (w 0x10c42f589570092 0xb94448800b14ee 0x61c1838aaa8863 0x224421887d30e0e))) (q (q (w 0x1240058a7705ca 0xa1c30687888863 0x17fc2a080bd01e6 0x1d6442083e30a8a) (w 0x1243f387e3053e 0x1a7c3f240f38fda 0x1fa44cc80f3137e 0x2c53b87e30fda)) (q (w 0x124218845708aa 0x210c41a89e681e7 0x210a14fc049107e 0x1da60248a7713ce) (w 0x1da441a87790ff1 0x10c422b800b01e6 0x10c422a84570aba 0x1ce2005c00b14ee)))) (q (q (q (w 0xd541908325157a 0x284c0878a7d040a 0x108420c87e70e12 0x292418c40f38092) (w 0x1cec24388a50572 0xe942a885f705ca 0x2c20c84590756 0x157646e863e8863)) (q (w 0x11c439cc3cd1541 0x1da6024857f08e6 0x10e22aec55d109d 0x166452b8aef12f2) (w 0x12431f86310c8e 0x15741aa83250873 0x3cc21084310ed2 0x10642a885f70602))) (q (q (w 0x2aea079c0490016 0x22ec22c4431821e 0x1c1c0c0888b04be 0x15442fb83010fa6) (w 0x2c21086e50832 0x29fc323455d8092 0xc044438473109f 0x1c1c0c085510bee)) (q (w 0x3cc3e984210dca 0x3ce024800b0832 0xc0421b8a7f0c75 0x1bac3a383e3070a) (w 0x1f8c3eb88cd0fea 0x108420c80f31332 0x3ce024800b083a 0xbcc2a0815f0bf5))))))) (q (q (q (q (q (q (w 0x236c50f81fb0572 0x154443884d509ea 0x57e024810f0602 0x180c0af8935065d) (w 0x1c24087817f1576 0x10842a884190dce 0x222a0afc0490602 0x1dc025816702d2)) (q (w 0x23c412b827f0432 0x15041f183610cee 0x97c4af81fb0572 0x135427884f511b6) (w 0x15441728871122a 0x10c2025c0490602 0x63444541818092 0x604369871304ce))) (q (q (w 0x18fc21c832506aa 0x15440af804b0ed2 0x12e02483010842 0xc042ae884f0ed1) (w 0x12c3e984210dca 0x11641d283ab073e 0x106407985510bee 0x25144cc415f8016)) (q (w 0x1074079815f08ae 0x12445f400b8016 0x22ec12f896e81e7 0x5fc37b415f8092) (w 0x1ae20c0c8e50daa 0x13da179c6c9039a 0x9f443643618186 0x17041ad441d84f6)))) (q (q (q (w 0xf044fc80c10792 0x22ac1998233077a 0x191c31f860b10a6 0x1cf403a86dd08e6) (w 0x19a2218c0490f16 0xf3440444398092 0x1241e083bf070a 0x170613389628abb)) (q (w 0x1b9c133807511f5 0x1243c487e90e52 0x17ee39486e702ea 0x18ee3cf8ac31219) (w 0x19a640281cd0f25 0x2bc233bc18d10ad 0x2ad23b4c00b0f46 0x20d2427c79f030e))) (q (q (w 0x18ec427870108ae 0x29fa31dc7a30f5a 0x17dc36f86470602 0x1c040c3842108e6) (w 0x154444280490f3e 0x21b622b89c8909f 0x1da43d1863b109e 0x249c33d463b8016)) (q (w 0x19ee25d82670a46 0x1f5c4008579107d 0x1a9602486a48ed3 0x8ca41fc2870a85) (w 0x2bc22f7c0490bde 0x2f44dd47698ed2 0x15cc2ff85430be2 0x213e024875907c6))))) (q (q (q (q (w 0x1c5c4058a970e6d 0x1244b748918092 0x57e0af84589157 0x2af445e831f1122) (w 0x22463b4863b063e 0x2af4448815f0fbd 0x57e3b4863b063e 0x1ca2448c31f0c75)) (q (w 0x12438487e7152e 0x2abc21f8712917f 0x1a8c42288af079a 0xc242c4443f8092) (w 0xccc197826b04de 0x191c035860b0b56 0xf3435b846108b6 0x1c443988809020e))) (q (q (w 0x22fc21f87570fe6 0x10fe45e8975157a 0x1f4c42b831d0edd 0x224421f8abd0fba) (w 0x57e3b4863b02be 0x267403a831d0ecd 0x1e2437f831f0e3e 0x18ec0af87910f0e)) (q (w 0xc7c55e415f8ed2 0x114424d829a887f 0x249a22dc5eb1366 0x60c35844618976) (w 0x251457845eb8dee 0x1fa23b4c15f08a2 0x249a3b7c8bd12ae 0x1f944118605039a)))) (q (q (q (w 0x1cda302c85710c2 0x18143f6831f13de 0x1dbe02488bd0ede 0x1e3c3c984bb0b81) (w 0x1dbc3cb85c18f12 0x11641aa834708ea 0x57c22d863b063a 0x1fa20afc0490ed2)) (q (w 0x57a23ac713030e 0x57e3b4863b087e 0x264393811f15bd 0x68401f807500e6) (w 0x93c12982c70596 0x180c41b85e70c62 0x47e31289750666 0xd7426584b50386))) (q (q (w 0xd5445e800b063e 0x1fa221fc049063a 0x189602487ed0c32 0xa7e42b829f0fb9) (w 0x1892318c69b101d 0x115c09f843f053e 0x1d1c4cc8455117a 0xc741aa815f0626)) (q (w 0x10c214fc0490c76 0x143c4ef82af083e 0x21fc293827d0e3e 0x1d1c4cc8405063e) (w 0x259435c849f0626 0x11543c4831d06aa 0x146c3c944318092 0x1e243c883850862)))))) (q (q (q (q (q (w 0x22f414f87870f2e 0x1240af863b08aa 0x1f4c42787e6853f 0x200c0e6811e8863) (w 0x12418e8355027e 0x30c41a86e4823f 0x1f6439381cd0bde 0x2c18f811f109e)) (q (w 0x266422a88bd08ae 0xd5424383130e8e 0xa7c0af8049063a 0x213c404411f8c76) (w 0x18c424386050fba 0x47c18e83550c4a 0x1d1c22a88bd08ae 0xa7c0af863b0626))) (q (q (w 0x210c3c4411f8092 0x57c22a88bd023e 0x107c378411f8092 0x1ccc0e685ef0186) (w 0x228214fc605100a 0x1cdc13386b700ea 0x10fe40787ed14c6 0xc7c21f829f0b81)) (q (w 0x2bac18e8355137e 0x115445e8457023e 0x18ec18987471332 0xb0208fc04902be) (w 0xa84170808b0292 0x96c4af841f06fa 0xf742b4850f03d6 0x12d4108887f0a4e)))) (q (q (q (w 0x115418f89a30996 0x1d1c4cc835d02d2 0x107c2fd41498626 0x107c551425b863e) (w 0x1cda12dc63b04b6 0x1c7a14fc7ed02fa 0xd52160c78902fa 0x22f418e814904b6)) (q (w 0xc4c18f87471332 0x57c22a811f0c76 0x213c39841498092 0x121c218817d10e6) (w 0x1d1c45e84570292 0x18ec189831f0582 0x5260af8455023e 0x99c03a84610bad))) (q (q (w 0x1f943f48729039a 0x1ccc0e6867a84b7 0x96c0be8acf155e 0x2bac18e8355137e) (w 0xc7c14f82c10292 0x115c3a38999023e 0x115445e863b0626 0x1a8208fc04902be)) (q (w 0x294439841498092 0x1d1c2818aec82bf 0xb860f7844484b7 0x1fa436188250e51) (w 0x10c63e987090fce 0x222a21fc31d0c75 0x12448c8185830a 0x135452789f0888b))))) (q (q (q (q (w 0x1cec24388a506fe 0x24c222843088c3 0x13444f8828103ea 0xa06024819b06aa) (w 0x212c51686771325 0x2292218c311061e 0x10c4140848705ee 0xe941d6889108c2)) (q (w 0xc042b6830f0622 0x18ec10b85f708b2 0xd5408f84190aa2 0x47c2108049087e) (w 0x10c620c811e8503 0x24640c2896d0b29 0x25b445441858092 0x1e243f281cd126a))) (q (q (w 0x1354292443f9232 0x12e400f8184888b 0xe84445843e803f 0x27c40fa80931232) (w 0x66c22282e1003e 0x257c2108891157a 0xc3c18883a5075a 0x17dc22c83010ada)) (q (w 0x18ec18e83550862 0xa040fc845b0aa2 0x21b200fc049023e 0x47c00f83130e8e) (w 0xc6c31d401f8c76 0x19142f5401f803e 0x55e0248156823f 0x10220adc04902b5)))) (q (q (q (w 0x12423b41858092 0x7d602484728337 0x5720acc04902b1 0x12421d415d8092) (w 0xb8602484368503 0x10321d0c04908e1 0x12420744098092 0x102e024840a881b)) (q (w 0xef2207c0490879 0x1241df43bd8092 0xeee02483ba877f 0xf021dcc0490771) (w 0x12446943c18092 0x10de024882a8863 0x258221dc0490c19 0x124420443d8092))) (q (w 0x11660248572887f 0x216222dc0490d45 0x12435344618092 0x11ce024895c88e3) (w 0xd5223bc0490b65 0x3558092 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073959),(5,133605294268475),(6,1026919682631073939),(7,810742502202146832),(15,16309240023),(17,118211594018951),(22,8560329705972183711912),(27,455612715245090992391564951686),(36,95),(37,2776773570894702515026404284260532444897959995),(38,614087779472288341232139903070),(55,122406174417886809864421391),(61,1040418382992457758),(70,117660227911766),(79,963221926005094768567124246543),(80,916177787583101432530488442964),(85,5756041752418271895585),(89,112443752355270242096021554),(90,10884029392041627942946),(114,716156463526002742),(117,125904685375521),(121,70372771102752),(123,963870386017198219),(133,1121528814205796553),(136,117570471193471488694116358),(143,86871888756769),(145,1825580289944514897476308764278790),(149,74961887142613322904117342),(151,1657395039200706577),(156,1058466323049701515),(158,38689869460746878073749542),(160,224307486441571),(161,14362820694),(164,70374851756058),(171,1288047087694594070),(172,1288047087694594062),(173,1288047087694561294),(174,1288046537603203086),(175,1053962170175938590),(176,132506453639344),(177,8670987639222433071242),(178,127007083511974),(181,8855148809893817745441),(192,86871888822305),(194,188022327492678),(197,8560181065193173598266),(205,1585337444088807456),(206,80273610948643),(211,91819019944070),(212,94018043199622),(213,98416425255046),(214,124804368777350),(216,174243515532930815652669529866404207386658),(217,14905419600110310195234),(224,194621209362531),(233,10847144907794660253702),(234,411078048925814595148352666896638757109794),(235,1121523315976298665),(236,1360113478899417105),(237,1044962120432017583),(238,1058472916629209118),(240,819750800968704134),(246,11843327642267988451354),(250,193522637217824),(252,1121529913650462902),(261,10994520702001000833034),(262,777516413555760094553181634604),(263,10994736881380184383498),(264,123155906691105),(266,1080963972637270070),(267,136904567079064),(268,837765199746654346),(269,1053937981860438154),(270,1053944579064422538),(274,901329760518984575619112189995),(278,128452353101016640017219596),(280,8892389113697934983342),(281,10551960974367507341334),(282,1067478468093370536),(287,1121528813870096557),(301,9150670557278186832060),(302,792729752825872427),(308,125359426855127),(310,13356465085861937504303),(312,1121528813870399702),(313,2271877479334687806636249575604240),(320,190221619118106),(321,131953275027600),(322,3837386676579804241942),(326,127558851551271),(332,11289668611578937106450),(333,1094503917571309772),(334,2312442300355490579888528234397714),(335,1117015863494377505),(338,85772108693537),(340,837769598330101906),(341,1089973376620331187),(342,1089973376620322962),(349,73450582456316567458594962),(351,15839207605),(352,1008906382692761633),(360,8892371093253520957623),(364,1089990971020664967),(367,131955087179888),(368,190221619183690),(369,576512432504307729),(377,8486322008206566809616),(378,7896026205551489114135),(381,129207784546474),(382,9187577560622870315189),(389,247606446115881701997610811420),(405,891425031574052344718489354278),(416,109411956121223638827786285),(426,1425454),(429,12027736550504451858438),(432,4722614206689821581337),(435,1035946125889290374),(441,255044061059643067450268180494),(442,62871485144761566481203340),(444,16242073755),(447,1026919683100868776),(449,247615514129579596624601300998),(454,1117025764334076084),(456,1053962723422060682),(458,38689205319406831163146266),(460,16174940336),(461,487304290122605574901487157182466651111458),(464,193522637217872),(465,62871706699349633019265160),(475,301758769300455438),(476,183623811153990),(477,1504246260973486094),(478,183623811153934),(479,183623811121166),(480,183623408467982),(490,125359426773137),(493,1085496717980590253),(505,12470404365078758055954),(506,1094504467595583690),(516,188022327394326),(517,188022327492630),(518,1540278906820018198),(519,1558295504352788506),(520,1540294300586926102),(521,48060409819999336426815512),(526,8892168412026620747834),(533,136354475983053),(536,576478346570022926),(539,4722582673246025596942),(540,157788509315104),(541,70372435574806),(542,576508584750628889),(543,8590925940),(546,1121528814205796521),(556,3539072),(557,3408000),(558,12322888965331752443921),(559,1585333595798052896),(560,3506304),(561,104584701487575831710801951),(562,16175112400),(563,10551947470165694996494),(564,1085496717980942540),(565,10551929453568162258958),(566,32040297801453765893636102),(568,3473536),(569,576493191252230170),(570,1080987066341130273),(571,576478346570055702),(575,194620672491619),(576,194621209395299),(577,16242262243),(579,15705358563),(580,16242229475),(581,10551929453568162258970),(596,1085497268072161446),(603,1040455773099180166),(606,1085497268138287153),(610,2271889873848535090615370251567138),(611,108207753244622453543288870),(620,2089335797133173826439968242941962),(621,74962293209726508034818248),(622,1288047087694594065),(630,1540294301392265303),(635,576486592974413846),(640,1639371844329504812),(643,616566986015657720641381187614),(645,12618090908207934595091),(648,136905372311697),(649,576523981134979159),(650,1099010266178748588),(653,4722911480553474342944),(656,837755302798901281),(659,1085494517279621265),(664,1044962121573015718),(666,13651113095330339184727),(668,1878064824006098994),(678,1675403390463148084),(679,1396146124410445865),(684,136355885498548),(686,100954161428872561898864654),(696,8486511180284925698087),(704,14351864145614343323654),(705,8265127720761850642528),(706,14499438098204019736582),(707,14647012050793696149510),(708,14315123789751604543522),(709,963869287847886934),(710,14942159955973048975366),(711,15089733908562725388294),(712,15089887040847405711394),(713,3449143),(715,3514655),(716,3547451),(717,70376865202270),(718,3209981194294905790490),(720,8966176092743229816966),(721,3449113),(723,16616688732437931716369072554770653190),(724,3383583),(725,117570471175457090184601610),(728,14315123807345938333762),(732,14499591230488700059682),(733,14647165183078376472610),(734,13208332681419566800943),(735,3187043),(737,16309330098),(738,132506923409581),(741,247605539200129040543652315146),(744,3252597),(745,132506453680273),(746,267427390867144407925154725926),(748,4722830383870988599310),(749,2744623),(750,3547439),(751,1396179110094872614),(752,282280554095039643588122443794),(754,13355929156955920621615),(755,3383607),(756,19940752691209069401735408180678549551),(758,963853886832238615),(759,2029353538183405756438),(760,3547447),(761,3383611),(762,3416379),(763,1099001469011984540),(764,4722803379867155169302),(766,13208332681418425950255),(767,1026938926634991766),(768,8590426144),(771,11585037196439035723823),(773,3547457),(775,2028466291749516060052333485178886),(776,14647165200672710262850),(777,14942313105852063088706),(778,15052993570294320398402),(779,3318099),(780,544997683627417632),(781,3481935),(782,3514703),(783,3514715),(785,1035908187906162790),(788,38689869415704284260204566),(790,3514711),(793,38689574254271261716135983),(794,3039579),(795,481939042305982506),(796,4722789854223926706202),(798,1089951383434608754),(800,1657386792527921249),(801,1396163716932059167),(804,1080944184179867760),(805,1031424380426772503),(807,131951059804241),(809,3449191),(810,1914089222441615402),(812,4722789847626051567654),(814,8634058098084846125086),(815,544988887534665760),(816,10551947470166701637663),(817,9187577550176100221080),(818,94902890714777104454901799),(820,8855473083357954695207),(830,1396179110363324454),(831,1116991675178483832),(832,508966138030710816),(833,3383667),(834,3416435),(835,3449203),(836,1053922586415644778),(839,576508585757302815),(841,3449209),(842,4722789854223926640666),(844,1085494517279613073),(845,576522881220722720),(846,29922832695026112912244742),(847,576527280341049438),(850,3440768),(852,132502963200081),(853,238047958712342),(858,16616688722534411512784511945324773386),(859,193521630584864),(876,684627416971264024),(893,503637843795665278203456558679590902759458),(894,125359024046237),(898,819741997224288271),(909,1558304301049856026),(910,163425616307353245215308726278),(924,1080947479962853409),(925,1121528814205984976),(927,819735405792378934),(929,837749804301860922),(930,1085496717980688557),(931,1876156),(933,981864992377716826),(935,1008886590141939808),(938,1441222253462421533),(940,70375925571666),(942,1099011914909565142),(944,203417369329699),(946,8892393620597372199057),(952,10551929449170115747865),(953,549957784193497929607120731413282958934050),(954,53199119357155448965939336),(955,15302533320),(956,925793),(957,136904500273367),(959,1053965465220816927),(973,1026919682631098536),(991,1053965467771551777),(992,8043744286519219970071),(1033,131953073455153),(1034,1504264404458881094),(1035,196819561537603),(1036,196819561537571),(1037,1867985),(1038,2629919),(1039,38687840084672552508801049),(1040,111829881547431942942285874),(1041,9150621011627119288416),(1043,10551947470165694996502),(1044,238052857741344),(1046,1121529913046417622),(1047,4722911482203211169824),(1048,8264979067335235330075),(1049,1085497266528002080),(1050,125358755643545),(1052,134156593365165),(1053,931005871798895159291025457210),(1054,190222692999194),(1055,133605831098419),(1058,576514084926259232),(1059,4722911475606074474534),(1060,3481959),(1062,1504264404458881038),(1064,3023183),(1065,3547423),(1066,11142297321521979711530),(1069,38689426680315922522431502),(1070,1080949679992578107),(1071,96722109052218387995254816),(1072,175929444130848),(1073,11142315338119512449038),(1074,4243237584543737929815),(1075,1094477525801844870),(1076,132506722082992),(1077,837771247731761298),(1079,2629947),(1080,132506923630800),(1081,981871586695659553),(1082,136905506832562),(1083,3514721),(1084,2892097),(1085,123155906568222),(1086,123155772350492),(1088,129207784661197),(1089,136904500322461),(1090,123157785616442),(1091,123159933100122),(1092,15302664392),(1094,3481903),(1095,16624574905800796888285198),(1097,1121528813870399654),(1098,1053965468711075873),(1099,3449175),(1100,8892357563211104788625),(1101,2547999),(1102,15369650290),(1103,15302615240),(1105,262474119626695491017844785186),(1106,136905506963634),(1107,1094504467595583658),(1109,8120565792),(1110,132506453811409),(1111,3416411),(1112,2842967),(1113,136350046101534),(1114,136353804197974),(1115,13208386729564038815782),(1116,136355549806721),(1117,16174915760),(1118,16644833409),(1120,1035930179346415677),(1121,1089973374874959933),(1122,33853944681719847509622818),(1123,8633787858466026315806),(1124,981870490875019297),(1125,8634085096041432768608),(1127,132505111175335),(1128,8486340030308973068315),(1130,981871590655082529),(1131,16174882992),(1132,3481969),(1135,132502963167313),(1136,1008885488952279121),(1137,11437765008666241982514),(1139,127004733890631),(1140,2028404386284037923462673126735878),(1141,1121529913650503862),(1142,2170465435547780508135207559380998),(1143,1639371844329496620),(1144,1121528809910419486),(1145,11142315338119445266446),(1146,9150639005139001606187),(1147,8855274911783164182555),(1148,8264843959344266731547),(1150,129207784136843),(1151,8892393616199057277072),(1152,2150183021712667094620374800023562),(1153,132506923581610),(1154,13651108582383788974135),(1155,3481963),(1156,11585073225236054728730),(1157,3416427),(1159,38689869460746877603864623),(1160,950361788171845811),(1161,1085497268072218825),(1162,132506923434160),(1163,224308023345251),(1164,131951059410991),(1165,125359426855112),(1166,118211594215559),(1167,125359426822348),(1168,136904500322508),(1169,15302492359),(1170,1053965468308422689),(1172,8590729248),(1173,119860794843274),(1174,14362927238),(1175,118211594494102),(1176,129207784300717),(1177,125359426347161),(1179,4722789838828884639761),(1180,1414162721943052317),(1181,247615514018863101733507317766),(1182,127007620407462),(1183,4036587345214876296287292840751223722029154338),(1184,1121528813870252208),(1185,1035914781552861214),(1187,16175112368),(1188,1657386792527863855),(1189,8707921672960638042284),(1191,1085481872895901865),(1192,127558852591715),(1193,911198831170329092483483123760),(1194,74962330125735402235445422),(1195,131951865364577),(1196,38689094625413994817773590),(1197,38689869402176441069002778),(1199,124806650757288),(1203,1099010266178748593),(1204,1612345298024849446),(1205,1396179110363324438),(1206,123155504037921),(1208,13208413754460270772294),(1209,13466420430076284846086),(1211,1121521114201645228),(1213,226507985649696),(1214,123159664664662),(1215,1085495068847636680),(1216,1121528813870252237),(1217,856689267492555752711668318214),(1218,13208413748962376736809),(1219,1008926173902356513),(1220,247615514129584100224161562642),(1221,968361341193633816),(1222,128457260727661745998151750),(1223,222108463186019),(1224,129758144512205),(1226,436900844861259805),(1227,127006881923177),(1228,15302459549),(1229,1085496717980950733),(1231,132506923598028),(1232,206716776947813),(1234,132506990485703),(1235,132506990485680),(1236,6863008500583537827867),(1237,797232803033186448),(1238,134706349539536),(1239,1085482420772519966),(1240,127008761258150),(1241,1094504467595583706),(1242,1441218404366417937),(1243,8634085103187788521498),(1244,16175161545),(1246,133605830910133),(1248,981870484633411611),(1249,1085496718383489169),(1250,708167594684214036332414230542),(1251,55617266144289887205113992),(1252,136904500240588),(1253,127558852821206),(1254,136904500150425),(1255,53332622573593),(1256,136904768413877),(1257,4722888963654916227154),(1259,85771571437601),(1260,86441553801713007995387935),(1261,123155973406774),(1262,13208332681419164295238),(1264,206716307046497),(1265,75264524642109965081100456),(1266,5903674262249538740366),(1269,133606502006965),(1270,16711975137),(1272,136905507012792),(1273,12765570287405265018909),(1274,6715331001493094449206),(1275,1080983763846643793),(1276,14315123789751940145186),(1277,122407096840658888262115334),(1278,125359426699421),(1279,1441222253462593568),(1280,132504909906065),(1281,14905419600110645796898),(1282,72846045714490915384860847),(1283,1630361895557619754),(1284,8670987648019666911370),(1285,8486484121854260568154),(1286,1085497266528559277),(1288,708169410360627974135089586208),(1289,1008926170479853643),(1290,67707778714526292569571424),(1291,8966135548799832473746),(1292,1094498968963571890),(1293,810742502202261534),(1294,3367548648892260790728930442054176270729756678),(1295,1008905284121591904),(1296,1094503917571063974),(1297,8523413684433464967302),(1299,11806492700365230940177),(1301,1026941125993840790),(1302,1080962878159519856),(1303,1085495068847775920),(1305,111829881506892948957519927),(1306,1504261105521393734),(1307,8966153565944704819334),(1308,136905507045564),(1309,8486321992267675230262),(1310,136905036882101),(1311,14698479797),(1312,1085494518957547689),(1313,8892141388778314014750),(1314,12064621012759039246370),(1315,1121528814205984944),(1316,132505111339181),(1317,1896078671618916402),(1318,134156593750204),(1321,123708481191966),(1323,711654509138894875),(1324,122407096840672632358789126),(1325,6862891406993494630427),(1326,7896044219949998620695),(1327,963870386016215063),(1328,1035926881885814886),(1329,9150620988537844391975),(1330,1094500068475199638),(1331,1396163716931960863),(1332,1008893184392421391),(1333,11806492730052850343968),(1334,136354072633434),(1335,11437247068317056942099),(1336,2028481148239060909712996319707142),(1337,8633778846318163615771),(1338,747786514375139103323181146126),(1339,16644964481),(1340,1035914785915191329),(1341,1504258906229702670),(1344,1044962122311319761),(1345,10847144907794660253719),(1346,1914089222441812010),(1347,70126220951324129169359015),(1348,1026919682966642856),(1349,1121530463808970936),(1350,108203104088588605979025455),(1351,9150639005135377129515),(1352,1085495068646047889),(1353,117653515804703),(1354,8966135553199758000274),(1356,8855491099955487432747),(1357,837756396002205711),(1358,1085496718316142761),(1359,9150593985088062685334),(1360,1080947480969617441),(1361,86871619936289),(1362,1080990361923018823),(1363,792729752825061391),(1364,8892389113697733558444),(1366,15302664345),(1367,1080950778497736734),(1368,8043618171433854951451),(1369,3383424),(1371,8486484144393913065499),(1374,123155906789409),(1375,109416051798313061766135850),(1376,1360149213027319846),(1377,837753100084658209),(1378,131953677172766),(1379,56825306493165181198278796),(1380,55616380669045303061651592),(1381,1026907036972097673),(1382,86871888371745),(1383,1035914782559707169),(1384,62871558931738411075223692),(1386,136354139668508),(1387,1085496712611577990),(1388,14631395466),(1389,133605830647955),(1390,579423646274939418348473507887),(1391,12766200828187340161050),(1393,132506923376816),(1395,981870487184031777),(1396,1441222257086529583),(1400,15302664407)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x238a2b9c0491089 0x1244f945958092 0x4f6024813c8b67 0x273a2e0c04913a5) (w 0x1244ca45d78092 0x17ee02489c48bd7 0x197a302c0490c71 0x124319460d8092)) (q (w 0x18c602486588c4b 0xdca319c04910b5 0x1241ca43738092 0x18e60248694872b) (w 0x186231dc049126d 0x1244ad46198092 0x1966024869e8c8b 0x8ca2cdc0490b35))) (q (q (w 0x12402642338092 0xb8e02482e2809b 0x146a32fc0490d35 0x1244ac451b8092) (w 0x126024812a8cef 0x27b2095c32106a9 0x18b4204467b8ffa 0x297c17a871e8d2b)) (q (w 0xb3e167886a85eb 0x248234dc32506a9 0x1144223875d092e 0x1a7e33d84190aa2) (w 0x296a350c35314c1 0x56a351c157104e 0xc741aa46a780ca 0x94c14683be8ed3)))) (q (q (q (w 0x99c548880c851b 0xf140cd476f84be 0x209e0828158904b 0x2502415c4d30a55) (w 0xcb241bc73b0476 0x80c2c681b30606 0x9440e281cb03fa 0x210630585dd04a6)) (q (w 0x203446b87fd1331 0x1164420825f04ce 0x254092816700be 0x15fc3af87bd0ff6) (w 0xc7c3d583230f2a 0x61c38a83250efa 0x210e0be873502d2 0x211603c80770c79))) (q (q (w 0x212e0a3881b0115 0xe84427cab30c7d 0x18f4018884a90af 0x210c4228167024e) (w 0x1c540c786cf0ffa 0x1cd40c686f3030e 0x1ad2421c16902fa 0xb2c18183050522)) (q (w 0x182c2f8832d0592 0x1d7c3de87fb08b2 0x18f401d80bd0afe 0x63437980dd01c6) (w 0x2034133817d0e6a 0x174c56842918efa 0x3f404546b59332 0x1eac14887fd0ba6))))) (q (q (q (q (w 0x18f402a831f064a 0x210c06e80e3108a 0x1c5436783230f2a 0x61c0c787350de6) (w 0x3f60b4817d031a 0x572148c57710ad 0x165c230463d80ea 0x211640d80929087)) (q (w 0x2ab20a3c1470115 0x3f43f5884b8ffa 0x2166305845890af 0x1faa42dc3df0731) (w 0x5fc38a80fd08aa 0xe207ec8570de6 0x814239485786fa 0x21b607e892890d7))) (q (q (w 0x16b443fc59314cd 0x2246457840e9117 0x18d629d8635081d 0x227a450c3eb0291) (w 0xa4c2ce48a987ba 0x22fe1f5840e8b3b 0x1402466c8f10e6d 0x15fc50f48d392e6)) (q (w 0x15fc2be87e891b7 0x1fac2f4878891bb 0x1f843d987e50fce 0x6f446d45e98afe) (w 0x236a471c1bf0372 0x239651e856f0622 0x204247dc5790f59 0x1354472490d8af2)))) (q (q (q (w 0x24d62bf87e4924f 0xb6e16e82db0f35 0x1e2216ec57f0fcd 0x16762bf87eb0b3a) (w 0x24de52482bd11b5 0x1faa4a2c2930f51 0x108c46e494d8afe 0x15e4405495994ee)) (q (w 0x25762bc867e92b7 0x29ca16fc57d05bd 0xd224b0c7db0c0e 0x263431549639226) (w 0xd4c43284ed09f6 0xbb441e462b88fa 0x174446d82af0166 0x14041aa867104ea))) (q (q (w 0x1a145038201040a 0x195c328861f1216 0x145c45e855b094a 0x103a13ac47d11ba) (w 0x19cc2c08a5907e2 0x82410085010cde 0x187c4858a070342 0x17461c286570ca2)) (q (w 0xa5e1f882970c69 0x234a31ac66f0a01 0x20f2328c2090402 0x1944503866b0c3e) (w 0x18da339c385052e 0x160432885b107ce 0x2064339811d0236 0xcd41a783570ba2)))))) (q (q (q (q (q (w 0x237428b849304ea 0x15fc3f0427588fa 0x18de08e883c8ba3 0xb8208dc11b052d) (w 0x46c2c7861507ce 0x129400e834f0c6e 0x187c40b8819094e 0x1394333866b0ca6)) (q (w 0x149425c84d504ea 0x27241c9850d0a52 0x237423e862b12fa 0xe142e888bd11c6) (w 0x1544005875c803b 0x22f4443801d129a 0xb3c1bd85668017 0x229429e889f015e))) (q (q (w 0x41443e401d8aa2 0xc94108887b0b3a 0x17a4227835504f2 0x236c4e489d112fa) (w 0x159c287850d03de 0x145c2ad85250a56 0x24d416e800b003a 0x237447182e5090e)) (q (w 0xdec0858569117a 0xb74243800b113e 0x24d447188dd117a 0x2402583fe8017) (w 0x95c10c84890a82 0x13d427888870572 0x227c2e2856f0632 0x24542b28457073e)))) (q (q (q (w 0x26e44cf850310e2 0x237445e82e50016 0x1594472400b91c6 0x22f42818871088a) (w 0x1594493401d91ba 0x12e46e88bd0a4a 0x221c432882d1299 0x8ca085c97d117a)) (q (w 0x18bc22788530302 0xd5443d82f50812 0x25f418d831d063e 0x27244be83530216) (w 0x12c27d850d139a 0x221400e82dd090e 0x237445e89350016 0x8142ea400b91c6))) (q (q (w 0xffc22082ff110a 0x78400180050436 0x12d40e1825906aa 0xadc2a0834906e2) (w 0x7bc4bb893711b6 0x11ec241855113e2 0x143416e89c91396 0x20dc438825f09f6)) (q (w 0x2c26489410e76 0x206c47188dd117a 0x24844ad400b91c6 0x19ec486401d8016) (w 0x15e449088068097 0x11e4005410b8016 0x247c1bd89ca8237 0x22bc17042198692))))) (q (q (q (q (w 0xe1427683eb0c4e 0x42c45a844714da 0x42e4ad800b123e 0x6fc0dc81bd12b9) (w 0x42c241821884eb 0x12c13a8451133e 0x2c490810b8016 0xb8445884ec852f)) (q (w 0x1cec1c283eb0fe2 0x126c3e387f50fae 0x12c08d8447052e 0x1144005810b0832) (w 0x1264444404b8016 0x108c08d804b10e2 0x23ea025c00b0216 0x1d410288b3063e))) (q (q (w 0x19b42ee8253049e 0x70c12c84e506aa 0x12d427d847b04be 0x46c4b1821911ae) (w 0x29b41c2837106f6 0x26e4228801d088e 0x14bc34f82751112 0x1d7200ec00b0096)) (q (w 0xdec00e8487135a 0x22242238af11372 0x12c297869f04ea 0xb7a00ec00b0236) (w 0x2c00e895908a2 0x7619187928017 0x1dda025c1750ee1 0x25ea085c525134a)))) (q (q (q (w 0x18cc3c0411b9566 0x103210cca750f4a 0x21e40cd424f87d6 0x1e7c3aa870884eb) (w 0x62417142978016 0xb7e0ba881e85bb 0xf021a7c8d908e1 0xe4e30e815d080e)) (q (w 0x10321f3c53908b5 0x576207815d076a 0x2222211c31f0e49 0x108c0a144458f8e) (w 0x195423844239526 0x14e6005846089db 0x159e0ab85658b2e 0x24a2cec4cd0a55))) (q (q (w 0x2321ebc05b07ae 0x2c0fa45c5863a 0x175600589288ba3 0x9944a085d30d7d) (w 0x5622f4c7c704be 0x241c238462780ea 0x18be211811a8c57 0x18de3b682670016)) (q (w 0x1c9421182f5086d 0x15f4133811a8ca3 0x199e158829c8cab 0x19ae0dd85570a29) (w 0x18de046831d0c6d 0x19ce44484cb145d 0x1182262c1e90989 0x24f41a448178c3a))))))) (q (q (q (q (q (q (w 0x133454e81eb10e2 0xe7c18783110b16 0x206628187c70ade 0x2b8a40fc39d133d) (w 0x21963bb85d304fe 0x207e24187c7103d 0x20be12f84b9105d 0x1cec29485250fa2)) (q (w 0x2c40c8545103e 0x234244842309ea 0x18dc3e684830a06 0x14a4417852489eb) (w 0x155c3e888650e77 0x2c3e384230b16 0x1f34281856f0a8a 0x42c25a48198c6e))) (q (q (w 0x20642668a9d03d6 0x1f3428187c705f2 0x42e04682130c6e 0x2342c5830f1031) (w 0x171408584f49033 0x18ba085c4890906 0x15cc3e144f584be 0x18bc1ec84448c5f)) (q (w 0xf0c31b87cd0846 0x84c0f9881887b3 0x234481891510e2 0x171408586370f9a) (w 0x97c08d410b87b2 0x1f2426583488427 0x14a425c850d151a 0x1f1c3c284f50a56)))) (q (q (q (w 0xf643e786370f9a 0x42c23888490f96 0x42e00585c50eda 0x26d21ecc38509d9) (w 0x22b435f87c304ea 0x108c39d83c30ba6 0x174c29542758f8e 0x26d419986bf04be)) (q (w 0x1f42222c7c70846 0x20e451c854504ea 0x18dc3e683110a1e 0xc743b6800b0216) (w 0x216422244ed811a 0x14341a484d709eb 0x15442c587d104ea 0x1f343e385450aaa))) (q (q (w 0x1db4005810b0c6e 0x9d6276808d063a 0x110622080ad07fd 0x1114304887703e9) (w 0x17a432844458846 0x1f343e389f105b6 0xc7c005810b0c6e 0x13b4046831d0eda)) (q (w 0xb6c22287d085b7 0xffc22387c300ea 0x110417f821b0012 0x150424383490996) (w 0x1c9400587c70a7e 0x13b418e876d063e 0x15bc281810b0756 0x18dc3e6808d04ea))))) (q (q (q (q (w 0x1f3400584f48437 0x23418e876d0c6e 0x222449487c284eb 0x9d216dc7c70846) (w 0x1f3400582db09ae 0x86c150858b0c6e 0x9d6276810b011a 0x7bc16dc81b0731)) (q (w 0x9d43e884d513e2 0x1f1c10d82a10b16 0x23408586370f9a 0x2c300408d89da) (w 0x2340f7c3010217 0xc7c17a408d8846 0x9d614382c68437 0x217a220c3eb0e35))) (q (q (w 0xf1c30a44458016 0x2c07943c78796 0x135634a84608797 0x183c0c244d786a6) (w 0x12040e784aa89db 0x17160b7875489eb 0xb4e16982d71459 0x3be07780f50c91)) (q (w 0x13aa07ac00b08b5 0x2c08d42d78c56 0x1e7446a84448237 0x1f7408c87a8888b) (w 0x185614984728bd3 0xcdc19d84e50f71 0x3f430c880c8c57 0x1faa317c32506aa)))) (q (q (q (w 0x14ac3b783c30c1a 0x97c13284b90d9e 0xd5407e88ab0b36 0x18be317800b064a) (w 0x18be317867b1021 0x18de3f5800b10d9 0x21b43f5462f8c5e 0x3cc00588c308aa)) (q (w 0x10ea328c00b01fa 0xc0c17485890b56 0x1fec3de8115065e 0x18bc39a80fd0ebe) (w 0x19ee0058ab30c06 0x163417883030365 0x32c068806b11d2 0x1664429847702b2))) (q (q (w 0x1ef433d800b08b2 0x1cd407e875f0ff6 0x1df419087950c5e 0x1944137826704d6) (w 0xc0c2c446518f56 0x10ec0aa85ab05e2 0x2c22c859911d2 0x2b8c3bb89148cf7)) (q (w 0x46c12f88ba8d2b 0xb9c19746bf81fa 0x1b3e00581e5058e 0x46c12f86bf02c1) (w 0x3f43fe8651101a 0xe761ce83a28ca3 0x21c21d1c0c30ced 0x148a35fc91503e6)))))) (q (q (q (q (q (w 0xd0c41a476d84ce 0x1e1606184368edf 0x235443984550fa5 0x5160a281468f57) (w 0x1ca20a3c0750781 0x1f2655186e702ea 0x93a3e5c8cb0fc9 0x3ac3f1424f86a6)) (q (w 0x193c47087e881d7 0x119e42184668c9f 0xb5616a85531515 0x250446b88ad0859) (w 0x324204442d928e 0x203644b86a48fa3 0x8d2408c2790a55 0x113c55e42358936))) (q (q (w 0x14f62a8853c9033 0x1322bec57d14d5 0x5d43c2404d8aee 0xb6e4a382da8f0b) (w 0x1dda232c46509b5 0x68448044db8e8e 0x131624884c4903f 0x1f4a28dc57f0a35)) (q (w 0x66435a482f95ba 0x20e600589568d6b 0xcc22bcc5790e75 0x156c02643318016) (w 0x1cee1a2876e809b 0x197a2bac5750cb1 0x21dc35b457b8af6 0xc3c4af46098c12)))) (q (q (q (w 0x43c38446598622 0x1dbe00f87fc8cbf 0x1e72421c0670d99 0x2b0c3cf4859870a) (w 0x1b94061878690bf 0x1c6e08c871a90cb 0x1e2437383a30f3d 0x5621d1c7290fa6)) (q (w 0x15ca2fdc5fb1562 0x157a0bdc17b079e 0x22e43f487ed1046 0x21b62bd880e8abf) (w 0x189e23085970c4d 0x1cca439c0e11591 0x2c427487b80ea 0x21f607080b0909f))) (q (q (w 0x22161fe82a70a81 0x13e2443c3530309 0x1cba11ac4f1046a 0x25fa458c78f01aa) (w 0x1ce41d048b39036 0x60c36141f583ea 0x1ea239cc9d70e12 0x97c2f548b5879a)) (q (w 0xbf62a982fc9173 0xbd426b4553846a 0x114c48f48bb8e4a 0x29ec4288522917b) (w 0x35414248518976 0x295c380428586a6 0x1c3444448c3820e 0x230c3ce48cb88aa))))) (q (q (q (q (w 0x165c1c948c39382 0x234e10286388727 0x20a246cc9a90f0d 0x2c48c86cd02f2) (w 0x1ccc0b7871291b7 0x14e41c9889091bb 0xe4e03a838501ea 0x8e611c808b0505)) (q (w 0xc1c1f1883f0c09 0x118430f810f0b66 0x16ce43687ec8507 0x61c37a8aad0fd9) (w 0x1b4241fc80102fe 0x28da448c7ed031e 0x1b42ec48e1800a 0x33c53748e38406))) (q (q (w 0x291c1d3894091cb 0x23ee2428ada874f 0x782480c44b003d 0x7c1fb891d05a2) (w 0x235c25a88cf04b2 0x24041a4835d0996 0x1b9a168c7471036 0x1c22480c6d3030e)) (q (w 0x2436480818d02fe 0x24763d3847d0f49 0x2152493ca3b0f21 0x112c4cf4929840a) (w 0x24de30e83c0926b 0x83a49ec00b102d 0x2c406494d8b9e 0x246e212891a901b)))) (q (q (q (w 0x11a6281899108d1 0x224c52381eb13c5 0x256625d8a8c92af 0x15444e689210cc5) (w 0x1ab436389328aa3 0x21c2331c17502f2 0xe941f046c78eee 0x38c0b343e186ee)) (q (w 0x464207477780f2 0xd3e1a7852292b7 0x1f543fd85350f89 0x1cc229ac495091e) (w 0x1f1639787271042 0x2576399817d0fd1 0x1c324b1c62d0815 0x59a4b2c72d02de))) (q (q (w 0x27224b7c12700ee 0x224a1d3c947074e 0x12c2003c00712be 0x6544b74973950e) (w 0x694503875692eb 0x18c08849798342 0x169a031c15b02ae 0xc7432845a793fe)) (q (w 0x1fe03f80fa92f7 0xc6c39a83610f29 0x2c3be86510c5e 0x180207dc6f3031a) (w 0x40c2c089f90612 0x3043e788bd0e2a 0x12c4148159017e 0x214c3fe807509ee)))))))) (q (q (q (q (q (q (q (w 0x1ef43fd862f0e6a 0x3f400584590ebe 0x1df437980fb0fd6 0x26c20740fb9096) (w 0x118430f811308ee 0x25ec07d863681fb 0xfb4066815c81f7 0x576540852a819b)) (q (w 0x7ae0f981eb0969 0x11dc30082e90875 0x5cc35341f38016 0xa3c1f4853a85d3) (w 0x19bc33885810c22 0x7a428c8501118a 0xdac02080170452 0x177445b82550c62))) (q (q (w 0x1a14238884908b2 0x11f416b839708b6 0x105c3758888802f 0xd862ba86f0851f) (w 0x2aca1f4c8171469 0x13ec13644178016 0x116e51080fa84db 0x132437883cd0ed9)) (q (w 0x12d425c89e10dea 0x19e434886ed08ef 0x11da280cab309ae 0xca431844778afe) (w 0x13d41c145198c72 0x16fc04f83c1070a 0xe841e483c50b62 0x11c430f88771092)))) (q (q (q (w 0xd4c1f283eb0a72 0x1b9c1928aa2813f 0x14e430e809e89eb 0x1b8436b84f50db6) (w 0x13d6373857f0dd2 0xf2450b898301f5 0xd2c25583a108f6 0x1b740808415039a)) (q (w 0x1e4191831f02ce 0x1ba436b800501e2 0xb2a300c3e302d2 0x1b7405e862f839a) (w 0x127c1f1832306ce 0x15fc55184590be2 0x13d437186010dce 0x212429c88770c3e))) (q (q (w 0x15fc4b68aa308e2 0x24540fa44f58dce 0xe141e1825f0dde 0xd5c1e083bf04a6) (w 0x177427a8073039e 0x14e422c861d10ee 0x1b6a0fac6e70afe 0x1b9c55181f5064a)) (q (w 0x71418288e883eb 0x7ec28c863908e6 0xe0421a807300a2 0x14e430e83b9077e) (w 0xd2c1ba83c30076 0x217c2bf86e90dc2 0x1b7419286db063e 0x1dc09381690646))))) (q (q (q (q (w 0x25b402a86e71546 0x7ac42b403b9202 0xec40d808b011e 0x1bac001807700aa) (w 0x25b448081f50dda 0xee3738aa302d2 0xf0419484350c09 0x14e422c861d1082)) (q (w 0x12140b140518526 0xf041c083850dde 0x3ec093c5390c3a 0x4940b3805f00a2) (w 0xd2c1b186d9012a 0x1b7401d898b082a 0xc94191885f0db6 0x1ba437086d7063e))) (q (q (w 0x1b9c55189010afe 0x7d437683e302d2 0x14607b89748077 0x1cc0368a710741) (w 0x3ec37486d7024e 0x15fc559863f07d6 0x70c16540f78db6 0x3dc1a5840708ee)) (q (w 0x1bb418f83250db6 0x19e422c85f103ea 0x1b8c36e8ab30d22 0x240401d80510afe) (w 0xee4b686e71546 0xe8207bc3c50741 0x187c0c282e1075e 0x2acc230863f0c5a)))) (q (q (q (w 0x1d6437741278afe 0x97c13386f10d2a 0x1b8436b84591082 0x17c2bf86eb0dd2) (w 0x254093841302ce 0x7d655181690db2 0xac01485010dc5 0x1e40b380bd1316)) (q (w 0xc8c36e857f03ea 0x2a8c0b483250db6 0x3ec149843a8057 0x25d402880bd003e) (w 0xc8c36e857f0056 0x522015c4331546 0x217c01581010afe 0x2404191803b063e))) (q (q (w 0xae4b686e71546 0x3ea01dc05b06e9 0x199433e405183f2 0x113c37241f58526) (w 0x3ea015c9010056 0x3243c941f99432 0x15dc0cd43758de2 0x104e061828e8337)) (q (w 0xd0c28684db0a51 0x11de2a180fa88c3 0x13d629489a709b5 0x2b7a280c3eb05c1) (w 0x14a228cc72714ae 0x23a41774543915a 0x15fe23d85bc8aef 0x3ea300c9b301f5)))))) (q (q (q (q (q (w 0x104c2f6463790ea 0x1064208808c8827 0x8241c484ea8bdb 0x135e00584d68413) (w 0xd5c30889dd07d1 0xb5c105871d0b9a 0x2c3528653070a 0x200449984128417)) (q (w 0x173647080fa87d3 0x1ea442e88dd01e5 0x9e41cc40f38016 0x18462128a528733) (w 0x2ab2196c00b0659 0x194655e818112ca 0xaa313c00b0c4d 0x47430746658192))) (q (q (w 0x2c574411d8792 0xd3e005834e8c1f 0x19c635881750d59 0x19c40c481790da9) (w 0x68c0cf888e82f3 0xe1c20746718342 0x44c06646a7822e 0x44e4c483bc819b)) (q (w 0x3ea356c8a701f5 0xa8407d43f787ee 0xa8e15180fa8543 0x3ea2aac55501f5) (w 0x150407d453f8a7e 0x121624280fa8a83 0x3ea2acc52f0ab1 0x14bc24146d990ce)))) (q (q (q (w 0xcce00583328907 0x1582200c52f0801 0x2c2b145618016 0xff61fe80fa8ac7) (w 0x14721fdc3fb01f5 0x2c28f451d8016 0xe8600583a08a3f 0xaaa156c52f0559)) (q (w 0xa9c07d42ab8a5e 0xcbe005832e854f 0x10c2291c00b0a45 0x2c21b44318016) (w 0x12262978488886f 0x10f221dc00b0875 0x2c347443d8016 0x10fe005843e8d1f))) (q (q (w 0x1a9222cc00b08b1 0x2c23846a58016 0x1b6e005875888e3 0x3ea239c00b08e5) (w 0x1d7407d43f587ea 0x144e00585128dc7 0x3ea374c00b13fd 0x2c2b942bb8576)) (q (w 0x1bce0058a268ae7 0x4f21bcc52f06f1 0x2c2e0413d8016 0x1bd645280fa8b83) (w 0x3ea0d8c00b0361 0x14bc1c647159472 0x1c764f880fa871b 0x3ea302c00b0c09))))) (q (q (q (q (w 0x26f407d473594ca 0x189600586248eb3 0x3ea3aeca9501f5 0x2c318475f91d6) (w 0x1db600589a08c63 0x13da319c00b0c65 0x2c1ca44f78016 0x18e60058638872b)) (q (w 0x17e2314c00b0c51 0x2c31d45f98016 0x1df6005890e8c77 0x211a3cac00b1075) (w 0x2c32247bd8016 0x166e005859a8c8b 0x2552171c00b05c5 0x2c33b47cf8a5e))) (q (q (w 0xb6629782d88cef 0x3ea024c00b0091 0x2c16f47eb95b6 0x7e00f80fa85bf) (w 0x5222ecc00b0bb1 0x2c32e41498016 0x1fee00588248cbb 0x22823fec00b1051)) (q (w 0x2c42048178016 0x8660058218904b 0x3ea414c82d01f5 0x2c16e453d8a7a) (w 0x171600585c485bb 0x1e1230ac00b0c29 0x2c3aa47858016 0xb5e00582d68eab)))) (q (q (q (w 0x13521ecc00b07b1 0xb5407d44d58016 0xf9e00583e685ab 0x3ea2e1c5c301f5) (w 0x2c45d42fd85fa 0x20ee0058850905b 0x21aa097c00b025d 0x2c23348418016)) (q (w 0xe8e00583a288cf 0x10e2423c88501f5 0xa0c07d44398016 0x154c07d42838016) (w 0x212e00588e28aa7 0x84a168c2d101f5 0x154407d42138016 0x214600588d28aa3))) (q (q (w 0x3ea42bc8fb01f5 0x2c4db429b8536 0x5ee005817a90cf 0x169a297c52f0a69) (w 0x2c07e45358016 0x16862d080fa81fb 0x27a00bc00b002d 0x2c07b409f8016)) (q (w 0x3de4f580fa8017 0x281a07dc85d0f51 0x179c4b545a788fa 0x11f4542486b8c06) (w 0x282c273487588e2 0x2216238890707b2 0x223e3d3813d0f49 0x1e02450c4bb116d))))))) (q (q (q (q (q (q (w 0x22963d387a5151a 0x1e22453c57b0f25 0x1e7a456c7930af6 0x234e3d488bb8af6) (w 0x1e4c470c2930875 0x23ae149884091c7 0x150447dc545087d 0x243e2ea87889203)) (q (w 0x1c7a4aac78d15e2 0x1e244aa8171063e 0x255637f878d15e2 0x1e044b2c3070215) (w 0x25ee4aa86ff030e 0x1744323860b065d 0xa3c0bf810a8c8f 0xc1c4bd87890836))) (q (q (w 0x25564aa87810dfe 0x25ee37f81870ba9 0x1e340bf8aad0db9 0x1e243c68aac92fb) (w 0x18b4208821b12f6 0x255404687870a72 0x86c3aa87808437 0x1e244be84170c06)) (q (w 0x1e2422386ff12f6 0x2034208421b92f6 0x86e22a821a92ab 0x1e2422a817f0dfd) (w 0x1e2236ec6dd031a 0x1b743c68187155a 0x11540c7878892f7 0x5124bec97b0dfe)))) (q (q (q (w 0x3920a2c77700f2 0x3960b3808b00aa 0x1e4446b825f10c5 0x17c1e68793133e) (w 0x27d4192876701ca 0xa4422c85dd028a 0x1e0440d84290f2e 0x11543c48457063e)) (q (w 0xb043c68999006a 0x1bfc22a897d0d72 0x3960b486dd12f6 0x51619684170c05) (w 0x1502160c5dd08b1 0xddc29246dd850e 0x143c0de889f06f6 0x25ee1e182908ecf))) (q (q (w 0x1d924bec301065d 0x111c3cf476587ba 0x20fe41f871692ff 0x224428788fb0add) (w 0x9ec28784f491f7 0x10fc41f48fb91f6 0x15bc2a288fb08aa 0x6f42a148fb8a1e)) (q (w 0x174c50645438a1e 0xc5c11b85430e72 0x8de28781bd11f6 0x224047803509b5) (w 0x15e13d807700ae 0x136e38081870f3d 0x1c0c387809f024d 0x2b9c0c386f90e16))))) (q (q (q (q (w 0x1f942bf8282813f 0x23404f87d30e12 0x1a9432982c3003e 0x25822a1c4710c36) (w 0xa4c32282310c4a 0x166426d85430912 0x1d9c192835508b2 0xc4418b823f0602)) (q (w 0xc5c4f68abd046e 0x232118c237037a 0xb0c417809f106a 0x136c10e824300ba) (w 0xc9402b8355063e 0x11c430d8abd02d2 0x9ec34a8a47121a 0x8dc11881bd0e72))) (q (q (w 0x1d9202bc50f0ece 0x6f44cc805d89a6 0x115c4e6409f8a1e 0x6f402b809f12da) (w 0x6f411b89ed046e 0x1eb4494880680af 0x299c33e8720843b 0x1d5418381ec8463)) (q (w 0x1f6c38887a7021e 0x42c18084f4821f 0x15e02b850f0426 0x2320f6c2630735) (w 0x197c3e942138842 0x189a11fc867046f 0xb1a083c16f020e 0x2552121c2c91506)))) (q (q (q (w 0x21cc5648423017a 0xc5401a82bf01ee 0x197436d877e857f 0xfac15185408623) (w 0x140c2b4831107c6 0x108c22787ab057e 0x8440758999106a 0x24a151c4570f92)) (q (w 0x253a02cc27b00b2 0xa8c02c800d04fa 0x1f244cc85d3006a 0x2af40b4821101d6) (w 0x1e7c15085408127 0x219c23181190aaa 0x287c29c862d0c3e 0xffc21188d704fa))) (q (q (w 0x1640be89b9083e 0x1eac1a485d3006a 0x24c0b482110f92 0x24e55e8457089e) (w 0x184c345854d0ac1 0x1a441e283eb07ca 0xabc20b82910cba 0x1ca4391872b1486)) (q (w 0x26e410883690e4e 0x235c3e4841f0846 0xd402c88cd089e 0x174c22b83490f92) (w 0x24c0b48abd0422 0xdc40b2405981d6 0x5962f884588127 0xa86211866511c1)))))) (q (q (q (q (q (w 0xa84151c32301c9 0xa8622a87c910be 0x1154150831f0f91 0xafe1be808a8543) (w 0xc464b780bd0875 0x24ba18bc0ed1429 0x7d21cdc3170802 0x16640fac8250652)) (q (w 0xd5402f84590be2 0x254092832502ce 0xa4c18883170736 0x1ecc3f0874d02d2) (w 0xc7c42f82a3031a 0x25b40c687e30692 0x115c15087c90056 0x24ea150c455089e))) (q (q (w 0x12442a382e10dae 0x187c06780d70192 0x14e44aa859b087e 0x156c217836907d6) (w 0x1bac0bf870c85c3 0x2484170883e8623 0xa8c2118311121a 0xc44464891f0302)) (q (w 0xa84486844708a2 0xb8618087468543 0xa84212816f1195 0xc46150842514a6) (w 0x2af218bc1cb0599 0x61c38743698622 0x111c40c439b8fca 0x7e40538734883f)))) (q (q (q (w 0x151436e40a78576 0x1e2407285d48577 0x118e3c68269084b 0x1092269c6030b89) (w 0xd4425244258436 0x394456435186da 0x153634386a48a87 0x232a2aac8e70a75)) (q (w 0x3a2b4c345060e 0x97c132852d07be 0x12640de81b9037e 0x3e13387f90936) (w 0x14b624d849709e5 0x14b43fa82050255 0x4642b4863903f6 0xc8c50d87d70f46))) (q (q (w 0xc6c0df81b9037a 0xb2c20d864a8a5b 0x59453387c70f1a 0x1a822bfc52d0f1a) (w 0xfac206834b0966 0x6f40dc8497037e 0x1b8c44b81c30932 0x3543eb849d092e)) (q (w 0x6e40df81bd0b16 0x15fc296878d0d4a 0xc041b4810a8967 0x1dbc0a6874708aa) (w 0x3c34d44b38966 0xc7c3d18569028a 0x1e32007c4b30e5a 0xc843c644b38646))))) (q (q (q (q (w 0x3e223800e8a5b 0x7341a984bb0f79 0x15fe22783188ad3 0x22722c5c31f01d5) (w 0x184e0df85c31222 0x192e2928a05128d 0xf2c14984b301d5 0x97c1aa800f0c4a)) (q (w 0x125c55487f5128e 0xd1432582e5037a 0x3c24d8499068e 0x1dbc37142e185c2) (w 0xb843a38319089e 0x127424b81bf05ca 0x12f42b942e1837a 0xc0424d84990796))) (q (q (w 0x1d1c189870d030e 0x3c3f182e10f46 0xc4e0e1863085c3 0x99c24c84970962) (w 0x1f5a18cc2e10ff2 0x73c22781b314b2 0xc0c182870d038e 0x18942f588410c62)) (q (w 0x1fd4102831914c2 0x126c24684971296 0x3c3f187b50ea2 0x99c2e182870f46) (w 0x6f40df81b906aa 0x184a0e3c2e10ff2 0x1d1a0e3c1c70642 0xc660de81bf0afe)))) (q (q (q (w 0x3c075c32501d5 0x3c28d87e2868b 0xd1e40082e10ff2 0xb0c1a38421042d) (w 0x85e3e383450a5a 0xc9431480d51435 0x1f8c0de81bf0372 0xc843c680eb001e)) (q (w 0xc643eb81c7001e 0xe1416b40eb842e 0x1f5c1aa820508fa 0x2b042ed8a348373) (w 0x12bc0e1834b079a 0x1f5c0dc87f10962 0x3c3f18499092e 0xd5410282e10ff2))) (q (q (w 0x3ac4a587f50632 0x1e8c0de849b092e 0x3c2c540eb838e 0x15ec3f140eb81d6) (w 0x3ac17087f9001e 0x1ea2075caad001f 0x204c19841b98caa 0x6fe30f840e837b)) (q (w 0x11f435282931495 0x71e34486230e86 0x71a10bc6550e65 0x1cfc18f853f1446) (w 0x8142ec42e1835a 0xd16200801e8633 0x27221a3c00f1179 0x11341a2440f801e))))))))) (q (q (q (q (q (q (q (q (w 0xd260078348889b 0x20d2246c00f1111 0x3c40d4497801e 0x126e007889e8933) (w 0x3224ec00f1241 0x3c4cf400d801e 0x12f6007877a8967 0x27b2296c00f0df9)) (q (w 0x3c4e6453f801e 0x162e0078a2a8aff 0xdfa2e1c00f1331 0x3c1ea437f801e) (w 0x176e00785fe87ab 0x220a2f5c00f0e69 0x3c49945ff801e 0x188e007879a8c27))) (q (q (w 0x2bc2134c00f04d1 0x3c44c4629801e 0x197600789fc8c97 0x174a32fc00f1151) (w 0x3c42245d3801e 0x1a2e00786b48ccb 0x2a22339c00f0ce5 0x3c49146a1801e)) (q (w 0x1b5e00788b28d6b 0xa6a2a8c00f0aa1 0x3c363429b801e 0x1e00780068d8f) (w 0x246a36ec00f1269 0x3c0b046e3801e 0x1a56007869482c3 0x29a375c00f1595)))) (q (q (q (w 0x324165400f801e 0x15462258550814f 0xa1c20583e30c6d 0x32429c843b0c5a) (w 0x5a4047896c8dfb 0x1774431833300be 0x1fa433682670c16 0x8ec28782410bca)) (q (w 0x1e240ed897706aa 0x1b9c23d83710dfa 0x15fc3e188290692 0x1f9c38e840f0932) (w 0x76e38a83ab09f6 0x76c26785c3047d 0x10220edc79f0fa6 0xa041c183af01ae))) (q (q (w 0x187c31683c90292 0x44c1df423b8a72 0x12e425a872e8227 0x166c0e1834b0946) (w 0x17c436a80a70fa2 0x1c9429c862d08b2 0xd5410282d6847f 0x9063cc833b066e)) (q (w 0x242c1dc86a90c55 0xcd429c80f50c3a 0x24da1d7c4df066e 0xc94391853900ca) (w 0x9e435e8337066a 0xc7c39143af875e 0x90430e81470947 0xd5419b83350a72))))) (q (q (q (q (w 0xf7c1cc43af875e 0xeec03f87848733 0x16b42d785a30c36 0x1af4032817305d2) (w 0x184c37084130732 0xeda03fc337066a 0x5b418e8799020a 0x9e448a416d80ca)) (q (w 0x1c0c0b686bd07be 0x1fe1d787b900fe 0xccc0b6c25f0d29 0x95c48286ac82e7) (w 0x5cc30186830d2a 0xcec18e87990a06 0x95e1d787b90672 0xba619c833b1209))) (q (q (w 0x1fc3d9817d04ad 0xcd449e814680ff 0xe663b58257866e 0xcdc4ad407f80fe) (w 0x1fc25143b78672 0x121402b894a8777 0xebc3dc83250776 0xa6a1ddc07f0e46)) (q (w 0xebc3dc83bb0a0a 0xba62a682e8875f 0xc7c3cc43af875e 0x1fe03f8723075e) (w 0x1941e188110d79 0x11c430d83c10772 0xc943918337066a 0x212423840658972)))) (q (q (q (w 0xcd403284a5075f 0x19603f87b70676 0xcd419d83af0955 0x1edc032876b039a) (w 0xcd42fe406580fe 0x95c391407f8676 0x1eca12bc31f0ed6 0x195c30e8815088e)) (q (w 0x3c24287b700fe 0xb0c19b8335003e 0x1ee403287bb0ed6 0x1e6417482570482) (w 0x225c0c2406584ae 0x1ebc19c83350d4a 0x187c1db406580ca 0x90618e806480ff))) (q (q (w 0x1c8c2e2844f0e05 0x11643058065064a 0x1c8a120c2410f32 0xc9429c879900fe) (w 0x19412087b1063a 0x194191878280cb 0x1c8c190839880ff 0x196032878300fe)) (q (w 0x1fe30085090535 0x562120c92d1445 0x14a208bc06b022e 0x30c2b342578ba6) (w 0xcca174c6e70e52 0x131219ac159103a 0xcde2b185610a92 0x162a19cc38b0691)))))) (q (q (q (q (q (w 0xd1c0c0433b87f2 0x17c4533438b8f92 0x99c13188c48733 0x6342ea43b78452) (w 0xeee0bf87548773 0xd8c20a83f70689 0xe7c1fa4345800a 0x16021efc29b0a12)) (q (w 0xfd6032807300da 0x19431380430b55 0x128c18f87328947 0xfd412a82e70f52) (w 0x22ac04c82b113f2 0x19a440782cb058e 0x19543fb875b0f26 0x11c444686a50b26))) (q (q (w 0x6544f244a38216 0x46c12583988b47 0xe6606a843108b2 0x67c0d289690ea5) (w 0xb2444d81568b5f 0x14c61bd85308c03 0xd14014836308b5 0x116e4cb859a8053)) (q (w 0x18ae399817d0ba9 0x195e13082b50989 0x18ae3f4831f0c55 0x209a336c0fb0215) (w 0x3cc31c85970492 0x1c4c3d487330a72 0x19b2079c8dd01f6 0x1b8c3f4468391ba)))) (q (q (q (w 0x1c4c399816b02e2 0x5c6313835482d7 0x4b40b581370cd9 0x3bc2c5412d8266) (w 0x4ce22487e881df 0x1fa4323844f01f5 0x113c2238475026f 0x191e2ea87e888eb)) (q (w 0x211c277856b05fd 0x11d400286d908ee 0x2409683fd0886 0xff409680090722) (w 0xff602d8ac68723 0x10c426a83b30ae5 0x1f3437880c50887 0x1c4a062c7e902fa))) (q (q (w 0x3d42fa8939089e 0xc8c3d482870e66 0x3ac0b5813688eb 0x3fa09bc325089e) (w 0x8cc0b4816b0dd6 0x6ac051873301aa 0x126a23bc0050012 0x11dc0cb80ff006a)) (q (w 0x1400481ab0146 0x2464379871281ff 0x5a423587330326 0x3fc3668843006e) (w 0x105c29c86030b2e 0x6dc15b813706aa 0x28c23a87930556 0x1ea400280090356))))) (q (q (q (q (w 0x10f201bc7cd0722 0xdc3c986f1050e 0x3fe19080a38f9a 0x14e42cb804b1589) (w 0x1bc405180ff06aa 0x6ac2c587cd006e 0xde05780050012 0x1ccc0b5817d0265)) (q (w 0x21ec06a84308147 0xb0443140af8e66 0x2ba099c80901ff 0xc7c18d87930146) (w 0x2be3e6831d06aa 0x162c05180bd09ed 0x1ccc1aa80af07f2 0xdc051c31f063a))) (q (q (w 0x2be23e8808806f 0x4de05184490d05 0x110a062c0c50e65 0x35409b87e902fa) (w 0xb4a0b5c7330f9a 0xd4564825f0eea 0x1f446d87fd0332 0x1ccc004800506aa)) (q (w 0x1a0c190852d01be 0x5ac3c9817d08b2 0x28c09b87e9018a 0x24077407d8e66) (w 0x10ea004c07d07f2 0xa4c39986f10186 0x2dc34140c58f26 0x4b400480c510fa)))) (q (q (q (w 0xdc1c880a30f52 0xd52004c07d07f2 0x59c192805f03ea 0x19b201bc06502d2) (w 0x25401b80a3089e 0x1ea422c87f70eb6 0x1a942c980f50bea 0x2406e83910146)) (q (w 0x76004801d025a 0x46a004c3230011 0xcec3e6407d9232 0x2447180bd06ea) (w 0xe4405187a9003a 0x7643587548013 0x1ea2051c3251445 0x37e47180c5863e))) (q (q (w 0x3be38981870ba1 0x3be07780eb0fd1 0x2012096c4850481 0x11ec511413789ae) (w 0x2a642ae8a070696 0x241c09b812d1012 0x1fa429c84710c3a 0x17c19283550c26)) (q (w 0xc7c077819302ce 0x37400487dd000a 0x37e42780df0f9a 0x64c0de831f01f5) (w 0x8ea096c169032e 0xf94089800b023a 0x14e430e80d7024e 0x17c07786130fd2))))))) (q (q (q (q (q (q (w 0x4b418f81670f52 0x25420b86030c7e 0x243ee87f70eb6 0x37c3c987cd01ba) (w 0xdc00f400b864a 0x164c20d87e90baa 0x3d435284590bea 0x1d6c04a831f0f52)) (q (w 0x1e4c06e80090fee 0x1fa2004c3230016 0x2409280eb1072 0x2a4480880e8013) (w 0x1fa436685a30bfe 0x10ec1dc82dd050e 0xd543e6837511c6 0x1bc41918793064a))) (q (q (w 0x5a403e400b8012 0x2c07681670b46 0x2e1928355024a 0xb94389817f0cd9) (w 0x131203ec0090de2 0x10f42b1834d0512 0x203c1ba840909ae 0x1d6c1a385ff0f9a)) (q (w 0x105c34887930de2 0x1752054c5390c5a 0x98405487e91542 0x2c02f8459104a) (w 0xc943c9835500fa 0x1fdc3ad80950646 0x29a004c0650012 0x24062400b839a)))) (q (q (q (w 0x1f630986f08013 0x2a6197881d08d5 0x281a062c0d50acd 0x5c206fc385044a) (w 0x3143e640ef8642 0x30c21c8156818b 0x1084378411382ee 0x19447641138226)) (q (w 0x4b60328586823b 0x1632000c0650001 0x1942c7413780ca 0x5ae03285b082af) (w 0x16120b8c0650b01 0x1944fd417780ca 0x65e03284d88327 0x28720ccc0650361))) (q (q (w 0x19403741ab80ca 0x6c603285aa80df 0x4420dec06511d1 0x194091411180ca) (w 0x7d60328a588247 0x19ea112c0651049 0x1941e3423b80ca 0xaae03285348483)) (q (w 0x5a031c06500c5 0x194105401780ca 0x19603285768417 0xd5433486ab08b1) (w 0x112c24b42c18f26 0xb76314862a85a7 0xaee21f82bb0875 0x94218ec14d1185))))) (q (q (q (q (w 0xcc6198839185d6 0x165c30585dd02b2 0x47a1dcc53908b2 0x18e208fc2110cc6) (w 0xa5416643c7820a 0x76613281d887cb 0x189a1fcc3af116d 0x14cc4b144398202)) (q (w 0x32421f843b0a72 0x158429982c888eb 0x1c8402586de8593 0x3ce47b80f28097) (w 0xedc27384a10ac5 0x11de23889070606 0x65c0b5854b087d 0x1894428809d02e2))) (q (q (w 0x6c4192873282d7 0x1fdc3d483030b12 0x10c17844a18eb6 0x1f43f444d585de) (w 0x1ccc46e817d02ea 0x1366210814280fb 0x1622277c5650916 0x3742d1453382e2)) (q (w 0x152e0be87208a6b 0xcc56683d70965 0x5a4551846f0422 0x5c43a43d784ee) (w 0xd4c49b8538802f 0x15de4a287928acb 0x1606484886f065d 0x16721e2c3c50ae5)))) (q (q (q (w 0x1c44c1458584fa 0xac4197458782b2 0x27dc1df42998532 0xf242c3455d8aba) (w 0xf2629c861f0b2e 0xc0c18281e504e5 0x161e19788ab058e 0x16222c6c0c309ed)) (q (w 0x80c29b8171092a 0x163e0d0829303fa 0x18e40fe82030379 0xbc622c859905e2) (w 0x1f9a2cec4850059 0x2f416545ab90a2 0x153c45185368b63 0x198e2b886308c57))) (q (q (w 0x3fe3f380ff0f3d 0xad41118a4506b5 0x166c21f814506d6 0x94c128819f038a) (w 0x1a442ee83bf0eda 0x14e420b84590c3a 0xd6e02f80110c66 0x98c19482f10d75)) (q (w 0x141410c436b84ca 0xf0c32784b50a4a 0xdac2cd835b0972 0x9c012805f0022) (w 0x1a443b684590bba 0xd6e44880e5082e 0x166c17584b90315 0x17c3198251028a)))))) (q (q (q (q (q (w 0x11642ee8027004a 0x166c25c8868804f 0xd6c013825f1232 0x106c0728891080a) (w 0x1084191831f092e 0x9e192835500f2 0x170a0c5c4010829 0xd6e39c82eb8e76)) (q (w 0xaa616789c70551 0xe6c02d83a50115 0x167c06d42cf82d2 0x165416580990002) (w 0xfc1aa81cd080a 0x177431988550342 0xd5407284590be2 0x2441d4808886d7))) (q (q (w 0x441b582ce8113 0x125c0b4808904be 0xc8c19280f9029a 0x9c20d835b0062) (w 0x26426181aa859f 0x2a6416581450562 0x174c3b682c70b36 0x17742f881a111ea)) (q (w 0x1164318808b0d22 0xf7c09d805b082e 0x4400280030bd6 0x10840b3832506aa) (w 0xbc0e1832301ca 0xc4044825f06c6 0xb3c24b841b06b6 0x3c40b48027063e)))) (q (q (q (w 0xb3c1b1841506f2 0x3c40b4802702ce 0x5a41bc8166804f 0x166c0c486d0805f) (w 0x12d414784190972 0xbc03c802512da 0x3c41b18415004e 0x25b2012c0f1068a)) (q (w 0xb64013807904d2 0x217c4758924805f 0xd1c134813a8113 0x2240c4c0050006) (w 0xc7c19180e5004e 0xc941aa81670202 0x2260b480f1005e 0x4a40c5835f0cb9))) (q (q (w 0x25b415280f1000a 0x3c40178167004e 0xec1c741ab82d2 0x2434094818b1256) (w 0x2240b181ab0312 0xbc0b38325063e 0x1400181690912 0x96012802701e2)) (q (w 0x2434017c129003d 0x1e418f81670312 0x9401380f102d2 0x94314896c804b) (w 0x1cec2964025804e 0xee3e48abd004f 0x1e7a044cacf0fc9 0x113401141898a96))))) (q (q (q (q (w 0x5a4018808b000a 0x84455e849700b6 0x941c580250836 0x962ba829e8047) (w 0xea011c4990045 0x1b8c0c041ab868e 0xee01d81ab051f 0xb820d5c0ed0675)) (q (w 0xd2c32484971336 0xc8c0d683c1109a 0x58c4d881c6854b 0x151415283810a5a) (w 0x69c29c83e70c3a 0x59c2c5805f07c6 0xac4c58293064a 0x63400780e5055a))) (q (q (w 0x1d3c0d687430646 0x9a40b481ab0046 0xddc15f41a78076 0x25b403b80550a5a) (w 0x9a40b481a7004e 0x2ac3a740278076 0x1ce4073816700ee 0x6ac0118027121a)) (q (w 0x9e01d826902d2 0x4d409480ab0b05 0xec0d58269004e 0x22e438840278046) (w 0x15741c283c30a56 0xee57383c1077e 0x3940c382bb0e2d 0x1b4000859f01b6)))) (q (q (q (w 0x25e4256803b00e6 0x2b404a88570fd6 0x14e430e834b15ce 0x18aa06dc471120e) (w 0x1db42a28559055e 0x7f4180883f0bee 0xa4c47586450342 0x17c434380db0c2a)) (q (w 0x105c22c86a50d22 0x8c2028367093e 0x40407c84db004e 0x2b420a890d01ca) (w 0xd540a683230842 0x4ec48680e7064a 0x215c2d540ad804e 0xa8a06dc1010b9a))) (q (q (w 0x1c2418380db0c8a 0x9c080813b015a 0x39c192835509b6 0xf7c2e640ad921a) (w 0xc1c42886450fce 0x8c3a78709046e 0x2434073832506aa 0xe14141871081b7)) (q (w 0xd2c01d83c1095a 0xfec2e6841507be 0x1c2c01b403b95ce 0x16642f881870df2) (w 0x14e422c861d0076 0x17c06d80ab012a 0x2b4191816701ca 0x136c013802302d2)))))))) (q (q (q (q (q (q (q (w 0x14ea011c90d01ce 0x72c23d858f07e2 0x1c4433e88fd038a 0x17c434381870606) (w 0x191430a84590d4a 0x7c08088eb0526 0xd5426d802715ce 0x59c19180e5064a)) (q (w 0x39c39c802300ee 0x7a01dc169121a 0xc8c07280270c8a 0x8c03b81670202) (w 0x5a448680e70e72 0x136c01d8709060e 0x23c0f880388047 0x166401b40398116))) (q (q (w 0x8a01dc4590be2 0x125c150402388ae 0x18a40138023003e 0x9e13785888047) (w 0x2af2047c0230715 0x8c31480ab85d6 0x3842e64023811e 0x2b613c8354811f)) (q (w 0xc7c31480ab0f91 0x8141ec40238046 0x240c3448303076e 0x8c13386490216) (w 0x6740d481ad06aa 0x36e011811a8157 0x174c295837b0a59 0x99c05586490e96)))) (q (q (q (w 0x8c1e280db04be 0x1d3c3a1832506aa 0x19f400f40ab863e 0x65407881670252) (w 0x2ac0b281cd00f2 0x8c487832506aa 0xbc0b340db8646 0xbe0788079032a)) (q (w 0x59c09483630316 0x38603c819501e2 0x38440188eb003d 0x59c080812906aa) (w 0xc940788079032a 0x7ec5048162826b 0x4ee00f86150912 0x4ec1b1818b07bd))) (q (q (w 0x40409480db026a 0x3c403c819502ce 0x4d618f83250156 0xc8c09a80e10f1d) (w 0x6fa06dc0ab01b6 0xf8c3d38539070a 0xd8c0c584150052 0xe3a070c79d01e2)) (q (w 0x844478163073a 0xbc0c584890696 0x1e0407087a5039a 0x59c080812901b6) (w 0x654055807901e2 0xc941aa831f0646 0xdec1d583488043 0xbe2e982570a56))))) (q (q (q (q (w 0x97c01782670011 0x177456c81630432 0xc8c2e6848908b2 0x168c02f81ab06aa) (w 0x14c42e1407981da 0x177413382530386 0xc941aa800908b2 0x2ae07685a300be)) (q (w 0xbc04181ef0295 0x65401180a50156 0x1e407685a3024a 0x20e18f83250042) (w 0x16c32582b90295 0x1a017c5db005e 0x174c4a0851104fa 0x29605b80b9153e))) (q (q (w 0x654052802f0161 0x22017c0ed024a 0x1e4041802f0caa 0xc941aa831f0046) (w 0xafc01c40098042 0x1dc00181950932 0x244ba80e700aa 0x2601183fe8007)) (q (w 0x8631b89011015 0x24191831f0552 0x1c440b487770252 0x38c3df8031030e) (w 0x262378925112a 0x1f6c00483eb024d 0x61c38887770252 0x8c21189250f7e)))) (q (q (q (w 0x26237889502d2 0xf8c21d82870041 0x1e9c3ed88e1024e 0x22541918791063e) (w 0x2f423780230846 0x1efc0c3871112ea 0x24344846f112a 0xd41bb808a8043)) (q (w 0x15403b80210a5a 0x61c38880090d12 0x22540b489250f7e 0xeb40b0400988de) (w 0x8609280b7158e 0x14ac15e81f70019 0x8f404080851592 0x15b40438528801b))) (q (q (w 0x2024010800d0cca 0x1164112825f04ce 0x25406e853500be 0x1e441aa87a70012) (w 0x1c441918325063e 0x225449287bf030e 0x5a423787f30eae 0x15cc46f859a8013)) (q (w 0x10c02282d6801b 0xbe20887de8043 0x1c2201ac3c31065 0x12142344039889e) (w 0x55c48b835080ab 0xb2420540778706 0x1e63498593112e 0x1f4a040c3af0b79)))))) (q (q (q (q (q (w 0x1f92041c9550baa 0x1b1a042c4d70886 0x144c39340879372 0x172204ac7250e5e) (w 0x20c43e940a5826e 0x225c03c802e8157 0x2c606a8442805f 0x1e7c3c480d512d5)) (q (w 0x3205bc4590be2 0x146c39940b984be 0x5c432d40db8e6e 0x6840cf825481bb) (w 0x203c1e683a081c3 0x39e214849a81c7 0x15ca05ac0b50485 0x222c23540ed879e))) (q (q (w 0x12040ab864c81e3 0x49e3b687fe824b 0xa0209ac6610255 0xa5c09dc5730762) (w 0x22bc2cb860b02b2 0x2af407a853908b2 0x1d520a5c31d029a 0x11643ce87070c16)) (q (w 0x52e0a68abd0296 0x1eb405cc0b90235 0x1e7a0b1c0ab0232 0x4ec0ac41658baa) (w 0x170a09dc5390b2e 0x137409d86c30d32 0x165c457814b02c6 0x170a0b1c0f50a72)))) (q (q (q (w 0x65612f818b8a4e 0x2ac0bd86bb0ffa 0x58c1aa86270cc2 0x52c29c84590b2e) (w 0x58e0a680588297 0x2e43ef414b8296 0x52c3e9814d130e 0x67619087808297)) (q (w 0x19ca0d3c3470285 0x52c3d688ab04be 0x6ae07584128353 0x50a0d6c5c50dfd) (w 0x27640dfc4130836 0x71c22a81ac838f 0x19dc33083550642 0x11642cb860b0352))) (q (q (w 0x19420d4c14b0a72 0x5340d481c788aa 0x184c43241a98296 0x97c42d41ef888a) (w 0x184c37241f18d82 0x53446a817503ef 0xb8c0f887fc8433 0x7bc0f941f188b2)) (q (w 0x7c41aa83210f0e 0x1e7410c84590c16 0x52e0a6814b0352 0x6a60a68219130d) (w 0x27840cd836d066d 0x7be3ef87490fa6 0x1eb43cf851b0f51 0x8de08c80ee83e3))))) (q (q (q (q (w 0x1f7c3ee851b0fa5 0x52c0f88237047b 0xa960d885888507 0xc14181803f04de) (w 0x11cc08d84670cee 0x1e5c40782930c0a 0xaa608c87ff0ec6 0x22ac035826f0475)) (q (w 0x180418280d108ce 0x1fb43f482930b02 0x17543c4874d0fc2 0xa0c0a588d30232) (w 0xab62bd87d28507 0xa0e0a582830fba 0x1ea415dc6550255 0x1a8a15ec2370296))) (q (q (w 0x3ac2098411034e 0x1e0429c85970c5a 0x3ac209821a857f 0xa0c15e82bf0cee) (w 0x3bc22a831c8437 0x25ac0758864857b 0x11642f882bd0f0e 0x86e141821b0f3a)) (q (w 0x86c0a5814d00f9 0x55c0a0853a8507 0x183c12880d305ce 0xd5453482670c7a) (w 0x108c24f814d0642 0x1774305817d0e9a 0x506011845910a6 0x50407280d511c1)))) (q (q (q (w 0x1a14066871b0d4e 0x3d4429862d0c3e 0x2ac1f584590a72 0x108c0a68189130e) (w 0xa0c10d802302fa 0x50607586de819b 0x46401188170845 0x1164429863c82af)) (q (w 0x3340ab81408507 0x23520abc21b02ea 0x5340ab82bf83ee 0x336066821b02ea) (w 0x6fa0abc14b0c8d 0x3bc33b879301aa 0x1ea42f487dd02ae 0x8dc45d41578296))) (q (q (w 0xc0c01341bf847a 0x42c08d81b1060a 0x15ec3a687e10f12 0x22ec233867700d6) (w 0xab40a58157037e 0x52e15e802782ae 0x10ec12180d10149 0x9ac13780fd0cce)) (q (w 0x22ac1978619070a 0x1e843d687810f4e 0x214c08b85f10c16 0x3d4485897908b2) (w 0x20f40d58790814b 0x187c05281190cee 0x115422240a58a72 0x9c22c860b029a))))))) (q (q (q (q (q (w 0x9c03f814b014a 0x9e066849f02ae 0x2962d4860310c1 0x6240a5c6130dbd) (w 0x9c0ba814d0ca2 0x22541c9812a82af 0x4640118423029a 0x194430986ee837f)) (q (w 0xd541c98175029a 0x46403f81bf0642 0x334011842302ae 0x7dc4c3407f804e) (w 0x534328807f02af 0x168203fc02702ea 0x299c3ae81c3000a 0x116421d85f1050e))) (q (q (w 0x39406a80cd090a 0x33601380230846 0x19420dfc0ab10cd 0x9720a5c1750296) (w 0x11540df41f784be 0x1fc066814d0ca2 0x19440ab802702fa 0x9e0138175029a)) (q (w 0x1fe22c816d0ff9 0x9a066c1370b9d 0x5b60f881578dba 0x6fe0a6844f11ed) (w 0x146c0ab802701de 0x21720f8c15710da 0x1e4c0df8581089e 0x55c0f8857b004e)))) (q (q (q (w 0xaec3f441bf82da 0xc0c13780b483e3 0x1864197811b060a 0x17c40f887890526) (w 0x1fb420b84590c06 0x6fc3f4874d0fc2 0x55e24f815702da 0x8ea0b6c57b0f51)) (q (w 0x9ac137806b00e2 0xf7a0dfc11b0862 0x35403c415782ae 0x9c223815680f3) (w 0x7c64b286fe82af 0x9a10dc447004d 0x8de0ab814d1032 0x53411ec449051d))) (q (q (w 0x55e0138157046e 0x180c11bc5d5052d 0x2064013844f082e 0x1fa2013c027029a) (w 0x124c320425d8caa 0x105c269428f8922 0xe215dcad5055b 0xb2607782bd820a)) (q (w 0x56a167c4c50b35 0x2b043ad415b81a2 0x86c01342d9833e 0x86e32a880e804f) (w 0xcc4070811113f1 0x219c3e942e182b2 0x1f4c50988be85d7 0x440b8866e864b))))) (q (q (q (w 0x45c02680df01fa 0x1e0448e87fb070a 0x1d043d6879f0f4e 0x165c20b863f0f3a) (w 0x4d43ed40fd8a72 0x4aa09ac5390b2e 0x13ec44243318466 0xd54497820508ca)) (q (w 0x12400283210802 0xbaa002c5730786 0x2f400280498156 0x14e42cb81350662) (w 0xc92002c48908d2 0x187c09a85d50156 0x122423481430a72 0x160138005004e))) (q (w 0x1e1c3c488d90275 0x187c48580fd000a 0x1224234853901ea 0x1f3a002c517004e) (w 0x3f601384890642 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(1,1008924524702572689),(2,5030634336512439334999547078508575),(3,9187564043223227007144),(4,128649974784033),(5,11437445244293988343833),(6,1085464275340501024),(7,8338914727845095194738),(11,2332742054721878693805620354924578),(14,4243016879569929216022),(15,14631493746),(16,58830448975883),(17,1761313),(18,9150593953745471332385),(19,136354945515551),(20,1058472920454586482),(21,123155503128600),(22,8560329705972183711912),(23,127248593081348227099713558),(26,1085497260689203232),(27,39555389699240286043962857525161479241204752457746),(28,123159999938588),(29,26421530278720937423751013617056882706),(36,8634085152671851610143),(37,86445059002893715791888431),(38,1035928528602734689),(40,1121525514999611506),(42,1085496718316486770),(43,16174653495),(44,132506184826913),(46,9187564045973415370897),(49,963203790936997240536834424849),(50,52174227224088951577941800193437548550),(55,14942074387581001416719),(59,267897818497450872452845131512372643105661355336744966),(60,15532703508846111809567),(61,1040418382992457758),(62,131951999451169),(63,16175161376),(64,463924643527843887),(65,8265123192968403222550),(66,8486511128053828280342),(67,16175161576),(68,1035951070201561121),(70,14362787926),(71,1035946122064060530),(73,15503794342),(74,8486484176283508826142),(79,1121528809977520273),(80,916177787583101432530488442964),(81,8523413684433464844422),(82,157787502272544),(83,1396163716931960857),(84,3210003715041821712398),(85,8265123232001669980187),(86,132503030603822),(87,8855491060922825105507),(88,436896996301996063),(89,112443752355270242096021554),(90,51509653890049695051188111275354030114),(91,67706708906933014279938079),(92,132499272114208),(98,72543444887774695153459226),(102,1346594981489491974),(109,9150666011338434936862),(110,1625818158386462726),(111,110025605532102609328627788),(112,166029410197518),(113,1585403424383369313),(114,12214255649),(115,16711901337),(117,1843353),(118,6509821969),(119,100607461679130),(120,3209981187697836023822),(121,8855274911783164182575),(122,416),(123,129754990026866),(125,1080966175620202557),(126,74962293205198716130975775),(127,70730425426523139070091278),(131,50030933434397),(133,491552),(135,579421831705618386133667209248),(136,14351832620417824284678),(137,616566683045900662833624113178),(139,1288079523354763275),(141,393248),(142,264949393471234821048244518918),(143,86871082541087),(145,222846737750257574251306500102),(146,34458297014635613919461382),(147,25234964581),(149,1499182),(150,1787947744971800582),(151,202317723697169),(153,72544182757539843632652302),(155,1823976541990764550),(156,1058466323049701515),(157,12765583798200791457818),(158,517972787932479526),(160,123707540848664),(161,14362820694),(162,491568),(163,1504242962169978911),(164,6107578394),(165,8301872589565300318239),(171,1117021915707818015),(172,1288047087694594062),(173,10551785325735635435527),(174,8892375605650315198640),(175,1053962170175938590),(176,16174907568),(177,132506183802911),(178,123157785034784),(181,90552724376748251302042079092034613794544404832272390),(182,1080966171660337184),(184,1751918947952836614),(185,175938035605536),(187,1769933346462318598),(188,86871620321313),(189,6509813777),(192,86871888822305),(194,188022327492678),(196,1008908581716049953),(197,1085494515601744017),(201,14942272545964605792262),(202,1085494514326577201),(203,255045873156951779398740230154),(204,2312459644814519774912772210810914),(205,1585333595798110240),(206,102266325909558),(211,123707541659734),(212,119852807495711),(213,123698749366295),(214,11806735948072161296415),(216,14351814606019314769930),(217,14905419600110310195234),(220,1080966169043001376),(222,247605841542286926641138581510),(223,279804674200949825227647606806),(224,194621209362531),(227,15100788769),(233,10847144907794660253702),(234,411078048925814595148352666896638757109794),(235,1121523315976298665),(236,166029410254865),(237,5050899417071382699509460421722208),(238,1058472916629209118),(240,819750800968704134),(245,127006882013353),(246,3991996744684384869592982791661288652735299618),(247,4193019256106993500825499379167948544779059232),(248,819740898048262176),(249,265742616732360726),(250,14942272559708702466054),(251,788221203784802347),(252,1017933926738837618),(260,1630361895557357579),(261,1193230081073897613502191509241534831472558090),(262,777516413555760094553181634604),(263,10994736881380184383498),(264,123155906691105),(265,136901412724822),(266,1080963972637270070),(267,1080950775141892126),(268,1013429768965857311),(269,1117024657036664864),(270,6125901788082387373775800200724527),(274,8782530964222715566986650928168974),(278,128452353101016640017219596),(280,93698613920561149874987046),(281,1288055334098952214),(282,1058470170803470504),(283,1441275038544396320),(284,594274089530533616215502471304),(285,16616546745664767841152857628687286278),(286,123709756260385),(287,7895918115859816964126),(288,1837530777085706321),(289,93702598165046504173453352),(295,12618090917005437362198),(299,132506990280849),(301,9150670557278186832060),(302,1080987062314065952),(308,15101288663),(310,13356510187279153061935),(312,1121528813870399702),(313,2271877479334687806636249575604240),(314,170436315242534),(320,190221619118106),(321,25840603840534),(322,3837386685925653078047),(326,827035228702344553834146553870),(327,202317723639905),(328,8120967248),(331,11806925115755695177760),(332,96725355237781912846336018),(333,129208120082546),(334,2312442300355490579888528234397714),(335,1117015863494377505),(336,10201489441),(337,10670751777),(338,2028377149487147582856308617043978),(339,102816350888050),(340,5030631847935023776678176526434335),(341,53171148218447224378777976373722177542),(342,3959676957),(349,1117013112164671519),(350,8265127686120791072795),(351,8302016704755523657752),(352,8855473083362115977238),(356,67707926396535030893772831),(359,299615343193471314942990057506),(360,1085494518219243634),(361,14698602649),(362,9187564043223428407410),(363,58830449360938),(364,1360219032015683619),(365,1974448),(366,131955825270896),(367,270246216292581401),(368,435611613816658866293130945919305459548166),(369,3154378769),(372,67705675754146449611554842),(376,247606143921333798935885725702),(377,8486322008206566809616),(378,963870386419859479),(381,129207784546474),(382,1121525514999603314),(389,247606446115881701997610811420),(392,123705662267425),(393,91812442529834),(395,11437229051170372370439),(396,3948067134974747598862),(398,981886983817388059),(405,891425031574052344718489354278),(406,21475328048),(407,21475328032),(409,21475229728),(410,216190376380416014),(412,129207314768072),(416,109411956121223638827786285),(420,1671368),(423,62129386946608),(426,1425454),(432,1080947481573646360),(436,86871888519201),(441,31133049948863736691679246),(442,8855256894083166822423),(447,98968060395688),(454,1117022462577901683),(456,91276150149420264703877134),(458,436899196801646618),(460,391843407305375775),(461,1035951070067343393),(464,23623114832),(465,554663030920027897868583698464),(467,1121528813870309552),(475,4021732510230953451554),(476,2176931999320511864846),(477,175925820104729),(478,183623811153934),(482,6510190624),(483,270248416054075421),(484,2332724721747607972695350010175514),(485,4026925088),(490,15101206673),(491,72846451389718905391685665),(493,1085496717980590253),(495,15772475506),(496,15034097808),(498,11437499269896189689875),(500,74961702558071294016086039),(505,12470404365078758055954),(506,1751926095852224527),(507,120410953375858),(508,517972787999858726),(510,61964384938171274156474513),(516,188022327394326),(518,1540278906820018198),(519,16711868620),(521,1013393482733314071),(523,413),(526,8892168412026620747834),(527,14698135585),(529,14362001441),(530,12214755382),(533,136354475983053),(534,9187564043225508741272),(536,17594266599438),(539,216190376380383246),(540,85215305531423),(541,3691397142),(542,47832447205401),(543,991348),(544,12765664871794137030682),(556,432),(557,127006881923193),(558,12322888965331752443921),(559,1585333595798052896),(560,132504910004400),(561,120410953138230),(562,9150670557827942711496),(563,409860003831472142),(564,132506923581658),(565,10551929453568162258958),(566,32040297801453765893636102),(568,424),(570,544998782669348889),(571,4192704811769860604822781497773402737462272034),(575,194620672491619),(577,15705333875),(578,129208120270962),(579,15705358563),(580,15436898419),(581,10551929453568162258970),(582,1843400),(587,14430077081),(588,209),(589,1794248),(590,16711950540),(592,39880612835046621321395870992745816074),(593,9150666050926557913120),(596,1085497268072161446),(601,16175161548),(603,1040455773099180166),(606,16711901399),(610,277330306866150144393750085666),(611,108207753244622453543288870),(618,1414163272303001611),(619,6912925718),(620,136901681160278),(621,1008908581581832225),(622,1288047087694594065),(630,56826525286096902824425371630515077126),(631,75262495148887067783847962),(634,132506990379184),(635,25840670990358),(640,1558308699096408138),(643,616566986015657720641381187614),(645,12618090908207934595091),(649,63228831555671),(650,1099010266178748588),(652,104580717454763510337069086),(653,66528037576736),(654,1657386792527921232),(655,1657386792527921200),(656,837755302798901281),(657,1657386792259289136),(659,1085494517279621265),(663,1666451723256750181),(665,247603725516224686323537100806),(668,428),(670,136904365981810),(671,2040033),(672,134154512908402),(673,131956429209654),(678,371),(679,1396146124410445865),(680,1121516718101299314),(681,9187537018878160076914),(682,111834161457776018038775858),(686,100954161428939082754998286),(687,113648177709826071799431264),(688,25233924212),(689,25233924200),(690,56630687907854),(691,17594266632214),(692,4464621029226292109359),(696,8486511180284925698087),(697,6510215200),(698,8121098343),(699,8855274924974552252467),(700,8892393607397393727520),(701,7584096288),(702,1441214007192444960),(703,16711778457),(704,4243021385370123370522),(706,1085494517749325969),(707,3568541202006726980068712615176941253043683344),(708,14315123789751604543522),(710,247723820176367641),(712,15089887040847405711394),(713,3449143),(715,3514655),(716,3547451),(717,991336),(718,71032952232041246404968562),(723,13355960682153648021546),(727,196828017123363),(728,170434436194342),(729,1117024664016584736),(732,14499591230488700059682),(733,14647165183078376472610),(734,13208332681419566800943),(735,3187043),(736,63779392733266),(737,1638557),(741,247605539200129040543652315146),(744,23623114784),(745,16174948497),(746,794656),(747,6509953049),(748,463901001343385614),(750,3547439),(751,1396179110094872614),(752,282280554095039643588122443794),(754,13355929156955920621615),(755,3383607),(756,8855419042361449373723),(757,120410952876146),(758,103372345069009481228836886),(759,2029353538183405756438),(760,3547447),(761,3383611),(762,3416379),(764,436896997509955606),(765,86446239720617418101612558),(766,13208332681418425950255),(767,16711950493),(770,32989308665882),(771,11585037196439035723823),(772,176479200354336),(774,66526963695648),(775,175929444237359),(776,123705662578718),(777,15100780697),(778,517946396431958042),(779,3318099),(780,66528037167136),(781,3481935),(782,3514703),(783,3514715),(785,98967590625448),(786,481918149437308975),(787,25840670990362),(788,1843415),(790,3514711),(791,1396172513025056790),(792,26391433527334),(793,463901001410535438),(794,1747458235386396716),(796,32989308600346),(797,17594266599441),(798,1288055334031802390),(801,1396163716932059167),(803,131956428636192),(808,10604478497),(809,3449191),(810,7583686688),(811,2373319253934111589751169952899106),(812,124807254859944),(815,132505849700497),(816,10551947470166701637663),(817,69521499588894111385903146),(819,2312442301262406305528384630046738),(820,8855473083357954695207),(821,1121528264315601077),(822,1080966175620202528),(824,247723820377620494),(825,132506655137968),(827,409860003831472150),(830,1396179110363324454),(831,1116991675178483832),(832,508966138030710816),(834,3416435),(835,3449203),(837,8892037792791872520332),(839,47833453879327),(841,3449209),(842,16175161520),(844,1085494517279613073),(845,1302574),(846,29922832695026112912244742),(847,16711950450),(848,98967926169768),(850,420),(858,1671367),(859,193521630584864),(863,132506923434153),(871,792375319070627035314632597536),(875,16175136968),(876,842271545871089778),(877,7181394002),(878,16175161563),(884,175925820301344),(890,136904365719666),(893,503637843795665278203456558679590902759458),(894,1121458985216958489),(898,819741997224288271),(906,136905036890226),(930,1085496717980688557),(938,175925820129309),(940,124257364779122),(943,1121525515335155826),(944,203417369329699),(948,1531950),(952,10551929449170115747865),(953,549957784193497929607120731413282958934050),(955,5903674260600472608903),(956,925793),(958,4243233078744013266991),(970,113648177709826069249294394),(990,544992736429260838),(992,8043744286519219970071),(994,7505070978810781734718419558088734),(996,123155906756641),(997,8634112177563386011744),(999,74962293205220706565341299),(1000,1540278906014588953),(1022,29058531360),(1030,343),(1039,262473513392659557448776220682),(1040,111829881547431942942285874),(1041,9150621011627119288416),(1043,10551803340134145040398),(1044,1121520566660677746),(1045,1121528812326690992),(1046,7896026205551489507358),(1051,1121528813870252205),(1052,16107405409),(1053,36574175471421786637598734),(1054,190222692999194),(1055,136349911810081),(1060,3481959),(1061,463903200903553035),(1064,481918149437284378),(1065,3547423),(1066,11142297321521979711530),(1068,981886980529414202),(1071,1008908581313396769),(1072,175929444130848),(1073,11142315338119512449038),(1080,132506923630800),(1082,517973337956999210),(1083,3514721),(1084,2892097),(1085,1080950779504091151),(1087,1896063275570085919),(1088,129207784661197),(1091,188023401275474),(1094,3481903),(1095,70730646787462470421659686),(1096,1117015862554853409),(1097,1121528813870399654),(1098,1053965468711075873),(1099,3449175),(1104,108203325485551235583762470),(1106,7261682063565781206096727329161263),(1107,1080963972637048864),(1109,8120565792),(1111,3416411),(1112,8486322015906839584791),(1114,1080966171660525626),(1119,12765664862997775466522),(1120,1035930179346415677),(1123,8633787858466026315806),(1126,1085462078800461854),(1127,132505111175335),(1128,8486340030308973068315),(1129,1080987068353953824),(1136,63225878470678),(1138,11437373171306787553299),(1139,127004733890631),(1141,4243233054552609906714),(1143,1639371844329496620),(1144,1121528809910419486),(1145,11142315338119445266446),(1148,8264843959344266731547),(1151,8892393616199057277072),(1152,115460667285618),(1153,132506923581610),(1156,11585073225236054728730),(1157,3416427),(1159,123157516566560),(1160,950361788171845811),(1161,1085497268072218825),(1162,132506923434160),(1166,8634112156672665083962),(1171,8634112154473641828406),(1172,91277847448039477437923375),(1174,14362927238),(1176,129207784300717),(1183,4036587345214876296287292840751223722029154338),(1184,1121528813870252208),(1185,1035914781552861214),(1188,1657386792527863855),(1189,8707921672960638042284),(1190,14905446625006609326090),(1192,127558852591715),(1193,911198831170329092483483123760),(1194,63228026216470),(1195,75264524664630714949877934),(1196,886401642377635721902182293551),(1198,1080987066475348001),(1199,124806650757288),(1202,3959685149),(1203,1099010266178748593),(1205,1396179110363324438),(1208,13208413754460270772294),(1209,8560329705972183736494),(1213,14026743905),(1214,21476384800),(1215,120409006276666),(1216,1121528813870252237),(1218,13208413748962376736809),(1219,1008926173902356513),(1223,222108463186019),(1237,797232803033186448),(1239,1085482420772519966),(1242,1441218404366417937),(1244,16175161545),(1249,1085496718383489169),(1253,127558852821206),(1261,123155973406774),(1264,206716307046497),(1275,1080983763846643793),(1276,14315123789751940145186),(1280,132504909906065),(1281,14905419600110645796898),(1283,1630361895557619754),(1288,708169410360627974135089586208),(1293,810742502202261534),(1295,1008905284121591904),(1305,111829881506892948957519927),(1310,136905036882101),(1311,14698479797),(1312,1085494518957547689),(1318,134156593750204),(1326,7896044219949998620695),(1328,1035926881885814886),(1329,9150620988537844391975),(1331,1396163716931960863),(1332,1008893184392421391),(1340,1035914785915191329),(1341,1504258906229702670),(1350,108203104088588605979025455),(1351,9150639005135377129515),(1356,8855491099955487432747),(1357,837756396002205711),(1362,1080990361923018823),(1363,792729752825061391),(1364,8892389113697733558444),(1367,1080950778497736734),(1371,8486484144393913065499),(1374,123155906789409),(1375,109416051798313061766135850),(1376,1360149213027319846),(1378,131953677172766),(1383,1035914782559707169),(1387,1085496712611577990),(1388,14631395466),(1393,132506923376816),(1395,981870487184031777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bfa09ac307078d 0x67407e8135089e 0x12243e7890303f6 0x5aa07ec005004e) (w 0x23cc22f8477039e 0x1c5c3858261040a 0xf1407083b90e22 0x1d44688105022a)) (q (w 0x18fc013814d0c4e 0x11642ee84170d22 0x594095862711f2 0x3f6002844f01fa) (w 0x113c20b86030359 0x16002816501fa 0x9c24486dd08d1 0x187c08c813a81fb))) (q (q (w 0x5ec2c341358a72 0x4d43a487d50fbe 0x1a942c984170c06 0x1d418c416b8526) (w 0x4d40b587d90fb6 0x284426e8586826b 0x2ac3a687e10fda 0x180c0b28293026a)) (q (w 0x164c29c8597082e 0x4d6013814d0d4a 0x74410480cb0a65 0x7cc18183050392) (w 0x1c2c19782c708fa 0x180c38787110df2 0xa4c3528593082e 0x4d40b2844f055a)))) (q (q (q (w 0x1407e80f51216 0x234c002c517004e 0x86c095879681fb 0x189c28d85e882d7) (w 0xd54190854282f7 0x676002816b02f6 0x1622154c2a90fbd 0xa3e2f48111051e)) (q (w 0xa3c0ac8aa70c29 0x70c0cf801903ca 0x97c0f98303060a 0xaa4455832f058e) (w 0xb0c14984a306aa 0x19e43018005033a 0x164c29c8597082e 0x207a0cec0270d4a))) (q (q (w 0x22ac2a482210d9e 0xc843c4855f0c2a 0x1fb4508811706aa 0x6743e980ab0fc2) (w 0x1a443018005029a 0x164c29c8597082e 0x3f426f80270d4a 0x444035815881fb)) (q (w 0x42c18185890362 0x6fc135826f01a2 0xd5419087970236 0x1eb43b187ff0436) (w 0x44629c8597101e 0xb8208bc00502d9 0xc841aa887b0dd2 0x180c0a6804d0022))))) (q (q (q (q (w 0x177429c8597082e 0x12820b6c7f708b2 0xc140e484dd022a 0xcbc0f9867d0b0e) (w 0x128c3c9857706aa 0x1d6c3fb880502da 0x14e42cb84170c06 0x15ec01386a50b26)) (q (w 0x44608b80050222 0x45627d82410a39 0x180c07e844f052d 0xd5207ec111082e) (w 0xb0c0b5832102f6 0x4d43c94117800a 0x45c2bd80fd000a 0x13aa024c0fd0092))) (q (q (w 0xed41aa852303ee 0x105c33c86550766 0x208c0ac81c300be 0x1fa415e89711142) (w 0x1f9c3cf87ed0fca 0x242c02481110f96 0x1a9407a85970ca6 0x9c00280fd0a72)) (q (w 0x12622884b2800b 0xb9c27388ef05ad 0x164433a868d0166 0x1a943438303060a) (w 0x80411484e68167 0x4460f283f881fb 0x42c08d80b303d2 0x115438b40b388fa)))) (q (q (q (w 0x180c3d68755022f 0x10409b4135882e 0x4d609a80048083 0x5ae38786130dd9) (w 0xaac09b806102b1 0x9cc03180c1017e 0x25aa030c1b30b12 0x18ec13940638826)) (q (w 0xc843c089850826 0x194c28b87010612 0x89c3a087a10d4a 0x10ea05fc2450236) (w 0x2614209830b0562 0x2fc09f83210f02 0x1d043d086a50ca6 0x46c113891d0f4a))) (q (q (w 0x9a40a140bf81d6 0x53454d804b0bf6 0x2fc1aa804b034e 0x14e42cb814d01d6) (w 0x1fc00281350216 0x130408840bf804e 0x1be438586d300c2 0x145c22a87110e1e)) (q (w 0x14e42cb84170c06 0x18607582450236 0x1c2c23e8205127d 0x1154388870f0df2) (w 0x46c030835504c6 0x141838303060a 0x242c03f8517026a 0x42c05f802701ea)))))) (q (q (q (q (q (w 0x164408a856e80c3 0x9bc2a285490a8e 0xc0408d879504d6 0x1e8420b86910cf2) (w 0x1843d484bb0e82 0x42c01387a5026a 0x1bfc430812a817f 0x180c031845501f6)) (q (w 0xc1c3528593082e 0x14030810b01d6 0x11540554005817e 0x25fa030c31d0baa) (w 0x5cc24340638baa 0x111c01c40bf801e 0x3060b587e48073 0x18c08285d50071))) (q (q (w 0x53454d406180c2 0x18e29c859702b2 0xc0436f8461092d 0xcbc061825f0286) (w 0xc843c088ab0916 0x105c301806306aa 0x18e2b385390b2e 0x1ea435b80eb0f3d)) (q (w 0x18fc0a6801f14ba 0x1eb40318567082e 0x4ea031c061000a 0x1fb43ef85390c3e) (w 0x1e5c156871707d2 0x8ea07dc0ef0ace 0x46c035826f04d6 0x18c03080fa820b)))) (q (q (q (w 0x1f9407586ec80c7 0xe5422f84ec81f7 0x3ac1a9806b0f12 0x122c458878b0e7a) (w 0x7c0a187c105ea 0x18b420b863f029a 0x14e42cb81590026 0x9c00280ef0ace)) (q (w 0x44603080ee80d7 0x4563c981ab0fd1 0x18e030806b00c5 0x1ae28189b908c9) (w 0x2fc09ac5750f51 0x1e943c080d50286 0x4ee00280270f5a 0x122c07585d10f11))) (q (q (w 0x18fc05f814305ea 0x180c0a685390b2e 0x4440308567082e 0x2fe013800500c6) (w 0x122c45885750f25 0xaec05f85eb0286 0x14031814d0276 0x165c05e84170c06)) (q (w 0x9c08885670a72 0xf84035400580c2 0x9c289808880c3 0x140118423029a) (w 0x18e002814d130e 0x1c3c05fc61314f1 0x140a6806302de 0x144c15f4111804e))))) (q (q (q (q (w 0x8c0ba84230222 0x18e002814d00c6 0x108c2b2815309ad 0x1fa2088c3850046) (w 0x2240be81630aea 0x140a6829f004e 0x194401380be8277 0x2fe09d8005029a)) (q (w 0xd4c2b284350819 0x2fc211814f02a2 0x1401185390c5a 0x34c03b8a7a829f) (w 0x44426b838702a6 0x194c29c861d0b5e 0x8c21183ed0d4a 0x1a440a48281024e))) (q (q (w 0x53c29c861f082e 0x9c0028063017e 0x18e09d80050432 0x5f4031816f0071) (w 0x13240434005800a 0x260203bc00500c7 0x2fe002840f074a 0x2504467825904fd)) (q (w 0x2fc13840d3906e 0x1de00280770906 0x132406980930dad 0xc9a049c0050932) (w 0x161413c800705aa 0x1dc0a688371282 0x24c2e98093000a 0x1de05582e8800f)))) (q (q (q (w 0x17a43ad87f70791 0x3ba049c3cd13ee 0x41205fc3cd0bd2 0x1e240df84670026) (w 0x1fa4133833481a7 0xd5405f8a690156 0x2fe003814d0642 0x2fc212809300ed)) (q (w 0x1c002814d0842 0x24e2ea825c80ef 0x354212832106aa 0x1c03b81430106) (w 0x1f4c06987e880ef 0x20e3cf874d0fc2 0x2fe095857304b9 0x1dc05f85730105))) (q (q (w 0x9bc1994077800e 0x1fa405286608107 0xd542ea879f0fa6 0x44c06240a58642) (w 0x27dc45a8119079a 0x13bc37340bf842a 0x1e240ed830105be 0x15ca062c75f0156)) (q (w 0x29605280c5017e 0x6fa038c07102b5 0x1dc05240bf81aa 0x15fa003c005000e) (w 0x2ac07740a588ae 0x35404240ab8baa 0x19dc06a84d8810b 0x1e7c3e987890746))))))) (q (q (q (q (q (q (w 0x140a680ab0baa 0x21c24182708157 0x133c24d40c58992 0x174c415849a81a7) (w 0x2aa4117869481df 0xb243cf41059206 0xe9a088c5d50156 0x21c241889304b2)) (q (w 0x140a684c9064e 0x2452043c005018a 0x108436f40c58cbe 0x280420741138bae) (w 0x97c077411984f2 0x44e07686bb0226 0x4ee281888111fd 0x97c09d80b30d95))) (q (q (w 0x1b2436286b30236 0x464244851701da 0x23cc36541198ab6 0x1d412f80ef05e6) (w 0x11642ee80ed0236 0x44c08c8355020a 0x2c421240ed8912 0x3d448580ed0286)) (q (w 0x140558111010e 0x2c6440840e810f 0x180c3c0844f0359 0xd7424d40ed882e) (w 0x44e0e1845a81df 0x3fa08cc42b0535 0xda207fc8630012 0x11d436f413b889e)))) (q (q (q (w 0x5360a883908293 0xfca004c0090fcd 0x53e29d85370806 0xa0a092c1a50249) (w 0x394011842301aa 0x5c1ac811c82a3 0x54e25f82950516 0x73445282cd111e)) (q (w 0x1e043d287410f42 0x1a9432985930f4e 0x88409b894c82b7 0x5542ec86330086) (w 0x1e720aac0cb01a2 0x58e40687a5049e 0x5ae06b846d1465 0x5b651981f5131d))) (q (q (w 0x14f20bdc57b0e65 0x17f20cec6f51222 0x35c09241a5954a 0x12cc1e98464834f) (w 0x5243d641ab9372 0x9140f041498286 0x6fe13b8354835b 0xb20e4c245064d)) (q (w 0xf6c1aa402d848a 0x786122894a83b7 0x4120f4c2450f9d 0x75c1aa4105848a) (w 0x7ce34c835483af 0xd520fbc2451355 0x91411c42019262 0x88612289568433))))) (q (q (q (q (w 0xb02114c24512e5 0x12841aa422f848a 0x8ee122859c8473 0x108a120c3d706a9) (w 0x212c0d342458046 0x28cc24241a78b7a 0xd2c089424f88f6 0x1a5c43b83a08227)) (q (w 0x1cca12cc4bb0ac6 0x1439787370aea 0x180c02c817284bb 0x1e9212ec25d082e) (w 0x22fc4a94135826a 0x13cc27c84fb0702 0x185448481fb0652 0x14bc0cf80370202))) (q (q (w 0x1a1c05e80cf058e 0x19e430f85f10b32 0x14e422c86a50876 0x9140118489082e) (w 0x128c34d42698526 0x4a401d426f8586 0x1a6c0e687ef0736 0x2f41378245019e)) (q (w 0x17c4163819f0876 0x9ba01dc29308b2 0x97409a803b04d2 0x105c31f80e28077) (w 0x1a6a01dc03b0fda 0x974244803b03d2 0x38e09a87ac8077 0x128a09ac69b04b9)))) (q (q (q (w 0x97609a81e98586 0x19a411788e5034d 0x17c43298779100a 0xb0c07184590d4a) (w 0xec09a825d048a 0xd4c3de40e389be 0x1f943f485711046 0xb0c12e824501c6)) (q (w 0x4942de40e3826a 0x1a942f8865311ca 0xdcc039806d08b2 0xf3413381e9048a) (w 0x1fb4407880714c6 0xb0c09a80e30f5a 0x66a01dc03b09be 0x174c0354035806a))) (q (q (w 0x16f43f2406180c2 0x38e03f803a80d7 0x166c25c897b10e1 0x494329806a824b) (w 0x4d4082847b0d4a 0x1ae07182450076 0x9140358081100d 0x4d4082847b01c6)) (q (w 0x17c2ec403b8076 0x1ae08082ed02ce 0xb2c05e80d705e2 0x11642f881cd058e) (w 0x6aa071c14504c6 0x1cbc2ba87330a06 0x4d634d80050076 0x59e22a86190cd9)))))) (q (q (q (q (q (w 0xec20b860302e6 0x5fc07d419b826a 0x2c0758360834f 0x66c12284590be2) (w 0x1c3a09ac03b026a 0x11bc09a81a708aa 0xec024803b0336 0x1434d87368093)) (q (w 0x115441f41358092 0xb0c09a84a30337 0x131a0d3c0490076 0x194c403810508f6) (w 0xb0c09a8a630d4a 0xee01d81a70092 0xec24480b10155 0x2c60bd87288093))) (q (q (w 0x175405b40498092 0xb0c024808d0162 0x2de25e801e8093 0x2dc04680850161) (w 0x12601d82c30092 0x2163e480a51579 0x12634d803b0092 0x4d624a848f0a6d)) (q (w 0x5ee3d486690cf9 0x11642f882c30caa 0x19540d28804834f 0x14423d80b7011a) (w 0x1a9432982c3034e 0x3320d2c03b0092 0x684111820f0132 0xb1c165803f0026)))) (q (q (q (w 0x73431988550cfa 0xc0c0e286fa807f 0x1d4c14983050cfa 0x99c307803f0f4a) (w 0x15fc37e802a819b 0xfc30741ab848a 0x83e26f81e984ce 0x137c10787ef0199)) (q (w 0xb0c0bd803b0ab6 0x17c42ee84170c06 0x124352868708b2 0x2060408244819b) (w 0xe6c0c680a50055 0x14423d80810fca 0x334040c03b0586 0x1c82024c049034a))) (q (q (w 0x114c0c040cd8d36 0x1a6c0bdc427093a 0x88e29f803a834b 0x33c01b40498092) (w 0x16642f88245017a 0x9a6347872884bb 0x1c82137c1cd0cf9 0x2932043c79f010e)) (q (w 0x6fc35083010aae 0x126c0fd8ae305de 0x122422c85991206 0x12401d80870526) (w 0x84405680c4810f 0x1242348049010e 0x122043c69b0912 0x2ac47840ad8dba))))) (q (q (q (q (w 0x12434d80ad00ae 0x76c50d40ad8076 0x15fa062c69b05fa 0x129425c81bf9386) (w 0x5f412080c508f6 0x1a9432982690d36 0x22410887c906a6 0x21c34d80ad048a)) (q (w 0x722043c03b0092 0x122408240ad8586 0xb6a062c049010e 0x1c5418083cb04be) (w 0x31401d80490a06 0x1262de87a48077 0x21c06280810075 0x36c394403b8446))) (q (q (w 0x1a6c01d81570103 0xc1c22a86f6810f 0x55c39080c58216 0x21e043869b0076) (w 0xc0c0f2819f0169 0x42c08d867d060a 0x1a1c09a84590be2 0x135205ac2930d4a)) (q (w 0x171c0bb85b9060a 0x130c2a4823103a6 0x17d42f880d7019e 0x116421d859b087e) (w 0x127c06dc29301ea 0x1ccc39b8087048a 0x55c39587190e42 0x36c12240878076)))) (q (q (q (w 0x36e390872b0e32 0xd2043c69b010d 0x1ca201ac17310f2 0x72639b8177824a) (w 0x173c12181af0419 0xb1c00c81370b92 0x43408485e70be6 0x1d5400e85810c06)) (q (w 0x137c22a86f7060e 0x661498719093e 0x8c0bc81f3085d 0x1c840e480190c22) (w 0x1a6c043803b02ae 0x4dc01e86148033 0x153c11281b3049a 0x33c18283030cfa))) (q (q (w 0x9140a285f101ae 0x99c14984590876 0x1c8438c872b0caa 0x1864323401d8e66) (w 0x21e00c821b0032 0x86c04381670031 0x8ac4a440878032 0x19e415a84c30616)) (q (w 0x105c0a2843f0b36 0x1ea43cf8267030e 0x21c00c87410f42 0xca412682248213) (w 0xdc08086050c2a 0x33c33e8135033e 0x17c42cc8687017a 0x91422c86a50876)))))))) (q (q (q (q (q (q (q (w 0x7408480378526 0x21c01d81570032 0x8c07581488213 0xdc0848087021b) (w 0xec0ab8019003a 0xdc3d64109810e 0x55c00e80870212 0x1c5a00ec0190076)) (q (w 0x1fc00e40878eaa 0x1eb4092879e8213 0x5e606b831682cf 0x4fc41f854f0ee5) (w 0x4b409b85a50242 0x13540d081fd02f2 0x2934180860505de 0x93c29b83ef0a8a))) (q (q (w 0x166434381350a76 0x137c22c86a50be2 0x11ec1498245093e 0xdc0bb4121820a) (w 0x4b401b8736825b 0x42400c801d02ce 0x422096c03b02ae 0x482086c12d021a)) (q (w 0x7400c803b02ae 0xb3a00cc10d0212 0x42c3ad82610606 0x166a00ec6551156) (w 0x743f4857306da 0xf7c01d401d8caa 0x46200cc0190213 0x1dc01d410d8046)))) (q (q (q (w 0x112c207801880ef 0x15fc284856e8243 0x232096c557062a 0xb0c09080bf817e) (w 0x1ca43f0874d0f3e 0x1ca403b85d50fd2 0xec00c80630baa 0x48626889ca80ef)) (q (w 0x25520abc2670a3d 0x55c3ee857f06ea 0x19e4161802d0972 0x1ad42574157882e) (w 0x13ec0ab416789a2 0x55e0f0850902ce 0xb41cf84cf0691 0x5de0dd81b5046a))) (q (q (w 0x18c03b80930d35 0x1f2203bc03b0032 0xb2049c69b0afe 0x22040b3809301a6) (w 0x4b40be8a1a8127 0x75c10087c9157a 0x55c12240d38d36 0x34c0bb80190076)) (q (w 0xec00c82c30126 0x15fc150409380ee 0x6342bf802a81a7 0x4b603b844b0032) (w 0xec26d824f15cd 0x115c0694157848a 0x1a94343812d02ae 0x24e03b80190126))))) (q (q (q (q (w 0x2b62096c88101a5 0x142417d84f1009e 0x1dc00c812d01a6 0x34e07387c8809f) (w 0x34c096c0370d35 0x24c3cf80770032 0x1f4c2a6824e81a7 0x24c3cf804f01a6)) (q (w 0x18c03b82450076 0x6201dc03b0032 0x59200cc03b0a7e 0x1a6c0c4403b8312) (w 0x6600c8108809f 0xe2031c0050101 0xec05885d5055a 0xe405580b08073))) (q (q (w 0xee09d89868073 0x224027847d1466 0x1a1c01c8245112a 0x14ca03bc0190d4a) (w 0x74404d826b0606 0x25ac08d810b033e 0x4d422c85f10cfa 0x20c35286870526)) (q (w 0x20610484170c06 0x242c3ad80b31009 0x1a1c149813501ea 0x1a6c03b40938d4a) (w 0x2012069c44700ef 0xeec38840af815e 0x8441e41098dde 0x100c1f8820b0277)))) (q (q (q (w 0x14e430f853b0a6e 0x13f427f86a50d0e 0x3d4485838509ca 0xa2c09d85ca82af) (w 0xe1427284ff02ae 0x242c29c861f0b4e 0x24743d287a101ea 0x20c069879d0f4e)) (q (w 0x6420b86030f52 0x6422a810e8277 0x3d44858080821f 0x1a94343847d0a76) (w 0x4ec08780b50526 0x25aa040c07701a6 0x261419782090472 0x46c04980af01fa))) (q (q (w 0x180c04088051012 0x194c22c85f1082e 0x6407a890b0d4a 0xb1444740818276) (w 0x1e740b183531042 0x24e00c87a50f4e 0x914002869b0f89 0xa4c00c86a50d0e)) (q (w 0x1a1c2238093034a 0x20412280770d4a 0x20632a880880ef 0x1702049c1a700ed) (w 0x101c08e853b0566 0x12fc06b80cf1582 0x1ea40ad81cd0bfa 0x1e9448e88a50f4e)))))) (q (q (q (q (q (w 0x11642ee82c30f42 0x6435286870ca6 0x7a440140af80ee 0x177420b86031012) (w 0x1dc00c84590be2 0x40412e88b081a7 0x23ac13788e105b2 0xa4c09a80d3040a)) (q (w 0xb0c0498245015e 0x1a1c22c85f10bba 0x33203bc0770d4a 0x59420c8077004e) (w 0xa2c13585328127 0x1c4321811b052a 0x214c235848b007a 0x1e843a084590be2))) (q (q (w 0x105c30187a90106 0x24c06682c3011a 0x1c603b849f016a 0x1cda041c3850a01) (w 0x9e03e802701b6 0x2401d83eb0db5 0xee00c8071048a 0x127c01d817b004d)) (q (w 0x5aa013c07100ee 0x22fc02380cf09c6 0x14e430f861511c2 0x9141f587611466) (w 0x9a01dc6a50d0e 0x52c39040278d36 0x19540134047809e 0x6e401340718c8e)))) (q (q (q (w 0x2be0d082d88127 0x1c432a845501e5 0x20c3ee4071804e 0x1b34001808d089e) (w 0xc1c32a871303b2 0xb0c04082050c4a 0x14e430f84590bba 0x115438940838526)) (q (w 0x189405ac655060e 0x6401380830102 0x1c6049829300e2 0x152418584ff1291) (w 0x278430785610986 0x1a4433c86030f5a 0x643d387a1082e 0x115c26d40838f3e))) (q (q (w 0x4a4220879c8127 0x15fa069c7a70202 0x217c0c380830126 0x17b40a440838f3e) (w 0x1e740a080eb0192 0xb0c3d48083088e 0x91401185390c5a 0x11642ee80af00e2)) (q (w 0x7142994083804e 0x2b041818305019e 0x189401ec03d11c2 0x2407f820511d6) (w 0x1a9434381350bba 0x11642f8829302f2 0x24e13382450032 0x1a1c3ed816d0075))))) (q (q (q (q (w 0x218a01dc2450d4a 0x8144758625007a 0x99c04984470076 0x1a9434381350bba) (w 0x11642f8829302f2 0x1cca01dc2450032 0x404194814d04ba 0x2024475862511c2)) (q (w 0x20c14981350076 0x177403b849f015e 0x9c352868708b2 0x332013c0710032) (w 0xae4335403b800a 0x6416186f5033a 0x1bf436f403d804e 0xec20c8427011a))) (q (q (w 0xee0b280270586 0x1a02038c6090af9 0x1c4180871509f6 0xee0dc803a80e3) (w 0x11e01d869b008d 0xc04185821f0a29 0x130c2a282b500ef 0x1eb44f08145087e)) (q (w 0x11c13387a10e82 0x105c34881870f52 0x11e01d80190f3e 0x11c041c4570355) (w 0x11e01d802709b6 0x19c1e884e10779 0x1482033c1d9025e 0x11c049c0eb08aa)))) (q (q (q (w 0x15d439b403b8076 0x11e002869b0e5e 0x14064c69b0e65 0xb0c2518047019b) (w 0x96012872e808f 0x32402380050d36 0x9439940c9800a 0x99c3bc8662804b)) (q (w 0xec06482050586 0x36e00c80470012 0x201407183291251 0x32401280db0fee) (w 0x11c0b482450012 0x1401d84590bba 0x1a6c03140258032 0x7406640478caa))) (q (q (w 0x127c01d8047101e 0x1de4394401d804a 0xd02023c0050d36 0x16dc2df85bb0382) (w 0x33c1fa40638b6a 0x6f421e81908193 0x1b43bc87e100c6 0xc1c181830500ce)) (q (w 0x183c43181c50396 0x127c05782671582 0x105c33c8603048a 0x14e430e84590bba) (w 0x2410280f51216 0x113c50387de80c7 0xc142c8864d0382 0x3363b187ff0606))))))) (q (q (q (q (q (q (w 0x1401d8063008d 0x6400e8027004a 0xf8c1a68184808f 0xa1c1448901098a) (w 0x91419482610c0e 0x18e22c85990b36 0x6f42c480c90875 0x71418183050193)) (q (w 0x18c40a2807300da 0x2a6431680630266 0x203c399869b0a72 0x24023875b0fee) (w 0xec00c801d048a 0x9c012849f000a 0x1c25e80be803b 0xb0c2ea874d0fc2))) (q (q (w 0x6401e84870076 0x15ec3944007803a 0x1e323869b000e 0x1a6c00380831579) (w 0x20e2003c01d004e 0x2a6450387dd089e 0x242c32a88090fd2 0x7401e847b01ea)) (q (w 0xcb2012c019000e 0x181c0d18289076e 0x13ec1cb87150602 0x180c2cc890b0bca) (w 0x105c22c80f505ae 0x1c0128009040a 0x6400e803d08f6 0x1f42003c03b004e)))) (q (q (q (w 0x1a6c062401d8226 0x14fc01d8007000a 0x2d40854025800e 0x9601280070076) (w 0x1c42013c007038e 0x9a01ec6cb0306 0x259c04840278d36 0x10fc180805f0a8a)) (q (w 0x424307837d10c6 0x11541ea842f107e 0x180c011816901d6 0x99c22c85dd082e) (w 0xf622a803c808f 0xc1c22a80670d5d 0xec023803d0c1e 0x19e430185390c3a))) (q (q (w 0x1c22c85dd082e 0x14fc0138019004a 0x5fc3894027800e 0x9c07584550de2) (w 0x12c2003c025000e 0x2e4003402584da 0x1cdc003872900b2 0x1ca2013c69b000a)) (q (w 0x11840b0403b8baa 0x42c08d830104be 0x184c11f403d800e 0x1a6c01187370ca2) (w 0x9e013803d000a 0x7342ef4047815a 0x1d043d087a50616 0x19f42ea857080cf))))) (q (q (q (q (w 0x17c408582c300ce 0x22ac131826108b2 0x1e7a033c13f004e 0x113c0f740ad801a) (w 0x91c0d9861503ea 0x19f409a819f0396 0x127c05683030526 0x14e443b851700ce)) (q (w 0x11642f884170d22 0x98412f86a50d0e 0x42c01388ab04c6 0x3414b4067800e) (w 0x1c20b860300ce 0x7a033c8ab04be 0xfd2007c2c3001e 0x15c44fc88f311ca))) (q (q (w 0x17543a687e10fce 0xb0c243800f011a 0x17c42ee88ab0032 0x19c0b2830308b2) (w 0x1792007c10b004e 0x14ac365836f12a2 0x170c27d84cb0a4e 0x640b2800f09ea)) (q (w 0x3d4485802705c6 0x42c18088ab04be 0x105c3018237000e 0x27e41818064801f) (w 0x23941fa884b00e6 0x1d8c3ff8003011a 0x98440382c314c6 0xe13286d104c6)))) (q (q (q (w 0x87453188f3010e 0x202c3d680470586 0x105c3018027151e 0x11642cc85f10bba) (w 0x1b42033c019001e 0x9c171811b032a 0x21c0338007001e 0x3c3d684170c06)) (q (w 0xdc48e8048801f 0x18c2024c019048a 0x35c14e811d04c2 0xb1c16582b30132) (w 0x27840e6843f0982 0x1d043d0879f0f4a 0x11642f884170d22 0x49c071806280cf))) (q (q (w 0x105c348824502d2 0x2431281a3028a 0x1b40e280c8810f 0x1d4c3f780ad802a) (w 0xc0c49488630c62 0x9140438329060a 0x2410284590bba 0xca449488c0810f)) (q (w 0x1240438066816b 0x14e4352862d0ca6 0x91402380070a2e 0x9c00c800f0012) (w 0xd94520802c80cf 0x120c06987770146 0x21e00380190586 0x1a051c85909c9)))))) (q (q (q (q (q (w 0x11ec05140b98316 0x3dc016844f09f6 0x2e420e827d062a 0x278435d84b9010e) (w 0x1e7c42f84db031e 0x8c0b480470586 0x14e430f8009048a 0x3d448584170d22)) (q (w 0x19c0138019000e 0x68c031402d801e 0x18e00481450c4a 0x70c26580250951) (w 0x18c19486310b86 0x127c07a890b0a2e 0x18a012c009040a 0x2b2031c49f0a2e))) (q (q (w 0x218c318870b0df2 0xca418283070606 0x81401b802500c6 0x9140238067005a) (w 0x177429c862d0012 0x64007800708b2 0xc4794025804e 0x1774161821d14c6)) (q (w 0x1eb422c85990be2 0x8b2001c019151e 0x19434584fb00a6 0x714066831501ee) (w 0x19fc02f801500da 0x97c13e88630c62 0xc24f80370316 0x224441f818d0056)))) (q (q (q (w 0x1eb43ff87ed151e 0x17742cc890b004a 0x2422c80f508e2 0x1c02b8019001e) (w 0x232001c047004e 0x1e940a0800b0c52 0x2e00180270586 0xb1c039806d0379)) (q (w 0x1c2c10281cd0bb2 0x1d5422a87111182 0x105c301810b0016 0x98c13084590be2) (w 0x9c00c80031156 0xc455825f0ce6 0xc1c08b400f800e 0x3c3d680030216))) (q (q (w 0x11642f8800a801f 0x5607581088017 0x2adc0e685b100d5 0x5405a862510a2) (w 0x11c013800b08aa 0x180c0078169088e 0x11642f885dd082e 0x244a005c0190006)) (q (w 0x1794246847909f6 0x272c23d8455002a 0x242c005859b0972 0x9c20b80f50c06) (w 0x3c04980230032 0x3c0cd80070006 0xa2c18540038006 0x46c163822704c6))))) (q (q (q (q (w 0x2e22c85f10216 0x3e0ff826110a9 0x14342bf840f0859 0x5626482210452) (w 0x120c25783710dad 0x1c00184c90032 0x13c0248188804b 0x9e01e86a50ca6)) (q (w 0x190c47880490d35 0x11642f8800700ae 0x91400186a50ca6 0x9e0138293007a) (w 0xc0bd812d0125 0x20a2013c03d004e 0x1bd40ce82b70aa2 0x641618487004e))) (q (q (w 0x6601e80230006 0xd0c36b4025804a 0x9c24e81aa804f 0xf400c84c9004a) (w 0x29a001c0070006 0x18b422c85f1003a 0x209c36940078a72 0x76095871e8033)) (q (w 0x243a012c003000a 0x3b4055402b8006 0xc8c00188a6805b 0xc01c89db0072) (w 0xe622a81f0806f 0x4ac01ec0030f02 0xf401b4047806e 0x76001801c8093)))) (q (q (q (w 0x2b14027c655008d 0x3ca029c049000a 0x14c02783230bfe 0xde01b80470092) (w 0x663b880750031 0x1cdc3948aaf0521 0x11540c04047800a 0x11c0e380368093)) (q (w 0xc01b80e50646 0x11c0428036808f 0x11e01b804702f6 0xdc02380030545) (w 0x1422a803a806f 0x13e3088728808f 0x1c8402389650ded 0x11431c4047800a))) (q (q (w 0x1b412885650652 0x3642cf80010406 0x18b42ee88870136 0xc29c845909ae) (w 0x1ca40268011048a 0x1c84001871f0e6e 0x1cbc01280470e32 0x1430880f9000a)) (q (w 0x12602487c88023 0x572008c0470022 0xcb425c848304be 0x180c01b859b024a) (w 0x1360028737082e 0x120c1028313096d 0x132029c023112a 0x13600287290046))))))))) (q (q (q (q (q (q (q (w 0x120c02981df0961 0xca42cd81250972 0x1c7c3908037009a 0x1439b87290006) (w 0x98413185e0809b 0x21440cc82b3013a 0x79c31840538c4a 0xc14181832903aa)) (q (w 0x177421f859b00a6 0x13403d820508b2 0x1c6439087370006 0x1844002849f0e56) (w 0x440128047000a 0xb2002c0470092 0x109c008c0030222 0xf40084025800a))) (q (q (w 0x1064008402d8256 0x17fc00c403d800a 0x165c02585390b2e 0xb401280050a72) (w 0x4601e81430022 0x2cc3984019803a 0x156c01b8517020a 0x1cbc39587190e42)) (q (w 0x9624480f51216 0x140088019016e 0x14012801c8033 0x126c28c40258022) (w 0x27c13d805d0a0e 0x23c40dd850f135e 0x1ac43908005006e 0x50c397801d08ba)))) (q (q (q (w 0x11c430d80f5115e 0x1a7a00cc0110032 0x4400c8729004a 0x26bc41b4019800a) (w 0x1400c803711e2 0x17fc02c40118022 0xdc00280110ca2 0x1e0401c802a800b)) (q (w 0xa8c00283230006 0x14f2001c0050006 0xb94001400587fe 0x6618780028023) (w 0xa00ec30d0005 0x4c400140258db2 0xb617f80028057 0xa01bc31b0005))) (q (q (w 0xc7c00140398ed2 0x11e17b8002807b 0xa024c2f90005 0x28f4001404b854e) (w 0x14e09c8002809b 0xc2a02ec7590005 0x4409140638022 0x19e32c800280cb)) (q (w 0xa035c7450005 0x4414c400385ba 0x1ce008815480db 0x1da03dc0110ccd) (w 0x4400540778022 0x26c493853a8017 0x962008c0cb0132 0x1ccc3978737155e))))) (q (q (q (q (w 0x21e4558736810b 0xe2049c6430f11 0x19a453340998946 0x1cc0ac409b8e66) (w 0x7a407d40738862 0x39401c817d02ea 0x27c0f4872e813f 0x1a94301888d0b26)) (q (w 0x39401c841708e2 0x91406a802e813f 0x1cbc4ac87368147 0x164c04d809f0146) (w 0x107c23886a51092 0xe404c824501ca 0x29e03a86328147 0xe2055c2870059))) (q (q (w 0x21ec03940ad8caa 0x1ccc3ad85390b2e 0x2b401c88050f26 0xc2408e40b389be) (w 0x42c131801101a2 0x5c005811b045e 0x202407a813d0d0a 0x1e4c40286690166)) (q (w 0x2b43ad87f70e66 0x83c03e400b8072 0x11c444684170c06 0x5ec04486a50b26) (w 0x54c41040b381ca 0x2cc004813d07f2 0x14bc4c383eb0ec2 0x2af4044844f039a)))) (q (q (q (w 0x394122802302f6 0x2607a868500fa 0x1cc40e689430279 0x2401c40b38e5e) (w 0xe32004c0a30016 0x122448185030092 0x3ea024c0090017 0x92c21880c30baa)) (q (w 0xe453181cd1156 0x2d603a85d88147 0x98c1fc84910239 0x18cc039801101a2) (w 0x1a1c29c85970862 0x68435285930bbe 0x2de124811a80e7 0x952039c0b500e6))) (q (q (w 0x280c068811d00de 0x22ac0f182cb052a 0x201c4018a61058e 0x177c03987530fde) (w 0x11c444680570146 0x28e01c86a50b26 0x21d427d897d0719 0x1ff205ac4170c06)) (q (w 0x1b429b40b9848e 0x47400085490bc6 0x92421880110036 0x1a9434384170c06) (w 0x12ac3c882070e7a 0x1e2c05c84a70982 0x11c4424892708b2 0x1e4405a811b0f1e)))))) (q (q (q (q (q (w 0xe4051878f0f2e 0xc040fd80aa80db 0x42c0e680b5058e 0x1b4397871f0e62) (w 0x2402486a50b26 0x97c57140498072 0x1b6234849b0236 0x1bb2051c1cd00e5)) (q (w 0x13dc2c680d50426 0x5c431a40a38146 0x21d416b81cf072e 0x2ae238888d04aa) (w 0x4f4195835701b9 0x98c13080ab048e 0x1d408d80970042 0x249c3c8862709ee))) (q (q (w 0x145c051873d0f1e 0x25e23888490ab6 0x25c38f80571199 0xe4024855b00da) (w 0xe2024c0090912 0x25f4016406d80ea 0x30204bc62306fe 0x28e567816f02ea)) (q (w 0x91407280d50c5d 0x28c01c86a50b26 0x2a05ac0490157 0x2e244806b11e2) (w 0xb2c067811d002d 0x1cac38c85df130a 0x1a942c984711092 0x1ae0e6813d06b2)))) (q (q (q (w 0x1cbc005877d0e61 0x12412280e5016a 0x232004c0090072 0x164c0e6840f14ce) (w 0x2012005c0390d4a 0x134284800b10c2 0x105c30180090132 0x2184399400b8072)) (q (w 0xe420b86030016 0x2c32a87928017 0x19ac251400b8072 0x2401c800b0032) (w 0x1260e686308017 0x136238888d04a1 0x32c1628193029d 0x92c218846b02b2))) (q (q (w 0x14e42cb86170396 0xf9204cc6a50d0e 0x954034806f0362 0x1a9444685930132) (w 0x27e42df847f08e2 0xabc01c811b1406 0x1fbc3a984df0012 0x92421840698e5e)) (q (w 0x15fc37680c30236 0xe403481fb05f6 0x15e2034c72f0912 0x96c0fb854507ba) (w 0x240c2818695149a 0xe403488070032 0x2c00481b70912 0x26606583e480d3))))) (q (q (q (q (w 0x1a540fd825f0091 0x122401c80691206 0x1c1412840698016 0x240c34a81fb04be) (w 0xe40348471111a 0xa92005c00b0912 0x10c40ff8207038a 0x11c4446804d04a6)) (q (w 0x264037406980ea 0xabc034406f8496 0xcba034c7ef0ea6 0x5640d8810300c6) (w 0x98c130806f0862 0x200c0348a0313f2 0xabc3a987ef0e5e 0x180c29c85970012))) (q (q (w 0x2c3528593082e 0x9d401640698072 0x1a942c9804903f6 0x472016c019039a) (w 0xb2c00b82950036 0x1cac398813d058e 0xb413180730e32 0x241578069039a)) (q (w 0xe400586a50b26 0x7fc0088196805b 0x1341298431040e 0x1a943438471111a) (w 0x1e3c3c582af0e0a 0x12aa024c7910e3e 0x8409b81970036 0x165c21881590022)))) (q (q (q (w 0x1a1c23888490a72 0x5c25540118d4a 0x280c008824b0492 0x249c3c8804904c2) (w 0x1cf43c5878f0e3e 0x2c2388849005a 0x2e00482af0072 0x4601c80a70145)) (q (w 0x22342c9803f0289 0x4439784710d4a 0x2c26f80e50072 0x91400880b2805b) (w 0x2c072802d0072 0x73443f86a48023 0xb612280390146 0x15fa01fc0ab0015))) (q (q (w 0x7405d873707fa 0x18443948abd024a 0x1ac42c982cb05ea 0x1cbc0e682650d4a) (w 0x8c0048039007e 0x76008800b01ca 0x734007806b03d9 0x1cac3978731118e)) (q (w 0x2234424802d0e32 0xe4008801d08e2 0x3941228009055e 0x162008c5170016) (w 0x28c397401d8622 0x4404f807c805b 0x4da01fc00b09be 0x6cc1ac87370132))))))) (q (q (q (q (q (q (w 0x22840578491097e 0x2a34007813d040e 0x73404d809f1582 0x164c00c802d0cd6) (w 0x11c4352888d1092 0x9140728011007e 0xe400482af0016 0x2e313871e8013)) (q (w 0x4601c84390011 0x6608086270071 0x180c43081730e65 0xe4008802d882e) (w 0x5e00b813c8023 0x4da01fc1cd016e 0xb1c16582950036 0x177c01f82531406))) (q (q (w 0x81c22c85f10bba 0x1cc40e6813d002e 0x6439787190e56 0x2c00880390012) (w 0x2e01c80090202 0x99c2ef87f71405 0x9541298207026e 0x10c406880cb0be2)) (q (w 0xe422c85dd01c2 0xd2c077855c8023 0x10842cd85b2802f 0x11bc00b84b50972) (w 0x70c43081150de2 0x187420b86030022 0x35404680c30a72 0xe404080390862)))) (q (q (q (w 0x1a7415780968023 0x13ec27384e9008a 0xcbc266830109ea 0x15c0e182470962) (w 0x98c130825f0202 0x37c05040178072 0xcf419f866f0c42 0x6c4000869d092a)) (q (w 0x9542ef8207023a 0x46c1308263002e 0x180c24180110a2e 0x1a9434385f1082e) (w 0x34406580f51216 0x56401c85dd01c2 0x10c406a845910a6 0x3ac00687e68003))) (q (q (w 0x1bbc199880b04be 0x30c00084170c06 0x120c01c80150862 0x6005806d0022) (w 0x4006c0ad0e65 0x57c51f8a1a8023 0x91c25884e9099a 0xe439884830386)) (q (w 0x5e12f84f509f6 0x47406384970da9 0x5c12a82c7052a 0x1cac2e186f70612) (w 0x242c22c85f10bba 0x98c02b873101ea 0xc0412f84610072 0xbd42ea804e8033))))) (q (q (q (q (w 0x97c293810b0032 0x1ac42418015010e 0x180c02b88cd136a 0x2c0008039082e) (w 0x5c16540198022 0x242c22c85f10032 0x149c085830101ea 0x120c00a808704be)) (q (w 0x15c46689b50d62 0x401c84170c06 0x13a2008c0110016 0x4c50182950082) (w 0xb2c2ef82c709f6 0x97c125824909ea 0x5408580870602 0x1cac38c84830016))) (q (q (w 0x3d448584590be2 0x4401c80010e62 0x1fc2128001001a 0x2e01c82170003) (w 0x46c13385d50229 0x400580390862 0x601c800b00ea 0x2005c4f70071)) (q (w 0x15542854001806e 0x72c032829507de 0x13412980430386 0x165c06a8a690c7a) (w 0x11642ee85390c5a 0x3612286a50d0e 0x3540bd8955130d 0x107c0004011848a)))) (q (q (q (w 0x10cc00680e48027 0x5f403e8267047a 0x11642ee80af02de 0x2006c0390002) (w 0x1a94006802f0022 0x412280e501aa 0x9c40df8482801b 0x1e414f40118992)) (q (w 0x47c01187c90022 0x1a9411e824501ca 0x6a2006c00d0002 0x39406a800d12aa) (w 0x2006c001048a 0x24080803902a2 0x257a006c037001a 0x244114821903d6))) (q (q (w 0x12d41a581848023 0x14e431683eb035a 0xe44968010802b 0x6dc019802302d2) (w 0x1c9c3e48211002a 0x1774146849900be 0x12e429c861d08b2 0x4c1338245069e)) (q (w 0x1ca401c8733155e 0x15fa008c00d0002 0x44018808b00b6 0x2af410881690932) (w 0x1774146805f0f92 0x12e429c861d08b2 0x1ca45578001069e 0xe4006873304ce)))))) (q (q (q (q (q (w 0x4414887368023 0xdc0068729155e 0x8c01580948023 0x4c01b80088027) (w 0x440068001157a 0x2400e80008013 0x61b480008013 0xf400084550011)) (q (w 0x2633480f08003 0x99c006c075086d 0x154c26783388023 0x1e1a009c1210476) (w 0x5622a86ff020e 0x13dc05e85eb003d 0x2a00bc0010072 0x1f2400bc01705ea))) (q (q (w 0x5a00cc7c90076 0x1cda00bc019038e 0x1cba003c69f000e 0x18a40468007105a) (w 0x5c38f86d50002 0x1e01e80370032 0x140c39480350e6d 0x662108006802f)) (q (w 0x121401b80390026 0x14c01240138002 0x12141fb81f90052 0x400981190002) (w 0x6e07380068027 0xe4399887b0011 0x7616980068013 0x23401c80d50021)))) (q (q (q (w 0x4404287288023 0x4c00e808d0012 0x20ec04640098036 0x1e3c3828267042a) (w 0x1e2423187970f26 0x6c00980390012 0x2b5c07485ea8013 0x41fb808f00a6)) (q (w 0x195c2b04011800e 0x201c05489e1001a 0x1a4c03a86710bf2 0x3606a82330b5a) (w 0x225c00683530811 0x35401c82330b5a 0x240088517011a 0x17ba006c0130036))) (q (q (w 0xe406a800d0ae2 0x4c0048011011a 0x3600d8009002e 0x97c13282570d71) (w 0x34281811b0072 0x232004c0370012 0xc3c9800d8732 0xdc05680390e66)) (q (w 0x19c24c86be8023 0x140c00080510e2a 0x18400080548027 0x2600880090026) (w 0x4604680d50015 0xdc00440138032 0x4200bc4470013 0xe400a80090c52))))) (q (q (q (q (w 0xe40168009002e 0x2940034009806e 0x24328810d0023 0x208c14240158002) (w 0x3940be80150112 0x1644ae8011048a 0x5601c80090ca2 0x540ee85690e5d)) (q (w 0x4414f805912ba 0x39400086510072 0xdc22a8009048a 0x15fa004c0090ca2) (w 0x462648007004e 0x1bd402584210009 0x1c2002c0070002 0x4401c87930002))) (q (q (w 0x4424380048023 0x2400d80130f12 0x1c7c02b88f0800b 0x32002c0050162) (w 0xe01c86550006 0x1e243cb82150c19 0xb42001c0050006 0xb42008c001008e)) (q (w 0xfdc00885410ad6 0xc01c800d0002 0xe40068001003e 0x78c03d4003921e) (w 0x287c00782c7065e 0x1d343f387e50ae2 0x32c02b85d50fc2 0x105c301800b0946)))) (q (q (q (w 0x11c444686a50b26 0x121c000805d0072 0x243c00280030012 0x20a001c0370076) (w 0xc07286510002 0x8447381468003 0x18f404e80650712 0x72c2b884710c36)) (q (w 0x1d340498a670386 0x4fc44a843302fa 0x1a942c980d50ca2 0x2401c85390b2e) (w 0x16001824501ca 0x18c11581ff157d 0x180c01c860f0562 0x2e3a687e1082e))) (q (q (w 0x714005805912b9 0x22540be809314ce 0x3d44858651027e 0x2401c86a50b26) (w 0x14001824501ca 0x130c15a8076800b 0x194409f895d0c1e 0x105c301872b0e32)) (q (w 0xe42cd843f0a8a 0x414f80050012 0xdc00180590006 0x407580068003) (w 0x7a 0x0 0x0 0x0)))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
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
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h28 h32 h39 h55 h59 h61 h95 h96 h97 h108 h110 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u106 := (R u110 (R u108 (R u98 Z2154 98) 108) 110)
  have u44 := (R u108 Z2223 108)
  have u46 := (R u110 Z2329 110)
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
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4150,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1032,(R (R Z2115 u97 97) u106 106),Z3613⟩,⟨Z380,(R Z1230 u96 96),Z2512,Z3831⟩,⟨Z618,Z1500,(R Z2779 u62 62),Z3945⟩,⟨Z790,Z1852,Z3317,Z4034⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1077 18),(R u108 Z2259 108),Z3703⟩,⟨(R u1 Z426 1),Z1268,Z2598,Z3881⟩,⟨Z640,(R u127 (R u95 Z1597 95) 127),(R Z2883 u55 55),Z3965⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1937 98),Z3428,Z4057⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1121 82),(R u110 Z2309 110),Z3760⟩,⟨Z517,Z1337,Z2656,Z3908⟩,⟨(R Z694 u46 46),(R u34 (R Z1729 u2 2) 34),(R (R Z2961 u123 123) u125 125),Z3985⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R u39 Z1984 39) u55 55),Z3495,Z4114⟩⟩,⟨⟨Z302,(R u32 Z1184 32),(R u63 Z2392 63),Z3800⟩,⟨Z542,(R Z1443 u96 96),Z2710,Z3926⟩,⟨(R u95 Z756 95),Z1782,(R (R (R Z3094 u28 28) u44 44) u59 59),Z4012⟩,⟨Z964,(R Z2059 u103 103),Z3553,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4158,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1043,(R (R Z2191 u44 44) u59 59),Z3618⟩,⟨Z400,Z1236,(R Z2538 u97 97),Z3845⟩,⟨Z624,(R u32 Z1512 32),(R u126 Z2787 126),Z3952⟩,⟨(R u32 Z794 32),(R u39 Z1868 39),Z3323,Z4041⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1089 18),(R u108 Z2269 108),Z3719⟩,⟨(R u65 Z447 65),Z1282,(R (R Z2619 u55 55) u59 59),Z3885⟩,⟨Z648,(R u32 Z1620 32),(R (R Z2909 u119 119) u128 128),Z3972⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1944 98),Z3460,Z4061⟩⟩,⟨⟨(R u65 Z233 65),Z1132,(R u110 Z2359 110),Z3765⟩,⟨Z522,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2678,Z3912⟩,⟨(R u110 Z715 110),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u106 106),Z2969,Z3997⟩,⟨Z926,(R u39 Z2016 39),Z3505,Z4118⟩⟩,⟨⟨Z314,Z1192,(R u63 (R u39 Z2399 39) 63),Z3806⟩,⟨Z547,Z1453,(R (R Z2724 u55 55) u61 61),Z3932⟩,⟨Z777,Z1799,(R u126 (R u110 Z3220 110) 126),Z4018⟩,⟨(R u18 Z983 18),Z2074,Z3574,Z4137⟩⟩⟩,⟨⟨⟨⟨Z88,Z4165,Z88,Z88⟩,Z1053,(R u108 Z2200 108),Z3635⟩,⟨Z404,Z1247,(R u34 (R u18 Z2557 18) 34),Z3858⟩,⟨Z630,(R u126 Z1535 126),Z2795,Z3956⟩,⟨Z799,(R (R Z1901 u97 97) u103 103),Z3328,Z4045⟩⟩,⟨⟨Z172,(R u82 Z1107 82),(R u108 (R Z2275 u106 106) 108),Z3733⟩,⟨Z455,(R u18 Z1293 18),(R (R Z2642 u119 119) u123 123),Z3897⟩,⟨Z654,(R u32 (R Z1630 u31 31) 32),Z2920,Z3976⟩,⟨(R u18 Z891 18),(R u39 Z1962 39),Z3465,Z4083⟩⟩,⟨⟨Z244,(R (R Z1153 u31 31) u55 55),(R u126 (R u110 Z2369 110) 126),Z3786⟩,⟨Z529,(R u95 Z1384 95),Z2682,Z3916⟩,⟨Z726,Z1754,(R u126 Z2992 126),Z4002⟩,⟨Z937,(R u39 Z2021 39),Z3531,Z4122⟩⟩,⟨⟨(R u39 Z318 39),(R u32 Z1202 32),(R (R Z2456 u44 44) u46 46),Z3813⟩,⟨Z556,(R (R Z1470 u31 31) u61 61),(R (R Z2747 u119 119) u125 125),Z3936⟩,⟨Z781,(R u108 (R u98 Z1827 98) 108),(R u63 Z3235 63),Z4025⟩,⟨(R u82 Z1008 82),Z2083,Z3579,Z4142⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1070,(R u108 Z2255 108),Z3680⟩,⟨(R u1 Z420 1),Z1256,(R u98 (R u82 Z2583 82) 98),Z3866⟩,⟨Z634,(R Z1547 u96 96),Z2872,Z3961⟩,⟨Z814,(R u34 Z1912 34),Z3339,Z4051⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1114 82),(R (R Z2299 u46 46) u61 61),Z3739⟩,⟨Z491,(R u82 Z1319 82),Z2647,Z3901⟩,⟨Z664,(R u34 (R u1 Z1668 1) 34),(R (R Z2935 u59 59) u61 61),Z3981⟩,⟨(R u82 Z909 82),(R (R u39 Z1979 39) u55 55),Z3488,Z4093⟩⟩,⟨⟨Z287,(R u95 Z1160 95),(R u110 (R Z2377 u106 106) 110),Z3792⟩,⟨Z533,Z1429,Z2696,Z3921⟩,⟨(R Z748 u31 31),Z1766,(R Z3015 u106 106),Z4008⟩,⟨Z952,Z2054,Z3540,Z4127⟩⟩,⟨⟨Z331,Z1218,(R u110 (R u108 Z2472 108) 110),Z3826⟩,⟨Z565,(R u95 Z1475 95),(R (R Z2752 u119 119) u125 125),Z3941⟩,⟨(R u32 Z785 32),(R u98 Z1837 98),(R u63 (R u32 Z3271 32) 63),Z4029⟩,⟨(R u82 Z1012 82),Z2103,Z3594,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4153,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1037,(R u34 Z2125 34),Z3614⟩,⟨Z382,(R Z1232 u96 96),Z2513,Z3833⟩,⟨Z620,(R u32 Z1501 32),(R u126 Z2781 126),Z3947⟩,⟨(R u32 Z791 32),(R u39 Z1854 39),Z3318,Z4036⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1081 18),(R u108 Z2266 108),Z3704⟩,⟨(R u65 Z440 65),Z1271,Z2604,Z3882⟩,⟨Z643,(R u127 (R u95 Z1598 95) 127),(R Z2884 u55 55),Z3967⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1938 98),Z3434,Z4058⟩⟩,⟨⟨(R u1 Z211 1),Z1126,(R (R Z2328 u111 111) u125 125),Z3762⟩,⟨Z518,Z1341,Z2665,Z3909⟩,⟨(R Z695 u46 46),(R u98 Z1735 98),(R (R Z2964 u123 123) u125 125),Z3986⟩,⟨Z917,Z2011,Z3496,Z4115⟩⟩,⟨⟨Z305,(R u32 Z1187 32),(R u63 Z2394 63),Z3801⟩,⟨Z543,(R Z1445 u96 96),Z2719,Z3929⟩,⟨(R u95 Z762 95),Z1792,(R (R (R Z3096 u28 28) u44 44) u59 59),Z4013⟩,⟨Z970,Z2064,Z3559,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4160,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1044,(R (R Z2193 u44 44) u59 59),Z3619⟩,⟨Z401,Z1239,(R Z2539 u97 97),Z3848⟩,⟨Z625,(R Z1525 u62 62),(R u126 Z2788 126),Z3953⟩,⟨Z795,Z1886,Z3324,Z4042⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1094 18),(R u108 (R Z2270 u106 106) 108),Z3721⟩,⟨(R u65 Z449 65),Z1283,(R (R Z2620 u55 55) u59 59),Z3886⟩,⟨Z650,(R u32 (R (R Z1627 u28 28) u31 31) 32),(R (R Z2910 u119 119) u128 128),Z3973⟩,⟨(R u82 (R u65 Z864 65) 82),(R u110 (R u98 Z1948 98) 110),Z3462,Z4062⟩⟩,⟨⟨(R u65 Z237 65),Z1135,(R u126 (R u110 Z2363 110) 126),Z3773⟩,⟨Z524,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2679,Z3913⟩,⟨Z718,Z1746,Z2981,Z3998⟩,⟨Z934,(R u39 Z2017 39),Z3517,Z4119⟩⟩,⟨⟨(R u39 Z315 39),(R u32 Z1197 32),(R u63 Z2401 63),Z3808⟩,⟨Z548,Z1455,(R (R Z2726 u55 55) u61 61),Z3933⟩,⟨Z778,(R u34 Z1802 34),(R u126 (R u110 Z3222 110) 126),Z4020⟩,⟨(R u82 Z997 82),Z2076,Z3575,Z4138⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1058,Z2211,Z3639⟩,⟨Z405,Z1248,(R u34 (R u18 Z2560 18) 34),Z3860⟩,⟨Z631,(R u126 Z1536 126),(R u126 Z2799 126),Z3957⟩,⟨Z804,Z1905,Z3333,Z4046⟩⟩,⟨⟨Z184,(R u82 Z1108 82),Z2276,Z3735⟩,⟨Z460,(R u18 Z1297 18),(R Z2644 u123 123),Z3898⟩,⟨Z657,(R u32 (R (R Z1631 u28 28) u31 31) 32),Z2922,Z3977⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z1965 39),Z3467,Z4085⟩⟩,⟨⟨Z247,(R (R Z1154 u31 31) u55 55),(R u110 Z2370 110),Z3787⟩,⟨Z530,Z1423,Z2690,Z3918⟩,⟨Z729,(R u39 Z1763 39),Z2995,Z4005⟩,⟨Z940,Z2051,Z3536,Z4124⟩⟩,⟨⟨(R u39 Z319 39),Z1205,(R (R Z2458 u44 44) u46 46),Z3816⟩,⟨Z557,(R (R Z1471 u31 31) u61 61),(R (R Z2748 u119 119) u125 125),Z3937⟩,⟨Z782,(R u98 Z1828 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4026⟩,⟨(R u82 Z1009 82),Z2086,Z3589,Z4143⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1072,(R u108 Z2256 108),Z3684⟩,⟨(R u1 Z421 1),Z1259,(R u98 (R u82 Z2586 82) 98),Z3868⟩,⟨Z637,(R u127 (R u95 Z1592 95) 127),Z2878,Z3962⟩,⟨(R Z826 u96 96),(R u34 Z1917 34),Z3341,Z4054⟩⟩,⟨⟨Z194,(R u82 Z1115 82),(R (R Z2300 u46 46) u61 61),Z3741⟩,⟨Z497,(R u82 Z1323 82),Z2652,Z3902⟩,⟨Z669,(R u34 (R u1 Z1669 1) 34),(R (R Z2938 u59 59) u61 61),Z3982⟩,⟨(R u82 Z910 82),(R u39 Z1980 39),Z3489,Z4095⟩⟩,⟨⟨Z288,Z1161,(R u63 Z2385 63),Z3793⟩,⟨Z534,Z1436,Z2697,Z3922⟩,⟨(R Z749 u31 31),Z1770,Z3071,Z4009⟩,⟨Z961,Z2055,Z3542,Z4128⟩⟩,⟨⟨(R Z349 u103 103),Z1224,Z2488,Z3828⟩,⟨(R (R Z590 u28 28) u44 44),Z1478,Z2753,Z3942⟩,⟨Z786,(R u108 (R u98 Z1839 98) 108),(R u63 Z3272 63),Z4030⟩,⟨Z1023,Z2106,Z3595,Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4154,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1038,Z2170,Z3616⟩,⟨Z383,(R Z1233 u96 96),Z2525,Z3835⟩,⟨Z621,(R u32 Z1502 32),Z2782,Z3950⟩,⟨Z792,(R u39 Z1866 39),Z3319,Z4039⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1083 18),(R u108 Z2267 108),Z3716⟩,⟨(R u65 Z441 65),Z1277,(R (R Z2615 u55 55) u59 59),Z3883⟩,⟨Z645,(R u127 (R u95 Z1599 95) 127),(R (R Z2906 u119 119) u128 128),Z3970⟩,⟨(R u18 (R u1 Z840 1) 18),(R u110 (R u98 Z1942 98) 110),Z3445,Z4059⟩⟩,⟨⟨(R u1 Z212 1),Z1129,(R u110 Z2357 110),Z3763⟩,⟨Z519,Z1355,Z2670,Z3910⟩,⟨(R u110 Z701 110),(R u98 Z1737 98),Z2965,Z3995⟩,⟨Z922,(R u39 Z2013 39),Z3498,Z4116⟩⟩,⟨⟨(R u39 Z309 39),(R u32 Z1190 32),(R u63 (R u39 Z2396 39) 63),Z3803⟩,⟨Z544,Z1447,(R (R Z2721 u55 55) u61 61),Z3930⟩,⟨(R u95 Z767 95),(R (R Z1794 u97 97) u103 103),(R u108 Z3111 108),Z4014⟩,⟨(R u18 Z971 18),Z2065,Z3560,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4162,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1046,(R (R Z2195 u44 44) u59 59),Z3620⟩,⟨Z402,Z1242,Z2541,Z3849⟩,⟨Z626,Z1532,(R u126 Z2793 126),Z3954⟩,⟨(R u32 Z796 32),Z1898,Z3325,Z4043⟩⟩,⟨⟨(R u65 Z130 65),Z1100,(R u108 (R Z2271 u106 106) 108),Z3722⟩,⟨(R u65 Z450 65),Z1287,Z2623,Z3895⟩,⟨Z651,(R u32 (R (R Z1628 u28 28) u31 31) 32),(R Z2911 u128 128),Z3974⟩,⟨(R u82 (R u65 Z866 65) 82),(R u110 (R u98 Z1949 98) 110),Z3463,Z4063⟩⟩,⟨⟨(R u65 Z238 65),Z1141,(R u110 Z2364 110),Z3774⟩,⟨Z525,(R (R Z1367 u31 31) u59 59),Z2680,Z3914⟩,⟨Z724,(R u39 Z1751 39),(R Z2990 u62 62),Z3999⟩,⟨Z935,(R u39 Z2019 39),Z3521,Z4120⟩⟩,⟨⟨(R u39 Z316 39),(R u32 Z1199 32),(R u63 (R u39 Z2402 39) 63),Z3809⟩,⟨Z551,Z1464,Z2736,Z3934⟩,⟨Z779,(R u34 Z1811 34),(R u126 (R u110 Z3223 110) 126),Z4023⟩,⟨(R u82 Z1000 82),Z2077,Z3577,Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1059,(R (R Z2222 u111 111) u123 123),Z3641⟩,⟨Z406,Z1251,(R u34 (R u18 Z2561 18) 34),Z3861⟩,⟨Z632,(R u126 Z1545 126),Z2802,Z3958⟩,⟨Z805,(R u34 Z1906 34),Z3335,Z4047⟩⟩,⟨⟨Z185,(R u82 Z1109 82),Z2294,Z3737⟩,⟨Z472,(R u18 Z1306 18),(R (R Z2645 u119 119) u123 123),Z3899⟩,⟨Z659,(R u34 (R u1 Z1663 1) 34),(R (R Z2933 u59 59) u61 61),Z3978⟩,⟨(R u82 Z906 82),(R u39 Z1971 39),Z3469,Z4088⟩⟩,⟨⟨Z275,(R (R Z1155 u31 31) u55 55),(R u126 (R u110 Z2371 110) 126),Z3789⟩,⟨Z531,Z1424,Z2691,Z3919⟩,⟨Z735,(R u39 Z1764 39),(R u126 Z2998 126),Z4006⟩,⟨Z941,Z2052,Z3538,Z4125⟩⟩,⟨⟨(R u39 Z320 39),Z1212,(R Z2459 u46 46),Z3817⟩,⟨Z558,(R (R Z1473 u31 31) u61 61),(R (R Z2750 u119 119) u125 125),Z3938⟩,⟨(R u32 Z783 32),(R u98 Z1829 98),(R u63 Z3269 63),Z4027⟩,⟨(R u82 Z1010 82),Z2088,Z3591,Z4144⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1075,(R u108 Z2257 108),Z3686⟩,⟨(R u1 Z423 1),Z1260,(R u98 (R u82 Z2587 82) 98),Z3875⟩,⟨Z638,(R u127 (R u95 Z1594 95) 127),(R Z2880 u55 55),Z3963⟩,⟨Z830,(R u98 Z1932 98),Z3422,Z4055⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1119 82),(R Z2302 u61 61),Z3756⟩,⟨Z512,(R u82 Z1325 82),Z2653,Z3904⟩,⟨Z670,(R u34 Z1724 34),(R (R Z2959 u123 123) u125 125),Z3983⟩,⟨(R u82 Z912 82),(R (R u39 Z1982 39) u55 55),Z3491,Z4097⟩⟩,⟨⟨Z289,(R Z1178 u119 119),(R u63 Z2388 63),Z3794⟩,⟨Z539,Z1440,Z2699,Z3923⟩,⟨(R Z750 u31 31),Z1780,(R (R Z3092 u44 44) u59 59),Z4010⟩,⟨Z962,Z2056,Z3543,Z4129⟩⟩,⟨⟨(R Z352 u103 103),Z1227,Z2499,Z3829⟩,⟨(R u108 Z600 108),(R u95 Z1484 95),Z2756,Z3943⟩,⟨(R u32 Z787 32),(R u108 (R u98 Z1840 98) 108),(R u63 (R u32 Z3273 32) 63),Z4031⟩,⟨Z1025,Z2109,Z3596,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4156,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1039,Z2185,Z3617⟩,⟨Z386,Z1235,(R Z2537 u97 97),Z3837⟩,⟨Z622,(R u32 Z1503 32),Z2783,Z3951⟩,⟨(R u32 Z793 32),(R u39 Z1867 39),Z3321,Z4040⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1087 18),(R u108 Z2268 108),Z3718⟩,⟨(R u65 Z446 65),Z1280,(R (R Z2616 u55 55) u59 59),Z3884⟩,⟨Z646,(R (R u95 Z1600 95) u96 96),(R (R Z2907 u119 119) u128 128),Z3971⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1943 98),Z3452,Z4060⟩⟩,⟨⟨(R u1 Z213 1),Z1130,(R u126 (R u110 Z2358 110) 126),Z3764⟩,⟨Z520,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2673,Z3911⟩,⟨(R u110 Z706 110),(R u98 Z1740 98),Z2968,Z3996⟩,⟨Z924,(R u39 Z2014 39),Z3500,Z4117⟩⟩,⟨⟨(R u39 Z310 39),(R u32 Z1191 32),(R u63 Z2398 63),Z3805⟩,⟨Z545,Z1452,(R (R Z2722 u55 55) u61 61),Z3931⟩,⟨(R Z772 u111 111),(R (R Z1795 u97 97) u103 103),(R (R Z3119 u123 123) u128 128),Z4017⟩,⟨(R u18 Z974 18),Z2070,Z3572,Z4136⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4163,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1048,(R Z2196 u59 59),Z3632⟩,⟨Z403,Z1245,(R u34 (R u18 Z2551 18) 34),Z3854⟩,⟨Z628,(R u126 Z1533 126),(R u126 Z2794 126),Z3955⟩,⟨(R u32 Z797 32),(R (R Z1900 u97 97) u103 103),Z3327,Z4044⟩⟩,⟨⟨Z139,(R u82 Z1103 82),(R u108 (R Z2273 u106 106) 108),Z3724⟩,⟨(R u65 Z452 65),Z1288,(R (R Z2641 u119 119) u123 123),Z3896⟩,⟨Z652,(R u32 (R (R Z1629 u28 28) u31 31) 32),Z2912,Z3975⟩,⟨(R u18 Z890 18),(R u39 Z1959 39),Z3464,Z4081⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1151 u31 31) u55 55),(R u126 (R u110 Z2365 110) 126),Z3784⟩,⟨Z528,(R u95 Z1368 95),Z2681,Z3915⟩,⟨Z725,(R u39 Z1752 39),(R Z2991 u62 62),Z4000⟩,⟨Z936,(R u39 Z2020 39),Z3524,Z4121⟩⟩,⟨⟨Z317,(R u32 Z1200 32),Z2435,Z3810⟩,⟨Z554,(R (R Z1469 u31 31) u61 61),Z2745,Z3935⟩,⟨(R u32 Z780 32),(R u98 Z1826 98),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4024⟩,⟨(R u82 Z1007 82),Z2080,Z3578,Z4141⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1065,(R u108 Z2254 108),Z3642⟩,⟨(R u1 Z417 1),Z1254,(R u98 (R u82 Z2577 82) 98),Z3863⟩,⟨Z633,(R u126 Z1546 126),Z2859,Z3959⟩,⟨Z808,(R u34 Z1911 34),Z3337,Z4048⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1113 82),(R (R Z2297 u46 46) u61 61),Z3738⟩,⟨Z486,(R u82 Z1316 82),(R (R Z2646 u119 119) u123 123),Z3900⟩,⟨Z663,(R u34 (R u1 Z1666 1) 34),(R (R Z2934 u59 59) u61 61),Z3979⟩,⟨(R u82 Z907 82),(R u39 Z1973 39),Z3471,Z4091⟩⟩,⟨⟨Z276,(R u95 Z1157 95),(R u126 (R u110 Z2375 110) 126),Z3791⟩,⟨Z532,Z1428,Z2692,Z3920⟩,⟨(R Z747 u31 31),(R u39 Z1765 39),(R u126 Z3004 126),Z4007⟩,⟨Z950,Z2053,Z3539,Z4126⟩⟩,⟨⟨Z328,Z1215,(R Z2460 u44 44),Z3823⟩,⟨Z562,(R u95 Z1474 95),(R Z2751 u125 125),Z3940⟩,⟨Z784,(R u108 (R u98 Z1836 98) 108),(R u63 Z3270 63),Z4028⟩,⟨(R u82 Z1011 82),Z2102,Z3593,Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1076,(R u108 Z2258 108),Z3697⟩,⟨(R u1 Z424 1),Z1265,Z2594,Z3880⟩,⟨Z639,(R u127 (R u95 Z1595 95) 127),(R Z2881 u55 55),Z3964⟩,⟨(R u18 (R u1 Z833 1) 18),(R u110 (R u98 Z1936 98) 110),Z3427,Z4056⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1120 82),(R u110 Z2307 110),Z3758⟩,⟨Z513,(R u82 Z1329 82),Z2654,Z3907⟩,⟨Z671,(R u34 Z1726 34),(R (R Z2960 u123 123) u125 125),Z3984⟩,⟨(R u82 Z914 82),(R (R u39 Z1983 39) u55 55),Z3493,Z4099⟩⟩,⟨⟨Z300,Z1182,(R u63 (R u39 Z2390 39) 63),Z3799⟩,⟨Z541,(R Z1441 u96 96),Z2700,Z3924⟩,⟨(R u95 Z753 95),Z1781,(R (R Z3093 u28 28) u59 59),Z4011⟩,⟨Z963,Z2057,Z3546,Z4131⟩⟩,⟨⟨Z372,(R Z1229 u96 96),Z2511,Z3830⟩,⟨Z612,(R Z1498 u125 125),Z2757,Z3944⟩,⟨(R u32 Z789 32),(R u98 Z1841 98),(R u63 (R u32 Z3274 32) 63),Z4032⟩,⟨Z1027,(R (R Z2112 u97 97) u106 106),Z3602,Z4149⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
