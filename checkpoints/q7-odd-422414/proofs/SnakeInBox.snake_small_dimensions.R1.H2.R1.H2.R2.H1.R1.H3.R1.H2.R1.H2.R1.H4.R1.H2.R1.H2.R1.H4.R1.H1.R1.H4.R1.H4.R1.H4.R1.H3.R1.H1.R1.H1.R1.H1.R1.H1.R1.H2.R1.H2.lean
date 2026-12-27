import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1872411 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 12214255646) (lf 155655) (lf 155655)) (lf 12685025453) (lf 62127843434573) (lf 132507057856721)) (node (node (lf 43432789794823) (lf 138550679928886) (lf 43432789794823) (lf 43432789794823)) (lf 16443154611) (lf 119311441748119) (lf 1711436585663037500)) (node (lf 963870386017198226) (lf 12953559221) (lf 68725718491165) (lf 3277117)) (node (lf 1466531) (lf 8486466154191170060422) (lf 127558852591782) (lf 3441009))) (node (node (node (lf 4764917767) (lf 11677319203) (lf 4764917767) (lf 4764917767)) (lf 96768768655502) (lf 132505178579089) (lf 134156727894226)) (node (node (lf 26939175854089) (lf 14631329882) (lf 26939175854089) (lf 26939175854089)) (lf 101167352037526) (lf 66526963769429) (lf 3293443)) (node (lf 7969822186296669536392) (lf 450591) (lf 9298167940976811278492) (lf 3162443)) (node (lf 127005338443943) (lf 8560262142083443769480) (lf 136905372803241) (lf 3473785))) (node (node (node (lf 900812294652502150) (lf 16644333688) (lf 900812294652502150) (lf 900812294652502150)) (lf 106114751783057) (lf 133605361361107) (lf 136905641320661)) (node (node (lf 12013723795) (lf 15369683030) (lf 12013723795) (lf 12013723795)) (lf 106115288719529) (lf 136904298930377) (lf 3522833)) (node (lf 51131384569877) (lf 1663171) (lf 1843417) (lf 3391835)) (node (lf 12416524455) (lf 129207314800843) (lf 129758144512202) (lf 100065222246416))) (node (node (node (lf 13624500363) (lf 136351119769646) (lf 13624500363) (lf 13624500363)) (lf 133602945179827) (lf 14564368595) (lf 1693419987324829752)) (node (node (lf 30238247673863) (lf 16242221170) (lf 30238247673863) (lf 30238247673863)) (lf 9150449853405433495704) (lf 121510733439131) (lf 3195173)) (node (lf 15101075613) (lf 47834058006599) (lf 958565) (lf 3342691)) (node (lf 15772016811) (lf 14832771277) (lf 139104127639725) (lf 126454038577176)))) (node (node (node (node (lf 1335431) (lf 13825064990) (lf 1335431) (lf 1335431)) (lf 1433647) (lf 53331750412305) (lf 132506990739632)) (node (node (lf 96216999387275) (lf 117660629778496) (lf 96216999387275) (lf 96216999387275)) (lf 9002857885867424759956) (lf 14430134471) (lf 139104664527069)) (node (lf 48929945346069) (lf 12685058205) (lf 139103053766861) (lf 3440961)) (node (lf 1417379) (lf 5973352521) (lf 62129454243913) (lf 3539313))) (node (node (node (lf 13355786375) (lf 12885426211) (lf 13355786375) (lf 13355786375)) (lf 62126769446959) (lf 8265082710607389065360) (lf 1099011914909499570)) (node (node (lf 10035244958226898321416) (lf 15705071722) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 66524816023607) (lf 53332287234073) (lf 3482023)) (node (lf 50029725442059) (lf 4362543153) (lf 1794263) (lf 3359055)) (node (lf 100617059360903) (lf 58829979623499) (lf 9150666052579048063144) (lf 3219847))) (node (node (node (lf 1812062219) (lf 11677491246) (lf 1812062219) (lf 1812062219)) (lf 132504104607917) (lf 133605092909203) (lf 134706483601589)) (node (node (lf 14161436819) (lf 128657491050586) (lf 14161436819) (lf 14161436819)) (lf 136901614297257) (lf 8265118743802991411352) (lf 3522841)) (node (lf 14832345243) (lf 11953940565911115726914) (lf 63229100089443) (lf 3539291)) (node (lf 11879653513) (lf 8634004080183119200394) (lf 129207784521898) (lf 123154966773776))) (node (node (node (lf 42333143965709) (lf 13087719478) (lf 42333143965709) (lf 42333143965709)) (lf 133602945163411) (lf 14832836821) (lf 136904835801273)) (node (node (lf 47830836371463) (lf 131957099724906) (lf 47830836371463) (lf 47830836371463)) (lf 12684976283) (lf 14698504347) (lf 3326245)) (node (lf 15101075601) (lf 47834057990151) (lf 2007269) (lf 3457383)) (node (lf 1417261) (lf 1695823) (lf 132507057627309) (lf 10940022812)))) (node (node (node (node (lf 1597579) (lf 827422) (lf 1597579) (lf 1597579)) (lf 3154468903) (lf 62128917192777) (lf 1666395641519816786)) (node (node (lf 113811198697611) (lf 15369502784) (lf 113811198697611) (lf 113811198697611)) (lf 3691405351) (lf 1777753) (lf 139104597409980)) (node (lf 10330573011789929414664) (lf 16980091037) (lf 139103322218701) (lf 3178821)) (node (lf 1482925) (lf 14564270279) (lf 66528037642281) (lf 3473779))) (node (node (node (lf 11208417415) (lf 14362632278) (lf 11208417415) (lf 11208417415)) (lf 62126769446929) (lf 63227757764691) (lf 66528306159701)) (node (node (lf 14027202705) (lf 16913031292) (lf 14027202705) (lf 14027202705)) (lf 66524279119897) (lf 119311441764505) (lf 3408135)) (node (lf 10537361555) (lf 12953559217) (lf 1843297) (lf 3490127)) (node (lf 6715398561535624495238) (lf 58829174300683) (lf 1925227) (lf 3441021))) (node (node (node (lf 80396297311661228071944203) (lf 119858445107246) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 132503030800529) (lf 8929206032956583854226) (lf 9150688575524852891828)) (node (node (lf 46731190542357) (lf 126458870415456) (lf 46731190542357) (lf 46731190542357)) (lf 136901614280857) (lf 50033349713947) (lf 3490077)) (node (lf 8117414155484147122316) (lf 1679561) (lf 133606435250403) (lf 3408225)) (node (lf 8560118009301034123400) (lf 5167996941) (lf 68726792478765) (lf 10939990040))) (node (node (node (lf 918828892453707914) (lf 123157516910646) (lf 918828892453707914) (lf 918828892453707914)) (lf 7852171315) (lf 16443416725) (lf 1121530463204868280)) (node (lf 118207768879251) (lf 12617924762) (lf 53332555816989) (lf 3309867)) (node (lf 123158188490896) (lf 113812943986823) (lf 1612345848116297766) (lf 3441003)) (node (lf 7315267629) (lf 1504246261309030414) (lf 9298240007367613317292) (lf 13087506460)))) (node (node (node (node (lf 1105927) (lf 16107044894) (lf 1105927) (lf 1105927)) (lf 96218744414351) (lf 132505178595529) (lf 134706483716307)) (node (node (lf 927837190414786698) (lf 133053792796736) (lf 927837190414786698) (lf 927837190414786698)) (lf 100617327796375) (lf 66526963769431) (lf 3187075)) (node (lf 119307280507029) (lf 532535) (lf 139103053652125) (lf 3162439)) (node (lf 1368103) (lf 15638077641) (lf 132506789404841) (lf 3375481))) (node (node (node (lf 13745036271623) (lf 1876131) (lf 13745036271623) (lf 13745036271623)) (lf 132503030849709) (lf 50033618214931) (lf 68727597867061)) (node (node (lf 1812127763) (lf 128656685744206) (lf 1812127763) (lf 1812127763)) (lf 94298575369917379513745432) (lf 119311441666201) (lf 3244303)) (node (lf 14698111115) (lf 614467) (lf 193520556769360) (lf 3473751)) (node (lf 3825606697) (lf 99740291233316286277107722) (lf 1630361895557480490) (lf 3383707))) (node (node (node (lf 11476787339) (lf 126455514972206) (lf 11476787339) (lf 11476787339)) (lf 1466419) (lf 5704933397) (lf 66528306077785)) (node (node (lf 954862087519248530) (lf 138553498501216) (lf 954862087519248530) (lf 954862087519248530)) (lf 136901614182553) (lf 1558295504352788506) (lf 3440927)) (node (lf 1288046537603203086) (lf 1876173) (lf 1876069) (lf 3514795)) (node (lf 11611234443) (lf 14027432139) (lf 139104396091627) (lf 13087473688))) (node (node (node (lf 25840603766799) (lf 128655075131446) (lf 25840603766799) (lf 25840603766799)) (lf 7852171285) (lf 1540279456911376406) (lf 68727329366077)) (node (lf 118209782145171) (lf 68723839311901) (lf 53332555767837) (lf 3162419)) (node (lf 417827) (lf 127007486173319) (lf 127008828350631) (lf 3244397)) (node (lf 11879686315) (lf 13893198023) (lf 1657386792527921232) (lf 138548935098396))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12885426206) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906250925) (lf 62127843434569) (lf 132507057856689)) (node (node (lf 43433863667727) (lf 12885450816) (lf 43433863667727) (lf 43433863667727)) (lf 12685090997) (lf 14564384967) (lf 1711436585662906428)) (node (lf 963870386017198214) (lf 12953559213) (lf 105181121517887267174711324) (lf 3244351)) (node (lf 1859747) (lf 8486466157489704943750) (lf 127008761233574) (lf 3457393))) (node (node (node (lf 4765048839) (lf 11678277678) (lf 4765048839) (lf 4765048839)) (lf 96218677297294) (lf 132506252353737) (lf 134156727894194)) (node (node (lf 26939175837705) (lf 15033983072) (lf 26939175837705) (lf 26939175837705)) (lf 100617260679318) (lf 53332287332377) (lf 3326211)) (node (lf 1269787) (lf 385055) (lf 1843419) (lf 3244363)) (node (lf 100616656707719) (lf 1663051) (lf 132506789159081) (lf 3506553))) (node (node (node (lf 1138699) (lf 16912769148) (lf 1138699) (lf 1138699)) (lf 132504104607919) (lf 120410819158163) (lf 136905641320629)) (node (node (lf 14161207443) (lf 136353804124246) (lf 14161207443) (lf 14161207443)) (lf 106115288719513) (lf 136904298930329) (lf 3211543)) (node (lf 10478164998020038606868) (lf 1728707) (lf 1843409) (lf 3440987)) (node (lf 11342766217) (lf 129206509461643) (lf 129758144512170) (lf 105562780467216))) (node (node (node (lf 7453250302387237781643) (lf 138550143057966) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 16308936883) (lf 14832804051) (lf 136905641238745)) (node (node (lf 47830433718279) (lf 16644874360) (lf 47830433718279) (lf 47830433718279)) (lf 9150449853405299277976) (lf 121510733373595) (lf 3227941)) (node (lf 12953264273) (lf 56630151028807) (lf 1876195) (lf 3359079)) (node (lf 129204361715851) (lf 15906513101) (lf 130307900154029) (lf 131951596797976)))) (node (node (node (node (lf 1597575) (lf 14362001438) (lf 1597575) (lf 1597575)) (lf 3288719403) (lf 62127843434513) (lf 132506990543024)) (node (node (lf 113809185431691) (lf 119859653066816) (lf 113809185431691) (lf 113809185431691)) (lf 1499191) (lf 14430134423) (lf 139104664527037)) (node (lf 48929945329673) (lf 16980091061) (lf 139103053766813) (lf 3473729)) (node (lf 1417385) (lf 7047159881) (lf 62129454243881) (lf 3359091))) (node (node (node (lf 10134610055) (lf 12886237248) (lf 10134610055) (lf 10134610055)) (lf 62125695688721) (lf 8855446076609772716176) (lf 133605831098546)) (node (node (lf 10035389090457605750796) (lf 16107724912) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 31339772715033) (lf 66526963769369) (lf 3514795)) (node (lf 50029859659787) (lf 1441187618913452080) (lf 1794255) (lf 3408207)) (node (lf 127005875364007) (lf 58829040082955) (lf 8855486620552901755048) (lf 3375485))) (node (node (node (lf 5033287691) (lf 13087653934) (lf 5033287691) (lf 5033287691)) (lf 132503030833297) (lf 133605361344659) (lf 139104933028053)) (node (node (lf 7748434236364146507923) (lf 131956025983066) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 136901614297241) (lf 9150593986187708924056) (lf 3244315)) (node (lf 121508719730843) (lf 1646787) (lf 106993846205060452603936802) (lf 3244381)) (node (lf 15637815465) (lf 8634058123378647646346) (lf 1941613) (lf 15369109520))) (node (node (node (lf 9887797121270329483274) (lf 113261912113206) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 16308920467) (lf 16443449557) (lf 136905574121688)) (node (node (lf 47832447049751) (lf 136355548954736) (lf 47832447049751) (lf 47832447049751)) (lf 12013887643) (lf 990912328639266970) (lf 3211559)) (node (lf 105563586494608) (lf 56630151012359) (lf 1892455) (lf 3506535)) (node (lf 3288703019) (lf 44535523139655) (lf 139104127393965) (lf 95667980976156)))) (node (node (node (node (lf 1335443) (lf 1875998) (lf 1335443) (lf 1335443)) (lf 97318524510375) (lf 62127843385361) (lf 1666395641519816754)) (node (node (lf 113811198697607) (lf 126456722931776) (lf 113811198697607) (lf 113811198697607)) (lf 101717107957927) (lf 53332287348821) (lf 139104597278908)) (node (lf 10330573028832560988180) (lf 139101174472885) (lf 123709890863261) (lf 3227973)) (node (lf 1876141) (lf 15638012103) (lf 62129453998121) (lf 3506547))) (node (node (node (lf 13355901063) (lf 14631067738) (lf 13355901063) (lf 13355901063)) (lf 91880723694654925561987088) (lf 63228026200147) (lf 68727329415253)) (node (node (lf 7674638247921714299016) (lf 119860592590926) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 66524816023593) (lf 136904298930391) (lf 3490059)) (node (lf 10537361547) (lf 12953526449) (lf 1585320401323098192) (lf 3359063)) (node (lf 8486285992611741450374) (lf 58829979607051) (lf 1630362445917470794) (lf 3473789))) (node (node (node (lf 11476770955) (lf 123156980039726) (lf 11476770955) (lf 11476770955)) (lf 132504104607889) (lf 1744981) (lf 9298262528114529304756)) (node (node (lf 117108257235091) (lf 128657893703776) (lf 117108257235091) (lf 117108257235091)) (lf 106115288604825) (lf 1558296054712647754) (lf 3522845)) (node (lf 2080595991) (lf 1745097) (lf 8634112179769926238370) (lf 3440993)) (node (lf 1400875) (lf 6241787981) (lf 68727060930637) (lf 95667712540696))) (node (node (node (lf 1171471) (lf 12214640694) (lf 1171471) (lf 1171471)) (lf 4094107701) (lf 1761367) (lf 136904768684216)) (node (lf 100615582834823) (lf 12617859226) (lf 68725718605901) (lf 3326251)) (node (lf 123158188458128) (lf 127008023060679) (lf 1612345848116068390) (lf 3457387)) (node (lf 4094009357) (lf 1504245711217672206) (lf 1974385) (lf 119857237147676)))) (node (node (node (node (lf 1543626759) (lf 16241279006) (lf 1543626759) (lf 1543626759)) (lf 792729753094504590) (lf 132506252353743) (lf 134706483716275)) (node (node (lf 927837190414786694) (lf 136352327729216) (lf 927837190414786694) (lf 927837190414786694)) (lf 828762948696850582) (lf 53332287348761) (lf 3195139)) (node (lf 14563877015) (lf 532527) (lf 9298167940976811344076) (lf 3342663)) (node (lf 88858040197222780681601030) (lf 15638143177) (lf 136904835915977) (lf 3408249))) (node (node (node (lf 40133852274697) (lf 15704809578) (lf 40133852274697) (lf 40133852274697)) (lf 106114751783081) (lf 63227757748243) (lf 112434528969722038816768052)) (node (node (lf 12013707411) (lf 131955220676686) (lf 12013707411) (lf 12013707411)) (lf 106115288719541) (lf 136903762043033) (lf 3375377)) (node (lf 981870491076804746) (lf 680003) (lf 1585320401323098192) (lf 3490135)) (node (lf 7046832169) (lf 129206509478091) (lf 130307900334283) (lf 9663922192))) (node (node (node (lf 13624270987) (lf 128654538260526) (lf 13624270987) (lf 13624270987)) (lf 11289650596080848748562) (lf 6241853525) (lf 1693419988130267224)) (node (node (lf 1237015) (lf 15436914790) (lf 1237015) (lf 1237015)) (lf 7084382990303170461848) (lf 14832853203) (lf 3473695)) (node (lf 10537345169) (lf 1876181) (lf 827491) (lf 3539297)) (node (lf 15772000427) (lf 14832738507) (lf 132507057873101) (lf 117657945423896))) (node (node (node (lf 43432789811215) (lf 131953610063926) (lf 43432789811215) (lf 43432789811215)) (lf 12416622771) (lf 1540278906820018198) (lf 68727329235005)) (node (lf 118209782145159) (lf 68723570810909) (lf 68725987057741) (lf 3309875)) (node (lf 811043) (lf 127008023044231) (lf 127558852821190) (lf 3285391)) (node (lf 12684992683) (lf 13893165199) (lf 1657386792527921200) (lf 286750))))) (node (node (node (node (node (lf 1138823) (lf 548894) (lf 1138823) (lf 1138823)) (lf 15906349229) (lf 44535523123217) (lf 132507057660081)) (node (node (lf 81605370723237347941498886) (lf 13087801408) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 16443187381) (lf 14564384919) (lf 1711436585126035516)) (node (lf 963870385950048390) (lf 12953559197) (lf 139103322218715) (lf 3350935)) (node (lf 10773348927599370633250) (lf 5436416071) (lf 1908841) (lf 3482023))) (node (node (node (lf 79187223900077411688054791) (lf 12214255651) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1450033) (lf 132505178546321) (lf 134156727763122)) (node (node (lf 44531361882121) (lf 1876035) (lf 44531361882121) (lf 44531361882121)) (lf 1515577) (lf 66526426865689) (lf 3350935)) (node (lf 50029859676187) (lf 1432179869500162078) (lf 1843415) (lf 3342667)) (node (lf 127005875314855) (lf 50033081294923) (lf 136904835670185) (lf 3539321))) (node (node (node (lf 1812045835) (lf 100067235512366) (lf 1812045835) (lf 1812045835)) (lf 132503030849681) (lf 133604958691475) (lf 139104664576213)) (node (node (lf 12013756563) (lf 123159932829786) (lf 12013756563) (lf 12013756563)) (lf 136902151184567) (lf 136903761928345) (lf 3424537)) (node (lf 10478164998020038606860) (lf 1859779) (lf 15101305041) (lf 3473755)) (node (lf 15637749927) (lf 129207314768011) (lf 129758144315562) (lf 13087408144))) (node (node (node (lf 15944059559947) (lf 105565330604086) (lf 15944059559947) (lf 15944059559947)) (lf 12282388627) (lf 16443416787) (lf 136905641238713)) (node (node (lf 47832447000599) (lf 16913309820) (lf 47832447000599) (lf 47832447000599)) (lf 12685041835) (lf 14698569931) (lf 3260709)) (node (lf 15100747921) (lf 56630687899719) (lf 1908965) (lf 3408231)) (node (lf 15771984011) (lf 15906611405) (lf 139104396091597) (lf 136349643374616)))) (node (node (node (node (lf 1204363) (lf 14630469662) (lf 1204363) (lf 1204363)) (lf 3288719399) (lf 62128917192781) (lf 132506722107568)) (node (node (lf 96216999387271) (lf 123158187999296) (lf 96216999387271) (lf 96216999387271)) (lf 3825655859) (lf 14430036119) (lf 139104664395965)) (node (lf 48932092846101) (lf 12684992669) (lf 139103322218709) (lf 3522881)) (node (lf 1482921) (lf 99135754527527676485877768) (lf 66527500755017) (lf 3391859))) (node (node (node (lf 11208351879) (lf 1597603) (lf 11208351879) (lf 11208351879)) (lf 62125695672337) (lf 1728595) (lf 2007157)) (node (node (lf 10035389090457605750792) (lf 16241942642) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 66524279136281) (lf 66526426767385) (lf 3547567)) (node (lf 10404098780955983101962) (lf 106115557171377) (lf 1761487) (lf 3440975)) (node (lf 127005338427527) (lf 58829979639883) (lf 9150634525732254580904) (lf 3391869))) (node (node (node (lf 5033385995) (lf 113261375242286) (lf 5033385995) (lf 5033385995)) (lf 106114751733905) (lf 8043744303020015894674) (lf 139104933028021)) (node (node (lf 15944596496403) (lf 138553095848026) (lf 15944596496403) (lf 15944596496403)) (lf 106115288703129) (lf 1794139) (lf 3277083)) (node (lf 14832607389) (lf 1679555) (lf 106994141352965631956762658) (lf 3318163)) (node (lf 15637881001) (lf 8634058124478159274122) (lf 68727060930667) (lf 131951059927056))) (node (node (node (lf 9887797121271134814221) (lf 117659958689846) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 8929043885775664726162) (lf 14564368533) (lf 136905574121656)) (node (lf 84022336846697872777953286) (lf 103366039781530) (lf 1810525) (lf 3309863)) (node (lf 123155772539024) (lf 98531217785703672605851654) (lf 57731273482311) (lf 3359083)) (node (lf 3020251149) (lf 1504246261309063238) (lf 8855504637150434525356) (lf 100066027552796)))) (node (node (node (node (lf 1597587) (lf 15435874334) (lf 1597587) (lf 1597587)) (lf 97318524510351) (lf 62128917192721) (lf 1666395641519685682)) (node (node (lf 783705509597364358) (lf 128655746220096) (lf 783705509597364358) (lf 783705509597364358)) (lf 101717107957911) (lf 66526426882133) (lf 139104060407996)) (node (lf 10330573028832560988168) (lf 139101174472877) (lf 139103322218653) (lf 3293509)) (node (lf 1876149) (lf 13490512009) (lf 136905372803303) (lf 3309941))) (node (node (node (lf 13356032135) (lf 15033720928) (lf 13356032135) (lf 13356032135)) (lf 106114751783085) (lf 63227623530515) (lf 68727329415221)) (node (node (lf 1204243) (lf 123159127523406) (lf 1204243) (lf 1204243)) (lf 66524816023577) (lf 123709622509721) (lf 3326221)) (node (lf 14698127515) (lf 106115490054320) (lf 193520556802136) (lf 3408215)) (node (lf 8486322021408760414342) (lf 99739700883462732043010058) (lf 1630362445917470762) (lf 3506557))) (node (node (node (lf 13624254603) (lf 11677769774) (lf 13624254603) (lf 13624254603)) (lf 8855234388183685070992) (lf 5973385299) (lf 9298276040562678857908)) (node (node (lf 954848893111279762) (lf 131956428636256) (lf 954848893111279762) (lf 954848893111279762)) (lf 136902151184553) (lf 1558296054712647706) (lf 3359007)) (node (lf 2080595983) (lf 1876169) (lf 8929260084949279064226) (lf 3473761)) (node (lf 10994466657705893576714) (lf 5436448781) (lf 68727060930605) (lf 100065759117336))) (node (node (node (lf 17043571204103) (lf 15369420854) (lf 17043571204103) (lf 17043571204103)) (lf 7852204085) (lf 1540279456911474758) (lf 2072701)) (node (lf 118207768879239) (lf 11946770586) (lf 68725718605853) (lf 3522861)) (node (lf 319523) (lf 127007083520135) (lf 1612345298024710182) (lf 3506539)) (node (lf 7315234829) (lf 14027448523) (lf 62129722695729) (lf 123155772080156)))) (node (node (node (node (lf 4764852231) (lf 16643981342) (lf 4764852231) (lf 4764852231)) (lf 96768768688294) (lf 132505178595473) (lf 134706483585203)) (node (node (lf 1187857) (lf 138551351017536) (lf 1187857) (lf 1187857)) (lf 101167352135846) (lf 66526426882121) (lf 3227907)) (node (lf 14563877013) (lf 532511) (lf 8265136760400524181660) (lf 3375433)) (node (lf 100617059377319) (lf 14564270217) (lf 136904835915945) (lf 3424633))) (node (node (node (lf 92918464454791) (lf 16107462768) (lf 92918464454791) (lf 92918464454791)) (lf 97318524493969) (lf 63228026183699) (lf 112434676543674628493180980)) (node (node (lf 14161191059) (lf 138552290541646) (lf 14161191059) (lf 14161191059)) (lf 101717107974297) (lf 136904298930389) (lf 3457297)) (node (lf 1286173) (lf 811075) (lf 15101305049) (lf 3539287)) (node (lf 7046897705) (lf 129207314784459) (lf 130307900334251) (lf 10939924496))) (node (node (node (lf 11476885643) (lf 131953073193006) (lf 11476885643) (lf 11476885643)) (lf 12282405043) (lf 7852466261) (lf 1693419988130267192)) (node (node (lf 30238650343447) (lf 15705350250) (lf 30238650343447) (lf 30238650343447)) (lf 9150449853405433594008) (lf 14832853147) (lf 3522847)) (node (lf 12953297049) (lf 1026937276964864194) (lf 860261) (lf 3162467)) (node (lf 129204227498123) (lf 15906480331) (lf 132507057873069) (lf 123155503644696))) (node (node (node (lf 43433863553039) (lf 133053121708086) (lf 43433863553039) (lf 43433863553039)) (lf 12685058227) (lf 14564384979) (lf 68726792364093)) (node (lf 819738705199775878) (lf 68723570745373) (lf 68725987057693) (lf 3211577)) (node (lf 1368227) (lf 7896134315035445444742) (lf 127558852821158) (lf 3375473)) (node (lf 11611234445) (lf 936862535504150670) (lf 1657386792527724592) (lf 1335326))))) (node (node (node (node (node (lf 1204359) (lf 1597470) (lf 1204359) (lf 1204359)) (lf 15906218125) (lf 62128917192783) (lf 132506990739664)) (node (node (lf 81605370723245044522893318) (lf 113262583201856) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 16443220149) (lf 119311441649815) (lf 14020088509751603462204)) (node (lf 1253401) (lf 16980123837) (lf 139103053766869) (lf 3375425)) (node (lf 1384611) (lf 7047028807) (lf 66528037642343) (lf 3506545))) (node (node (node (lf 11208302727) (lf 12215148598) (lf 11208302727) (lf 11208302727)) (lf 62125695688745) (lf 132506252353681) (lf 1099011914909499570)) (node (node (lf 44533509398541) (lf 1876163) (lf 44533509398541) (lf 44533509398541)) (lf 31339772813337) (lf 66526963769417) (lf 3449251)) (node (lf 50029725442067) (lf 1581121) (lf 1843407) (lf 3457357)) (node (lf 127004935774343) (lf 58829174317131) (lf 9150666052579048063176) (lf 3187075))) (node (node (node (lf 5033271307) (lf 105564793733166) (lf 5033271307) (lf 5033271307)) (lf 106114751766673) (lf 133605361377491) (lf 139104664576181)) (node (node (lf 14161240211) (lf 15369715802) (lf 14161240211) (lf 14161240211)) (lf 101717107875993) (lf 9150593986187843240136) (lf 3490073)) (node (lf 10478164998020038557708) (lf 630857) (lf 1859683) (lf 3490139)) (node (lf 12416589993) (lf 8043708269824413548682) (lf 1062978719843958954) (lf 113259361976336))) (node (node (node (lf 24740957921293) (lf 12214362166) (lf 24740957921293) (lf 24740957921293)) (lf 16308953267) (lf 14295916693) (lf 136905641107641)) (node (node (lf 47830836371475) (lf 136354877866086) (lf 47830836371475) (lf 47830836371475)) (lf 12685041819) (lf 14698569883) (lf 3309861)) (node (lf 15101075609) (lf 56630687948871) (lf 1941733) (lf 3424615)) (node (lf 8633859947400709554314) (lf 15906480269) (lf 139104396091565) (lf 10469228572)))) (node (node (node (node (lf 1335435) (lf 15033171998) (lf 1335435) (lf 1335435)) (lf 3288719375) (lf 62127843418129) (lf 1990771)) (node (node (lf 113811198713999) (lf 12885729344) (lf 113811198713999) (lf 113811198713999)) (lf 3825655847) (lf 972895731106496662) (lf 139104597410012)) (node (lf 10330428896601853558792) (lf 16980091053) (lf 123709890928797) (lf 3547567)) (node (lf 1876137) (lf 14027399367) (lf 66528037642313) (lf 3424627))) (node (node (node (lf 13355835527) (lf 13825761358) (lf 13355835527) (lf 13355835527)) (lf 62125695639569) (lf 50033618231379) (lf 68727597867123)) (node (node (lf 14026940559) (lf 16644595832) (lf 14026940559) (lf 14026940559)) (lf 66524816023605) (lf 136903762043093) (lf 3383707)) (node (lf 10404368998033136959498) (lf 12953559225) (lf 123159933796558) (lf 3457359)) (node (lf 127005875298439) (lf 50033081278475) (lf 9150666052578913616040) (lf 3416479))) (node (node (node (lf 5033517067) (lf 117659421818926) (lf 5033517067) (lf 5033517067)) (lf 132504104607913) (lf 8929188018558074372242) (lf 9298276040563618513076)) (node (node (lf 29139004497941) (lf 15369764960) (lf 29139004497941) (lf 29139004497941)) (lf 136902151184565) (lf 51133398278219) (lf 3391773)) (node (lf 121508719730837) (lf 1745091) (lf 106994141370980030466244642) (lf 3375457)) (node (lf 15637749897) (lf 1679437) (lf 62129722712109) (lf 10200793112))) (node (node (node (lf 918828891648401546) (lf 119858981978166) (lf 918828891648401546) (lf 918828891648401546)) (lf 1482805) (lf 16443482325) (lf 136905573990584)) (node (lf 100615582834835) (lf 12617924778) (lf 68725987057755) (lf 3162411)) (node (lf 123158188490904) (lf 127007486189767) (lf 1612345848116297798) (lf 3391851)) (node (lf 4094042157) (lf 1504246261309063182) (lf 9298226494919463764140) (lf 105563585773596)))) (node (node (node (node (lf 873787397950750854) (lf 15704342558) (lf 873787397950750854) (lf 873787397950750854)) (lf 97318524477583) (lf 132505178595533) (lf 1666395090623021106)) (node (node (lf 927820697673220230) (lf 131954281152576) (lf 927820697673220230) (lf 927820697673220230)) (lf 101717107859607) (lf 53332287348809) (lf 3162371)) (node (lf 10268893333) (lf 9298023808193998979228) (lf 139103053717661) (lf 3342661)) (node (lf 1026919682631073954) (lf 14564335817) (lf 132506789404873) (lf 3252619))) (node (node (node (lf 7305658333200028598407) (lf 1876003) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318524526737) (lf 63228026216531) (lf 68727597867093)) (node (node (lf 3422724115) (lf 15369617486) (lf 3422724115) (lf 3422724115)) (lf 66524279021593) (lf 136903762043081) (lf 3211535)) (node (lf 14698111123) (lf 581699) (lf 193520556802128) (lf 3424599)) (node (lf 1384489) (lf 99740291179273090748661770) (lf 1630362445917274154) (lf 3539325))) (node (node (node (lf 10403045515) (lf 15369355310) (lf 10403045515) (lf 10403045515)) (lf 8855301943827363070096) (lf 6241820755) (lf 2039929)) (node (node (lf 954862087250813074) (lf 136354475212896) (lf 954862087250813074) (lf 954862087250813074)) (lf 136902151184537) (lf 1558296054712582170) (lf 3408159)) (node (lf 2080563215) (lf 1745101) (lf 8929278099347788546210) (lf 3490145)) (node (lf 11745468587) (lf 100344827939109294114947084) (lf 110016824868412175078228012) (lf 105563317338136))) (node (node (node (lf 43431850270727) (lf 126456051843126) (lf 43431850270727) (lf 43431850270727)) (lf 7852236853) (lf 1540279456911474710) (lf 68727329366109)) (node (lf 118209782161559) (lf 1548349) (lf 68725987057749) (lf 3211569)) (node (lf 352291) (lf 127008023109831) (lf 128108608643239) (lf 3178861)) (node (lf 90673421238059478307651596) (lf 14027448463) (lf 62129454063665) (lf 15369207836)))) (node (node (node (node (lf 2617434119) (lf 16912449566) (lf 2617434119) (lf 2617434119)) (lf 96768768688270) (lf 132506252353741) (lf 133605898215603)) (node (node (lf 26939175854093) (lf 13826023502) (lf 26939175854093) (lf 26939175854093)) (lf 101167352135830) (lf 66526426882073) (lf 3260675)) (node (lf 14564139161) (lf 450607) (lf 9298167940976811344028) (lf 3457353)) (node (lf 96218610196615) (lf 15638012041) (lf 136905372803273) (lf 3449251))) (node (node (node (lf 756688309946753158) (lf 16241680498) (lf 756688309946753158) (lf 756688309946753158)) (lf 132503030849705) (lf 133605092925651) (lf 139104933028083)) (node (node (lf 10403111059) (lf 123159664394326) (lf 10403111059) (lf 10403111059)) (lf 136901614297269) (lf 136903762026649) (lf 3490065)) (node (lf 15944730714125) (lf 1630403) (lf 1843421) (lf 3359067)) (node (lf 11879653543) (lf 129206375243915) (lf 130307900137643) (lf 95667175669776))) (node (node (node (lf 13624369291) (lf 133052584837166) (lf 13624369291) (lf 13624369291)) (lf 100617462112403) (lf 7852433429) (lf 1693419988130136120)) (node (node (lf 47830836387863) (lf 16108003440) (lf 47830836387863) (lf 47830836387863)) (lf 9150418326558640242840) (lf 121510733439179) (lf 3178789)) (node (lf 12953297041) (lf 1630279) (lf 893029) (lf 3309923)) (node (lf 11745452171) (lf 13758980237) (lf 139104127639757) (lf 15369175064))) (node (node (node (lf 43432789794827) (lf 136351656640566) (lf 43432789794827) (lf 43432789794827)) (lf 12148170901) (lf 119311441748167) (lf 1711436585663037532)) (node (lf 963853893275631750) (lf 11658630518499183001628) (lf 68725718556701) (lf 3244349)) (node (lf 1400995) (lf 8486430125394151096454) (lf 1044962122311188646) (lf 3408241)) (node (lf 15906218155) (lf 1712209) (lf 1657386792259289136) (lf 11677319198))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd72476c40707d9 0x1ee43b148ef872e 0x1b563dc86d491e3 0x161c3f0c4ab0fc1) (w 0x235425587e291e7 0x16404a47e391d6 0x23de05f82f091eb 0x1b62386c6ad0e19)) (q (w 0x23423b3c7670f3e 0x1e723f0c8e70fc2 0x1e7c3c048d18f3e 0x17fc47cc79d11cf) (w 0x15442bd48fb8cba 0x12e625c835c91fb 0x23fe18d83191089 0x1e74480c79f0ea5))) (q (q (w 0x197c482c5391207 0x24262c3865a920f 0x1e62485c6d50e9d 0x23c43cc490d8f72) (w 0x161c484856f121f 0x1c543a686e69223 0x1da2489c349030a 0x70414f49158d52)) (q (w 0x24660e285ae922f 0x14e248dc7b90ef9 0x247e357891d8e9e 0x1de2356c6ad0db9) (w 0xd242eb87130f2e 0x1afe3ac86be8dbb 0xa823bcc1e10445 0xbca490c0f30352)))) (q (q (q (w 0x99c17749238246 0x249e0f087fe924b 0x14e2494c1990545 0xc84401492b882a) (w 0x9ac00b492d90ca 0x1e9c37c492f8302 0x24c614286548df3 0x89e11385910bf5)) (q (w 0x24ce2fc891b0ec5 0x24d610f805b0b89 0x24de0fd81ff0d21 0x65a49cc1ab0af9) (w 0x1ebc3a8493b859a 0x24fe29b893d8f5a 0x1d5a4a0c6af0f55 0x1e1439749438eb2))) (q (q (w 0x251e3ac8730928b 0x242e0ac890b0a6d 0x25260988133002d 0x1d3c4a5c7b90e7d) (w 0x22844198016929b 0x4d409881331067 0x25464a587aa929f 0x254e42188b1002d)) (q (w 0x20ae442882b002d 0x20d641a88a3002d 0x2556288850d06b9 0x12e249dc2d31275) (w 0x20e400b44b18962 0x159c2b4868e8973 0x255e3cf87369073 0x256e23c89598db2))))) (q (q (q (q (w 0x1e644aec7b90e65 0x258632f847912bf 0x209e4348827002d 0x11e44b1c9570e59) (w 0x14241ae496587e2 0x21b424c887e8a13 0x25743a7496790e2 0x25ae29b847912d3)) (q (w 0x65a4b6c7af0f59 0x1d5c29b496f838a 0x210c49d46ab8d56 0x25c6181830711ca) (w 0x210c4318235032d 0x256c0ac497391ca 0x25cc11d886292b7 0x2304418819692e7))) (q (q (w 0x230638883489063 0x25d60bf818105dd 0x25de2b385690d21 0x65a49dc9751276) (w 0x24ec421c8e51086 0x1ffa49dc2cd05a6 0x25e642289758642 0x25ee191831f1001)) (q (w 0x1a94374497d92f2 0x24411146a5830a 0x15c11146e983be 0x314149801712ff) (w 0x26060eb82f305de 0x20024c1c72907e1 0x18fc33749858632 0xcd40fc82ee930f)))) (q (q (q (w 0x190c4b749898606 0x5f433786730ad2 0x262e18382f092df 0x2636178805d05dd) (w 0x263e42981df1069 0x211a4c8c1e10439 0x1abc4c1431f863e 0x264e0f085c49307)) (q (w 0xcd24c1c9830e9d 0x18fc31149958486 0x26662a885c2932f 0x1d3c4cdc7b90e51) (w 0x267e2118954933b 0x1cd44d0c7af0e81 0x207c4cf88189347 0x251436d499f9026))) (q (q (w 0x15cc48a8738934b 0xcfc1c049a788f2 0x26ae4b183f09353 0x26b640589651011) (w 0x88a4d7c1ab0b01 0x1ba400b49b18356 0x10dc44c49b3900e 0x200c18d87fe936b)) (q (w 0xc741918846936f 0xd142c149b7936e 0x161c2b949b9867e 0x77c4bf82f29377) (w 0x208c425801692ff 0x227c4178016937b 0x206c2a48816905f 0x36613f80d8937f)))))) (q (q (q (q (q (w 0x27062b185690c41 0x270e04881df043d 0x18324e2c17d0365 0xe642d649c7838a) (w 0x8824e4c60b0c12 0x27360ce89cb8476 0xc044e7c25d05dd 0x15942b4866c93a3)) (q (w 0x3bc132829e93a7 0xe5c1cd860c93ab 0x1aa6354878293af 0x17142ab49d98bfe) (w 0x21824edc01100be 0x23124eec84f0932 0x1fd63fa88d909ea 0x23660fd82050b89))) (q (q (w 0x277e2b383e30be1 0x1e644f0c7b90ed9 0xb840c682dc93c7 0x62c0c882de85bb) (w 0x1e3e3cf878e85c3 0x1e2a4f2c91b0ed9 0x27942da49e78f72 0x99417849e58bf2)) (q (w 0x27ae4f3877c93d3 0x19823c5c9410f15 0x1a9c3d849418f32 0xbc2353c79d0d06) (w 0x159c2f749ed865e 0x9ec14182f093df 0x27ce4b6879a93e3 0xbc417a81fb03cd)))) (q (q (q (w 0x27de3d3869693eb 0x27e60c280030dbe 0x197a318c6310cbd 0x18bc40e49fb8956) (w 0x184c4f3879893fb 0x1e343d7876493ff 0x27f64fe881e8f1b 0x1a5e34c86970005)) (q (w 0x1a66357876d0b69 0x18323b6c96d0efd 0xaa44234a018486 0x10641ae42a9908a) (w 0x281631786829407 0x15524fdc2ad13f5 0x17222aac1830ac6 0x1722503c05d00be))) (q (q (w 0x1ca2504c05900b6 0x141c284491b9236 0x142614086928a0f 0x87a505c7850ee5) (w 0x87a506c1fb0402 0x1ebc3b74a0f837e 0x113e232844e8edf 0x1a52508c2c10669)) (q (w 0x1e9c3904a1388de 0xd241da87110e43 0xbd40bf89f4942b 0x285e183869293eb) (w 0x1a1250cc60d112d 0x1a5444e4a1b8b9a 0x287e2e685fc943b 0x1ca2510c9171389))))) (q (q (q (q (w 0x72c2d6490d921a 0xd72511c6070c16 0xd721cec46b073a 0x62c1714a258982) (w 0x172c2e28894944f 0x28ae48785709453 0x2252516c49f0cbd 0x19bc44d4a2f8a92)) (q (w 0x19bc0e685aa9463 0x72c3394a338cd6 0x28de51082a2946b 0x1f463ec87d1002d) (w 0x1a123ecc7810bfd 0x1c42357c6af0f56 0x27de1a4800313ee 0x344066803b0072))) (q (q (w 0x195251cc113022a 0x5a51dc68d050e 0x108c1ae4187830e 0x28f613382a28847) (w 0xbca51fc26705e9 0x158c2a94a418606 0x290e1c8837c8aa7 0x147e28f83570a41)) (q (w 0x65a290c7590f0d 0xa8c14181db0382 0x99c17882f5053e 0x291e2378620948b) (w 0x19ba524c5050d25 0x218a525c66b039a 0x3ec00b4a4d8d26 0x99c3154a4f81f2)))) (q (q (q (w 0x294e2bc855494a3 0x27da52ac7af0dad 0x160252bc3a5075e 0x188252cc399071e) (w 0x8140cb4a5b8aa2 0x19bc525868f0506 0xa0430e865094bb 0x17be1f285ee94bf)) (q (w 0x1822357c6af0e7d 0x17342d94a61849e 0x29964b4853894c7 0x29543a04a6788f2) (w 0x295621789f68e83 0x29a623c847501ce 0x66a52ac43914a9 0x162e2ba856f0b16))) (q (q (w 0x1e143a2815309a9 0x1d34376858b0ed2 0xc52b86a108b6 0xd9c0748a5514d2) (w 0x2892074c3a5075e 0x107c211458b897a 0xeb409284d68847 0x181c10185ee8ddb)) (q (w 0x1e143a245ef8c1a 0x1dce2dc84d30ee6 0xa1c1774a25875a 0x24143304a698502) (w 0x29ae2c389058956 0x88a536c4ef09ad 0x253429a4a0f941e 0x1c92538c4d514df))))))) (q (q (q (q (q (q (w 0xc1db86a30e0a 0x29d6290875694e7 0x17e253bc2670c45 0x17c253cc5890822) (w 0x6fc179860d0d16 0x195253dc1b10316 0x65c3398a7d8bc2 0xa0453d81a50526)) (q (w 0x11342be86210c56 0x290c1a98393071e 0x29ee2a885c306fa 0x65c53fc5dd0b5d) (w 0x29fa540c6490c82 0x98414981970cde 0x2a04310862308c2 0x291253fc1c506ba))) (q (q (w 0x215c411844d0916 0x29f40cb4a839096 0x2a0c310862b0502 0x6c453f83530b36) (w 0x208c2bd8583038a 0x29f62a8884b10ae 0xbcc53fc305136d 0x1cfc53681250fd6)) (q (w 0x13bc33f87ab0f72 0xd74316864510c6 0xdcc3ff862110a6 0x29f453d84890a4a) (w 0xefc02f85cb10a2 0x170c1d183c3078a 0x212c42b88230b92 0xfb239fc00d0aa2)))) (q (q (q (w 0xbca53dc539133a 0x183442e4a7d85ee 0x1d8a541c3ff0816 0x65a48fc56f123e) (w 0x28cc13d8a858bba 0x14d2543c66f1496 0x17e2480c7371202 0x21743ab85870a42)) (q (w 0xff41ff841d0a72 0x149c42988590116 0x12bc54386248117 0x101c2fc45218c82) (w 0x190452d85209513 0x28fe0f28a3e8a43 0x16642be4a8b92f2 0x65c2f881a5151b))) (q (q (w 0x18840ee86490c8a 0x215c41185510e7e 0x99c3124a8f86ae 0x1d5c25585349523) (w 0x3dc3da87590fa6 0xbdc24788630d06 0x13c4316846b0c8a 0x99c3f5862505de)) (q (w 0x214442588231292 0x17429288530a52 0x1484430837f1516 0x212c42b88230a5a) (w 0x15ba290c979151e 0x2a42549c75f0a9e 0x18b45484a958c82 0x218c3da84ef0cfe))))) (q (q (q (q (w 0x10ac3ab85d90eb2 0xd5c2e5808b0a72 0x149c429852b10a2 0x2a5443089dd07fe) (w 0x15c29383fd10a6 0x2a5609c852e8117 0x59c07f4a978a62 0xc5c0cb82c1053e)) (q (w 0xbbc324864511b2 0x214c4a482670c4a 0x212c42b8823152e 0x2a2c045805d001a) (w 0x2a3c42585210702 0x5443f5408b92f2 0x1a0427a82f70a43 0x17c54549498cfe))) (q (q (w 0x16f417a408b8116 0x14d2545c92f0c56 0x2a3e3d687af0ea2 0x18aa54bc4ef0cfe) (w 0x212c5454a99925e 0x2a2c05f8a369517 0x15444ba884504d2 0x212c04580171532)) (q (w 0xc443f5408b9046 0x25d627784f110c6 0x211251bc4ef149a 0x1ffc1338a4d8642) (w 0x2a6654889789517 0x29fc09d4a9b8c82 0x99c2de82ef05ea 0x29fe003800514a2)))) (q (q (q (w 0x18b43228a9710c5 0x68c16382a0953b 0x28de2768a36953f 0x14ac3ff8a7f1499) (w 0x14a453f808a9543 0x14d453a85f894ff 0x2932552c4071547 0x65a53fc7ff14fe)) (q (w 0x68c177864911b2 0x99c51e85bd0c4a 0x1c5c1a44aa794a2 0x2aa627685348e2f) (w 0x1ccc3dc87ab0d01 0x191423c82f710c6 0x189406d82ef0c5a 0x29441338aa70b7a))) (q (q (w 0x2aae2e588571046 0x127c3e980f3154d 0x2a9e42b88231556 0x29320b2c1650f7d) (w 0x213c1b387ff154e 0x2184550884d14fe 0x29fe42c808b1536 0x149c42989dd1539)) (q (w 0x212c42883c70a5a 0x1faa54ec64106ae 0x1a1c15484fd060a 0x1ee43cc87ab0cbe) (w 0xbcc23c82f70e66 0x2774528884501d6 0x214c42687ff06ce 0x148c29584e9109e)))))) (q (q (q (q (q (w 0x21844318a9d0a52 0x188431686410c8a 0x216453f85bb0b7e 0x1a1e04580050b96) (w 0x65c2f881a71519 0x15ec01a857c834f 0x19140d3818b1502 0xd5c2a886210c92)) (q (w 0x215c411808b0d0e 0x292c5428a328117 0x15bc48786608d0f 0x24cc2b7490f8b0e) (w 0x29fe0728a669267 0x2a062c384071265 0x24ba542c7590e75 0x13d43f54a8d83ca))) (q (q (w 0x2a860b389b6953b 0x2424553c8f90bf1 0x2aae42c885d0b0e 0x1a12556caa10fa5) (w 0x2abe3ab87590f6a 0x101c5554ab18a6a 0x1e1439c4aab90ba 0x23fc4234ab388f2)) (q (w 0x2ad617b82ee908f 0x14da55bc49f1559 0xcc1504ab9880e 0x2af624885349577) (w 0xff255fc4070bf9 0x25ba1c0c52d0702 0x1954160829d157a 0x26dc42289d1032e)))) (q (q (q (w 0x215c41187ff0642 0x19fc3d687af0ea2 0x1894315862d0b7a 0x178c2e584ef1516) (w 0x22c1ae85df10c6 0x1efa3d6c8571096 0xc44e24abd82d2 0x2b0e14e829f1583)) (q (w 0x15d42488ab30ed1 0xa7c0cc896f01b6 0x190c0cb82c9053a 0xa7c0c68ac09567) (w 0x24c432a8ac1853a 0x151c19088451566 0xd9c54586250c56 0x149442687ff109e))) (q (q (w 0x208c3d688530a4e 0xd7442c85df0bc6 0x1eb642b884b0116 0x2b1631582eb0b91) (w 0x2932563c5851265 0x218454586251566 0xd9c56285471502 0x213c429884d0ffe)) (q (w 0x13ac29485230a56 0x172c41187ad10a2 0x21742f183e507ba 0x22c1ae85db10b2) (w 0x2a323d6c8571096 0x15ec562c57d006a 0xa040cb86550b3a 0x1544310862b0b92))))) (q (q (q (q (w 0xf742ef85e30f5a 0x215c411808b06ba 0x105429b408b9096 0x2b264a685368f5b) (w 0x28ca565c93f0d09 0x1d5429b4acd88ca 0x17e4567c7830f0a 0x14e2569c40715a3)) (q (w 0x17e43c187850eaa 0x101c53284748f07 0x19cc2a78ac694cb 0x65c3a682d90ebe) (w 0x1f4c1a486430e2a 0x125c24d84931466 0xd742c58acc8927 0x1d743d38710892f))) (q (q (w 0x18dc2a787118692 0x17e4484856f0806 0x1d643be87990ed6 0x11d4399873b0f72) (w 0x26da3afc3670b0e 0x161c5684ac782d2 0x19fc3168a3310c2 0x177c43184ef127e)) (q (w 0x2134428835d080e 0x14b4294843f08fa 0x22c2e5884b10ae 0x2112566c85d10b2) (w 0x215c4118321148a 0x291606180c70ffe 0x212c2958ad1889a 0x2b561ab8acd0116)))) (q (q (q (w 0x2994248849313b9 0x2b54426840706ce 0x208442483cf0bc6 0x183c42b88551046) (w 0x22c21685cb0b62 0x2b34427885d10b2 0x8144918a708927 0x19d427785f103fe)) (q (w 0xc1c4db492390ae 0x218c56bc69315ab 0x28cc4ee892315b3 0x1184232846310a2) (w 0x2b34249835d0882 0x22c216884b10ae 0x248e2c3856e8927 0x22c425835715a1))) (q (q (w 0x124c42985250a46 0x1cdc47385f8959b 0xd9c3af84750802 0x2a0c0b247378b0e) (w 0xfb20b2c527109a 0x1ee42e487290746 0x17e4499877d0a8e 0x1cdc24f87d302ca)) (q (w 0x19d42f8820303fe 0x215c42a88211092 0x21341b385cb0b62 0x161c292884f0a4e) (w 0x71c150416590ba 0x169c0b28ad88e6f 0x125c232846310c2 0x212c42b8acd06ba)))))))) (q (q (q (q (q (q (q (w 0x214c045842d0c1e 0xbba0b2c8590926 0x2a1c14186230b7a 0x1184411866f0d0e) (w 0x5942ed835d08ca 0x124e04588571096 0x1d7e3a9895708ed 0x239e538853502a6)) (q (w 0x13bc24989dd0ffe 0x218c2208851085a 0xd7421f884f0bb2 0x215c42581650bb6) (w 0xb3c4db44938116 0xa72343c66f0d0e 0x27440cc81970582 0x188c2a385bd0aea))) (q (q (w 0x1d643b589b704ce 0xc8423a88450e76 0x2adc3ff88571046 0x21341b3868710c2) (w 0x208c24988530a4e 0x119423085dd085a 0x176c1ae843f109e 0x22c42b884b02ca)) (q (w 0x704339416590b2 0x65a249c59d0afa 0x1194321835d0bc6 0x1544249866f0d0f) (w 0x21342c28aa48e77 0x255e244852d0af6 0x1674541c1a50af9 0x118c52e8692950f)))) (q (q (q (w 0x177c31f835d08c2 0x1c4e389834894bb 0x5942a884930d0d 0x215c425808b0922) (w 0x18b454b4aa59046 0x22c52e88630b96 0x2a5e41188571096 0x17241d18a6f09a5)) (q (w 0x11341ab85f103fe 0x2a5c31180c912ae 0x5942a8842d0b96 0x218c27784cd10ba) (w 0x215c425808b14ba 0xb5c42349579046 0x213c24d87d30596 0x65c2f1835d087e))) (q (q (w 0x124c39d862304f6 0x15444ab8491154a 0x215c425808b02ca 0x167434348479046) (w 0x3241be86230af6 0x1cfa4abc551000e 0x7fc2e483c7000a 0x255c22683570be2)) (q (w 0x211c42985270a4a 0x29740b28551099a 0x208c42b884b0116 0x9fc13e85208e7f) (w 0x1a1c0cb84fd0c46 0x15ec2c2859d1546 0x10b42e58a6506be 0x297443181650aa2))))) (q (q (q (q (w 0x208c42b884b0116 0xb440cb4521880e 0x126c249873b0fa6 0x178c1f385210922) (w 0x213c1ae8853109a 0x110426d85230a56 0x1cfc42884e7088e 0x22c42588571046)) (q (w 0xb4642e81650aa2 0x14862fc876d0cfd 0xd400b83c306f9 0x16bc2e4857b0afa) (w 0xdf2343c18b03fe 0x1cee2bd857d006a 0x1cfe2bd89190b05 0x218c311862d1291))) (q (q (w 0xf9c06380c9017a 0xd7422685df07ca 0x22c2e5884b10ae 0x211e26681650aa2) (w 0x118c3438ad70be1 0x211c1ab844508ca 0x11d439987b90f56 0x208c244884f13ba)) (q (w 0xd7c045842d1096 0x5942a882d10e7e 0x2994426468790ae 0x111c42789dd0a56) (w 0x22c216868710a2 0xb4439f835f10ba 0x1a1e42b81650aa2 0xbc2423c4890115)))) (q (q (q (w 0xb943494919850e 0xf1c0d386230b92 0x11341ab846508c6 0x14003818d0316) (w 0x149c39d837d0b5e 0x212c41184cd108e 0x1544168873f0116 0x1a1c429885702ca)) (q (w 0x211e291885085a3 0xb46343885305a2 0x65a343c5950cd5 0x154439d859904c6) (w 0x13bc4ee88e69293 0x252429387ff10a6 0x214442786230d0e 0x110421f846108ca))) (q (q (w 0x17742ed886306ba 0x215c41182d10bb2 0x1544045842d1096 0x2a2c315408b82ca) (w 0xb4607d8a3c82cb 0x25ba473c63f0d1d 0xa7c14e8989090a 0x21144db8267058a)) (q (w 0x2aca4a4c7ff0642 0xb142a386251312 0x255e4db8a5104ce 0x1a842c4874d1525) (w 0x10e400d800314aa 0xfc423a8479075e 0x1dac394873311da 0x1d5c3a787590f72)))))) (q (q (q (q (q (w 0x6e20383670a66 0x19cc52ec1c50b55 0x190c130862494cb 0x5c4ea84c894df) (w 0xa7c14e803112de 0x99c0ed81e5058a 0x17141908845136e 0x208c29383bb0ffe)) (q (w 0x22c42b884b06ba 0xc844ab88449527 0x255e42683670ffe 0x213c42b88231526) (w 0xa7a549c8591292 0x7943128a4f1262 0x10543df4a4f84ce 0xd2638a8348952f))) (q (q (w 0x1b9c2b7874d06c6 0x6e431081850a8e 0x17fc31686370c72 0x1dac3c389090cc2) (w 0x17543ab87590f46 0x101c2c38aa30a66 0x18ac14086548e2b 0x7c43ec4aa58c42)) (q (w 0x1ddc3ce85d70f3e 0x18b43d3865b1556 0x151c2a786210eba 0x183c42a88211092) (w 0x101c42c85870b62 0x161c48f45d790ba 0x1d7642e840710b2 0x25543bbcad50d29)))) (q (q (q (w 0xd9c2eb875c8fb3 0xb0c14f45d7909a 0x2114133875d81ee 0x12ac3e989b70642) (w 0x208442484ef0e2a 0x2aae3ff886110aa 0x129c25081f10db9 0x1df448e85f90bfe)) (q (w 0x1b762c388551092 0x14cc48ec9030cb5 0x1a5434884ed0c5a 0x1d763ae87d29567) (w 0x2acc42284ab04ce 0x218c56a89b70642 0x213442884071556 0x14b429488530ffe))) (q (q (w 0x21842c383cf0a4a 0x6ca555c85910ba 0xa7414f818d0062 0x99c31289310caa) (w 0x19d43ff8321108a 0x1a420d9c8571046 0x14d2559c62505ca 0x1d4c554869512ea)) (q (w 0x18b432d879d0f3e 0x161c1dd85c51566 0x27740d988630bae 0x218442e83cf10b2) (w 0x218a2ebcaab109e 0x175c42981b30fb2 0x215c425835d1526 0x19dc29941b38116))))) (q (q (q (q (w 0x1d8c3dc874f0dba 0x101c2b78a811222 0x21344ee854706ce 0xef429588530b82) (w 0x213c0d988510a46 0x2a4c43085871556 0x216404585b110ba 0x215c425835d079e)) (q (w 0x65c5378a4c8367 0x181c30585a103f2 0xeec20b87ff0b8a 0x22c425835d0366) (w 0x14da2ebc82310ae 0x1ec36ec3ef133a 0x252429747638812 0x19ba2ebc4cd0bae))) (q (q (w 0x190c16787d98a82 0x16844db8249032e 0x175c20f86070c16 0x212c1ae808b1046) (w 0x29322ebc1b310ae 0x215c4118675149e 0x218a4a4c7ff1096 0x295a3bbc9490eee)) (q (w 0x163400f8439085e 0x15bc2ba83ed08ea 0x1ee43b587290e66 0x25ac3ab874f0eb2) (w 0x1a5200fc3670a66 0x13c443187eb0622 0x213c4ee801f09de 0x171442985470eee)))) (q (q (q (w 0x108c1f0884d0b82 0x288c1ff841707b2 0x208442485d710c2 0xd7442c808b10aa) (w 0x7e0d988571096 0x14a42958957109d 0x14e2217c8571046 0x1efc03d84399306)) (q (w 0xffc210849906ce 0x213c429884d0ffe 0x14a4291852b1446 0x7c428842f10c2) (w 0x212c42b835d0366 0x1d1a00fc8590116 0x2a6c00f41b38eb2 0x23b44868908885f))) (q (q (w 0x1ca62e98aa28baf 0x170c2e08061078d 0x13bc3a985348e67 0x2164491885c8e8f) (w 0x1c5420387288eef 0x1e7c3a347158b0e 0x19dc48847298f3a 0x1d1e1b387151502)) (q (w 0x21643048585123d 0x217455b89108f3b 0x1ee642c884d06ce 0x29843048249032d) (w 0x1dac2b789b70b0a 0x1ec1f887310eb2 0x288c21383ff0f7e 0x1ffc1b385470f72))))))) (q (q (q (q (q (q (w 0x148c293884d0e66 0x218442588571046 0xe8c2e047b990b2 0xd9c3a385d70a8e) (w 0x17041d18a7a8baf 0x94412581968e8f 0x10a43a385470f3a 0x175c42e8a2307fe)) (q (w 0x2084424884d06ce 0x216442b88551046 0x218c3dc885313ba 0x2a6431686490c8a) (w 0x7c1ab8861109e 0x2422125c42f0116 0x94642c885d0e52 0x29840df829d0551))) (q (q (w 0x161430481f9032e 0x1e8c32f865b054a 0x17043ab861b0eb2 0xffc1fa85330b8a) (w 0x214427782511446 0x214c4ee824b0a56 0x192432288630f72 0x208c4278a990c5a)) (q (w 0x10bc430835710ae 0x2112125c08b003e 0x26dc19084ab0eba 0x2084424885d0e2a) (w 0x13bc42c87ff10aa 0xb0417b833484a3 0x21143da89c90d06 0x26dc190875904a6)))) (q (q (q (w 0xffc21485370eae 0x218c27782511446 0x2a6431686450c36 0x1ffc42688510e66) (w 0x1494296852910a6 0xd5c21788610496 0x22c4258857003e 0x92e18282f0803f)) (q (w 0xfb2128c1cd0669 0x15440b2425386ce 0xb0414f401f803e 0x1ec4d5847a82cb) (w 0xa7c018829c8553 0x10be06d892887eb 0x54c07380e909b1 0x1d1423a847b093a))) (q (q (w 0x1ddc3b487850e72 0x212442e849710c2 0x212c42b88551042 0xc8442c8367085a) (w 0xbd402f83c681d3 0x10bc2ba44978b8a 0x1d6439c876b08f6 0x10be39787310f0a)) (q (w 0xfc42ebc07b0f7d 0x19ba38ac3ff084e 0x1c54511872f858a 0xc8442280e9085e) (w 0x21343ff89b706ce 0x2a2c31185470a4e 0x214442c842d0116 0x212c1ae846508c2))))) (q (q (q (q (w 0x3a6427801f10ae 0x362217c3450aa9 0xcfc52940d98176 0x154e0c185528aab) (w 0x11320d8c17d0361 0x15a4328444d8686 0x194e2b486528ca3 0xe0a2abc1830aad)) (q (w 0xcfc1be4383867e 0x9b60c0826c86fb 0x79a228c34308a1 0xd041e341e782fe) (w 0x6d60be81b4878f 0x193a1bfc33f06fd 0x15a4498464f8ad2 0x19562b486548e2b))) (q (q (w 0x17b21e5c3410795 0xd041e445ed8ace 0xf361a083cc8793 0x169a2d4c5650b51) (w 0x15942d545a78aca 0x16be2b285ae8b57 0x16b22f8c5670be1 0x15a41ce45ad8aca)) (q (w 0x113e1a1844e873b 0x297a398c33f1485 0x11bc51d47478ad2 0x18f62b0863c8eaf) (w 0xeda1dcc3390771 0xce41da43b78672 0x18ee2b0863a876b 0x66a0bcc17904b5)))) (q (q (q (w 0x5dc0ea417582ea 0x75619b836c8337 0x152a12dc17b0a99 0x5ec2a7436d82f6) (w 0x152e0798a9e82f7 0x267a2a6c9711275 0xce4539454f900e 0x1da63fe89b28ebb)) (q (w 0x295a3bbc18313b5 0xcec52a479d8672 0x1ee60c489808677 0x69a411c49b14fd) (w 0x1a8400141a78012 0x1a8e35180028d43 0xa34dc69b0005 0x1a7c001469d8d3a))) (q (q (w 0x9635880248007 0x612028c6b300a1 0x1b840c2469f8dbe 0x1ace37181848d63) (w 0x61236fc6e50309 0x1bd40fb41858dce 0xc96381832483ef 0xe32370c71f0719)) (q (w 0x1c9c1eb438d8e3a 0x1b3e3d786ce87af 0x1af2362c79f0d89 0x1e1437046bd8f0a) (w 0xf5e3c283d68dc3 0x1b42363c7590d8d 0x1d6402846d18eb2 0x1b0638786c080a3)))))) (q (q (q (q (q (w 0x1b4a364c70f0d91 0x1c3c0fb46d38e1e 0x1b8e3d3871883ef 0x1a6a372c7a70ddd) (w 0x1ea4358469b8f52 0x1a763cb869c8d63 0x1c4a359c7970d65 0x1dec00146e78f2e)) (q (w 0x1b7e3bd86de8007 0xd22350c74d0d41 0x1c1435a43498e9a 0x1bbe38286f28d6b) (w 0x5a351c7050d45 0x60c00b417d82fa 0x5fe0bf80168307 0x5a0c0c181002d))) (q (q (w 0x1ff400b41898312 0x1bd641f80168de7 0x5a381c83d002d 0x210400b47058fd2) (w 0x1c4e41d80168e1f 0x65a00bc7bd002d 0x3c0cb40098012 0x4e0098196801f)) (q (w 0x96a0cbc82d032d 0xcf41b6425b867a 0x5ee19e817a86db 0xdb212dc55b04b5) (w 0x156c0bd433d8ab6 0xdb645384b882f7 0x155a25cc3450aa5 0x11943a345578ac6)))) (q (q (q (w 0x1c662b487568ab7 0x65a0c1c3450305 0x201c3794197914e 0x1bd645686f48de7) (w 0x1c12381c8ab0e05 0x22bc38747058fe2 0x1c4e45487128e1f 0x1dda00bc7c5002d)) (q (w 0x159c0d3471d80ba 0x10fc22080e8834f 0x215c425801f06ba 0x1494522844c81d3) (w 0x7c07483570a46 0x6041bd844c81d3 0x7ec009471f8192 0x199438a82850d2a))) (q (q (w 0x160c0e281b1053e 0x30c064837d0c46 0xd5c1ed844d000e 0x149c291873b078e) (w 0x26642e080610a4a 0x22c00f80e90aa2 0x94a074c8571096 0x26843954253875a)) (q (w 0x62c2d6860c8e4f 0x1d1e51189ef0406 0x6023a6c2c51089 0x188a3abc00f0012) (w 0x182a3acc44d0192 0xe24489477787ca 0x1dee02e81e68713 0xbc43c2c05d0275))))) (q (q (q (q (w 0x3406389f48f2f 0x1a8437d479f889a 0x197c4af84768df7 0x1ea64b183f28f4f) (w 0x291a3d7c5e51445 0x119431547bd88c6 0x1fa654587c58c46 0x1e7e545879f0c55)) (q (w 0x149442585530fd2 0x27ba3f4c0e90a46 0x1fc6303860d0406 0xcea3fec95109ad) (w 0x55426b84d909e6 0xfbc1b4836100fe 0x102c55e482d87da 0x1dd44a381b3105a))) (q (q (w 0x26dc3e2854714c6 0xeb441088551516 0x215c1ae885d0ffe 0x2134292884f1096) (w 0x216c29188510a4e 0x2a7426b482d81d2 0xbd41778123060a 0x26843b785b903a6)) (q (w 0x109c2eb83ee8edf 0x1ec0ac45d787fe 0x1efc06d883b824a 0x5840b482a30fd6) (w 0x1cac2eb87f10aee 0x21142a3876f0dae 0x2a2c4db83210f8a 0x19d442d83ad0ffe)))) (q (q (q (w 0x20f627a86ec8baf 0xd743f485d71059 0x149c426884b10ae 0x175e074852310a2) (w 0x218c4aa864515ad 0x212c42b835d0bae 0x1fa603d83ee8baf 0x20ea416c0c30899)) (q (w 0x1f4c3f587bf01be 0x1b5c550816102d2 0x1e7c4db85470ede 0x1ffc42784cd1516) (w 0x2134074885b075a 0x175c1ab85250a4e 0x1e7e32a86248edf 0x20ee3128715053d))) (q (q (w 0x17f441fc76d0d01 0x22b63168a769083 0x3c00980091379 0x24362168624915f) (w 0xbc417785eb0ef5 0xb8a488c5110d2a 0x247e51e829f034a 0x3a45458ad51221)) (q (w 0x3a62eb876f10c6 0x11da2ebc3070d29 0x3ec4de476f885a 0xdec4de491181f2) (w 0x3a607488469253 0x1cb2498c96d0d05 0x24ee308872d8f1e 0xdae03b836b07e1))))))))) (q (q (q (q (q (q (q (q (w 0xfba3cec43d0f39 0x1d92396c6130e5a 0x254426a494992da 0x13544d1847692af) (w 0x10dc24f80df12bf 0x151c2e5873292c7 0x1e3c3d586110cfe 0x25ae26a87431296)) (q (w 0x1e9a498c9310dad 0xb144bc47a781ca 0x1d36190874c92e3 0xcaa4bac94507e5) (w 0x260e3db89818e1a 0x5624cfc161136d 0x37c03d847712b2 0x5a43e987bf093e))) (q (q (w 0x1fac09289b71542 0x149c42687ff133e 0x3a442f843710c2 0x26ae292884e92b3) (w 0x7fc2f8495992b2 0x276e2e089b38b92 0x11da51dc9a109b1 0xb40be4a4381ca)) (q (w 0x1e9e15687a6948b 0x13d417c86a70cbd 0x282c39c46a78c5e 0xd9c2a484750b66) (w 0x256a523c437075a 0x211a4adc36700f6 0x2fc4de484792b2 0x2936317886292b3)))) (q (q (q (w 0x293e2ea85d31225 0x17e22e8c5d11225 0x18b44b54a538b9a 0x1fac33784f5024a) (w 0x1ffc4db8161058a 0x25ae42889791096 0x14944b58437109d 0xd7425e80e910be)) (q (w 0x2144423884b10ae 0x26dc325872e92d7 0x12f4293896b10c6 0x25e4425885706ba) (w 0x1d040ac496b908e 0x5843f58125107a 0x1ffc4db80df00f6 0x1f4c4268525109e))) (q (q (w 0x149c56387bf1542 0x1d064b5885b10a2 0x1d04431864b15ad 0x212c42b835d0a7e) (w 0x19ba3a0c523108e 0xd9c2b748478c5a 0x49427a84d492d7 0x295e3c7874294ab)) (q (w 0x22ba52fc15d136d 0x24a439f48af90ae 0x215c4cc855103ca 0x24a600f84490116) (w 0x29be28b851906b9 0x10b42e083a309a5 0x1972539c01f0aa2 0x29ee2c885ff0372))))) (q (q (q (q (w 0x1cca53fc5cd0cfd 0xe643044a8186a2 0x2a045394a938c16 0x2a06266884b0aa2) (w 0x170254cc5511549 0x9d431e4a9b8aa2 0x10fc31042758cc2 0x9d432d463d8c8a)) (q (w 0x2a76323862284eb 0x7a54fc1a50541 0x215c425835d0882 0x1b9c3a585029547) (w 0x176c1de85c08a07 0xfb402583b88e97 0x2a3c341404b87e2 0x2a641a9801e8773))) (q (q (w 0x18bc53f4a9990ae 0x4e41e284ea94ff 0x36606c81209553 0x22c0ff83510be1) (w 0x2aae2a88a9b0b92 0x15f2559c95d08ed 0xbca55bc5830726 0x1d7c29a4ac7860e)) (q (w 0x195438a8ac08ebf 0x2b3609a82f09583 0x154454d83db0e65 0xbcc13e826c95a3) (w 0x98c3114ad785ea 0xbca56dc64715b3 0x2b7e0f28add8266 0x2b861e3800d0899)))) (q (q (q (w 0x1a0a571c36708e9 0x76c1794ae585ee 0x17e2574c30315cf 0x1fc2575c4010ba6) (w 0xa723f8c3510b2e 0x26941f74aed84ce 0x2bbe27e8536934b 0x2302578c62d0cd9)) (q (w 0x246c2fe4af38e42 0x2bde162833495eb 0x15f42bd80350361 0x2bee248853895f3) (w 0x39e21d80e708f5 0x10ee25b84af06b9 0x12be2bd83910e75 0x12fe26284bf06b9))) (q (q (w 0x23be23483e111dd 0x19ca57ec5df06b9 0x13f456542d785ae 0x193415f866c9597) (w 0x1784187869495ff 0x193418586929603 0x2c1603880b29607 0xbbc17980c504d9)) (q (w 0x2043518724960f 0x39c1f8804b00fe 0x994151407f86ce 0x39e15f866e8103) (w 0x2c26184825d05e1 0x19ca585c2870ca5 0x2c3e2ce8b0d8592 0x2c461a983570e81)))))) (q (q (q (q (q (w 0x1aaa589c42f0b81 0x27da58ac7b507fe 0x10cc3ce4045808a 0x1e7613289bc8867) (w 0xa7c0d2825d115d 0x7940ed89110542 0x14d44a684d6962f 0x2c66241857a929b)) (q (w 0x7a571c43715c5 0x15441c884af08fe 0xbba23fc84b11fa 0x2be258dc26703b6) (w 0x99c1784b1d8926 0x15bc2a385c0963f 0xd9c23a8739122a 0x10b41de8a9b10b2))) (q (q (w 0x214400f808b1546 0x294e2038a529547 0x2c8632182630c49 0x14720bdc71102f5) (w 0x18fc47386910622 0x2c8e2f386908e23 0xcd23acc7590c41 0x99c5614b258606)) (q (w 0x2ca60e585aa964f 0x752595c3770af5 0x1a8c3ae871b068e 0x1354010804d0172) (w 0xd1e23b847509a6 0xeda38dc6b10ded 0x2712390c8c10e42 0x290a3aec5a10b2a)))) (q (q (q (w 0x1343904a438936 0x2cb653a85fc8e43 0x840ea4b2f8a6e 0xd1a0eac47708ea) (w 0x15ac5894347886e 0x240c29a4b138746 0x2cc61a9851c9207 0x196a599c30705dd)) (q (w 0x2c4c2694b3593e6 0x25742d88437068e 0x11141ae4b139296 0xd243ca863a966f) (w 0x19fc13b845d0c77 0x18b4572445d8d0a 0x2ce6230801e95cb 0x22ba20bc4171405))) (q (q (w 0x2ce42634a03849e 0x29862cc8a60898f 0xbd259cc62d0c49 0x99c41d4b3b84d6) (w 0x145e28b86929077 0x189259ec9030cc1 0x1d3a572c2f115ca 0x1e52589c5351626)) (q (w 0x247429c47958692 0x2cfe208858f123b 0x75646086e303a9 0x1852371ca850f25) (w 0xf8c1ae4b418c5a 0x2d161ab85ec9687 0x24ac5a3ca750bfd 0x10dc23b4b49882a))))) (q (q (q (q (w 0x2d3649782f09697 0x19aa5a7c64d0cdd 0x251c3ba48ef91de 0x280e1248a0296a3) (w 0xcd25a9c2030d21 0x2841194b55844a 0xd8c37b83f10dc2 0x18cc31a8a4f0d62)) (q (w 0x7c4410884910aa 0x28635485f90bfe 0x22ba0f8c4fd1561 0x2162319cb250602) (w 0x18cc0db859d0142 0x1a0c3a7899b064e 0x25b418287eb09fa 0x89419a82f70ea2))) (q (q (w 0x14e43aa86a90bfe 0x213a050c585080e 0x2a0423e88590036 0x2154050885f003e) (w 0x252c1cd88211092 0x294c42d8aeb0e9e 0x1fac27e85f90b96 0x17fc1128335060a)) (q (w 0x101c29c87550d52 0x12443348585109a 0x167403f88588037 0x1ffc551863310be) (w 0x6c4288529109e 0x17fc42d8225066a 0x25743548a5315d6 0x14e43a787551336)))) (q (q (q (w 0x2084424884d080e 0x1244334839b0b0a 0xd1c539885e8037 0x172c2e6856b10b6) (w 0x8940e585fb0b56 0x161442e88211092 0x1fe545885e803f 0x71452a829d086e)) (q (w 0xcd418286330fd6 0x25744a586a9003e 0x211429a874f0eaa 0x1ffc4288321146e) (w 0xfa4296852b109e 0x217433486630036 0xe6c248885310c6 0x217c49484c68037))) (q (q (w 0x1a0c2e6862f10b6 0x14d43a8896d0d0a 0xbdc18287eb09fa 0x16bc0e581cd066a) (w 0x218c42e88610b4e 0x6c1cd849110a6 0x7e23586528037 0x2a2c4c440a18cda)) (q (w 0xc8414e8844868f 0x6fc263c7ff1516 0x24aa2d3c347115e 0x19b2370c415165a) (w 0x13f41dc49298ca6 0xbdc18287eb0773 0xc405f80fe94a7 0x211414e829f090a))))))) (q (q (q (q (q (q (w 0xbc40b187ff0642 0x6340c8828104aa 0x194c2d3833494e7 0x19b4235833514e6) (w 0x18b4248886314a6 0x6c42989710cda 0x244e17e89128b4f 0x103420885910c6e)) (q (w 0x17f42fd867f0d0a 0x1d543a886a912da 0x22bc27e826f0a6a 0x9340af82470fd6) (w 0x212442a86e10f7e 0x1a0a539c2251042 0x293c38084f705fe 0x197c53d82b10dbe))) (q (q (w 0x1d4c354896d11a2 0x105449587550ea2 0x57c0ae87bf0fa6 0x20844248855027a) (w 0x18bc59f85d5064e 0x10d4146817889ef 0x1be419e86110c26 0x293c352869f0ec2)) (q (w 0x197c17d8591067b 0x2344341865b1212 0x1d443a989e712da 0x1fac27e85350e9e) (w 0x21543178b3f09ee 0x17542e688211092 0x131c0df8254886b 0x2a6a1a3c15f068e)))) (q (q (q (w 0xfe647e847f07f2 0x1efc15b81630fa5 0x18dc2088415149e 0x242433085ff0c72) (w 0x23441fc88590b0e 0x14d43aa87530d52 0x217c1a387eb09fa 0x172c2e6885b086a)) (q (w 0x215419a822514e6 0x124442e88211092 0x6642a38570868f 0x11fe54584c70c46) (w 0x216c1fc88590b0e 0x25b434285cb0b9a 0x14d43a7875111e2 0x18b431784fd10be))) (q (q (w 0xbdc1828a530fd6 0x1244429885d068e 0x74c2da434790c2 0x16d41d5819a87f3) (w 0x2a2c48681d48757 0x1034426852d109e 0x18dc52785fd080e 0x16442c7862d0c72)) (q (w 0x2344330865f0b0e 0x1d543a9895d0d52 0x208442488550e9e 0x1a142fa866083ab) (w 0xbfc27d8684881b 0x1a9452787010e2e 0x18e431b81e90dbe 0x197c45785910b1e))))) (q (q (q (q (w 0x234415d82c10cc2 0x1d443a9884512da 0x1efc3ff892b0642 0x212442a813d02be) (w 0x13de15283271042 0x1bdc119809d02d9 0x75434281ef0d62 0x18e431b885f149e)) (q (w 0x197c2c8858f0c5e 0x1d4c4b688d10cc2 0x1fac27e85350ea2 0xd1c152811f09ee) (w 0x215400d85a710c2 0x218c42e88211092 0x6e2488853064e 0x47e31c8637149d))) (q (q (w 0xcf21a3c3df00dd 0xbf417d85910b1e 0x19fc32f865b1212 0x279c317868314fe) (w 0x23443a8896d0e9e 0x10d433f433d8ea6 0xadc33043df8c5e 0xeac42d44fb8b22)) (q (w 0x1a41eb83a31556 0x163c2ff43ab8466 0x2c4c42f43d78822 0x14ac321884f10a2) (w 0x1efc12388af0a5a 0x101c20a885b109a 0x17ec2ff85cb0b9a 0x19cc33785850396)))) (q (q (q (w 0x1d5435488211092 0x2562208c2250a6a 0xbc414f803103ca 0x2a2c263885b05de) (w 0xf7c539885f0b9a 0xc84422841110c2 0x14d43a8896d0ffe 0x214c00d885d066a)) (q (w 0x11fc42c441190c6 0x47c263858f034a 0xc843198845036e 0x208442488550ffe) (w 0x21841ef885f0c5a 0x294c342862d0cde 0x25b420882f70662 0x14d43a7875111e2))) (q (q (w 0x218c429801b10ba 0x14b424d884e87bf 0x21343df81630fa6 0x17fc208c407082a) (w 0x213a23fc7550d52 0x104429b45a78a5a 0x19cc2c2847f0823 0xbec341447f844a)) (q (w 0x17f42c88659149e 0x1d44354896d0bfe 0x1efc20a85370eaa 0x1f4c0ae81630fd6) (w 0x218425084a70956 0x215419a822508fe 0x1a0a23fc8211092 0x250c20844a1908e)))))) (q (q (q (q (q (w 0x11fc17b84a10f6a 0x1a0c08f86848823 0x14dc0db875112da 0x58c3df84150c66) (w 0x218425384ab0fa6 0x11fc17b83310822 0x2084424885507be 0x218c429801b10ba)) (q (w 0x12ac21a8a7287bf 0x9540e5867310c2 0xbcc54581f910be 0x1f4c19a813505e2) (w 0x1fac0af815d060a 0xf7c27784fd10a2 0x6c429886310ba 0x18bc0ea885e8037))) (q (q (w 0x7563a988d10cbe 0x7544b688d10819 0xeaa1efc7510ea6 0x1c5c37b86e504b6) (w 0x1ac434f88590ec2 0x163c2fb86370d4a 0x217c0dd85f50b0e 0xcf417d86610cbe)) (q (w 0x1fac4f088d103de 0x1d3c3aa875303aa 0x215429a83df09ee 0x218c42e88211092) (w 0x25e20eac2a5064e 0x754430425b8586 0x756429801b12e2 0xeae3ff874d10c1)))) (q (q (q (w 0x75427e87eb09ee 0x218c429801b10ba 0x75425583aa83ab 0x214c00d825b0fa6) (w 0xc4061817c8037 0x8840d6855283ab 0x77c17943ab83c2 0x1036312887c87bf)) (q (w 0x2762208c74f1255 0x21fa21ac7550b0e 0x18bc206447f8956 0xad4195440d8c5a) (w 0x13de1d6886e894f 0x209a2a9c08f043d 0x164643a8013001e 0x29c22fac13505e5))) (q (q (w 0x242c845f789e2 0x11ac23086208b23 0x1b7e04682208c67 0x18ca372c1e105e5) (w 0x8e410f46f78aa2 0x1c06230844c8df3 0x20b23a6c1a10af9 0x25744a0476188c2)) (q (w 0x250623b8585105b 0x11d24acc6931101 0xbba4b8c4d91346 0x13d44ac497984c6) (w 0xf741e3495989da 0x264a4d1c5c90b86 0x26741f74a538746 0x9d63ca8274933b))))) (q (q (q (q (w 0xbc22c8c8750b21 0x7140da479584d6 0x2a6c2a889b294e7 0x12bc1cd835c9367) (w 0x188a53dc5510dee 0x872540c2630c86 0xc042c84a8b8342 0x3141774aa38606)) (q (w 0x1fa44004aab85e6 0x29b443783c110d6 0x252c4cd83a30246 0x21bc09a87ec8fd3) (w 0x1d3c29b84ef09fa 0xb410e47e98fd2 0x8941158845043e 0x24c1f7886a9563))) (q (q (w 0x102c3e04aeb80e6 0xf942e24b1390f6 0x2d5e2e585fc967f 0x27225acc41d02d9) (w 0x184a5adc18b0472 0xf64214478d8f1a 0x2d7614c82f487b3 0xa825afc0c10301)) (q (w 0x5f41114b618356 0x7140d84b6382fe 0x1e420d8c57b0b06 0x29d429d49d993b2) (w 0xf9428e453b943e 0x17ea5b2c6930d22 0x19bc2c2862d107e 0x274c471483f8ce6)))) (q (q (q (w 0x2da6140869096cf 0x17c25b5c68d1615 0xbc2c14b6d840a 0x18fc3104b6f805a) (w 0x27ce4f9868096e3 0x27e6032806713f1 0x2dce09380cd0285 0x17b25bac63f14ed)) (q (w 0x1a4c17781ff0a22 0xb942e345118d22 0x1a3c34883db16ef 0x137c5bb4b798bbe) (w 0x1a4a26fc68f0d22 0x13942e482e509b6 0x2de41a1843b0eb2 0x18cc31f86230c42))) (q (q (w 0x1c4425a82da89b7 0x1a4426f83070eb2 0x6540c7856716ce 0x2de432b863309b6) (w 0x12d631f86230c42 0x1d5c2f0830f0d21 0x292c335827b0aca 0xd0c06484b50cde)) (q (w 0x12d631f86230c42 0x136e2e183dd0b91 0x20e03e80830f75 0x20c40480790f8d) (w 0x20e20387c680f3 0x219226fc40b0bfd 0x26da18fc8ff063e 0x19a40f082e5066a)))))))) (q (q (q (q (q (q (q (w 0x188c1cd85ab0396 0x1e0e20387828e23 0x14e2432c97b0115 0x267620388ff933a) (w 0x18cc1cd84db06b9 0x1c442b286210686 0x178c0ed85c68e23 0xef426482d90eae)) (q (w 0xb6613d835106b2 0x148c16c84e513b5 0x18cc1a184b5088e 0x188406487110cda) (w 0x11f43ac42d98c46 0xb66319862105b2 0x1d5a388c3211031 0x159c2f1859d04c6))) (q (q (w 0x14ac54d89b3095e 0x12d423e875909ca 0x188c31080c90686 0x19b216cc2d90c66) (w 0xd742d289d7038e 0x2a040ed85670eae 0x1d2c27285c10b92 0x18cc16c847d0eb2)) (q (w 0x188c31080c90686 0x12be2ee85c285b3 0x6045b7821f10c9 0x8142e482f300be) (w 0x12bc51985c30406 0x292c13d875703b6 0xd0c31180c90cde 0x188416c866b0aca)))) (q (q (q (w 0x188427287588c67 0x14b402f83c689cb 0xd4c272844705e6 0x17242e182050c66) (w 0x9ec3ab81db09b6 0x19ac2b28a4b0cde 0x18841a180c905b2 0x101c1f742d98c46)) (q (w 0x170c5b682f2888f 0x2bd447644e589b6 0x17242e183a30b96 0x2b2426b4633880e) (w 0xc8c03f486589e2 0x66c35086f080ff 0x3c00486f48d43 0x13b42eb46f191c2))) (q (q (w 0x8ec11a800891db 0x8ec11a87569467 0x102c305887a9593 0x1c9c1f74b6d87fe) (w 0x8725bbc4d70e4f 0x3c004817f02fa 0x204c0074b79832e 0x2df6409800896f7)) (q (w 0x2dee5be8b7b0de5 0x4a5bec5910642 0x16441908b7d1026 0x2dfe24c8a7096fb) (w 0xb402b8aab0de5 0x2e06179821f043a 0x15c5224b8383ae 0x75c522c21f043a))))) (q (q (q (q (w 0x75c555832110d2 0xc0c0eb8b8305e6 0xb4c16682c316fa 0xb0c4bd825a859b) (w 0xeb4432425b859a 0x96e199825a859b 0x2de2169caab1489 0xb4c1794b798026)) (q (w 0x2de45c2c1d705a7 0x26125c3c8071026 0x24b64968985863a 0x1c00982010f71) (w 0x205c52983ee9713 0x1c1c2e6899b14a7 0x102c17c832b1082 0x251450f8a529717))) (q (q (w 0x10dc30a87910d52 0x2e2c3f38135101a 0x1142529c40b0c5e 0x2dea228c4e108c6) (w 0x201c5c482f303ae 0x102c47d4b899026 0x24c40a88090b0e 0x246c1f748fb96de)) (q (w 0x2e2e20583ad143e 0x2dee409801316f5 0xbe427a89831435 0x1e4c27786aa9307) (w 0x14a4309880f101a 0x23ec40585470a4a 0x102c039862f14a6 0x1942355c0931012)))) (q (q (q (w 0x1a5447dc69108de 0x1aac5c6c81f14a7 0x96413382231036 0xa943dc82ef0352) (w 0x1eec40c881d100e 0x80c11b82391712 0x2dec11281f90402 0x103c2e6817a8d57)) (q (w 0x17ec1c289fd0c6e 0x15cc2b8865d0bfe 0x1c2c47888d10d52 0xbdc19587070e12) (w 0x20444028675170e 0x6ac40a85870332 0x20745bd81d7043a 0xc3c3dc417b8462))) (q (q (w 0xeb43fe8a1a881f 0x10bc1ab883a8e0f 0x1c1c40b85c3092e 0x4dc063880d09ea) (w 0x8143f382f50246 0x1bcc5c382f7061a 0x1eec04780891012 0x6a410f880702f6)) (q (w 0x2dec0eb821d0356 0x8145c3417b903e 0x103c0bd88191392 0x6ac14b82930352) (w 0x201c15286ab043a 0x5ee5bd81d71026 0x27f424bc9ff0cb9 0x964133881b137e)))))) (q (q (q (q (q (w 0x27cc32e46ab903a 0x27f4311881a8e13 0xbbc17b87090c5a 0x205c40f85cd0d56) (w 0x200a385c81d0b0e 0xb2c15e89b702f6 0x5ee12d892d058e 0x2441dc0131055)) (q (w 0x27ce44881d703be 0x80c30985c3145d 0x1e644f38a45085e 0xbcc2b585870cba) (w 0x2244555875704b2 0xbbc1338899110a 0x16144ec49ff93e6 0x151c2c0840b0c26))) (q (q (w 0x2dbc01787c3110e 0x276611282370126 0x224c5228223081e 0xb2c44d82a513fe) (w 0x1d5c149825905e6 0x226444288911556 0xb1c4f982ef04ce 0xc7449689b7057a)) (q (w 0x24ca207c25b02f6 0x2d4c10e493386ce 0xa4c3ab840f0c5a 0x221444882ef1556) (w 0x24b415e82c713e6 0x96c0bd831d136e 0x24007883a881f 0x8e4522483b9122)))) (q (q (q (w 0x2aac1798897145f 0x27cc442830f081e 0x5ec18e883b136e 0x96c49682bd058e) (w 0x88c4ec87b8881f 0x225c4ff8893148a 0xa4c44c862f145e 0xbbc179825904ce)) (q (w 0xb2c44d8885054a 0xb1c41d89b713e6 0x103c44e892d057a 0x27660bd831d04b6) (w 0x27fe0d480f30545 0x2d4e10e829305d9 0x26dc4f98aab13b1 0x96c49682bd058e))) (q (q (w 0x1c224ecc17b063a 0x225a5c4c5cd0b0e 0x22443178b8916b6 0x2e2618e88931136) (w 0x2e3e31187c50e29 0x16c425c8b891132 0x2e2618e889d054a 0x13d431687fd0d05)) (q (w 0x31c44586250ffb 0x29141d1842f026e 0x2e2444a89930b86 0x6ac14982f50246) (w 0x87418e889d110a 0x80418682050fde 0x20ec20789d905ee 0xb1c0bd831d13e6))))) (q (q (q (q (w 0x26dc49682bd0596 0xf8c4f7417b84b6 0x1c1a12dc6090c1a 0x295c26b440f89de) (w 0x240c32f49d98c26 0xbd40fd82f09207 0x10241d686dc94af 0x2e2655b837c8dbb)) (q (w 0x17142a383a30e59 0xd9c444472d8b86 0xa0c1774b919126 0x2e5606386249727) (w 0x2e5e0e381c10439 0xc3c2f088fb1601 0x2e66478857091f7 0x2c1a5bfc43716fd))) (q (q (w 0x284c3284b9b861e 0x2e7627886dc9427 0x10e25cfc5e10b85 0x28341794ba18812) (w 0x9ec5c94ba383ae 0x71c0e0821a9727 0x284e509864e974b 0x2e9e20484151175)) (q (w 0x1fe627784f10ff1 0x2722567cacf0bfd 0xa8a5d4c1930bba 0x20c29c4bab82fa) (w 0x8ac37040839256 0x2ebe211860c975b 0x1d3a5d8c41514d5 0x101c43246998d32)))) (q (q (q (w 0x25d64ba87449767 0x225dac1a90545 0x14e25dbc2cf05aa 0x9b41784bb98812) (w 0x2ef60ec82f29777 0x23325ddc9f11775 0x1fce3fc87f309fa 0x1fe63a1878f0c29)) (q (w 0xd9c205807d12c9 0x24064808b4a80fb 0xe324b2c54910ed 0xec2c683f11336) (w 0x25d426b438d880a 0xfc41c385fe880b 0x1aec35f899b0f0e 0x2b6205803b015a))) (q (q (w 0x7842c6c3e50bd9 0x2e4c35dc6930d22 0xc843794bbf850a 0x7844d14bc1904e) (w 0x2f160f085c89787 0x222a486c62d1219 0x264a5e3c86f0632 0x1fcc3fa4bc98b96)) (q (w 0x203c19088708fe7 0x1c46388887a8feb 0x206c25589fd1205 0x127c4054bcb903a) (w 0x2e543ca4bcd8cbe 0x2e565e488168f2b 0x1a4a5e4c5cd102d 0xa142c6c6910b1a))))))) (q (q (q (q (q (w 0x8740f0825a979f 0x148c292844c97a3 0x2f56292880e97a7 0x8825ebc4ab0dc1) (w 0x1b7a5eccb6f035a 0x5fc5bd86df833e 0x2f6e40381d703be 0x874046808902f9)) (q (w 0x2f6e4038bdb043e 0x2e5650f8b950bf9 0x2f7601580310441 0x19b40e883e30739) (w 0x16840ce86730c12 0x7fc5bd439d8592 0x18141ce821d17bf 0x2f745af439d900e))) (q (q (w 0x2dea302c2a1053a 0x14725f0c23f0472 0x29bc1f089550a0e 0x80c5c14be388de) (w 0x1ff44064be5840a 0x1f9c40f81370c4a 0xc3c0918a45018e 0xbd417b8201061a)) (q (w 0x1ff6403826705de 0x27f4407858b0cdd 0x201c342868109de 0x29725f3c81f1026) (w 0x2976336866f0736 0x194c235835314c9 0xf4c1c44a6594ba 0x17e40f781b904e6)))) (q (q (q (w 0x6e62fd86810cfe 0xadc15884ad149d 0xe262b8881484e7 0x2fa64058499120d) (w 0xa725f5c3570851 0x2f841408a690426 0x2fb6193892d136e 0xa1c534805d05e1)) (q (w 0x6ac4bf4bef8502 0x7fc101821c97e3 0x2fd62c385fa97e7 0x17d25fbc61b085d) (w 0xc1c19a45f58622 0xd2c21187f097f3 0xf8428e47f186a6 0x1a445f1869497f7))) (q (q (w 0x2ff62ca860897c7 0x2a4c11c8249136d 0xc3c5f14bff8bce 0x179c409880717fe) (w 0x1934185869097c7 0xb3c15f892c97ff 0x133428e84690cde 0x203a600c13d0a62)) (q (w 0x20343f38c0112aa 0x18342cf850714de 0xf943268813100e 0x23ba2cfcbff1606) (w 0x23be40988070c02 0x19b457f82cf1259 0x23bc2cf86030c9a 0x167e3268b0317fe))))) (q (q (q (q (w 0x23be16a82c91259 0xb545fc4aff8ce6 0x208e41187ce9803 0x23be2d088ef0cd9) (w 0x674304839d0c19 0x16844c289b7047e 0x93c5fc439d864e 0x23bc333839d1006)) (q (w 0x167c5bd85a115fe 0x5ae122816a873b 0xbc402e87950275 0x79a2cfc26305de) (w 0xbbc178805d1402 0x25f2477c6910bb2 0x261612e827b132a 0x141c40483ad1019))) (q (q (w 0x2784212841d0b6e 0x14cc0a4874f02da 0x74c1ff854f101e 0x261417782f111de) (w 0x17cc33a8813100e 0x20743e7880b093e 0x205c2e5869309da 0xe7418586910bb2)) (q (w 0x2806314881a8a67 0x2bfe5388b7f085a 0x151c57f84dd1019 0x14d43a789e10b6a) (w 0x48c40b84ed093e 0x84c05f82a295ff 0x143428a8baf0276 0x77c57f880f1492)))) (q (q (w 0x97417782f103a6 0x176429989b7125a 0xc2c34986910b96 0x207440988071016) (w 0x5aa299c7cf073a 0x143428a8baf11de 0x19d440988070a9e 0x1740f386930be6)) (q (w 0x1a442ec82ef05e2 0x14361d684d682d7 0x13744a58809101a 0x13b429a874f0a5a) (w 0x5ac40784ab0246 0x1f3c1ce881d05e2 0x1a442ec88170d26 0xb5c5330616))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,9298240000218438680622),(15,1135041812513890484),(18,125730867955240634914242567),(34,16617053857906804222867419894030376966),(37,827043686533867342118183862342),(40,129660024460957366941220875),(60,113259361722383),(62,279805581965369832402776670225),(63,98417968562207),(64,100616455241875),(65,12987435648587183956056),(69,8966185102140568354862),(80,76171514204269013099806900),(86,34155069318466083049578510),(108,534854176828931903333271257224),(115,1121530462130856117),(116,1094498417932353582),(143,20771641895413477735266988153133924386),(178,869295345343209622),(181,5132053817309384619113814988881950),(186,10846928735012546469894),(188,1378131176279400466),(189,1515673),(190,873790146729820294),(191,873792345753075846),(192,873796743799586950),(193,124804368777350),(194,14905419600110310195234),(195,873791246241448070),(196,873793445264703622),(203,107214464712872),(205,1342097980676988938),(211,623993417178057513059625566343),(216,8523413684433464967302),(217,3514715),(218,1035927981128999046),(220,34714767393885933500583382057903757640672481845282),(234,950366185211486346),(243,1053937981860438154),(248,4612172460519363936285),(251,130870204740245898366631948),(275,13577348635934796931113),(293,106114818744474),(296,1049444828667314345),(297,100949254004974105169363023),(301,9298244509318241452204),(310,1089971177462849682),(313,170161290326087664951897333753144326504473),(314,511805285337479959051515661745160391819330),(340,215426352766793142379607146513),(358,32342344752913181934067738),(360,1094492919233298567),(361,873801693615481002),(363,1121523865061171353),(364,9187577560622870315190),(366,1116998273120780440),(368,1116994424628682904),(399,12886393006),(402,1783460640435060766),(413,2028466291749516060052333485178886),(414,480499473734255572127530993747382554083357),(419,914325292021031050),(420,14942313105852063088706),(437,12322888955985366491143),(438,125903880405126),(446,963883583378350214),(447,1035941177416278150),(448,569515289851756770775348134022),(449,1035945575865442438),(452,13208904641871515795486),(454,2454426604289227855520991960768526),(462,1139547611097038878),(469,68613698392560558132019335),(474,12175256455500821782538),(475,12175328513094859710474),(476,4612208489316382900253),(483,981897982156300426),(484,1053955576194228362),(485,1053962173263995018),(486,1053962173398212746),(491,13577348635934058946608),(492,8265082710607321956496),(495,103365838323851),(506,101167352135815),(508,1630397080600928354),(514,27808651514382943346966542),(518,63475320946320323218677814),(519,309519165923789312969746645018),(520,1855545175393894417),(523,8892357580805304344770),(529,8892357587952331268290),(535,16242229475),(537,2332724719933924086383570313297926),(538,13023946313723175108656),(540,3579064711052628901902),(541,9187505488733838868674),(547,12322934001327489499150),(550,981902380739747986),(551,1103514963975757970),(552,1089992620019769490),(558,517249969341432039186687935647780430217282),(575,9150404769024406110233),(585,1121523315976634537),(587,36574286205938771480215602),(592,114857140314817161924935740),(595,11806461178467179692057),(599,1085496717980573866),(600,8412692696941886718105),(602,9335174031210683580598),(604,15705358563),(607,9187505488733100589209),(611,1094475876199088174),(621,129207784546474),(623,13577312602188029493265),(626,9298240006267967193242),(635,8043600130098720235574),(637,13872496541112807530521),(641,2515266406971510306941989988876316),(643,9335079443522806939842),(644,1139531664621740211),(646,12765628834750780792858),(648,76473561182725834091757746),(651,1139544860439052445),(655,1135030266232520860),(656,37783212016548400826384464),(669,309519165923789313520106602544),(677,100616656593031),(678,869296444452053116),(681,932341891634380945),(682,133056142303399),(683,133056612294850),(685,136355885244595),(709,9187505493132019597506),(710,9335151511563211866284),(712,819754099772031030),(719,9003105602539097596060),(723,113811131121710),(724,1117024664621465768),(725,1080992019110232232),(726,1117020816129196200),(727,1117024664621220008),(744,170159296362377242199287870806293202927650),(747,139104060408001),(758,1080994218401956012),(759,76171219020335037466517712),(760,1135039063399170220),(762,139102919147677),(763,3579078226249758515226),(770,58639691477384140665700490),(792,13872496542212319518776),(793,581900129045338900901715820592),(797,2434178864865468816033824912195636),(798,1139544311555875029),(807,1135043461982863540),(808,1117027414004367540),(809,1135041812513849524),(810,1135043461982617780),(835,1121530463808970968),(843,14351864145614343323654),(844,1589830049271136298),(845,14499438098204019736582),(846,14647012050793696149510),(847,14315123789751604543522),(848,163421989456102916485516705798),(849,15089733908562725388294),(850,15089887040847405711394),(851,309521584070549424159477661725),(852,3481969),(853,5111781309108619257439356522528798),(854,3547423),(855,1562817797422809148),(856,14499591230488700059682),(857,14647165183078376472610),(858,3350797),(861,76473561182700541968744619),(862,3481873),(863,3514641),(864,3547409),(866,3449113),(867,3514649),(868,3547417),(871,3416349),(872,3514653),(873,3547421),(874,3383583),(878,32342344757422828875292686),(879,792729753027223687),(880,4169450602750334599185),(881,3039575),(882,129205234163866),(883,14647165200672710262850),(884,113811198886027),(886,104576031414278396255133725),(887,3350827),(888,8929034874177625145458),(889,80273610948638),(890,1089951383434608754),(891,1094503917571219669),(892,1085463729074946190),(893,11326598117525976858630),(896,981904030141407378),(897,1080944184179867760),(898,702641815480746012),(899,309519165923766794971609792538),(900,37783396497499936803749944),(901,41875712484230805057375261561979338782),(902,3547457),(903,1116972981198831736),(904,16107618416),(905,1053922586415644778),(906,1135043461982617785),(907,15052993570294320398402),(908,136355885326525),(909,11252964273515818975266),(910,8929287106547042967691),(911,571994192429384540482069487754),(912,2150183031385254387290908018622491),(915,1562793056464879630),(916,1697925785505718360),(918,4787230549663885844985537347600398),(919,1121530462130938039),(920,977398780709625990),(921,71335294344911141176180930),(923,824256049930616982),(925,70126220951341723301773506),(927,74962256293719262832951494),(928,1013422079767593006),(931,5111781311226121239412233716990152),(933,1085496717980950733),(934,1044962122311000233),(939,68915929865480813025755282),(940,9003105606939157643476),(942,9187564044322335940742),(943,3579082729849721864214),(944,981904030141407383),(945,3579082724901046706193),(947,2941215),(948,7637740267719808303134),(950,3121521),(951,1540347076943732758),(953,32342381650910976496189482),(955,1085489020191482032),(956,129204361674894),(957,1053937981860438171),(961,4169450606599229603919),(962,981878737481195666),(965,3121523),(966,1616856045618741298),(967,3449203),(970,1099011912359100563),(971,8043627190735321923730),(974,6752314570977768947758),(975,76171477315273469722001586),(979,36574286084332234618626073),(980,1544778107864006670),(982,1585329197751697425),(983,626472622171585122908373622984),(988,58639839060347777887608966),(990,133605831188693),(994,133605831123122),(1000,684627416971264024),(1004,136905574064312),(1008,9150621011629736509529),(1009,9150666047626010296409),(1012,4766868915525936260150975611191313),(1016,76171219020334487710736585),(1017,1135030266030686301),(1018,15033876576),(1020,1562812850090164274),(1022,73448995838144754014044190),(1041,45942760205563361036263454),(1043,819735405792378934),(1045,864771402066083904),(1046,1544801199621603384),(1047,927821796849270862),(1048,963869287847886934),(1049,981864992377716826),(1050,1008886590141939808),(1052,16980418780),(1053,864790096045736000),(1054,104576695564619044209549341),(1055,616559428347343398083389521968),(1056,37783212016548399215509552),(1057,1135006073687965820),(1059,136903694680181),(1074,3579078221851175133210),(1110,133605830877301),(1111,810743601982406702),(1120,14315123807345938333762),(1128,3449209),(1132,129206173802669),(1139,1139547611231781084),(1142,139104060186717),(1144,3383655),(1145,69518842983037269615321177),(1146,783720353071489158),(1147,103366039625875),(1148,3088753),(1149,9335169527061300019373),(1150,1094503917638443206),(1151,3579064711052628934670),(1152,34760196396652087829258262),(1153,4464634536726975152184),(1154,4464580493530641137689),(1155,4464634536726706651192),(1156,13872496542763753201752),(1157,29319845686869334409003022),(1158,133602609111123),(1159,36574175471427834488602680),(1160,7932924206094562181166),(1161,170157800514327138535910292746713447022621),(1162,3481959),(1163,824256599686439062),(1164,134702322565274),(1165,3023183),(1166,4464634540575601393744),(1167,5030639290387257416679358402330774),(1168,828762948495417479),(1169,13208413754460270772294),(1170,133603280740522),(1171,129204092256286),(1172,76171514204269012764262580),(1173,1585329197751664657),(1174,1573046),(1175,1094481374092542086),(1176,1292601820317450300),(1177,279807093713012229090033926223),(1178,8707921645472109117579),(1179,139104596893867),(1180,1044962122311065775),(1181,1508769654561849426),(1182,3121505),(1183,209463475404880),(1184,70424393500982588605923350),(1185,3514721),(1186,3481935),(1187,3514703),(1188,3121511),(1189,3383643),(1190,3579082731499056349210),(1191,86322065752154),(1192,3121499),(1193,1134987379708313724),(1194,9335079445721964413122),(1195,1715922041670615066),(1196,73751411791970360027955229),(1197,255042247670909128711262617617),(1198,3383639),(1199,27808651554922487624187926),(1200,36574286084332233813327894),(1201,299616249518986732073845473305),(1202,8486321992267675230262),(1203,9150593984536427307062),(1204,2892119),(1205,13208337187768711700559),(1206,3416445),(1207,9187573042176412975271),(1208,27506309415048039130251290),(1209,9298028306845622304814),(1210,1562792506373488654),(1211,16980418748),(1212,133603280724138),(1213,1490991),(1214,1491118),(1215,103365838422155),(1216,1950094376806318128),(1217,309519165923762277076787658781),(1218,1085473625686319283),(1219,1139547611231617208),(1220,106115221569709),(1221,139101174382746),(1222,12617924747),(1223,8264911540831501680686),(1224,129204428857510),(1225,129758144315567),(1226,1085473625686343855),(1227,1139547611231699122),(1228,1094504467595583658),(1229,3383631),(1230,4169401058206027431950),(1231,15100919965),(1232,3416411),(1233,8670987648019868237962),(1234,1292577078822649870),(1235,31435871735624143372337174),(1236,1035945575462789254),(1237,123706735771694),(1238,529900599740840194487313678350),(1239,1044962120432017583),(1240,1040432130981970062),(1241,76171292834334579537576138),(1242,8929088872837496332352),(1243,1573038),(1244,15503745190),(1245,13208413754460270542886),(1246,783706608773414958),(1247,1089999759597133854),(1248,16309330130),(1249,113811266068619),(1250,1035923583082487942),(1251,1085481871218122919),(1252,74962293209726508034556072),(1253,869290946692694158),(1254,869295345141883022),(1255,103366375415978),(1256,106115154485418),(1257,16711983288),(1258,101167351931027),(1259,132505715417264),(1260,287236849347498364010905354266),(1261,9298240006267967471818),(1262,9150548926544216793134),(1263,1135039063399211180),(1264,3383659),(1265,3088747),(1266,34156139382775536759210026),(1267,3383667),(1268,103366375194771),(1269,3039601),(1270,106115288678554),(1271,1135037413930401964),(1272,12416622746),(1273,7084360468456138932288),(1274,1053940181017772170),(1275,2028448957264014187361744988487686),(1276,16616688715103144019930474951534026758),(1277,13872496542762679066649),(1278,1135043453391888414),(1279,824256600088977543),(1280,9003029036946714148894),(1281,8892199937224012578862),(1282,14020088512500852293692),(1283,129207784136843),(1284,129207784038539),(1285,3481963),(1286,103915594293390),(1287,96218677321870),(1288,869298094457880745),(1289,9150688575525389566132),(1290,2028463814962558657141726528421898),(1291,139104597278913),(1292,8560226104488653357120),(1293,14020088508102268911676),(1294,8707854100274663620672),(1295,13577366650333239574576),(1296,69519986937908557633470598),(1297,74962293209726508034818248),(1298,32342381650910976496230442),(1299,9150449853405299318936),(1300,7453349390372918083648),(1301,1697914241036337190),(1302,13872496542762007986201),(1303,72844938756707061037490322),(1304,9002983991055238496320),(1305,8412584591307564245127),(1306,1121515066820534441),(1307,9002794787637979471918),(1308,3122240455364105195389349438561857214248787978),(1309,1878051077896093722),(1310,133602945056918),(1311,1094503914349478027),(1312,106114483306650),(1313,12618009843415447429145),(1314,7158129430352400441490),(1315,284758853980834210783664201807),(1317,136905573990569),(1318,9297942706013082640430),(1319,20771479616325677961960456857401491490),(1320,133605831098551),(1321,9335169527061367193780),(1322,12765709898993713274909),(1323,11946795162),(1324,127007620407462),(1325,1099011915513651410),(1326,75264635363109006095089831),(1327,11678228633),(1328,1085497268072095913),(1329,13356005721448725102666),(1330,5111783787408652626005323712725159),(1331,3579064714900986707990),(1332,16443154602),(1333,36574175471427284195803161),(1334,12765709902292852490266),(1335,9335079443521531822237),(1336,3579082731499056414746),(1337,1049465169229701254),(1338,3023201),(1339,134156727894199),(1340,13577312604388663763017),(1341,4929207435329698817189611755372738),(1342,11409768509),(1343,114852565094406983399596124),(1344,136905506963637),(1345,1044962122311065769),(1346,3514711),(1347,1121523315976364201),(1348,13577312604388730871887),(1349,1040428282691272873),(1350,8966176072399915933830),(1351,209463475404888),(1352,134156727763127),(1353,132506990485680),(1354,1008923978100859019),(1355,6420115518126182506542),(1356,623996742166823858300951838766),(1357,1094504467595583690),(1358,1139544311555596466),(1359,1040432681274646678),(1360,15100919961),(1361,869298644146520118),(1362,76171477315282266889027794),(1363,1697919189174255696),(1364,1058466873409683595),(1365,12617859219),(1366,123706735443992),(1367,1589839395187032124),(1368,55012397293498764422946833),(1369,1860035030454779926),(1370,11946770493),(1371,127008761258150),(1372,1585329197751697487),(1373,896317493198766215),(1374,1013416030707761168),(1375,13577312604388260962352),(1376,623996742240588306150480822446),(1377,8486331036855090659496),(1378,4929207435632040993081860809973931),(1379,139101174317210),(1380,564559297937638673671957897362),(1381,4612172460518827065373),(1382,120409141166237),(1383,4169432588352093814832),(1384,601710194387062244390360170690),(1385,4169450606599229636687),(1386,16980091054),(1387,1089971176791556242),(1388,134156727894197),(1389,139104530219189),(1390,103365502804107),(1391,129205234016395),(1392,65894353330339971014951115),(1393,103367400792108542938767439),(1394,114856918926863383057637468),(1395,129205234147482),(1396,129205569691802),(1397,826998958824431004027525349430),(1398,133603012305062),(1399,1585335794821365789),(1400,136904768422005),(1401,12212194982943049449538),(1402,1508768004824498224),(1403,1121502422705299632),(1404,8560329705972183711912),(1405,193528609906768),(1406,76473302905787504613982402),(1408,139103993299117),(1409,139104932823221),(1410,4219246330294658328979492876402824),(1411,1089974476131958954),(1412,100617461932186),(1413,1135041812513849533),(1414,1121523865061089449),(1415,1121523315305275561),(1416,123709353738286),(1417,8855256889683039871030),(1418,209470991638620),(1419,581901641863140188680963317806),(1420,1044962122311344343),(1421,1094503914685259949),(1422,75264192600716640590938286),(1423,133603280740506),(1424,136905506832565),(1425,1139544862318100653),(1426,106115221553325),(1427,8966153548904489402536),(1428,1080992019110232241),(1429,1044962122311327951),(1430,1589832798117167152),(1431,4169450602750603296816),(1432,8265136760399987286172),(1433,139101174382762),(1434,1715937986267119704),(1435,73450656207258018903507091),(1436,133604757094517),(1437,133602072543379),(1438,4464580493531446706232),(1439,1058467422225907882),(1440,1666466560019677234),(1441,8744783628215627874498),(1442,1080994218402029740),(1443,1589832797848731696),(1444,4169432588351825117201),(1445,12618090910408166268950),(1446,8965991421514980868230),(1447,1139547609419415733),(1448,2974031),(1449,56826339641450344322777242),(1450,106115490054193),(1451,1657454962584191024),(1452,8892339564757392785560),(1453,74962293209726508034547885),(1454,824252201505603735),(1455,873796744135131270),(1456,1040432681274695830),(1457,7158124910807975280774),(1458,76473561110659443088392348),(1459,15369437304),(1460,1139540460714762419),(1461,1103514964445528253),(1462,71333338764784021524627473),(1463,127008760782983),(1464,1139547611231699154),(1465,85837127803408787347546131),(1466,1139547611231699127),(1467,27808651518889292021841934),(1468,8412526042313250930856),(1469,98967590600734),(1470,100067639132328),(1471,36574249231379233229168666),(1472,846773498714341406),(1473,846773498714365982),(1474,873801693615481005),(1475,6936786516416486768670),(1476,69823804974949734867583110),(1477,309519165923762284772831928334),(1478,74962330103191562487824414),(1479,9298276039463032791218),(1480,8486466149785069477952),(1481,12416622762),(1482,911184926124853858978618540062),(1483,101716571013289),(1484,1860043827621675046),(1485,9335142472474495918250),(1486,32342344752912628822712334),(1487,1139539913509019818),(1488,3579064710502268674062),(1489,96218878525582),(1490,833262149740863630),(1491,1080977166776803345),(1492,74962293205222904917500072),(1493,58639654561363699512197254),(1494,4169450602750334590993),(1496,36574175471427282584936465),(1497,34155733482334575604768794),(1498,824256600088952967),(1499,9187505475537685807239),(1500,1585320401054588945),(1501,8929070910122409279634),(1502,103365704106123),(1503,76473413374559122804301996),(1504,100065357152390),(1505,8670987648019868278922),(1506,129207784521903),(1507,119859653820506),(1508,1053911039865626654),(1509,623996742129308796978561531929),(1510,113646922795238020455055385),(1511,76473413581726355199271084),(1512,76171219011297048329027750),(1513,123709286932626),(1514,14429192222),(1515,36574175493945280184918033),(1516,1040455770549117063),(1517,6641620596286922301470),(1518,96768768532615),(1519,1067452079210299422),(1520,1085466478122491934),(1521,1139543210903052318),(1522,130303873359902),(1523,63143441571180025360863382771320979486),(1524,64681995983919387016364062),(1525,8265100726655300206736),(1526,9039990064794825138206),(1527,16443154571),(1528,1040434880297951371),(1529,130303873360038),(1530,13577348635934797389872),(1531,134705611301043),(1532,139101174431920),(1533,8265136760400524222620),(1534,1121528814205984944),(1535,139104932954293),(1536,1139547607875846313)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872411,get4 s1872411 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872411 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f9a299c42506b9 0x1c022a7c2f9026a 0x2a3431548ef8876 0x1c02524c551100e) (w 0x25f2380c0c90a56 0x2dec57fc1a50342 0x292438086230c86 0x2a6c2f1855109b6)) (q (w 0x204c37b835d0776 0x1c0431145e3900e 0x178c2be47018c42 0xddc2a887010cc6) (w 0x2dea2f1c36f06f2 0x154432187018926 0xd5c2958758975f 0x2a1c5bd4c038aa2))) (q (q (w 0x300c4d984b504c2 0x1a1c06486f30786 0x15442f18baf0c46 0x2cda25ac37906ee) (w 0x77454d86f30776 0x204c40384b503fe 0x1bca25ac36f06f2 0x136c1e1835d088a)) (q (w 0x204c40384b50b92 0x12d61b783790aa2 0x136a2f1c59d0af9 0x1884320835d1492) (w 0x15444098807096a 0x1c8225ac36f06f2 0x134c26a8495093a 0x1eac4ae894b08ea)))) (q (q (q (w 0x5443f384f50cfe 0x201422580c7101a 0x1a1e216880b1022 0x1a1a390c52b0899) (w 0x1d643168655050e 0x2a94390844b017a 0xf941f385df103e 0xf3c1dd8a9b0b96)) (q (w 0x15442d8881306ae 0x17221ddc81d07d2 0x1a1e2a88807151a 0x1f1434383c3125d) (w 0xdbc25a83bb06ba 0x204c403837706f2 0x208a1b7c35f0aa2 0x11c44078121080e))) (q (q (w 0x29ec22086210a46 0x204c40383bd06ba 0x202c404835f0aa2 0x1a54552437786de) (w 0x2b441e383570e3e 0x16640e6881906ee 0xa40198b7b0e76 0x76c400837b06ea)) (q (w 0x98c13382e5125e 0xdbc2a88813100e 0x11321bbc0610b7e 0x1bca1ddc37d000e) (w 0xeea238c37b0892 0x1bca1dec35d077a 0xd441ba87330896 0x18ac3e28471077a))))) (q (q (q (q (w 0x201c2df806106ee 0xdde1b785511026 0x2b8422583c50de5 0x1c7e02f82f2896b) (w 0x203c40182290c65 0x1c7c1e38523066a 0x7040df81a10ffe 0x1784345881916f6)) (q (w 0x18ac55282810bb2 0xdd455b84b50c42 0xd7c409835306e6 0x136c2e1836f1012) (w 0xdf2319c55106ee 0x16ba38fc0070a52 0x69c39d818b095e 0x191438f86f306f6))) (q (q (w 0xf1422086210c92 0x18cc1ae85c306de 0x201c409837709b6 0x99c57c471f8aa2) (w 0x2dec25785af17ca 0x136c1ae87c50b86 0x1c862a888071026 0x17c42cc8aff0af9)) (q (w 0x188432487210316 0x141be843f0c7a 0x18cc1ae871f078e 0x201c1bb85c309b6) (w 0xdde1b785511026 0x10fe2a886870f89 0x15441bb81e50b91 0x10fc57e8aa48c67)))) (q (q (q (w 0x204c403837b08e2 0x10fe1bb8a9b0aa2 0xd741dd85df1549 0x98c0d343bb8aa2) (w 0xd5c2e48a9b03fe 0x9d2343c5510f8a 0x1e642fc84030802 0x11d439c895d0d52)) (q (w 0x119c09087cf093e 0x16bc31081cd085a 0x19d42ec86451032 0xeec22986f70d0e) (w 0xdf42c280290066 0x18cc21f880b0e76 0x20444028813100e 0x20241af85510c1e))) (q (q (w 0x2a6c2e5881d06de 0x19140d3427586ee 0xd5c22086210c92 0x125424e86e6834f) (w 0x257402584750e46 0x102c2fc877d1336 0x72c21680b30f76 0x177c40c85af154a)) (q (w 0xf3c3a583e707c6 0x2dbc01481a706ba 0x202c39d837d0b0a 0x20444028813100e) (w 0xdbc404835f0b62 0x2a6c0ff85cb103a 0x13342a883770b92 0xa613a852904ea)))))) (q (q (q (q (q (w 0x2a94062868909d5 0x12e22586210c56 0x1f3c062c49f0f4d 0x10b40ea80bd0242) (w 0x694400826b0c56 0x201c3238b7b0382 0x15442e48a9b03fe 0xa7c40041a78c5a)) (q (w 0x4843e7849f0f4e 0x10b406481d5017a 0x18b40d38aa50e2a 0x18cc379804b0eb2) (w 0xdd41ca8ab71016 0xa41a9839106e6 0x201c40e83771536 0x1c02014c5511026))) (q (q (w 0x12d454d85c903fe 0x15441a8839106ea 0xa4321864106de 0x2a6c2ce8bde8097) (w 0xd741de873b09b6 0x204c40384710096 0x190c320836f0aa2 0x1674562404b8052)) (q (w 0xa42a8880716f6 0x201c1ae84db03b6 0xa432186411026 0x24ba064c5510c56) (w 0x12c31580c906ea 0xb62025c551100e 0x1544025862304ce 0x166c1be404b8052)))) (q (q (q (w 0x1884477866b0912 0x340028813100e 0x7742e483c509b6 0xdbc2a880290096) (w 0x2adc14986728193 0x19041ae83910b36 0x2dec0ee84db0192 0x204c4038261150e)) (q (w 0x3262a880290096 0x124c58e8be516f5 0x136c1ae83910b36 0x19043218a8d0b86) (w 0x142a88813100e 0xb6406480290096 0xa601485510192 0x136c1ae83730969))) (q (q (w 0xdbc40988070b92 0x1f14315804b000a 0x12c0f285510052 0x176c2cb835c8053) (w 0x16bc1a889b28097 0x1f1432186470096 0x6c45bd82610c46 0x1840f181dd1536)) (q (w 0x7144098807000a 0xa447e85510b06 0x75414f897c8193 0x191c4098649154a) (w 0x2b641408285100e 0xa42c180c91502 0x82449340c98aa2 0x2f8c30540c98192))))) (q (q (q (q (w 0x3240ed8b7a834f 0x23f42a88583038a 0x2b6c5bd40c98052 0x23f42c181c50bc2) (w 0x154406485c30052 0x826133897c83bb 0xd4c32a862317ca 0x23f42c181c50b5e)) (q (w 0x136c2f881910052 0x154406485c303ba 0xd7432082d883bb 0x136c01488fd0b36) (w 0x201c40985510192 0x166c1ae87c504ce 0x23f4409880703ba 0x154406484db0052))) (q (q (w 0x2dec13187c483bb 0x201c0ee84af0096 0x23f42c181c51026 0x154406485c30052) (w 0x1264339881c8053 0x14c038404b8922 0xd441ca80b302be 0x91c0e58b7a8193)) (q (w 0x9d60b187ba83bb 0x214a16cc2c51649 0x127c3ea436f93ba 0xb14339437390fe) (w 0x233c24c8b6686eb 0x126424f87dc86ef 0x1f9424d88d6872b 0x12ac3ed4395872a)))) (q (q (q (w 0x24ec12943bb917e 0x230a129c549086e 0x1a021cac3950776 0x25242b843bb8f16) (w 0x100625c862a877b 0xc5611a83150669 0x100e3dd8415159d 0xcd440c82250482)) (q (w 0x14b4404443f932a 0x872225cab90883 0x1054577445380b2 0x58c0ae87bb0fce) (w 0x11c607b880a88cf 0x8820f1c1e31269 0x9245bd445388a6 0xb3c5bd4495849e))) (q (q (w 0x1b8c30b449d85aa 0x88225ac4371696 0x96a2cbc1cb038a 0xc8440b46338b42) (w 0x2de40eb8b528c83 0x190e19a82c10576 0xe52324c36714cd 0x2de2343c4910ce6)) (q (w 0x1b9e2b184b90342 0xbc417981df16bd 0x1c062c388768def 0x7522abc3450aad) (w 0x12043b041d58686 0x1c562378b6a8903 0xd1a228c0c708a1 0x4c3ab405580aa))))))) (q (q (q (q (q (q (w 0x1c7e07d8bb4868f 0x23ea38ec5630e39 0x270455247218322 0x18ee2b0863a8e47) (w 0x29720bbc1770d41 0x62c5d446a193a6 0x18ce0c586328e67 0x47a3a5c55f149d)) (q (w 0xd8c1c6411f8abe 0x264002809a871b 0x40400381028133 0x170c03083c68137) (w 0x65c1a341018b82 0xd1e13587948207 0x26122afc19316b5 0x2c1d5475784fa))) (q (q (w 0x1d6611889828757 0x2c5a1c6c4ad0719 0x7fc2f6476183c2 0x5e402686fa8f17) (w 0x134c05c80e304e2 0x2d2c30b861109aa 0x272a071c549086e 0x77c0818bc1033e)) (q (w 0x24b44be82f31746 0x1a7435c808482f3 0x27423c8159003a 0x1f540b6849b01be) (w 0x1b54298882510ce 0x2164bd880112ba 0x84c2c882850669 0x6845518aab03ae)))) (q (q (q (w 0xc1c180865484e3 0x1a761708b248b23 0x1ae63e286550c45 0xfc236ac4370bed) (w 0x2c4a03bc07706d2 0x22ba1b4c2410486 0x182c2b2820516f2 0xaec19a46fb8c1a)) (q (w 0x2de23d3cb790f2b 0xa7a3eec2c10576 0x27ba3f2c52501fe 0x161412d482386a2) (w 0x230e2b38100917f 0xaec45748d786b2 0x159c30448ef8582 0x2bc30548fb8aca))) (q (q (w 0x1116222862691fb 0x189e0d5819d1391 0x16b2493c02b0541 0x2e843e148239046) (w 0x24ee4b68a1a926b 0x6ac35049498ea2 0x26160d286a09307 0x14e40418ba70f99)) (q (w 0x26ce02e8a448107 0x272e2be8ab70b5d 0x203c4eec5231019 0xac06086f29493) (w 0x293e11082a1053a 0x161c416c82d08f1 0x101c3244a5d86ce 0x203c0b487ba94f7))))) (q (q (q (q (w 0xae2543c4070816 0x203215cc6b10dfa 0x1bac0ba46fd8a56 0x1bae4fc814682eb) (w 0x22d24a6c4f11299 0x25c23e4c7c90816 0x24437948b5886e 0x97c14e49718126)) (q (w 0x19b4140829e84bf 0x10464ae8410951b 0xd7c1b389af1029 0x2a9629f86929537) (w 0x17c255bc5450d25 0x2d8a562c5c309b6 0x28cc0078acf8026 0x2b8611a823b032e))) (q (q (w 0x2400780130e1d 0xaec1628aef91c6 0x160a57ec1c7046a 0x10bc2e14aff9712) (w 0x2c5e1d684d89627 0x278458ec3ad0b71 0xcbc1608b86966f 0xa6a5a9c2430576)) (q (w 0x2de40ce821d05ca 0x2d4c4ca8b250602 0x25a5adc24311f6 0x1c0b48b6b8a4e) (w 0x16d431489be9713 0x1eac09089e1017a 0x7c434285910922 0x182c3a385cb06ae)))) (q (q (q (w 0x168417281d305ee 0x12e440b81cf0b46 0x166440a821d03c2 0xc045928b7917a2) (w 0x2fe440f84fd11f6 0x265418287e70486 0x32c2308120817b 0x5b405e841701a6)) (q (w 0xb941748305011e 0x2e243fa8015039e 0xc045928b7917a2 0x114c10e899511f6) (w 0x2d6c1218bf90442 0x12ac2e581f0817b 0x58c05787cf0c16 0x2e243fa80bd012e))) (q (q (w 0x207c17b8b5b000e 0x114c11083050fce 0x2fe45e885a1103a 0x26541808b2516f2) (w 0x174205ec24311f6 0xd8c1d386370c72 0xfc41f786830d0a 0x1d3c3a8899b12da)) (q (w 0x34e27e84090a6e 0x172c090c5430c15 0x27f435c881a839f 0x1f3c15681cf0e12) (w 0x202406987f502ce 0x2f45ed89710f76 0x205c25c881d102a 0x1cc2c285a10b32)))))) (q (q (q (q (q (w 0x8845e881e105ca 0x20443fd8805043a 0x207c17b8b5b1002 0x6dc18287e717f2) (w 0x26541808b2516f2 0x1fd205ec24311f6 0x172c1ff85431596 0x2f40e286090c1a)) (q (w 0xc145bc881f0fce 0x2c945fc82f70602 0x2d6c12188fb132a 0x73e0f08b80817b) (w 0x4c409b87f31795 0x2e1c14289f1068e 0x75c24e825b039a 0x5ec3e782a51556))) (q (q (w 0xb4a174c243039e 0xba4379801103be 0x12ac48142e98486 0x1fd419782e886c7) (w 0x75c51782f285d3 0x2032230c00b000e 0x13f427787e7026a 0x27c43d189430a6a)) (q (w 0x7342558b870cc2 0x127412d881d0b0a 0xa9440f82e908c2 0xcbc0e7817b0f9e) (w 0x2cf2174c7f50486 0x5ac349858509da 0x1f3c25582a5050a 0x18b448345d182f6)))) (q (q (q (w 0x18340a483ff0d26 0xb7c5ed81cd02da 0x12ac15282eb0ba2 0x5ec3e787f5103a) (w 0x142c36e880c8c53 0x241c316869309da 0x24c306880907fe 0x7343dd816d00e6)) (q (w 0xbc416f8bdb02f2 0x2074255862913e2 0x2c23082d3093a 0x1f3c15288fb000e) (w 0xcbc0e7881702f6 0x1b7617487f50486 0x5b420c8a6f02a1 0x1794057809700de))) (q (q (w 0x2ec304860d0442 0x2f040e681c1002a 0x27c417881df05be 0x1be0bd88fb05e6) (w 0x18a4057813102d9 0x7045cb860d0442 0x1742314c17b039a 0x1bc3148b870eae)) (q (w 0xcbc121849d103a 0x174636e82e90fea 0xba42e885e7034d 0x90c09041a78486) (w 0x16dc1d689dc85d3 0x27f432e879913c2 0x17462e5881d1036 0x2022314c5230b3d))))) (q (q (q (q (w 0xba431485d10a4e 0x2de41428b9303a6 0x23ec12d8585039a 0x5840e78817054a) (w 0xcbc0d38b83093a 0xba605e824316b6 0x7345bc82851549 0x1746197824311f6)) (q (w 0x1744314c5430c19 0x2d6c19781a71706 0x2f617480bd0486 0x26a174c0bf0275) (w 0x5ec05e86dd8a4a 0x2f2a0d3cb53034e 0xab43fa84fd0d72 0x166440e84b91712))) (q (q (w 0x78412d86330b2e 0x3405f80c105ea 0xc045bd8bf9103e 0xc143f38243164a) (w 0x1f3c40081a7132a 0x172c5574747817a 0x2abe20486090a6e 0x1fd440481c509fa)) (q (w 0x59c4e184530f76 0xbdc07e8bc117b6 0xc045bd8bf9103e 0x265418287e7164a) (w 0x90c05e8bdd034e 0x18b44fe8a009597 0x207425c84990772 0x202c12d86330b32)))) (q (q (q (w 0x59c07881e10fea 0x304061874705ea 0xbdc05e8acb017e 0xc045bd8bf9103e) (w 0xc143f38243164a 0xa7205ec1a7132a 0x1d1e0ce821d05ca 0x2c941808b7b017a)) (q (w 0x2f612181a7132a 0xc04009819d0539 0x23ec321832f0606 0x69e06080bf0486) (w 0x26545518b890b2d 0xeb44d24643801a 0x2696092887902b2 0x1b760d381670db9))) (q (q (w 0x21ba166c1250599 0x21e41668a018a52 0x107410f886b03c2 0x1fb404d816d015e) (w 0x26e1ff832110e2 0x21fc4b3840d1239 0x78412d86330b0a 0x2fe4551888105ea)) (q (w 0x5ec0788995164a 0x2fc12183ff0136 0x1b7443880c30182 0x26e05e8321034e) (w 0x22042d0896703e1 0x26545fc82f71546 0x21c4121817b01e2 0x168423f81f081e3)))))))) (q (q (q (q (q (q (q (w 0x2fe417b8aa31102 0x27b4206c243132a 0x182c2e580f10faa 0x1b74438809b0c1a) (w 0x90c05e83210fda 0x92c0d380c1017e 0x87204dc0c1017e 0x1f7414b80f183ae)) (q (w 0x26520d3c24311f6 0x102125c1a70606 0x1d1c5bc439f873e 0x69c4ca824b0602) (w 0x28020d3c24311f6 0x220427e890b024a 0x21c43f6840900f6 0x5744358bf90f82))) (q (q (w 0x270c0bd816302ce 0x69c413810501fa 0x90c06d8bdd0136 0x2aba04dc0bd0642) (w 0x270c229886b038a 0x21f425c8444820b 0x28140f082e5082e 0x165c43f821d012e)) (q (w 0x182c53085a1038a 0x1a1431685cb0c12 0x2f0400a88fb0d06 0x5743f684fd020a) (w 0xbdc5518bf91102 0x59c438817b132a 0x2f419081630f82 0x14b44b341058486)))) (q (q (q (w 0x1024306886b0b42 0x250c29a853707fe 0x1fb427e81050f6a 0x2a8c5fc888102ba) (w 0x59c438817b132a 0x2f419081630f82 0x34c43b41058486 0x166443c886b10fe)) (q (w 0x78403980930b42 0x67c10e822117a2 0x2a8c44081b7020a 0x1f0443887ed05ee) (w 0x5744ca8b2517f2 0x90c0bd816302ce 0xc84439882510ce 0x148c43740d3817a))) (q (q (w 0x1eac4a586ed020b 0x220443c85cb0d0a 0xc8443581210642 0x69c27a8104834f) (w 0xc1444087ed02da 0x78406982f7060e 0x2f41908243043a 0x2bac28584f6834f)) (q (w 0x1d3c316899b0d26 0x5b42558539120e 0x2f441ff862910e2 0x2edc0e6887f0c1a) (w 0x21ac0d38995054a 0x784049808d10f2 0x62c0cf821d0442 0x34c3ea824311f6))))) (q (q (q (q (w 0x5b20d3c0bd0642 0x1a4c4f885450292 0x92e142860d17a2 0x21b2222c4091209) (w 0x41223fc3730a4a 0x2db2082c879075a 0x4142db8aeb0b96 0x19843cc899b13c2)) (q (w 0x161422287f508fe 0x23443c87c10496 0x87411081d303c2 0xb7c43f82a50faa) (w 0x90c47d8461176e 0x69c551899501a6 0x27ba082c0bd0642 0x27242d683510ba2))) (q (q (w 0x96a125c24311f6 0x90c125860d156e 0x141c437424b932a 0xffc2128693059a) (w 0x21e447d860d04b6 0xd44582447f8642 0x5b423f85ad0c02 0x21c447d89c90fda)) (q (w 0x15b434c44f78642 0x12ac2048ba10a72 0x57c3e0807b088a 0x21e4125887109ee) (w 0x87c2e581d303c2 0xb401388771392 0x143ea8105035a 0xa1443f82a50016)))) (q (q (q (w 0x23ec2308bb705be 0x2a8c4ca80d30486 0x9e05e8321034e 0x183412d8517082d) (w 0x14ac1e5410591f6 0x16b4300835107fa 0x4145ac43cb800a 0x272412583cb0c1a)) (q (w 0x87c0d6803503c2 0x9c43580930442 0x11845db82df050a 0x2c0d38aa3132a) (w 0x2f4190824311f6 0x106c0b6402781a6 0xf9c0384105883a 0x69e04780b280e3))) (q (q (w 0x69c125c52702d9 0x1834305839f00e2 0x77c12180d3020a 0xbc21cfc1d7004e) (w 0x4c3ab839f0262 0xc8412188fb1546 0x77c5e081d7017a 0x1bc12d439f804e)) (q (w 0x4c44ca81cd05aa 0x75c121830502c2 0xf2e01381df1782 0x172c20686430fe9) (w 0x414306860b039a 0x90c1cf83cb0fda 0x2f419080d30faa 0xe7e01381df1782)))))) (q (q (q (q (q (w 0x21bc436895912c5 0x27c409181370a4a 0xa1443f834710fa 0x2a8c0098595132a) (w 0x25c1108597036a 0x1f5412188fb02d2 0xc840138bc101a6 0x25643764417817a)) (q (w 0x1e6409b894b10de 0x21fc255866113e2 0x7340098285059e 0x161419082a5065e) (w 0x172c47e8596883b 0x10744ca840d1546 0x23ec20b887102da 0x2f0406987d50486))) (q (q (w 0xc843f6886b004e 0x110c275440d817a 0x21bc344835d026e 0x5b4166847f084a) (w 0x5443c88fb10e2 0xf8c1ff83210fda 0xb3612d86090c1a 0x8840e082710369)) (q (w 0x5a42a280970d26 0x2fe418383c9059a 0x1824306825b07c6 0x21e40698243081a) (w 0x9c0ef8bc103ae 0x2f4190839f10d6 0x1bc45f844484e3 0x4c15282cf10fe)))) (q (q (q (w 0xf2c4ca87c110e2 0xc140af81610262 0x2f041cf886b04e2 0x90c47d81df03ae) (w 0x2f419080d30faa 0x15c179406f804e 0x9c45558bc084e3 0x90c10f8027060a)) (q (w 0x92e047824a859b 0xc0c1cfc1c504b5 0x15c1388ac71546 0x87c10e80bd0642) (w 0x1a721e5c24300de 0x18342068a730b2a 0x92c1e58097015e 0x1bc10e821f059a))) (q (q (w 0x2f4190824310f2 0x2a8a037c02701a6 0x2f043068aab038a 0x2f41908089015e) (w 0x78410f821d004e 0x18a2125c24300de 0x9c455183cb838a 0x90c10f821d0642)) (q (w 0x784166824b02da 0x103606980bd00de 0x2aac08289c71545 0x92c2068bc1012e) (w 0x78410e821f059a 0x90c069802700de 0xbba013c0bd0642 0x8744ca806f8526))))) (q (q (q (q (w 0x2de205ec243004e 0x2f4069c3030602 0x90c47d821d033a 0x67414d40bd804e) (w 0x1f744ca82e501a6 0x90c47d80bd03ae 0xb6204dc0270136 0x11ac58540bd8492)) (q (w 0x168457b83750cda 0x99c081824f1802 0x2f416289d30eae 0x1322125c09b12fa) (w 0x18344eb8543090a 0xdd4336846b0236 0xc8c457429b858a 0x93c05e82cd892a))) (q (q (w 0xa74018875d0536 0x25f4162824b053e 0x121407f40bd8136 0xc0408d88f70537) (w 0xc43ae8375017a 0xb14125829f053a 0x1bca05ec09b12fa 0x7943b0824b8646)) (q (w 0x10364be82bb13a2 0x274420bc77b05e1 0x26f220ec3010322 0x103420e424b8496) (w 0xc40c689c501fe 0xaec14f88f7053a 0x26c3ab830112fa 0x213c0928b7e881b)))) (q (q (q (w 0x218442887eb10a6 0xa22221c32310be 0x92c206811717de 0xa7c14e88f70062) (w 0x25f415d83010eae 0x280c19a440d8136 0x12ac3178903054a 0x21444298863146e)) (q (w 0x193c42f87d310c2 0x13bc1528902888b 0x203c19a89fd0956 0x207c3e7881d101a) (w 0x111419184951036 0x111620680bd0136 0x2f422285d914a5 0x17642eb4461881a))) (q (q (w 0x12561278a1088ff 0x11fc35c85630012 0x76c0a481310496 0x118413382ef05e2) (w 0x25f4182815d15be 0x13de04d840d017a 0x4ec05f81650025 0x7c20b2c1db03ca)) (q (w 0x20743f3880f0956 0x22c191881f0f9e 0x10962e5816d084a 0x203c405804b03e1) (w 0x22c191881f0fce 0x109407b852f0832 0x714304860d0b96 0xcbc14f829d164e))))))) (q (q (q (q (q (q (w 0x59417782f70662 0x99c35c85630aa2 0x26c20680bd12fa 0x3dc14f408b89ee) (w 0x92412782cc82cb 0x92a124c40d0136 0xb36004800f0026 0x110a20cc9110541)) (q (w 0x25f41918419098e 0x12ac2a587ce898f 0x2bb440d89fd0772 0x207c40e87e7101e) (w 0x25f412581a3098e 0x11c43e744c78fe6 0x27f41dc84ab0932 0x20743f3880f1036))) (q (q (w 0x12ac1dc4471903e 0x3dc31787d30a2f 0x21843f5885310c6 0x11c4191844300fe) (w 0x1fcc4be82a1053a 0x214c09288648adb 0x16b619188510fd6 0x203c40d893f17cd)) (q (w 0x17241d185ad101a 0x10bc2e585db07fe 0x7140d286090c1a 0x193c3f9897d0ada) (w 0x16b40458a3e8b5b 0x13dc05e897d03ca 0x2c94166833505ee 0x26c206824911f6)))) (q (q (q (w 0x7142de86088b5b 0x1ae40458aed1676 0xb342d684c704ca 0xbdc20688fb164a) (w 0x2f427b8249066a 0x11c22e8c09b12fa 0x1fcc4be80f90886 0x131c13285d1053e)) (q (w 0x2c9417b82cd0b5a 0x2f404d897d066a 0x13dc12488fb081a 0xb340458ae88887) (w 0x5ec19782c1088a 0x26c206897d0886 0x2fea045c24911f6 0x5ec230860b0c8a))) (q (q (w 0x2b542ec869108fe 0x92427b808b17f2 0x1c7409d408b8136 0x12bc55589990887) (w 0x76c39985dd15d2 0x25f419782c1059a 0x23ec04d840d017a 0x118604581610492)) (q (w 0x106c20f842f0201 0x2cd2080c60b14c2 0x13d44fe8a05093e 0x1f9c40d87cf1016) (w 0xc8c40f881d101a 0x18a42c285a30e82 0x58405e81010bb6 0xcd417b8bf91542))))) (q (q (q (q (w 0x23ec2308b25059a 0x22c292840d0492 0xf2c57641018136 0x118459282cd0202) (w 0x103404d897d0116 0x2dea045c24911f6 0x25f447781018646 0x1fa1e5c40d0136)) (q (w 0x1494177884f12c6 0x7fc2f3886309ea 0x1fac21181250c16 0x212c0c981611622) (w 0x218a20dc32310a2 0x16142f386610e52 0xbba20fc60d0c16 0x179c431862f00fe))) (q (q (w 0x19842c2860903fe 0x14e4483875311a2 0x214c255841f07fe 0x218419782a50836) (w 0x5ec19187d310a2 0xf2c12480bd0136 0x107e1338b8e8837 0x161440481050c19)) (q (w 0x234426b865d075a 0x19fc3d587b11296 0x48c133881b13fa 0x207c27a8a4105de) (w 0x4842e581ff0bce 0x9244be81610fce 0xf2c197817b054a 0x207404588170136)))) (q (q (q (w 0x48620d880d017a 0xbc4216812314e1 0x2c8c22282670c4a 0x26c4be89030c5a) (w 0x11862f38694888b 0x111427684ef103e 0x207440784ab101a 0x106c09087cf017a)) (q (w 0xa940bd832f0796 0x40608088ae8243 0x103404d8121164a 0x10dc2d341218492) (w 0x252c41e8a55109a 0xc8c31786830f56 0x69425c441b89ea 0x1fc222caed0d72))) (q (q (w 0x218c3f5841b10be 0xc8c430885b10a2 0x99c222441b8582 0xe7e0c5839e888b) (w 0x10dc23fc5251015 0x15b414e82590c2a 0x1a0c3d589e712fa 0x203427a881b13fa)) (q (w 0x11141cf881f0fce 0x2fe417b83050836 0x22c09082c1066a 0x103405e809b12fa) (w 0x148c407408b8492 0xe7e29188528243 0x106e40a832310b1 0x131e40f832310c5)))))) (q (q (q (q (q (w 0x12643e78aa1101d 0xee409044f7893e 0x206c40589fd09ee 0x2f4191881d0fce) (w 0x131c19a830505ee 0x22c294824917f2 0xdbc1dc41218136 0x217c317852310a6)) (q (w 0x14a409088610fd6 0xc1417b808b017a 0x9245fc84c7066a 0x4e40c341218136) (w 0x16f421282f513aa 0xd14304860d0a86 0x111435c81a3038a 0x25f4090826715da))) (q (q (w 0x2fe4045840d017a 0x92419a830505ee 0x26c59281010136 0x2fa2090c249081a) (w 0x14a427383ff1672 0xbbc0ff82670c16 0x2074152826705e2 0x1eec0af87e6884b)) (q (w 0x241c481840909fa 0x12ac15284c713fa 0x206c0bd87cf103a 0xcbc16083cb084a) (w 0x2f4124808b0242 0x2c8a2b6c09b12fa 0x20222d1c5e71426 0x168c2b685a78a56)))) (q (q (q (w 0x22c124840d084a 0x25f416083cb065e 0x103609080bd0136 0x22a212c1ff05dd) (w 0x1034407856d8a46 0x2ce4481440d8646 0x1fac27e84e70b47 0xa9413382f1026a)) (q (w 0x5ec3e988610956 0x241c1ff860a8b5b 0x131c2d6885f0c5e 0xcbc152808b0492) (w 0x15b442984ab12fa 0x10343e980bd10c2 0x926090817b0136 0x16b6276862d1205))) (q (q (w 0x12ac12486951646 0xcbc152856d10a6 0x21844be82c10796 0x26c20687d3017a) (w 0x240a124c12102f6 0xe7c2b6c4ab09fa 0x4d403f87eb0c5e 0x179c52082ef098e)) (q (w 0x21843e9824903fe 0xb041e5840d0ffe 0x484152817b065e 0x26c4be80bd0116) (w 0xeb403d8b768117 0x31c5e9409b8816 0x217c03f862505e2 0x68c3ce829e817b))))) (q (q (q (q (w 0x1e7a090c4191222 0x1fc2168a99083a 0x25745a5847710be 0x297432f88590f32) (w 0x2144426849f01be 0x14942918527109e 0x1ffc045885d12fa 0x2a843e986571622)) (q (w 0x194c2a0872e8493 0x2c444c48267073f 0x24a21e5c2c50322 0x6340df81cb15da) (w 0x10340b48254881b 0x10661628b110796 0xe7e1808b11073d 0x2bb407484c112dd))) (q (q (w 0x106457b82d9073e 0x1d9c0ac40e9858a 0x161c03d81230ae2 0x36c20d884d147e) (w 0x6942a3852703aa 0x1114312829f0332 0x25f41338aed0d72 0x27e220cc8610ffe)) (q (w 0x5640a28b7300ea 0x1a0c3db86ad0da6 0x26f409c885109ea 0x21544108123017e) (w 0x1a0203ac0db1092 0xef62e68549077a 0x213c24f8367134d 0x1d417a81e50242)))) (q (q (q (w 0x1d60db829f01b6 0x1d417382e509c9 0x10bc0d18527109a 0x161c1de885b034a) (w 0x217417b885f0332 0x1ffc26381a50836 0x1d63df886112fa 0x49427a893102b1)) (q (w 0xa8406d852310a2 0x149c426807b05ee 0x1d43ff84c712fa 0x1efc3e982b10832) (w 0x5a40b387eb115e 0x2c9418283010b22 0xa94588885d066a 0x25f407488610492))) (q (q (w 0xcc07f40758116 0xa8413285810a4a 0x4860df81cb053a 0x25f41008301115e) (w 0x486090897c8b23 0x110e4e585230885 0x214427a89631355 0x110c0d7824b0272)) (q (w 0x2aac133807f0246 0x1ffc04589891482 0x5843f5897d10c2 0x48412a81f90406) (w 0x22c083859102d2 0x104c3a54121955a 0x1a02221c5fb0bfe 0x242413984ad1226))))))))) (q (q (q (q (q (q (q (q (w 0x1dfc3c0896d11a2 0x161c27f85010886 0x129413942b18562 0x25b4468867f1212) (w 0x2132139c77f0f02 0xac413984df0a4e 0x2a843e981610fd6 0x212442a8821036e)) (q (w 0x217420d8587044a 0x92415280750242 0x22c4be80e910c2 0x170c42d4443898e) (w 0xac413985fb0b9a 0x59c3f587d3056e 0x9540fc820302c2 0x2154410842f0886))) (q (q (w 0x106c2c382251092 0x92415280750242 0x25f426380e910c2 0x9ce04e808b10ba) (w 0xac659381bf15d9 0xade30884cf14fd 0x48415882731579 0x218412482a500ea)) (q (w 0x131c045897d01d2 0x10341e5825480eb 0x5a4199862f10c2 0x1740ea40e99622) (w 0x189414f82ef05e2 0x3a442f807f15da 0x3a631683330662 0x25f457689850831)))) (q (q (q (w 0x18bc430412190ba 0x22bc090885f073e 0x18b419a8b250602 0x1d407481690f7e) (w 0x22c4be84c70ffe 0x218431780bc81d3 0x18b407482c5065e 0x131c3ff8b1100ea)) (q (w 0x2e143ee407592fa 0x158c05ec333065e 0x3a6162841f068a 0x238c470862f11c9) (w 0x254c31786f08243 0x2400780130e1e 0x75c52042498242 0xac6037821a84e7))) (q (q (w 0x6a45b5439f80ae 0x9cc1cf8169043a 0x8d418181d70562 0xb1416080e90492) (w 0x29121e5c0750576 0xac404b80070016 0x5a40eb8273073e 0x149c1818075046a)) (q (w 0x238c57e87dc84e7 0xadc53142b1858a 0x1e6c4f089e712da 0x161c2a4865d0f32) (w 0x239446388db11ba 0x2f215bc8df11c2 0x2f616082bb032e 0xadc1cfc1e10b85))))) (q (q (q (q (w 0x22c15880bd0ace 0x10bc13983cb054a 0x60a05ec07501d2 0x158c004800f0026) (w 0x2f629180bc81d3 0x2f4158c1ab1395 0x3a416280750116 0x1d615d82c104e6)) (q (w 0x5f205ec25d0205 0x8d459242738026 0xf2e2328652856f 0xcd439582f71275) (w 0x2e2c205822507de 0x674069440d875a 0x106e19a821d0833 0x286c0a286d30f6d))) (q (q (w 0xcd2221c2fd00ce 0xc044e884658426 0xcd4172841a894b 0x21e220dc18f0476) (w 0x27ac2fd44ad8c82 0x131e2a485870c26 0xbfe35986ff05fd 0x133e3f383210fd9)) (q (w 0x13bc1408acd1019 0x8ec29b866f16fa 0x12743c383351286 0x1b8440e85fd0922) (w 0x1f3c3dd8bd7082a 0x57c045871112fa 0x24b40b087f502ba 0x1ec296886a89ff)))) (q (q (q (w 0x1e2443686c10156 0x105437085fd0936 0x13fc19087c10faa 0x57c0ae81610fea) (w 0x175417e81f3099e 0x22c38881e903de 0x21b20f7c2f7125a 0x14dc24d84ef1402)) (q (w 0xbfa0f9c4151256 0x287c33f822f04ee 0x2d5c4c942778b9a 0xbcc5e087e91562) (w 0x21e40f08adf1556 0x21bc27782ff84ee 0x209417b897d0a52 0x1d54354841510e6))) (q (q (w 0x1f540f9875112da 0x1fd40af87c102ba 0x1c440f784cf02c2 0x140649683270116) (w 0x7841d185b710f1 0x4d417984eb03a6 0x13b4277867d10de 0x11dc21682ff05ee)) (q (w 0x1404436849b01be 0x25744f086a912da 0x7cc3a787550ea2 0x21cc3e087d5082a) (w 0xc9c4be8801104a 0x7bc17b808b0e22 0x5843fa815d02be 0x135a0f9c92d099e)))))) (q (q (q (q (q (w 0x4d45ca880d0746 0x73c17982250246 0x25b413b881703c2 0x1d543a8894b0d52) (w 0xc9c4be85370e9e 0x20443fd81ef05ee 0x7cc19087bb082a 0x133c0b087f502be)) (q (w 0x9de496808b0e22 0x67c1e489710441 0x35c5bd817f06ae 0x1540a8827f0176) (w 0x127440e40558682 0x10b419a880b018a 0x89402a84eb0a52 0x77c0f081d709fe))) (q (q (w 0x203409a82f305e2 0x13b4277867b0cfa 0x7cc19087cf04ee 0x57c0ae81610fea) (w 0xbdc4be892d099e 0x2034190886e80ab 0x316205872c8177 0x35e3dd881b1012)) (q (w 0x1f0443e80c510d5 0x2ea062c0d70642 0x13d43fa81f38a46 0x9fe02a827789fa) (w 0x24b404580c50e21 0x21f4317887e818b 0xc844fe881a85ff 0xda443542ff85fe)))) (q (q (q (w 0xc84543880886d3 0x22c388897d06d2 0x19d417f4369925a 0xf2611d833485ff) (w 0x17c09d450185aa 0xf322c8caab05e6 0x16440ef81e10a4e 0x4f417b897d0a46)) (q (w 0xc8440443cd80aa 0xdcc43645d190d6 0x102c19087c08bb3 0x24b40458711150e) (w 0x1ec06f81588bb7 0xc843e087d510da 0x1edc3568b870bbb 0x5a40b3827f0cfe))) (q (q (w 0x24b45208123046a 0xbdc4be8b7d03ae 0x17344c984ac8bcf 0x29a433746018b96) (w 0xccc56485410c53 0x17242b3834505a6 0x7844c982ef1556 0x20544df896a8c67)) (q (w 0x18b43ec46419016 0x17f43bf896d0cfe 0x180413f8335044a 0xbdc1e6808b0e22) (w 0x24b40b485db12fa 0xd8422e8a388c87 0xfbc1f883b1074e 0x37c4b686c5128a))))) (q (q (q (q (w 0x1b5c36c86db00f6 0x20943e087d510da 0x2e1c19085dd10ce 0x2aac091826d0c1e) (w 0x75c520856105de 0xccc1678b7d0bce 0x9fc02a8643054a 0x22c388860102ce)) (q (w 0x18cc25685010cae 0x176c4be82f7079a 0x1744292892d02d2 0x2df40eb8b0684db) (w 0x149c136436192fa 0x2054190887684db 0xec62c3865c874f 0x63c1f7807302f1))) (q (q (w 0x1dd41788b7d128e 0x75c2db813b0b3e 0xeb44be81d303be 0x127c52e41798176) (w 0x207440582ad01ca 0x22c38887cf1002 0x149c2e8445d925a 0x37c23c83670ac3)) (q (w 0xc843ea886d0bb2 0x2574292892d02ce 0x1c442c385f90efa 0xc8443f892d0116) (w 0x10b452d84ac8b3f 0x37c092895f0136 0x21b42ec80bb0ba2 0x1c4429285230a4e)))) (q (q (q (w 0x1f540b487c10116 0x26e49681670642 0x4ec0088ac905a5 0x5e417782f304c6) (w 0x117440a8029095a 0x5a42ed81671026 0x5e64be8347125a 0x5e404d859f074d)) (q (w 0x18b417f85250a46 0x9fc02a813d05ee 0x22c38883cd0c02 0x149c2e885db04da) (w 0x26e496816912fa 0x20720bcc1250bb9 0x2ec0bc87cf179a 0x59c0b485250a46))) (q (q (w 0xc8440e4179925a 0xa940bc45d990fe 0x23442fe8225066a 0x1ecc3d886ad0d52) (w 0x176c04d867f0f6e 0x180413685270ba2 0x1c444be8169079a 0x15417b892d0116)) (q (w 0x264c43c409b84fe 0x17f20bcc5cb0b9a 0xe8c0bc826d96aa 0x1f040bd807b088e) (w 0x4f417b897d02da 0x1d3c4cd840700aa 0x9fc55c87550d52 0x1fd4496808b0e22))))))) (q (q (q (q (q (q (w 0x8ca1e6c3210136 0x17f4119c1bb0e36 0xb4a2eec4071512 0x21e41a085e783c2) (w 0x9042ee85cd02f2 0x209443983cd013a 0xc9c4bd897d0642 0x15417d81ef05ee)) (q (w 0x9fc55c87550d52 0x1fd4496808b0e22 0x73c40b41798136 0x1eec2ee82410b9a) (w 0xbdc193897b12fa 0x1aa402a82fb03de 0x1c4413f8ab90eaa 0x26c3fa892d0116))) (q (q (w 0xf360bc88110ff6 0x2b2430982631035 0x73c1a082590a8e 0x264c1778aab0b86) (w 0x173433c881703c2 0x279c17b897d0b96 0x1c4413f8ab90e9e 0x26c3fa892d0116)) (q (w 0x5ec13681791026 0x1aa41e6809d02da 0x1c442038ab90eaa 0x4f417b892d0116) (w 0x26c3fa827f00aa 0x67c56c8b7c82f3 0x87c11083ab03ae 0x270c1a389711782)))) (q (q (q (w 0x75c2a941cf92fa 0xcd40bd849d02da 0xbfa136c97d125a 0x1744136862d039e) (w 0x15409e809b02f2 0x27ec3e741cf85ee 0x1ec44a188d108ce 0x20740e7867f0f6a)) (q (w 0x24b4045871104da 0x9fc02a813d05ee 0x5e42e8809b0fea 0x105459641cf9002) (w 0x9040b687bb08ce 0x1c444be81cf044a 0x15409e892d0116 0x2cba0e7c09b0fea))) (q (q (w 0x9043e0826d882a 0x5ec19a43ab844a 0x15409e82f702da 0x1fd40e783210756) (w 0x24b404587110136 0x17e21e6c27f12fa 0x212119c5fd0466 0x2f0409283b3016a)) (q (w 0x14b401a80bb10da 0x8cc1ff83fd0a56 0x78443c85b70746 0x58c10f822103a6) (w 0x1aa41e6809d011e 0x25ec3a7875513c2 0xbec09e81ef064e 0x270c439882500aa))))) (q (q (q (q (w 0x1fd40e783210756 0x22c388827f0136 0x5e42e8897d125a 0x126c296886c806b) (w 0x10543e081630faa 0xd429a8537010b 0x22c38881cf0642 0x26c3fa827f125a)) (q (w 0x164201ac1790ba2 0x12b40f089930782 0x174401a85cb0b9a 0xbdc02a813d02f2) (w 0x24b4045871112fa 0x1560d6842e806b 0x2b2404982630446 0xbbc55582d31782))) (q (q (w 0x26e2b1897d125a 0xcdc1c385870c75 0x15c4341827908be 0x24543d581430aea) (w 0x1d243a2894b0da6 0x183c59d812309ae 0x6641d3842f1782 0x874545819f09ea)) (q (w 0xc141988b7d099e 0x2ec04d83030602 0x174c01a83c30782 0x151c4c983410746) (w 0x12b42e581e10b86 0x24b404587110b9a 0x2ecc05d40b592fa 0x5a409181370fea)))) (q (q (q (w 0x10bc04b8bc11676 0x8740f18a8b033e 0xcc45be84cf043e 0x1c441818301060a) (w 0x7842e1892d0116 0x17444be89930746 0x2ddc27480ba82f3 0x88c03980c50cee)) (q (w 0x2f04131842f035a 0x17c12083691592 0xbcc16982590246 0x17440bc82ef1556) (w 0xe8c1a08563016a 0x12b40f089930b86 0x1c444be85cb0b9a 0x20fa05ac92d0116))) (q (q (w 0xd431987f515f6 0x17f43c3894312fa 0x24b40458711016a 0x17c02a817c818b) (w 0x1cc1118ac50682 0x266c06283a307de 0x17f413182ff0efa 0x8ec1b48b7d1082)) (q (w 0x19d41128333046a 0xd4496808b0e22 0xbbc2e8897d016a 0x276a02ac2f31556) (w 0x3161a28341069a 0x5e62ed81690fe9 0x22c38883ef088e 0x101c0bc419f925a)))))) (q (q (q (q (q (w 0x5e6496808b0e22 0x1a84292859f08b9 0x25c02b82f517ee 0x5e405a816902ce) (w 0x874016832f0ba2 0x2df454583a7043e 0xb4c1818ac50602 0x24b4045897d018a)) (q (w 0x24f455c41cf8cea 0x73c3fa84fd0d0a 0x1c441698305099e 0x25f406280b5006a) (w 0x174433a892d0116 0x73c1988054839f 0x15e41fe4055925a 0x1c74217822313be))) (q (q (w 0x26c13183c30122 0x2b145be82ef05e6 0x31411a823b0662 0x26e496808b12fa) (w 0x11642ae858915e5 0xf440238339076e 0x50c26b84d50ae2 0x1b4c4a588f1028a)) (q (w 0x13d434287b70f56 0x2cec09181370176 0x151c54583a7085e 0x2b145be84cf1782) (w 0xc0418280930332 0xb4c10f821d0606 0x1541f4809b1386 0x25f433a85b1018a)))) (q (q (q (w 0xd4496808b0e22 0x31c3154055816a 0x2f0400a892f1676 0x1b9c4e1821f0126) (w 0xc0c1808055043a 0x21f204dc97d125a 0x12b44df85490642 0x78e3778716839f)) (q (w 0x15c40cd855d0b12 0xce422c85b503da 0x135c26a83d1008e 0x23c44f081450286) (w 0x1edc3d586d31296 0x4dc05d84f51436 0x22c388897b0246 0x11e05a8035125a))) (q (q (w 0x7b422c81e30335 0xce40a2814309aa 0x185c40d419b809e 0xea40cd812509a2) (w 0x279c2b8855d0b12 0x1eac369894b11e2 0x2ec27a8a1b0f6e 0x22c388897b0a56)) (q (w 0x1fd20cdc035125a 0x7b627e81e38a4e 0x27842da819b14c5 0x9640f68a1b0f56) (w 0x26c0e7804705ea 0x2d401a808b0e22 0x8740cc8055095a 0x270c10f80931782))))) (q (q (q (q (w 0x2a2c1d38305099e 0x24b4181830116fa 0x24c5e08aab12fa 0x11e4be89c3043e) (w 0x12ac248883f10fd 0xc843e087d50dc2 0x5740b084ff0fea 0x2d401a808b0e22)) (q (w 0x8d41998241044a 0x26e496833112fa 0xc840f184fd0755 0x24b405a808b0e22) (w 0x11c04d84cf12fa 0x26c0f684ce8337 0x10540f141cf808e 0x286c3d986a90bfa))) (q (q (w 0x9040cd87bb039e 0x1c444be8047044a 0x2d401a892d0116 0x5da023c055095a) (w 0x16dc2fe801d03d6 0x2784354819f07da 0x1ecc09481271336 0x13d450d87070f56)) (q (w 0x24b4045871112f6 0xeb40bc80b5006a 0x15425680470ba2 0x4d420780ba803b) (w 0x58417987f50246 0x24b40458711060a 0x174402a84ad006a 0x644fc4129808e)))) (q (q (q (w 0x50c5e080cd019e 0xbcc0918139028a 0x33c4fc41779556 0x66e0a28143019a) (w 0x126024804d033d 0x67e09780030d99 0x28c33984910221 0x67c05c80cd028e)) (q (w 0xdac40e819b0092 0x2df454583a70b0e 0x5dc19783030602 0x5a40b387bb0f9e) (w 0x8940dd85850fea 0x250c2fe85f91572 0x1b24369899b0d52 0x1edc3d587b30f6a))) (q (q (w 0x22c388897d1436 0x12b405a8035125a 0x11c2e8817900aa 0x7405d88110ff6) (w 0x1264028129099e 0x12427e85230fe9 0x4a4267801d0176 0x740f94049900a)) (q (w 0xc844338129099e 0x252455c401d8092 0x133c00e87f509fa 0x12b402385d10252) (w 0x24b4045871100aa 0x2142e8401d806a 0x250c55c85370a6a 0x22c3888a1b0f6a)))))))) (q (q (w 0x7842568035125a 0x21b2023c97d003a 0x250c29c849b0a52 0x9ec5be40498f6a) (w 0x12ac43f8a4b0cde 0x37c3b740558922 0x14a41d1886d09d6 0x1d3c4ae89e10b6e)) (q (w 0x1a0431680550a72 0x1f5417884150092 0x57c0ae81350f82 0x13bc26780bb060a) (w 0x1c4402384ed09fa 0x2d401a892d0116 0x78425681d703a6 0x11e400897d003a)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,9298240000218438680622),(14,12215206013),(15,1135041812513890484),(18,125730867955240634914242567),(19,132504104648879),(20,133606435250206),(26,12214837309),(34,16617053857906804222867419894030376966),(35,100063947530294),(37,8560117965864955469854),(40,129660024460957366941220875),(55,846778447053537447),(56,1067447680156934282),(58,9298172429181061095470),(59,12322816898391328563207),(60,113259361722383),(62,279805581965369832402776670225),(63,98417968562207),(64,100616455241875),(65,12987588805061455388760),(69,1974465),(76,113261375783055),(77,100067437682813),(80,76171514204269013099806900),(86,34155069318466083049578510),(90,12214837357),(93,14631223386),(94,1026921332368310440),(98,138554573152451),(100,4219238909606520932819894937985166),(105,8412584596255299461288),(107,329432548172220427189785926997743203762190),(108,534854176828931903333271257224),(113,276898478962457506218146157910980581873304172648218649),(115,1121530462130856117),(116,124806650757288),(120,96768768712870),(128,98967724851368),(129,1026919683100868776),(130,1085482423054205080),(143,2535600817311215543840439949131810),(144,1135043461781430389),(178,968375087236792473),(181,5132053817309384619113814988881950),(186,14462490573459618586630),(188,12214476879),(189,1515673),(190,873790146729820294),(191,873792345753075846),(192,873796743799586950),(193,124804368777350),(194,14905419600110310195234),(195,873791246241448070),(196,873793445264703622),(203,107214464712872),(205,3166841946425577600608726120151796729356886022),(207,222849155601905810708910653446),(211,62871780364736984255660168),(216,8523413684433464967302),(217,3514715),(218,1035927981128999046),(220,34714767393885933500583382057903757640672481845282),(234,116009685147786),(238,8597052032044659515422),(241,13893025888),(243,1053937981860438154),(248,4612172460519363936285),(249,15100985434),(251,130870204740245898366631948),(260,16308920494),(275,13577348635934796931113),(292,76171477310752275358351477),(293,95667310641286),(296,1049444828667314345),(297,287236849679589296934451019855),(301,9298244509318241452204),(303,828762948898177171),(310,4169450602750603034641),(312,103365502689419),(313,564559297457987292910505246854),(314,106113139982352),(315,100063947497501),(333,977364692157743238),(340,215426352766793142379607146513),(344,74962256293718160435437736),(347,106115221545133),(348,2028399433919380983149711151349784),(358,1026919682765324456),(360,1094492919233298567),(361,873801693615481002),(363,1121523865061171353),(364,1121502422369697965),(366,1116998273120780440),(368,1116994424628682904),(372,981870491076845706),(394,1139516820946280621),(399,12886393006),(402,1783460640435060766),(413,2028466291749516060052333485178886),(414,480499473734255572127530993747382554083357),(419,134156727582867),(420,14942313105852063088706),(432,1089974476131958952),(433,4464634536726974890009),(436,113261912924241),(438,125903880405126),(439,9150593984535890436142),(441,9150404799260976144438),(442,1121523865061171383),(443,1031447472318914647),(446,963883583378350214),(447,1035941177416278150),(448,569515289851756770775348134022),(449,1035945575865442438),(452,13208904641871515795486),(454,36573806428446221117038606),(458,1117015867252736089),(462,1139547611097038878),(463,129758144512175),(467,15436529766),(472,13872496542763753201720),(474,12175256455500821782538),(476,4612208489316382900253),(477,1670904189016703036),(478,2535588437306359771240771785031718),(483,981897982156300426),(484,869298094524981417),(485,1135041812513841332),(491,13577348635934058946608),(492,8265082710607321956496),(495,103365838323851),(506,101167352135815),(508,1630397080600928354),(512,1094503367748239538),(513,43525498938715002382975006),(514,27808651514382943346966542),(518,32071357671197333264929146595109380110),(520,1544796801105330193),(523,8633923001094229033131),(524,68915893012527261544734887),(525,7121271975400650956969),(526,8633945521841614766254),(527,9298276039463032791223),(529,8892357587952331268290),(530,130304745816237),(535,16242229475),(537,2332724719933924086383570313297926),(538,13023946313723175108656),(540,3579064711052628901902),(541,9187505488733838868674),(543,477901681466868679923292930078),(544,14429044766),(545,309519165923766769679486631953),(546,623996742166819328860989325481),(549,12987476163940326277150),(550,981902380739747986),(551,1103514963975757970),(552,133055739748507),(553,96768768655499),(558,74961296842309258497875998),(560,1139543211641372845),(562,7121289990348647784615),(563,106392593258419289309585438),(568,5111781311527983547725648088236062),(575,15100198942),(576,119861331779735),(585,1121523315976634537),(586,1085473625686335657),(587,36574286205938771480215602),(590,1121502422503882782),(592,114857140314817161924935740),(594,7121271975400785174695),(595,11806461178467179692057),(598,15704965226),(599,1085496717980573866),(600,8412692696941886718105),(602,34760233285634986286137366),(604,15705358563),(607,9187505488733100589209),(611,2454458798891753094050231674617904),(615,12215091228),(621,129207784546474),(623,13577312602188029493265),(626,9298240006267967193242),(635,783692861589348382),(637,13872496541112807530521),(640,1121502422705234089),(641,2515266406971510306941989988876316),(643,9335079443522806939842),(644,1139531664621740211),(646,12765628834750780792858),(648,76473561182725834091757746),(651,37783396497493886536753177),(655,1135030266232520860),(656,37783212016548400826384464),(665,72846193301957052991029393),(669,309519165923789313520106602544),(677,100616656593031),(678,869296444452053116),(679,8080372030950865346590),(682,133056142303399),(683,16242262243),(685,136355885244595),(687,9150670557827942441133),(688,15100985422),(694,37783396497493886268317721),(709,9187505493132019597506),(710,9335151511563211866284),(712,981896331814846620),(715,128104850071694),(721,601702334265810460760647335992),(723,14697480222),(724,1117024664621465768),(725,1080992019110232232),(726,9039899958162292932664),(727,1117024664621220008),(744,13825917006),(747,139104060408001),(748,16644489336),(753,1121523315976249510),(755,1058452577677869231),(758,1080994218401956012),(759,76171219020335037466517712),(760,1135039063399170220),(762,139102919147677),(763,3579078226249758515226),(770,58639691477384140665700490),(787,614091105974070521880817033383),(788,1121515066820567210),(792,13872496542212319518776),(798,1139544311555875029),(800,886438216774531133957932179486),(804,31133418919791602235465750),(808,1117027414004367540),(809,1135041812513849524),(810,1135043461982617780),(835,8560298174177856389209),(843,14351864145614343323654),(845,14499438098204019736582),(847,14315123789751604543522),(848,9187577558973266985127),(849,15089733908562725388294),(850,15089887040847405711394),(851,309521584070549424159477661725),(852,3481969),(853,5111781309108619257439356522528798),(854,3547423),(855,1562817797422809148),(856,14499591230488700059682),(857,14647165183078376472610),(858,3350797),(861,76473561182700541968744619),(862,3481873),(863,3514641),(867,3514649),(868,3547417),(871,3416349),(872,3514653),(873,3547421),(874,34760196392146838866862106),(879,792729753027223687),(880,4169450602750334599185),(881,3039575),(882,129205234163866),(883,70730536080009972552138919),(884,113811198886027),(885,25942769225118331704216396750799578304220217090054),(888,8929034874177625145458),(889,80273610948638),(890,1089951383434608754),(891,7158183473546855112838),(892,1085463729074946190),(893,72845455328595368381579310),(894,13892272158),(896,8486321995566612815926),(897,1080944184179867760),(898,702641815480746012),(899,309519165923766794971609792538),(900,37783396497499936803749944),(901,41875712484230805057375261561979338782),(902,3547457),(903,1116972981198831736),(904,16107618416),(905,1053922586415644778),(906,134706416558269),(907,15052993570294320398402),(908,136355885326525),(910,1090000867430719627),(911,968374537145409671),(912,1139547061408850093),(913,9298276039463033012434),(915,1562793056464879630),(919,1121530462130938039),(920,977398780709625990),(923,824256049930616982),(925,70126220951341723301773506),(927,74962256293719262832951494),(928,1013422079767593006),(933,2535581007851665260734022372622370),(934,1044962122311000233),(940,309519165923762277076787503121),(942,9187564044322335940742),(943,3579082729849721864214),(945,3579082724901046706193),(948,7637740267719808303134),(950,3121521),(953,32342381650910976496189482),(955,1085489020191482032),(956,129204361674894),(961,4169450606599229603919),(962,981878737481195666),(965,1080994218401956011),(966,1616856045618741298),(967,3449203),(970,869298094457921712),(971,8043627190735321923730),(979,564558995521729838427049132200),(980,1544778107864006670),(982,1585329197751697425),(983,626472622171585122908373622984),(988,58639839060347777887608966),(990,133605831188693),(994,133605831123122),(996,8265069165717538734161),(1000,684627416971264024),(1008,9150621011629736509529),(1009,9150666047626010296409),(1010,68008866579398614737633414),(1016,76171219020334487710736585),(1017,1135030266030686301),(1018,15033876576),(1020,1562812850090164274),(1022,73448995838144754014044190),(1041,623996741945458426917663637672),(1043,819735405792378934),(1045,864771402066083904),(1046,36573843362474464784089110),(1047,927821796849270862),(1048,963869287847886934),(1049,981864992377716826),(1050,1008886590141939808),(1052,16980418780),(1053,864790096045736000),(1055,616559428347343398083389521968),(1056,37783212016548399215509552),(1057,1135006073687965820),(1059,136903694680181),(1074,3579078221851175133210),(1110,133605830877301),(1111,810743601982406702),(1114,34759975017706604842237978),(1120,14315123807345938333762),(1121,8671001163217602461900),(1128,3449209),(1131,1058471821681836238),(1132,129206173802669),(1139,1139547611231781084),(1142,139104060186717),(1143,7121276478999942758446),(1144,3383655),(1145,69518842983037269615321177),(1146,783720353071489158),(1147,103366039625875),(1148,3088753),(1149,16175112368),(1151,3579064711052628934670),(1152,34760196396652087829258262),(1153,4464634536726975152184),(1155,4464634536726706651192),(1156,13872496542763753201752),(1158,133602609111123),(1159,36574175471427834488602680),(1160,7932924206094562181166),(1162,3481959),(1163,824256599686439062),(1164,134702322565274),(1165,3023183),(1166,4464634540575601393744),(1167,5030639290387257416679358402330774),(1168,828762948495417479),(1169,13208413754460270772294),(1170,133603280740522),(1171,828762947891355783),(1173,1585329197751664657),(1174,1573046),(1175,1094481374092542086),(1177,279807093713012229090033926223),(1178,475412499994156862713822183438),(1179,139104596893867),(1180,1044962122311065775),(1181,15385147569556775731260),(1184,70424393500982588605923350),(1185,3514721),(1186,3481935),(1189,3383643),(1190,3579078226249221644314),(1191,86322065752154),(1192,3121499),(1193,1134987379708313724),(1194,9335079445721964413122),(1195,1715922041670615066),(1197,255042247670909128711262617617),(1198,3383639),(1200,36574286084332233813327894),(1202,8486321992267675230262),(1203,9150593984536427307062),(1204,2892119),(1206,3416445),(1207,9187573042176412975271),(1208,932341339932188702),(1209,9298028306845622304814),(1210,1562792506373488654),(1211,16980418748),(1212,133603280724138),(1213,1490991),(1214,1491118),(1215,103365838422155),(1216,1950094376806318128),(1217,75264635363083714307678375),(1219,1139547611231617208),(1220,106115221569709),(1221,139101174382746),(1222,12617924747),(1223,8264911540831501680686),(1224,129204428857510),(1225,129758144315567),(1227,1139547611231699122),(1230,4169401058206027431950),(1231,15100919965),(1232,3416411),(1233,8670987648019868237962),(1234,38883610500585922467613792598432595982),(1235,31435871735624143372337174),(1236,1035945575462789254),(1238,529900599740840194487313678350),(1239,1044962120432017583),(1240,1040432130981970062),(1241,7158129430351393734795),(1242,8929088872837496332352),(1243,1573038),(1244,15503745190),(1245,13208413754460270542886),(1247,1089999759597133854),(1248,16309330130),(1249,113811266068619),(1252,74962293209726508034556072),(1253,9150666051479267508390),(1254,869295345141883022),(1255,103366375415978),(1256,106115154485418),(1257,16711983288),(1258,101167351931027),(1259,132505715417264),(1260,287236849347498364010905354266),(1262,15100231710),(1263,1135039063399211180),(1264,3383659),(1265,3088747),(1266,34156139382775536759210026),(1267,3383667),(1268,103366375194771),(1269,3039601),(1272,12416622746),(1273,7084360468456138932288),(1274,1053940181017772170),(1275,2028448957264014187361744988487686),(1276,16616688715103144019930474951534026758),(1278,1135043453391888414),(1279,824256600088977543),(1282,14020088512500852293692),(1283,129207784136843),(1284,129207784038539),(1285,3481963),(1286,103915594293390),(1287,96218677321870),(1290,2028463814962558657141726528421898),(1291,139104597278913),(1292,8560226104488653357120),(1293,14020088508102268911676),(1294,8707854100274663620672),(1295,13577366650333239574576),(1296,69519986937908557633470598),(1297,74962293209726508034818248),(1298,32342381650910976496230442),(1299,9150449853405299318936),(1300,7453349390372918083648),(1301,1697914241036337190),(1302,13872496542762007986201),(1303,72844938756707061037490322),(1304,9002983991055238496320),(1305,8412584591307564245127),(1306,1121515066820534441),(1308,3122240455364105195389349438561857214248787978),(1309,1878051077896093722),(1310,133602945056918),(1311,1094503914349478027),(1312,106114483306650),(1313,12618009843415447429145),(1314,7158129430352400441490),(1315,284758853980834210783664201807),(1316,6443188254),(1317,136905573990569),(1318,9297942706013082640430),(1319,55617340003333672558215198),(1320,133605831098551),(1321,9335169527061367193780),(1322,12765709898993713274909),(1323,11946795162),(1324,127007620407462),(1326,299615645461891783585207615510),(1327,11678228633),(1330,5111783787408652626005323712725159),(1331,3579064714900986707990),(1332,16443154602),(1333,36574175471427284195803161),(1334,12765709902292852490266),(1335,9335079443521531822237),(1336,3579082731499056414746),(1338,3023201),(1339,134156727894199),(1340,13577312604388663763017),(1341,34155954870290006558760982),(1342,11409768509),(1343,114852565094406983399596124),(1344,136905506963637),(1345,1044962122311065769),(1346,3514711),(1347,869256855925940254),(1349,1040428282691272873),(1350,9187523484988258820246),(1351,209463475404888),(1352,134156727763127),(1353,132506990485680),(1354,1008923978100859019),(1355,6420115518126182506542),(1357,70124449834157238676676638),(1358,1139544311555596466),(1359,1040432681274646678),(1360,15100919961),(1362,139104597319868),(1363,1697919189174255696),(1364,1058466873409683595),(1365,12617859219),(1369,1860035030454779926),(1370,11946770493),(1372,1585329197751697487),(1373,896317493198766215),(1375,13577312604388260962352),(1376,623996742240588306150480822446),(1377,8486331036855090659496),(1378,9298240006267967209642),(1379,139101174317210),(1380,564559297937638673671957897362),(1383,4624869764775942602002249773301894),(1384,601710194387062244390360170690),(1385,4169450606599229636687),(1386,16980091054),(1387,1089971176791556242),(1389,139104530219189),(1390,103365502804107),(1391,129205234016395),(1392,8412584591307564245134),(1393,103367400792108542938767439),(1394,114856918926863383057637468),(1395,129205234147482),(1396,129205569691802),(1398,133603012305062),(1399,1116991675178483832),(1400,136904768422005),(1402,1508768004824498224),(1403,1121502422705299632),(1404,8560329705972183711912),(1407,8523413693231168536710),(1408,139103993299117),(1409,139104932823221),(1411,1089974476131958954),(1412,100617461932186),(1414,1121523865061089449),(1415,1121523315305275561),(1416,123709353738286),(1417,1090000867968204970),(1418,209470991638620),(1419,12765628834200420999194),(1420,1044962122311344343),(1421,1094503914685259949),(1422,13355924648408021327914),(1423,133603280740506),(1424,136905506832565),(1426,106115221553325),(1428,1080992019110232241),(1429,1044962122311327951),(1432,8265136760399987286172),(1433,139101174382762),(1435,15237492543926395592746),(1438,4464580493531446706232),(1439,1058467422225907882),(1440,1666466560019677234),(1441,8744783628215627874498),(1442,1080994218402029740),(1443,1589832797848731696),(1444,4169432588351825117201),(1445,12618090910408166268950),(1446,8965991421514980868230),(1447,1139547609419415733),(1448,2974031),(1454,824252201505603735),(1455,873796744135131270),(1456,1040432681274695830),(1457,7158124910807975280774),(1458,76473561110659443088392348),(1459,15369437304),(1460,1139540460714762419),(1463,127008760782983),(1464,1139547611231699154),(1465,85837127803408787347546131),(1466,1139547611231699127),(1467,27808651518889292021841934),(1468,8412526042313250930856),(1469,98967590600734),(1470,100067639132328),(1471,36574249231379233229168666),(1474,873801693615481005),(1475,6936786516416486768670),(1477,309519165923762284772831928334),(1478,74962330103191562487824414),(1480,8486466149785069477952),(1481,12416622762),(1483,101716571013289),(1484,1860043827621675046),(1485,9335142472474495918250),(1486,32342344752912628822712334),(1487,1139539913509019818),(1488,3579064710502268674062),(1489,96218878525582),(1490,833262149740863630),(1491,1080977166776803345),(1493,58639654561363699512197254),(1494,4169450602750334590993),(1496,36574175471427282584936465),(1500,1585320401054588945),(1501,8929070910122409279634),(1502,103365704106123),(1503,76473413374559122804301996),(1504,100065357152390),(1505,8670987648019868278922),(1506,129207784521903),(1507,119859653820506),(1508,1053911039865626654),(1509,623996742129308796978561531929),(1511,76473413581726355199271084),(1514,14429192222),(1515,36574175493945280184918033),(1516,1040455770549117063),(1517,6641620596286922301470),(1518,96768768532615),(1520,1085466478122491934),(1522,130303873359902),(1525,8265100726655300206736),(1526,9039990064794825138206),(1527,16443154571),(1528,1040434880297951371),(1529,130303873360038),(1530,13577348635934797389872),(1532,139101174431920),(1534,1121528814205984944),(1535,139104932954293),(1536,1139547607875846313)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1872411 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5a43e0840b0ac1 0x1fd4496808b0e22 0x27c0ac4049808e 0x4940f94055828a) (w 0x200443680df00aa 0x5a43e08161099e 0x149449681670faa 0x1ab436986a90bfa)) (q (w 0x1c4450d87b70f66 0x12b405a80350116 0x1fd44be801d03c2 0x126024892d008e) (w 0x12402ac4f503e5 0x11c3fa8161099e 0x3840cd4047925a 0x5840b384cf0f9e))) (q (q (w 0x201449685370fea 0x12619088110ff6 0x13bc40585290175 0x5843e787f501ca) (w 0x9dc267808582ba 0x250c2fe822f0092 0x1ecc3da86d30d52 0x24b404587110f6e)) (q (w 0x11c19080b5006a 0xc84042892c8093 0x9dc2674085808e 0x22c3888a1b010a) (w 0x7842568035125a 0x1742042c97d003a 0x124543841503c6 0x24b40458711010a)))) (q (q (q (w 0x50a024c0470642 0x286c08487b70da6 0x133c3e784fd03e2 0x5a40af81630fea) (w 0x22c38880490f76 0x12b405a8035125a 0xc844be801d03c2 0xf540224049808e)) (q (w 0x1b4c4a181470a6e 0x128c08487b70f6a 0x7c40708a1b0952 0x1fd426787cf09fa) (w 0x1c440b4815f02c6 0x2d401a892d0116 0x25f400e81e1095a 0xc8440887fb100a))) (q (q (w 0x11602480b9008e 0x41c072847f02d9 0x4f402280470642 0x59c23387f4808b) (w 0xc84496808b0e22 0x11409640cd808e 0x1f3c07080030d9a 0x250c2db804d019a)) (q (w 0x2143d587b513c2 0x74c05a80490172 0x25f400e81e1095a 0x11c19087fb100a) (w 0x12cc116883e8007 0xab4155881d0d3e 0x28e440582a5054e 0xd4045871108ee))))) (q (q (q (q (w 0x20443fd8805016a 0x1eec54286c70006 0x41c0b680470642 0x1baa022c92d027a) (w 0x12615382ab021a 0x1a7c4fc822d03ed 0x29405185fc810b 0x1b44363810f028e)) (q (w 0x2a411780848147 0x28c09f80cf0216 0x204426880450092 0x1edc36886bf0006) (w 0x1a5c3dd87b30d52 0x16dc1d680870752 0xd450d87ab13c2 0x74c496808b0e22))) (q (q (w 0x740f084ad016a 0x201434d86b712fa 0x11c190897b0ff6 0x1c5c2c985fa808b) (w 0x50c0cd80d1045e 0x1b4440883a9008a 0x27842db87b30d52 0x1c4401a8a1b0f56)) (q (w 0x2d40e9892d0116 0x25f400e81e1095a 0x20143fd86a30f76 0x287a022c0470642) (w 0x1a411783b502f2 0x1140cf81450336 0x1fec40286a30e4a 0x1ecc35486d11022)))) (q (q (q (w 0x286c3d589e10b6e 0x24b40458711006a 0x78425680b503a6 0xc843dd897d003a) (w 0x2dcc0f94045808e 0x5b401a86d1008a 0x512022c13d020e 0x28e2024c04d00ca)) (q (w 0xe1c1c58025051e 0x27c0c285f90692 0x1aa44b6822f014e 0x9603480390f66) (w 0x19650f8a870ac1 0x110c06880cf004a 0x1fec40281450286 0x1aa436380031022))) (q (q (w 0x4f4083816d0f66 0x27842db8049008a 0x22c3888a1b0f56 0x12b405a81d3125a) (w 0x1b444be801d03c2 0x11c19087bb006a 0x4bc1d68560804b 0xa9c15586b30d96)) (q (w 0x1c4409f80670146 0x1fec256892d0116 0x1b4402483211022 0x14b440540678002) (w 0xe2c1c3847900d3 0x17441a484130bf2 0x1b2c09783ad0752 0x8bc11686b3030a)))))) (q (q (q (q (q (w 0x2014496808b0e22 0x19454288110ff6 0x19c0a380d1019e 0x1240228001004a) (w 0x11c19087bb02da 0x1aa436881070006 0x1eac4f085b70f66 0x22c38880351436)) (q (w 0x12b405a81d3125a 0x4f44be801d03c2 0x126c03485d08003 0x5a43fa85351572) (w 0xe496808b0e22 0x133c0b087ad0fe9 0x1c4400187bb0002 0x11c190892d0116))) (q (q (w 0x207424e83348003 0x1eec3fa892b0956 0xc140af81610136 0x75c496808b0e22) (w 0x11c190897d003a 0x133c13b80008007 0x9dc50d40018006 0xc26780010f6a)) (q (w 0xd4496808b0e22 0x25f400e81e1095a 0x58402a84ce8003 0x43a8896d1436) (w 0x25f400e81e1095a 0x24b40458711006a 0x14a4521880a8007 0x133c09a84eb085a)))) (q (q (q (w 0x1fd427784fd0176 0x286c1d184ed0006 0x25744f0896d0b6e 0x1c44000874f0ea2) (w 0x2d401a892d0116 0x740f084ad03a6 0x6023832112fa 0x133c3a884fd1275)) (q (w 0x59c0ae80cd0fea 0x11c19080010f9e 0xd400e81e1095a 0x24b44be808b0e22) (w 0x8ac35983248003 0x10542fc85fd0376 0x2dec05e841c8007 0x76120824d048e))) (q (q (w 0xbf4401800304e9 0x25b450d82f905f6 0xa2c3aa87510d52 0x173440887fb0002) (w 0x76409801c8007 0x965ed823716f5 0xa7c150825d033a 0x1614025880a806b)) (q (w 0x270c11285fb01ee 0x1aa401a80f30de6 0x26dc17c8a1b0f66 0x14d44ea84671006) (w 0x1eec29b84071012 0x42e680030f5a 0x25bc2aa400382f6 0x236402b89df07fa))))) (q (q (q (q (w 0x171414e82ef05ea 0x1160f283c30b92 0x2c3c05e820305b1 0xa642178769136e) (w 0x172440e804504ce 0x7941e184990b8a 0x3cc07b86f31016 0x275424888130cea)) (q (w 0x1722022c17b0002 0x15dc0ed824b0786 0x299405e81ab035e 0x1264025881d038a) (w 0x204c33a852d1016 0xa84000825d04ce 0x44ea8045053e 0x6ac589404582f6))) (q (q (w 0x10ba023c9b717ca 0x99c05e8ac5034a 0x17c38e85c08093 0x11c5928ae90406) (w 0x99c40986750092 0x5ec023c1e50002 0x1263e785f3102e 0x207423382250869)) (q (w 0x2f440a8a65164a 0x6a42a581af136e 0x204c33a80490de6 0x1f3c0bd89d50be6) (w 0x126000825d04ce 0x113c2378aa90a5d 0x207402ac66f0ca6 0x3dc379880b0932)))) (q (q (q (w 0x97402482a101e6 0x2754248867504ce 0x2024203817b0002 0x17cc0018817008a) (w 0xbd2024c80f0f9e 0x3cc37981e5152a 0x114024829f02ca 0x17cc0bd800113aa)) (q (w 0x203c3e78003102e 0x10dc312881a808b 0x1b0c0764049885a 0x13409380210d36) (w 0x17dc3af847509a6 0x14d43a7894b12ba 0x4ec0f282ee8043 0xee44ea8ae505ee))) (q (q (w 0x10dc024881b0c5a 0xa2c2668021085a 0x202c09e87fb100a 0x43e7817b02ca) (w 0x203429a875112da 0x1bcc0f282f50272 0x44ea829f01e6 0x1f3c001881702f6)) (q (w 0xa840d78a648043 0x2cfc25f404d81e6 0x14ac1e28aa900aa 0x2d2c3af880d085a) (w 0xa8406d80f71016 0x1bcc00881e5008e 0xcf44ae881d009a 0x99440d85350e9e))))))) (q (q (q (q (q (q (w 0x114010826704ba 0x19d42f98003102e 0x1fec40288130002 0x1f3c0bd880f1022) (w 0x12ec4c986408007 0x6ac404805b0b0a 0x270c10f86090cde 0x206c5f089fd043a)) (q (w 0x77c0bd826704ba 0x4316808b136e 0x4e440640218cea 0x36c3af82f50092) (w 0x840b2829f1016 0x1d3c2e5862d11e2 0x429a81f10772 0x77c40182f902f6))) (q (q (w 0x270a010c08b136e 0x15cc1b3880917da 0x18b434187ab11e2 0x205440e85850cde) (w 0x6640d584990096 0x5ec0b2829d1016 0x124404589b71006 0x2f6c0b840458002)) (q (w 0x84022825d17c2 0x203c09e8001001a 0x22c4db880305f2 0x275449086f28043) (w 0x22c4db80210093 0x5ec00080031032 0x25b425040038f9e 0x2ae424c8751103a)))) (q (q (q (w 0x1da407b88091016 0x34002817b0542 0x205a025c0010922 0x27f456f8587077a) (w 0x206c532830d103a 0xa7c133825d017a 0x6740d5881516ba 0x19d440c804b0332)) (q (w 0x77c099817b1026 0xc34179404b8002 0x8740ce804d817a 0x12c022825d17c2) (w 0x40ef81331026 0x1160ef813314fa 0x12e50d876d143d 0x203a02ac245043d))) (q (q (w 0xc3f387cf008a 0xc3f387cf14be 0x16c4d8842e808b 0x205c4c98a3f09ca) (w 0x8c4370853b0b96 0x433a87bb082a 0x26dc0ef8803101e 0x13417a40659032)) (q (w 0xc2412e82ec809b 0x2160ce804c80cf 0x204c0328be1043a 0x4cc4db81df00ce) (w 0x1140ae815b0002 0x11600187e70f9e 0x1f3c0bd80490001 0xc3f38a5f008a))))) (q (q (q (q (w 0xe8c2e240038f9e 0x48c09a880d14da 0x17f440b85cb05e6 0x1d544a586a9143e) (w 0x8ac20a85370e9e 0xc1404588190ffe 0x93405e4045936e 0x57c3dd4065848e)) (q (w 0x21e4db8045808a 0x1d2c4ae836508f1 0x7c421886350e9e 0x126c3af83b90a6a) (w 0x11c42ce880b102a 0xa840e880db01f6 0x2f40db81a3007a 0x19419a82f70606))) (q (q (w 0x1fec40288130cea 0x99c40d808b1032 0xc40787e70002 0x41c407808702da) (w 0x2f2a01ec9b70006 0x99c01e82a5058a 0xc40780010cea 0x68c14e403d936e)) (q (w 0xc0418180090582 0x1bcc409800105de 0xf64db86f3007a 0x1712043c30515b9) (w 0x205c2e582f300be 0x1d543548a1f0bfa 0x1943dd87ad082a 0x22c40c88130002)))) (q (q (q (w 0x41c0b6409b844a 0x26dc04d82ee813f 0x26dc198880f007a 0x27e04f80028137) (w 0xa410685470711 0x163c1eb82670c46 0x47c47886a91036 0x1d3c3aa833d0c5a)) (q (w 0x425585350772 0x1ffc40887fb100a 0xc045bd81b705ee 0x20642e688170606) (w 0x10ea014c9b70116 0x10bc07f85c7077e 0x7142ce8aed0542 0x44002866f0cda))) (q (q (w 0x1ad403581468147 0x1d2c38b86d3019e 0x1a0c25484a30f6e 0x2074051862d0772) (w 0x174c2ea88170052 0x201440985cb0b9a 0x22c40c88110ff6 0x2dec16081b70086)) (q (w 0xbdc00083030602 0x202a021c107136e 0x1ed424d89430896 0x274021868503e2) (w 0x22c40c82f7013e 0x203c3f3803d136e 0x249440d403d8006 0x20742558535067a)))))) (q (q (q (q (q (w 0x43f3803d15ee 0x203c40887fb100a 0x26dc04588190006 0x26dc40780450136) (w 0x10e05f82f4807b 0x2dec1608045853e 0x99455583010606 0xf64db8001007a)) (q (w 0x18b440e862514c9 0x126c0f883b90052 0x3e406181a51016 0x2dec160829f053a) (w 0xc1418083030fce 0x22c409867505ee 0xa60008265136e 0x20745e584ab0b45))) (q (q (w 0x19d414f82a5058a 0xbc406380bf0002 0x41328003101e 0x26dc001880f0052) (w 0x12ac5478a7e8053 0x151c20f881a80d7 0x27844b685b514fe 0x433a874f0ea2)) (q (w 0x2ca04dc5cd103a 0xc1404f8a1b162a 0x164029833505ee 0x2dec0f381bf0386) (w 0x414e841d1312 0xf44db808b1032 0xdd2029c817101e 0x1eec0e58bad0922)))) (q (q (q (w 0x7e400e881d017a 0xb9440d833500d6 0x1734409800104ce 0x14c0458819102e) (w 0xc01e89b70ffe 0x2aec2c04053901e 0x196c40a8585035e 0xc414f406b9212)) (q (w 0xa7a04ec26715da 0x27e01881a3017a 0x205440686490b4d 0x1eec2c08437082a) (w 0x9340e5849b0ebe 0xcc07d83351016 0xa8417280bd01b6 0x27440d809f053a))) (q (q (w 0x14c0f281db0de6 0xf401488130002 0x26dc04588190006 0x26c40b4029901e) (w 0x2dec25581db0a6a 0xaec16282c1103a 0x206401e81d30052 0x203c00089b70116)) (q (w 0x6a437940038006 0xac02d86f28053 0x1ff42178b611362 0x2f944c985c30746) (w 0xafc14e403d83c2 0x14e4098b7b017a 0xe8c2c189930aad 0x1cc1f883ef06be))))) (q (q (q (q (w 0x75c10e82230406 0x22c54388188137 0x9942ce80248147 0x6ac14e866d04ba) (w 0x14c11b80f0804b 0x102c3dd80250592 0xafc5f040258356 0x20642ca860d0cda)) (q (w 0xffc05189b7004a 0x160401787b8804b 0x6ac4dc81d71362 0x137c48d809a814b) (w 0x8dc3dd8225004a 0x6ac10e8201124a 0x2fc176402583ae 0x26e4b882650102))) (q (q (w 0x2942c280251012 0x8745f082011032 0x2dec0eb81ab1362 0x26a053c2c9057e) (w 0x75c10e82230402 0x1e242a789808137 0x102c5c58a1f101a 0x2034129880a8153)) (q (w 0x18b433384dd091e 0x207c34a869108a2 0xa940bd82e30152 0x205c015802f0542) (w 0x200c02b85c3012e 0x1eec20589251036 0xbcc054c0731012 0x26c0c581910446)))) (q (q (q (w 0x26245bd40b383ae 0x57c12a40b5883a 0x23dc236811901aa 0x2dec1808289066a) (w 0x12cc07f40b98116 0xbb437080bf101e 0x8940fc87bb0236 0x64418182d903ba)) (q (w 0x124440c829f0172 0x6bc33681c50e5e 0x203a05cc08b0d42 0x1eec066c6e10a82) (w 0x2f416c8225048e 0x206440981c50172 0x19b439784910116 0x13a425a880c8173))) (q (q (w 0x12142e285471016 0x33e24880db0b86 0x33c40b85cd0199 0xbcc10182250922) (w 0x26da066c1f90402 0x206a067c08b17c2 0x26c40440cd819a 0x3343dd4025804a)) (q (w 0x16ac01289b700ca 0x1a4440f80cf1032 0x72c02982010406 0x97412c8aed1026) (w 0x19bc1cd85850542 0xc0c1628335053a 0x10bc05940cd936e 0x8041018237124a)))))))) (q (q (q (q (q (q (q (w 0x9440a81d7044a 0x15c37940d18e5e 0xe6c068821c81ab 0x3340eb80250b56) (w 0x960c588190b0a 0x197430884550371 0x1e3c3be87ab0cb6 0x16d43b889e111a2)) (q (w 0x1fec40289bf0b0e 0x206c40b85cd1022 0x61c132829c819b 0x15f44dc8b6f039a) (w 0x127c1af896081a3 0xb240e6881d135e 0x27c431684b916f6 0x2fc40586250c56))) (q (q (w 0x2f7437980f90186 0x24b41338a3d01b6 0x26dc0ef81d703c2 0x30e0bd87cf054a) (w 0x36c405849f1059 0x14c04080f9103a 0x3442c286f306be 0xa942be8b6f0b06)) (q (w 0x27c2068c17b0f9e 0xa8c5ee86f3017e 0x77c4098b7b017a 0x3864db892d03ae) (w 0x172c2c386091031 0x282c3cc85b50cc2 0x3b640e873912ba 0x2a6c078c5a71019)))) (q (q (q (w 0x127c07684791696 0x20407c80db1016 0x1f3c152881703a6 0x20544df881b02f6) (w 0x77c110855701a2 0x26dc0f0892d03ae 0x3840e6881d0186 0x2b8c5d08a488213)) (q (w 0x20244db892d1536 0x102421988fe8217 0x1494294880f101a 0x27f2086c8110ff6) (w 0x197c2e5862d0d22 0x279c50587990b6a 0xe3408686170f22 0x25c404688090f76))) (q (q (w 0x88412c82e500e6 0x1bcc00c81a90e3e 0x78440b81df03a6 0x5ec3e782a5136e) (w 0x2032086c92d103a 0x2062087c3ad0a52 0x19844fe858702d6 0x20740bd82a50cbe)) (q (w 0x43c2204111850a 0x4443cc89e10b72 0x994084819d16f6 0x205c0eb81d3021a) (w 0x43e49689b703c2 0x24b408789391029 0x26dc0f0860f0aae 0x6ac4788388821f))))) (q (q (q (q (w 0x198407087990332 0x26dc4968585039a 0x188a08cc81d054a 0x6ac5bd84b9050a) (w 0x24b413380c3033a 0x30e4db81d703c2 0x2dec15f8119021d 0x20544df81d7033a)) (q (w 0x26dc0f0892d0356 0x12ac5ea410f8c1e 0xafc40e810f023f 0x26dc0eb819d16f6) (w 0x43e496817b0f9e 0x2074084811f0219 0x20544df817b0f9e 0x43c2ab822101a2))) (q (q (w 0x78449681d703be 0x14a086c60f136e 0x43c086811f8592 0x4364db81d7125a) (w 0x2f6c076810b0f75 0x127c0c681cd12e2 0x47c40e80e10212 0x1cc0688815137e)) (q (w 0x75c0e9892d0442 0x1f3c152881703be 0x784307855702f6 0x346086880b136e) (w 0x161c2e586271031 0x23c44f085710b6a 0x127c08c81110f32 0x205415f89bf103a)))) (q (q (q (w 0x6740d5829316f6 0x24b440980d10332 0x78440b81d703a6 0x183c0bd87cf136e) (w 0x26da068c10d1016 0x2cf2070c2c1172e 0x13b429f880f0956 0x26fc24b862d0d26)) (q (w 0x272c40a85870e16 0x5ec3e782a50aae 0xb1440e808b1032 0xa4c12c89251036) (w 0xaec5bd830305de 0x203421e869681db 0x1f9c036813500a2 0x1c5c35a86a505f6))) (q (q (w 0xf4c2b983851182 0x8ac106820b041e 0x89c2fd85f908ae 0x25b435486150cfe) (w 0x1e843d188f113ce 0x197400c87990f36 0x207c4fe86f30e12 0x172c2f083a300be)) (q (w 0x161c21785c30b92 0x20443fd88050ad6 0x48c40d81e9103a 0x12ac5ea880a8033) (w 0x1ffa028c7cf093e 0x170c40a8be50032 0x279c30985471396 0x27f4028865f0f32)))))) (q (q (q (q (q (w 0x96414980ed0e42 0xa9417782f31556 0x2074045881902f6 0xc0c492881b058a) (w 0x1dca00cc2bb16f6 0x139c40684f30752 0x1c5c1788547085a 0x1a941338a770c4a)) (q (w 0x27f431b86391036 0x1fec4028937103e 0x74c0f4881d1022 0x163c31681db102e) (w 0xa9432f866109f6 0x14404588190f9e 0x5ec162881d0606 0x203427a87e680db))) (q (q (w 0xbc437981370262 0x20544e58293035e 0x107c40d89bf14fe 0x207c2e685b50a8e) (w 0x74c40e808b1032 0xc0c0ed881703b2 0x25b43cc89e1058a 0x2dec00c806d0f36)) (q (w 0x14d440740ed8576 0x175c276853f0213 0x1b43d1894301da 0x5ec00c81ff00a2) (w 0xaec5bd82c5103a 0x76c49287208033 0x27f4066406d8606 0x1a0412c8ab481db)))) (q (q (q (w 0x27843c787ab0c26 0x42e2a485b50ee2 0x2032086c4f50e0d 0x15c08686f3026e) (w 0x1f9c17b82f50246 0x4dc17a410d861a 0x23c3dd8759101a 0x200c086880912e2)) (q (w 0xc343f389b703ae 0xe8c3fe842e821b 0x6ac10288d90b86 0x43e0eb8201043a) (w 0x31c213848f0a5d 0x1bcc04b837f026e 0x19a417a805707ee 0x20643048a930df6))) (q (q (w 0xa5c0878817021a 0x87401681ab0526 0x75c1008205141a 0xa941418b7b05c6) (w 0x200c18d89b702f6 0x1994053410d8032 0x2cc40c40a5814a 0x33c10182370526)) (q (w 0x10bc5c382ef044a 0xb8c49280a5102a 0x26dc0bd819103ae 0x2032053c10d0032) (w 0x25741958b4b0a9e 0x197c3d287990e1a 0x1bcc38f880b093e 0x84c15180db017e))))) (q (q (q (q (w 0x206c06889fd044a 0x1f3c15284b9083e 0x207433a880302f6 0x2ce4db81e103be) (w 0x43e3cc842d1565 0x16142ab86610c4a 0x202c4d78583093e 0x2fc379871f0066)) (q (w 0x2cc0d582a301b6 0xbbc17881df03c2 0x26dc0bd87cf054a 0x127c5a540b3903a) (w 0xafc14280b28233 0x43405380bd16f6 0x206a053c0191026 0x84c059c0c301a2))) (q (q (w 0x644db82ef0546 0x8dc05488188187 0x88c11280cf0406 0xbcc04d825d170e) (w 0x26dc40980bd03ae 0x2a61878b7a8137 0x10bc04d40d18506 0x2f417180a5102a)) (q (w 0x204c133825d0526 0x34400c89b702f6 0x1a4204dc0a7103e 0x140a052c16b0c06) (w 0x14d41e9814108b2 0xcac0898b4b08ee 0x1b244ae894314d6 0x1e943cc87a30e1a)))) (q (q (q (w 0x16a4487811106ca 0x155c2c18815137e 0xa9440888051036 0x203c40c881d093e) (w 0x3445bd82850a22 0x4360bd87cf103e 0x12e42168941135d 0x2940868a9d0c4a)) (q (w 0x202c110849f044a 0x1c7c0158033103a 0x2dec379811f050a 0x78405f80db052e) (w 0xbc406181d703be 0x207c068809b05de 0x6440189b7014e 0x660bd87cf054a))) (q (q (w 0x71c0e080b30439 0x6600c82c1136e 0x1fd40478bb10f75 0x11742e885270442) (w 0x1c440bd87cf054a 0x24b4199897d004e 0x1a4204dc81d0032 0xb7c1a882850f16)) (q (w 0x1742052c1cd0b5e 0xfec03989ad02f2 0x20542c0822106be 0x200407283330136) (w 0x202c3e7881d093e 0x7840eb849d014a 0x9c1978001103e 0x5ec00c892d12fa))))))) (q (q (q (q (q (q (w 0x7045e782de814b 0x75c0f0849d014a 0xcbc4be802702f6 0x64000881f125a) (w 0x2a2c04d83a6814b 0x2e4c5c381c105aa 0xcbc199897d014a 0x4ea04dc019125a)) (q (w 0x8744be40a58a2a 0x1fd2053c92d0666 0x2ce27683630a4a 0x1dc446880510cbd) (w 0x174405d83ad0b6e 0x175c2e585290a5a 0x5ec3e782a50166 0x163431688170136))) (q (q (w 0x9c1978001103e 0x26e00c892d12fa 0x16345298b450ca1 0x74c04d881c8167) (w 0x25f40bd82e103c2 0x1054483409b8032 0x26c05340c38956 0xa14059409b8032)) (q (w 0x3461678b86814f 0xccc4be809b05aa 0x26e00c892d065e 0xcbc19980d112f9) (w 0x26c0e08019125a 0xb845df82de81a3 0x207c04d81c101a2 0x25f40008027065e)))) (q (q (q (w 0x660bd8019125a 0x125c3cc82911731 0x20042c389bf0cba 0x191c40d862d0e22) (w 0x2df401383070b1a 0x207c5fc823b062a 0x24b44be80190002 0x26c4e588148137)) (q (w 0x207440082ad0137 0x163432385570426 0xc545be8027060e 0x440f8bf90476) (w 0x25f40f0892d0032 0x84c04d881c81a3 0xc1c2c686470aae 0x78411d831516fa))) (q (q (w 0x64000881f17f2 0x26e496897d004e 0x155c086c2131395 0x2df4183858d0c8e) (w 0x2fe40f0823b062a 0x9c00c8001103e 0x184a088c92d12fa 0x161c4df85ff13d6)) (q (w 0x26c1468111074e 0x1f3c0b387f5082a 0x18b4323881b01a2 0x1c4440081e10b1a) (w 0x2df41128307004e 0x9043dd823b062a 0x64000881f17f2 0x26e40e897d125a))))) (q (q (q (q (w 0xda2068c4e30b21 0x250c2fe87ad03c6 0x1c443c887930d52 0x894496897d004e) (w 0xc1c5348aa48223 0x2fe411d831516fa 0x25f400c8001103e 0x196421f411f925a)) (q (w 0x184c08f87f50dc2 0x3442e485470222 0x172c27681491036 0x1a4c2c6825904c6) (w 0x29a417982ef0d22 0x9c388881d0136 0xc545be8225060e 0x2fe412087bb0476))) (q (q (w 0x24b400c8001103e 0x9b43fa409b92fa 0x172c27681e1023e 0x19345ff8b030b1a) (w 0x8ec5be87bb0136 0x2fe418a82250482 0x9c388881f060e 0x64496897d0002)) (q (w 0x2c00886f2804f 0x192c234866e8137 0x89412384028223 0x26dc05e881915ee) (w 0x204c4d88b0f0b2a 0x9c00c86730b0a 0xe041f58808823f 0x6cc2b7853709ae)))) (q (q (q (w 0x1e443c989151286 0x47c40a89bf0c26 0x249440d86730b0a 0x47e00c8259004e) (w 0x10dc1d684411015 0x47c24885f7129a 0x1a4431685c5102e 0xf941f0800500ae)) (q (w 0x1f9c068880d0276 0x204c537850706ba 0x26c09182ef1036 0xbcc49284ed1556) (w 0x47e00c80270222 0xbcc0a484dd0a39 0xd4429880190222 0x1940b6411f823e))) (q (q (w 0x26fc1d689d8824f 0xff42e28809102e 0xe4c3168689102a 0x19cc33783990b36) (w 0x164409d84c100ae 0x14144aa8515101a 0x204c276811f101e 0x9c492881b0032)) (q (w 0xbcc09182ef04b2 0x26da08fcaab0136 0x2f410182d905a6 0x4a634a82ef0b4a) (w 0x2fe4096ca45136d 0x204c2f580bd0396 0x4be04d80270032 0x2f410182d90259)))))) (q (q (q (q (q (w 0x19cc097835d0b4a 0x9c17980191026 0x192c555809b05de 0x4be08f86950d26) (w 0x13a410185c90bd9 0x200c4db82d317da 0x2aac04d82f30032 0x4f40938af6827b)) (q (w 0x131440586d5101a 0xbbc4098351096e 0x48c01389251036 0x47c34a869305e6) (w 0x49e3f385310922 0x101c27884f91429 0x16d429c8535009e 0x282c4a18a790b66))) (q (q (w 0x184c3c887930d52 0x177c40c8817137e 0x49c1ae83cf0bca 0x206c40888051026) (w 0x2aac04d82ef04b2 0x172c349864b0c5a 0x10bc40a811f0d2a 0x12443f38027124a)) (q (w 0x26a41fe404f825e 0x291c00280571012 0x148c40b880d0276 0xf742ef83e31016) (w 0x203c2c584b30982 0x204c0978491009e 0x9c492881b05e6 0x1a542e58aab0136)))) (q (q (q (w 0x11ea027c815023e 0x2a1421b880906ce 0xcc3c9880b07fa 0x184c06d802b01f6) (w 0xf8c04f89bf0542 0x204c1ee85eb0bbe 0x49e40d80270032 0x19ca097c02d124d)) (q (w 0xff209ec399072e 0x4a4339413f86e2 0x4cc379812706ba 0x13c2fa880d05e6) (w 0x96434a862d102a 0x26c409892505de 0x47c349864b1556 0x1852094c019004e))) (q (q (w 0x202c21b8ae30dc6 0x204c09484910876 0x1bcc093809b1036 0x203455582f30266) (w 0x18b440a804f0bea 0x96408f86950d26 0x4a6013892505de 0xe8c21b87f909b1)) (q (w 0x2024296813f1016 0xd74097813d0252 0x4cc40686f3024e 0x204c40a804f0bea) (w 0x9c492881b0032 0xbcc09182ef04b2 0x18b434a8aab0136 0x13e08f86930c96))))) (q (q (q (q (w 0xde41fe8a591685 0x4cc37981af025e 0x13541d184f10fce 0x18543c981b309b2) (w 0x203c405880d086e 0x204c293852d0a56 0x26c09180270032 0x1945d687ba824f)) (q (w 0x1ffc0458af71032 0xe4440789af136e 0x166c33984910b16 0x9c00c881306ba) (w 0xcc243837c8253 0x2c3c0d282a10afe 0x177c05e85570b3a 0x49c09483510bd6))) (q (q (w 0x18b432585cb009e 0x26c08f86930d2a 0xbcc555881b04b2 0x64409892505de) (w 0x1214398404f804e 0x2c3c4b8802b0b02 0xa8406089b10b3a 0x2dec56a819d053a)) (q (w 0x9c027830b061e 0x72c10e411f8032 0x2b540ce8673024f 0x13c185830f16f6) (w 0x49a094c019004e 0xc3c5bd8ad5033a 0x4f6013804f0616 0x2a6c40784b31015)))) (q (q (q (w 0x25144a183f11256 0x102c30987910f26 0x2244c987bb137e 0x206c013807300b6) (w 0x130c07f413f8922 0x24ac40781418966 0x1eec30987931286 0x86c3bc823d137e)) (q (w 0xe7440c86f3027e 0xa840608aed1036 0x2b540ce829d04b2 0x2054185830f16f6) (w 0x18b40948491023e 0x6409e866d0d16 0x88a08fc04f004e 0x4a600c8027025e))) (q (q (w 0x4a43b4811f1011 0x674150829d0182 0xc2c1878ad516f6 0x13e0138019009e) (w 0x2bb414e825d0141 0x28602780270032 0xc27e80870fcd 0x7a043c9b7101e)) (q (w 0x3fc14f8a8d04ce 0x19b404384b30986 0x13c40f80270032 0x974329411f8de6) (w 0x15c506412984ce 0x2dec492813d85ea 0x13c2358129003e 0x1bcc3368a69004e))))))))) (q (q (q (q (q (q (q (w 0x9c050811f033a 0x6a411140a18032 0x64404f829c823f 0x19b4235801f0252) (w 0x6440980a1013a 0x26da04fc04f004e 0x6a40d786a10116 0x4fe2a084c88143)) (q (w 0x12f440784fd0005 0xcd418287e7027e 0x22c0128b7b0396 0x3cc07d839b136e) (w 0x28414e825d0542 0xe01380190cc6 0x26c410d80cf1651 0x28414e825d0006))) (q (q (w 0x207c0138019025e 0x27c1cd8663009e 0x2865f0821c8007 0x4fe1cd81270b55) (w 0x9409f859d16f5 0x97404f86630142 0x4fe0138019053a 0xa8409f8141010d)) (q (w 0x13c40f80270032 0x205a09fc0030de6 0x2e414f85cd008e 0x206425984c301fe) (w 0x644db875d010e 0x198c027881f004e 0x27c09f80030de6 0x108c2f4860a808f)))) (q (q (q (w 0x203a05cc58b097a 0x1dac4a180b91772 0x270c4df88090ae2 0x2f43dd8be1007a) (w 0xa7c01a826704ba 0x26c01380191026 0x28bc17a40358922 0x19a05cc09b16f6)) (q (w 0x8414d40678266 0x2e403387e709fa 0xa64027881f101e 0x260c0d58815006a) (w 0x71402386630032 0x161400186f30332 0x50409f8027013e 0x260c0d58815006a))) (q (q (w 0x4fc0cc81c5008e 0x161433180030de6 0xe0138019013e 0x28bc17a82990141) (w 0x86013809b16f6 0xd600c80030c51 0x206c4df878d0ae1 0xa7c023c25904ce)) (q (w 0x284010803d0332 0x18b42c2803516f6 0x19cc2ca88150cde 0x8601380190006) (w 0x6401ac12f023d 0x4f4177409f804e 0x4f610084528173 0xd4c2d581ab17e2))))) (q (q (q (q (w 0x1bcc02780b90252 0x19cc0138021013e 0x205209fc0190006 0x6640d580b9008e) (w 0x4fc33880250b0a 0xc010809f0de6 0x211c0138019007a 0x19ba010c0030032)) (q (w 0x845bd8a690032 0x35c5e440218006 0xd5c17b85f11082 0x18b4329840b05e6) (w 0x1bcc33887bb00ae 0x8940e5823d1012 0x87403989710056 0xc027881f0446))) (q (q (w 0x9641508aed0316 0x28440c8019053a 0x840c68027033a 0xef4108810a8043) (w 0xbdc56288170b9a 0x2bb457b881b085e 0x2c3c0e281cb102a 0x13c40f80190316)) (q (w 0x18b404588190ffe 0x26dc1ba85850e5e 0x9600180270042 0x1bcc07f8167010d) (w 0x13c40f8033091a 0x1362023c021136e 0x6cc406880b086e 0x1e4c1d184e901f6)))) (q (q (q (w 0x1c7430985c50de6 0x11c2c185470aae 0xa843168a410246 0x80c12c8aed1036) (w 0xd4c2d58053164a 0x1cbc00c829d0252 0xc0138375009e 0x9401089b70116)) (q (w 0x1e427a840c808f 0x149c40687e71012 0x21c09c8133102e 0x6bc2bb86f30b86) (w 0x290449287bb14ca 0x2c9418182470406 0x204c02389d116f6 0x1ffc027881f0032))) (q (q (w 0x2064001802706ea 0x9401089b70116 0x29940d28b7a8007 0x204c04583030602) (w 0x112010c0270032 0x64001802584ca 0x255c5024003804e 0xc2c054404789ea)) (q (w 0x64022404f903e 0xbba022c02704ca 0x10dc023405384ca 0x4cc01489b6808f) (w 0x352014c027060a 0x2a843f240798056 0x1bcc56a881f010e 0x9c14e829f0062)))))) (q (q (q (q (q (w 0x1aba04fc0450032 0x10b44c984d50b96 0x2a631186250972 0x59438684a70f9d) (w 0x11c502880b0f6e 0x29a440180a91036 0x29145bd82250602 0xc40e84f50172)) (q (w 0x1f9c09182f70136 0x4e4406805f0052 0x11414f80310de6 0x27c0d5819d05ea) (w 0x13c00c8027053a 0x6414e809f033a 0x2243dd4029804e 0x13e11282310436))) (q (q (w 0x1f3a04fca090ef1 0xcac32082b501ee 0x1e243be870d11e2 0x88c04487bb09be) (w 0x1da4404804f013e 0x2b1c4018045000a 0x161c2178027033a 0x27e001881d102a)) (q (w 0x2a6379812f141d 0x641508045013e 0x2bd204fc027033a 0x102c4c983f10b96) (w 0x1eec02d855706be 0x20243798939135e 0xac11281cb047a 0x26c4545807312e2)))) (q (q (q (w 0x11400c82a1013e 0x28440c8027033a 0x204c18780bd033a 0x9c12e826705ee) (w 0x87204fc02905ce 0x26c40983171592 0x356013825d008a 0x172c2e685c5102d)) (q (w 0x2243dd840b1082 0x25c4404804f00b6 0x4bc379404f808a 0xc14027c803009e) (w 0xbdc00c818b01aa 0x206c04f89fd103e 0x28440c800304ce 0x114013802904ba))) (q (q (w 0x2f4181804e81ab 0x11400c881301aa 0x27c4fe881f05ee 0x206400182671036) (w 0x9c014825d0142 0x205c2e684c6809f 0x86c3bc8815044a 0x28440c804f1362)) (q (w 0x207c12e8259103a 0x99c40d809f13fa 0x13e00180270052 0x15c42c3855f1031) (w 0x26fc3098791122a 0x2f440a803d040a 0x13c0cc819d0356 0x64409809f13fa))))) (q (q (q (q (w 0x9640228003103a 0x9c01482671036 0xef45628816809f 0x69440a842f0b0e) (w 0x207c40e80270332 0x2064001881b13fa 0x292204fc9b70116 0x1eac50284fd09ea)) (q (w 0x13942a3861313ce 0x207c4db808b103a 0x1f9c001881b13fa 0x144550808681ab) (w 0x1614019865b0de6 0xc40e857d0b06 0x6401382a1008a 0x234430989bf102a))) (q (q (w 0x1a043d587b113ce 0x35440b85570b9a 0x27f440c80bd013e 0x22c1828303103e) (w 0x206c02789b715aa 0xa412c826705ce 0xbdc00180271026 0x13e2c383bc8053)) (q (w 0x20645bd81a5102a 0x9c04583030602 0x21e317819905ee 0xb4a027c62f009d) (w 0x26dc014809b17c2 0x9a04fc0450116 0x27c06ac029139e 0x20742c38819013f)))) (q (q (q (w 0xa417740d78006 0x29fc22d81b88217 0x80c529413f8b9a 0x207c5fc81418166) (w 0x1e643d58909027e 0x125c3c889e70d52 0x201440b89bf0c26 0x207400c88110ff6)) (q (w 0xa4492881b0006 0x42c12c80d5004e 0x4fe06b809f1032 0x202c15080f700a1) (w 0x1e04468890909ee 0x2f42e581bf0bf6 0x1c841128ac914a6 0x207400c881317f2))) (q (q (w 0x2494022809b0006 0x42c06a80270052 0x4fc06b809f1032 0x80c2e140d59006) (w 0x10bc00c8335158a 0x9c01489250ad6 0x354401813f013e 0x4fe00c833481ab)) (q (w 0x17c05441438052 0x204c01e85c9017a 0xbcc02280270032 0x5d201ec9b70052) (w 0x248c2e780230d62 0xacc48a84c70ae2 0x125c3c88329055e 0xf440b89bf0c26))))))) (q (q (q (q (q (q (w 0x96406a83270636 0x35c04f88190216 0x20443fd856b085e 0x206c001881d0516) (w 0x8e0138029124a 0x644d8807916c1 0x160a03cc045004e 0x640d782a10066)) (q (w 0x27e0138023102a 0x2a62e585cd1719 0x202206ac143136d 0xeb42c2880b1656) (w 0x135426b85fb086e 0x1eac3d9894b0d52 0x50440f84f514fe 0x203405480d5044a))) (q (q (w 0x1bcc09981390fce 0x9740918079013e 0xc40e82ef05e6 0x8c40a881b008a) (w 0xa44928557102e 0xa7206bc5f3004e 0x26dc0d580a104ba 0x28601380190116)) (q (w 0x172404f805f0de5 0x206406b82f3008a 0x8c40a80290142 0x3cc028806a813f) (w 0x203a035c0270032 0x102c20a88090a4e 0x1943dd85fd01af 0x3540138813044a)))) (q (q (q (w 0x1e44db871d0b96 0x184c3c886a905e6 0x249440d809f0a8e 0x20641778259004e) (w 0xa401188150142 0x6bc03582a081ab 0x279c3cc80d50de6 0x96404f85470c26)) (q (w 0x2054050881905de 0xc40e80190046 0xa4492881b008a 0x2dfc4054023804e) (w 0x14fc246880d101e 0x10bc150858109ba 0x48c40e80190b92 0x1a4c0a480d109da))) (q (q (w 0x8c4fe82f30c5a 0x9c01489251036 0x2f40df81cb0006 0x204c5fc81410e42) (w 0x27f4177825d0032 0xc492881b0046 0x27e2f980270052 0x10bc01e81411489)) (q (w 0x17cc04f89b700f2 0x97417980450136 0x206c01189fd05de 0x9c0148003124a) (w 0x22c067812c8007 0xbcc12e80031032 0x11404d802905de 0x2fc3794003804e))))) (q (q (q (q (w 0xbac14e829f0062 0xc013801900ba 0xa61dc880e8047 0x4bc14e85970179) (w 0x27a4379403d8352 0x9c00c8813007a 0xc4db81df03ae 0x27a4013403d8046)) (q (w 0x124408440458046 0x1a5433984ed0a7a 0x16d42e585cd103e 0x1e443c98a0b1286) (w 0x1e600181d30032 0x6403c8af10c25 0x206400181e1102e 0xad40a086aa80f3))) (q (q (w 0x206403c881d0b0e 0x88412c825d019e 0x1bcc0d4812f053a 0x24e440a89bf008a) (w 0x6402487cf007a 0x206c0ef8803004e 0xc4db81e10aae 0x640d4829c807b)) (q (w 0xf417289b7004e 0x208c12d40458006 0x20245a586fc80f3 0x269c3b58367150a) (w 0x19bc2c284910ae2 0x277204fc0190cda 0x11c415a849f0d4e 0x207c3f3809f103a)))) (q (q (q (w 0x2dec18582870612 0x1f3c0cc819d01b6 0x64024829d053e 0x77c0eb8803004e) (w 0xf417282f71036 0xc4db81e1137e 0x27e07c829e8093 0x2054050c1ab0539)) (q (w 0x1bcc04f880b0092 0x6401e82e5008a 0xc4db81df004e 0x6ac0ea8400807b) (w 0xf41338aed053e 0x644db81df03c2 0x242201ec003004e 0x206402885871456))) (q (q (w 0xa2022c03d0116 0x2bb44b784910a82 0x2074014c0270032 0x2dec0d28815008a) (w 0x151c31687e7103e 0x7ec18283070602 0x3bc315862505ee 0x6640ea86f305e2)) (q (w 0x2bb404e8023053e 0xf400180270032 0xf41838020808b 0x126022802305e2) (w 0x3c2011c02305e1 0x26ec502836709ea 0x1e643cd88f112da 0x27c40584f71212)))))) (q (q (q (q (w 0x6940d188150de6 0x207c4fe8b7b033a 0xc1418383010fce 0x207401182f703f6) (w 0x9c00c81990092 0xf404588190006 0x6414e80451036 0x6bc4e54023804e)) (q (w 0x27f440e80cd102a 0x155c5fc8af7103e 0x204c05e8ae903f2 0x22c40c81d30032) (w 0xc17582e5007a 0x99437982671036 0x293a022c0270046 0xf400c88131592))) (q (q (w 0x1140d1809b04ba 0x9c01182650de6 0xb9409f803c8093 0x46204dc0030046) (w 0x1ac406879912ba 0x1f3c40d89fd0a56 0x1f4404865704ce 0x3ec405854b00a2)) (q (w 0x22c40c80490ffe 0x204c01e80650f76 0x72c0198581102a 0x6415080db0136) (w 0x99437980450346 0x2f5a035c0270046 0x149c529880f0b96 0x14403e880900d6)))) (q (q (q (w 0x99c04588190cae 0x1243ff82e504ba 0x1943dd82250006 0x152c3e78813007a) (w 0x205407d880b01b6 0x6415080330b02 0x8c13286f30346 0x11404d81cb004e)) (q (w 0x20344ae8b4a80a3 0x2024495852b0e9e 0x12442a0807d101e 0x2054028881d06ea) (w 0x3ec019880b0b02 0x206400c82a101b6 0x68c133881b0116 0x1243ff82650de6))) (q (q (w 0x1943dd80450396 0x204c011803d0136 0x35c40c4023804e 0x322022c03d0116) (w 0x9c1fe8381003a 0x7940088005007a 0x8c02c806103b2 0x1143dd83ff0006)) (w 0x93 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491069),(1,1392670),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,1515550),(13,9298240000218438680622),(14,8633945521841346060318),(15,1135041812513890484),(16,76171514204247570743877662),(17,1130526),(18,101167352070291),(19,1490974),(20,616567588153903940707335520285),(26,828762948495556743),(30,1572894),(33,97867944616083),(34,5436063761),(35,309521584070549423609386082330),(36,126457729392670),(37,37783101309053563100954672),(38,8412539549813128274074),(39,309521584070648513799190446118),(41,103366375325843),(42,1085463728873414798),(50,8412584592956965920913),(51,824258249020907659),(52,13892239390),(54,9335169523210190774445),(55,846778447053537447),(56,1067447680156934282),(58,9298172429181061095470),(59,12322816898391328563207),(60,5111781311226231937892171847663784),(63,98417968562207),(64,100616455241875),(65,12987588805061455388760),(66,68915524014588245140807834),(67,477901983070909114440150245406),(69,1974465),(76,113261375783055),(78,133603012305031),(79,968375087236792467),(80,1040432681274720431),(81,106108308545566),(82,76472860120873839417770122),(83,5132063722038993922395282962063532),(84,614091406434421783192476147742),(86,34155069318466083049578510),(89,626472622208523650349258932396),(90,579414275845580450235606695966),(92,801736952550604939),(93,14631223386),(94,1026921332368310440),(97,36574286196927721115951121),(98,138554573152451),(104,8154375214669480820891),(105,8412584596255299461288),(108,534854176828931903333271257224),(112,101717107884201),(113,276898478962457506218146157910980581873304172648218649),(115,1121530462130856117),(116,124806650757288),(118,343045836833097821368627915873064537374750),(128,98967724851368),(129,1026919683100868776),(130,1085482423054205080),(134,614090803558139166988571074728),(135,1697973063901700118),(136,1139547609755197624),(143,824254950485901447),(144,1135043461781430389),(147,1049434931854647462),(148,1135041810500346035),(151,101167351849095),(158,851276548451647627),(160,626472622208523650349258932401),(178,968375087236792473),(188,12214476879),(189,1515673),(190,873790146729820294),(191,873792345753075846),(192,873796743799586950),(193,124804368777350),(195,873791246241448070),(196,873793445264703622),(203,107214464712872),(205,3166841946425577600608726120151796729356886022),(211,62871780364736984255660168),(216,8523413684433464967302),(218,1035927981128999046),(234,116009685147786),(243,1053937981860438154),(260,16308920494),(292,76171477310752275358351477),(293,95667310641286),(296,1049444828667314345),(301,9298244509318241452204),(303,828762948898177171),(312,103365502689419),(313,564559297457987292910505246854),(333,977364692157743238),(340,215426352766793142379607146513),(344,74962256293718160435437736),(347,106115221545133),(348,2028399433919380983149711151349784),(358,1026919682765324456),(360,1094492919233298567),(361,873801693615481002),(363,1121523865061171353),(364,1121502422369697965),(366,1116998273120780440),(372,981870491076845706),(394,1139516820946280621),(399,12886393006),(413,2028466291749516060052333485178886),(414,480499473734255572127530993747382554083357),(419,134156727582867),(432,1089974476131958952),(438,125903880405126),(439,9150593984535890436142),(441,9150404799260976144438),(442,1121523865061171383),(443,1031447472318914647),(447,1035941177416278150),(449,1035945575865442438),(458,1117015867252736089),(463,129758144512175),(467,15436529766),(472,13872496542763753201720),(476,4612208489316382900253),(477,1670904189016703036),(483,981897982156300426),(484,869298094524981417),(485,1135041812513841332),(492,8265082710607321956496),(495,103365838323851),(506,101167352135815),(508,1630397080600928354),(514,27808651514382943346966542),(520,1544796801105330193),(523,8633923001094229033131),(524,68915893012527261544734887),(525,7121271975400650956969),(526,8633945521841614766254),(527,9298276039463032791223),(530,130304745816237),(535,16242229475),(540,3579064711052628901902),(541,9187505488733838868674),(546,623996742166819328860989325481),(550,981902380739747986),(553,96768768655499),(560,1139543211641372845),(562,7121289990348647784615),(576,119861331779735),(585,1121523315976634537),(586,1085473625686335657),(587,36574286205938771480215602),(594,7121271975400785174695),(598,15704965226),(599,1085496717980573866),(600,8412692696941886718105),(602,34760233285634986286137366),(604,15705358563),(615,12215091228),(621,129207784546474),(635,783692861589348382),(640,1121502422705234089),(644,1139531664621740211),(646,12765628834750780792858),(651,37783396497493886536753177),(655,1135030266232520860),(656,37783212016548400826384464),(665,72846193301957052991029393),(677,100616656593031),(678,869296444452053116),(683,16242262243),(685,136355885244595),(694,37783396497493886268317721),(710,9335151511563211866284),(712,981896331814846620),(715,128104850071694),(724,1117024664621465768),(726,9039899958162292932664),(727,1117024664621220008),(744,13825917006),(747,139104060408001),(748,16644489336),(753,1121523315976249510),(755,1058452577677869231),(758,1080994218401956012),(759,76171219020335037466517712),(760,1135039063399170220),(762,139102919147677),(763,3579078226249758515226),(770,58639691477384140665700490),(792,13872496542212319518776),(798,1139544311555875029),(804,31133418919791602235465750),(808,1117027414004367540),(810,1135043461982617780),(835,8560298174177856389209),(848,9187577558973266985127),(852,3481969),(854,3547423),(861,76473561182700541968744619),(862,3481873),(868,3547417),(871,3416349),(874,34760196392146838866862106),(879,792729753027223687),(880,4169450602750334599185),(882,129205234163866),(883,70730536080009972552138919),(884,113811198886027),(888,8929034874177625145458),(890,1089951383434608754),(891,7158183473546855112838),(892,1085463729074946190),(896,8486321995566612815926),(897,1080944184179867760),(898,702641815480746012),(903,1116972981198831736),(904,16107618416),(905,1053922586415644778),(906,134706416558269),(908,136355885326525),(911,968374537145409671),(912,1139547061408850093),(913,9298276039463033012434),(915,1562793056464879630),(923,824256049930616982),(925,70126220951341723301773506),(927,74962256293719262832951494),(928,1013422079767593006),(934,1044962122311000233),(945,3579082724901046706193),(955,1085489020191482032),(956,129204361674894),(961,4169450606599229603919),(962,981878737481195666),(967,3449203),(970,869298094457921712),(971,8043627190735321923730),(979,564558995521729838427049132200),(980,1544778107864006670),(982,1585329197751697425),(983,626472622171585122908373622984),(990,133605831188693),(994,133605831123122),(996,8265069165717538734161),(1000,684627416971264024),(1008,9150621011629736509529),(1009,9150666047626010296409),(1016,76171219020334487710736585),(1017,1135030266030686301),(1018,15033876576),(1043,819735405792378934),(1045,864771402066083904),(1047,927821796849270862),(1048,963869287847886934),(1049,981864992377716826),(1050,1008886590141939808),(1052,16980418780),(1053,864790096045736000),(1057,1135006073687965820),(1074,3579078221851175133210),(1110,133605830877301),(1111,810743601982406702),(1114,34759975017706604842237978),(1121,8671001163217602461900),(1128,3449209),(1131,1058471821681836238),(1132,129206173802669),(1139,1139547611231781084),(1142,139104060186717),(1143,7121276478999942758446),(1144,3383655),(1145,69518842983037269615321177),(1146,783720353071489158),(1147,103366039625875),(1148,3088753),(1149,16175112368),(1152,34760196396652087829258262),(1153,4464634536726975152184),(1155,4464634536726706651192),(1156,13872496542763753201752),(1158,133602609111123),(1160,7932924206094562181166),(1163,824256599686439062),(1164,134702322565274),(1166,4464634540575601393744),(1167,5030639290387257416679358402330774),(1168,828762948495417479),(1170,133603280740522),(1173,1585329197751664657),(1174,1573046),(1175,1094481374092542086),(1177,279807093713012229090033926223),(1178,475412499994156862713822183438),(1179,139104596893867),(1180,1044962122311065775),(1185,3514721),(1186,3481935),(1189,3383643),(1190,3579078226249221644314),(1191,86322065752154),(1192,3121499),(1193,1134987379708313724),(1197,255042247670909128711262617617),(1198,3383639),(1202,8486321992267675230262),(1203,9150593984536427307062),(1204,2892119),(1206,3416445),(1209,9298028306845622304814),(1210,1562792506373488654),(1211,16980418748),(1212,133603280724138),(1214,1491118),(1215,103365838422155),(1219,1139547611231617208),(1220,106115221569709),(1221,139101174382746),(1222,12617924747),(1223,8264911540831501680686),(1224,129204428857510),(1225,129758144315567),(1227,1139547611231699122),(1230,4169401058206027431950),(1231,15100919965),(1232,3416411),(1233,8670987648019868237962),(1234,38883610500585922467613792598432595982),(1235,31435871735624143372337174),(1239,1044962120432017583),(1240,1040432130981970062),(1241,7158129430351393734795),(1242,8929088872837496332352),(1243,1573038),(1244,15503745190),(1245,13208413754460270542886),(1247,1089999759597133854),(1248,16309330130),(1249,113811266068619),(1252,74962293209726508034556072),(1253,9150666051479267508390),(1254,869295345141883022),(1257,16711983288),(1258,101167351931027),(1259,132505715417264),(1264,3383659),(1265,3088747),(1266,34156139382775536759210026),(1267,3383667),(1272,12416622746),(1273,7084360468456138932288),(1274,1053940181017772170),(1275,2028448957264014187361744988487686),(1279,824256600088977543),(1282,14020088512500852293692),(1283,129207784136843),(1284,129207784038539),(1285,3481963),(1286,103915594293390),(1291,139104597278913),(1292,8560226104488653357120),(1293,14020088508102268911676),(1294,8707854100274663620672),(1295,13577366650333239574576),(1296,69519986937908557633470598),(1297,74962293209726508034818248),(1298,32342381650910976496230442),(1299,9150449853405299318936),(1300,7453349390372918083648),(1302,13872496542762007986201),(1303,72844938756707061037490322),(1304,9002983991055238496320),(1305,8412584591307564245127),(1306,1121515066820534441),(1309,1878051077896093722),(1310,133602945056918),(1312,106114483306650),(1314,7158129430352400441490),(1317,136905573990569),(1318,9297942706013082640430),(1320,133605831098551),(1321,9335169527061367193780),(1322,12765709898993713274909),(1323,11946795162),(1326,299615645461891783585207615510),(1330,5111783787408652626005323712725159),(1331,3579064714900986707990),(1332,16443154602),(1336,3579082731499056414746),(1338,3023201),(1339,134156727894199),(1341,34155954870290006558760982),(1344,136905506963637),(1345,1044962122311065769),(1352,134156727763127),(1355,6420115518126182506542),(1359,1040432681274646678),(1363,1697919189174255696),(1365,12617859219),(1372,1585329197751697487),(1375,13577312604388260962352),(1376,623996742240588306150480822446),(1377,8486331036855090659496),(1378,9298240006267967209642),(1379,139101174317210),(1380,564559297937638673671957897362),(1383,4624869764775942602002249773301894),(1384,601710194387062244390360170690),(1385,4169450606599229636687),(1386,16980091054),(1387,1089971176791556242),(1389,139104530219189),(1390,103365502804107),(1391,129205234016395),(1392,8412584591307564245134),(1395,129205234147482),(1396,129205569691802),(1398,133603012305062),(1399,1116991675178483832),(1403,1121502422705299632),(1404,8560329705972183711912),(1407,8523413693231168536710),(1408,139103993299117),(1411,1089974476131958954),(1412,100617461932186),(1414,1121523865061089449),(1416,123709353738286),(1419,12765628834200420999194),(1420,1044962122311344343),(1421,1094503914685259949),(1422,13355924648408021327914),(1423,133603280740506),(1424,136905506832565),(1426,106115221553325),(1432,8265136760399987286172),(1433,139101174382762),(1435,15237492543926395592746),(1440,1666466560019677234),(1443,1589832797848731696),(1444,4169432588351825117201),(1445,12618090910408166268950),(1446,8965991421514980868230),(1447,1139547609419415733),(1448,2974031),(1455,873796744135131270),(1456,1040432681274695830),(1457,7158124910807975280774),(1458,76473561110659443088392348),(1459,15369437304),(1460,1139540460714762419),(1464,1139547611231699154),(1466,1139547611231699127),(1467,27808651518889292021841934),(1468,8412526042313250930856),(1469,98967590600734),(1470,100067639132328),(1471,36574249231379233229168666),(1474,873801693615481005),(1480,8486466149785069477952),(1481,12416622762),(1483,101716571013289),(1485,9335142472474495918250),(1486,32342344752912628822712334),(1487,1139539913509019818),(1488,3579064710502268674062),(1489,96218878525582),(1490,833262149740863630),(1491,1080977166776803345),(1493,58639654561363699512197254),(1496,36574175471427282584936465),(1501,8929070910122409279634),(1502,103365704106123),(1504,100065357152390),(1505,8670987648019868278922),(1506,129207784521903),(1507,119859653820506),(1516,1040455770549117063),(1518,96768768532615),(1525,8265100726655300206736),(1527,16443154571),(1529,130303873360038),(1530,13577348635934797389872),(1532,139101174431920),(1534,1121528814205984944),(1535,139104932954293),(1536,1139547607875846313)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1872411 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa7c15081a50179 0x166051803c80a3 0x144035c16301fd 0x1eec02c88090092) (w 0x9c00c8813008a 0x7640068005007a 0xcd2022c0030046 0x7414f804985ca)) (q (w 0x79401e80270032 0xf403580030046 0x76011800d000a 0x11dc40d842d14a1) (w 0x26fa035c0271696 0x14440a8909115a 0x16d42a3806b01b6 0x1e044ae89e111a2))) (q (q (w 0x642e68a1f0efa 0x205c0ec81d3004e 0x1eec115804503ca 0x77c3ff8473003a) (w 0x203401e808b1032 0xc01188130a56 0x99c12e80b2803b 0x7440f8ad505e2)) (q (w 0x1740ec81e5004e 0xc01181df0cae 0xa7200ec03d0116 0x207c222881b010e) (w 0xbc420e830716f6 0x77c01e80270032 0x79440b805d03b2 0x1ae32b80030046)))) (q (q (q (w 0x24ca03ec1a515fd 0x1f440a8587137e 0x204c05e80451012 0xb9412e80a90aae) (w 0x79440b82671032 0x140ec847300d6 0xc01e808b0046 0x72022c657004e)) (q (w 0x8c0ef804509ee 0x116034801d8006 0x1a6013826700d5 0x2fe440a80ed103d) (w 0x9c00c81bf034a 0xf4045881903a6 0x195c001802303ca 0x279203ec0691036))) (q (q (w 0x20640e98587137e 0x79440b803d0116 0x202402c80030046 0x160a022c069008a) (w 0xa840228815091a 0xb9405e80a900fa 0x206400c881304ba 0x205c0ec803d0116)) (q (w 0x9c00e880b0cae 0x8c0f280690aae 0xa6a00ec06b0006 0x6fc1ba82a10236) (w 0xbc457b80bd0396 0xa431686a0808b 0x1f9c40f8021034a 0xc14183829d016a))))) (q (q (q (q (w 0x207402282f705ca 0x77c0ec805d003a 0x8c002800d03ca 0x9c001803d0116) (w 0x1a0a001c8130032 0x19ca00cc4d5121a 0x184a00ec66d003e 0x2e5c07440218776)) (q (w 0xb2407440239726 0xc2c1784029857e 0x16648c8a76807b 0x1f7c00780130fa1) (w 0x1c4a034c7df0012 0x2374009800f0012 0xb1c0ce82a080d7 0x21e0eb8aaa80fb))) (q (q (w 0x26e009800902fd 0x4c0078009105d 0xc1c34840a3916e 0x3ac06e87da8153) (w 0x4c0048834816b 0x37c43640c9801e 0x5a05ac0b50faa 0x233c06440cd801e)) (q (w 0x33e00986f08193 0x87206ac1db173d 0xf9c2f840d78402 0x3ae162829c81bb) (w 0xa1c5f788f702f9 0xa1414e829f0062 0xc7400140ed8502 0x426191800281e3)))) (q (q (q (w 0x28c05e84a50539 0x22dc19a82b70476 0x67420d829c8217 0xc0c18380a300ea) (w 0x3c444385d10602 0x87208cc109109a 0x8d4096c2ef0526 0xb0415d80a303ae)) (q (w 0x221c42681190216 0x42e07881090ba2 0xd141a1834f0e45 0x4fe0c88a268233) (w 0x2e20a1c1ab17e5 0x13bc29b40b983be 0x51e261866e828b 0x11320b5c1a10bc5))) (q (q (w 0x6d20bac62b0f8a 0x268400c4177837e 0x10540a2401992da 0x61613e8508828b) (w 0x202a0cfc63f0d25 0xc8440541b3816a 0x80c2e241b990da 0x108429941bb83f2)) (q (w 0x1a841408a64839f 0x7661fb822083a3 0x77614282830d21 0x2a0a0f1c4530c09) (w 0x19342c641e9839a 0x9f4141829c83d7 0x2c0d481e283db 0x4cc042845283df)))))) (q (q (q (q (q (w 0x22440f7882b03be 0x2754042c9b701e2 0x253c109804c83e3 0x8fc05e89ff053a) (w 0x13bc46588c70472 0x2b720f9c5351256 0x19c05141f783be 0x20bc11c823f03be)) (q (w 0x7cc204852b1176 0x24844ea892b0a72 0x287c02d8a2880cf 0x225c11184150dc2) (w 0x134354823f037e 0x19c0ef81330eaa 0x2484448889d1056 0x7c411289b701e2))) (q (q (w 0x4cc026406793aa 0x1264078889a8147 0x7c60b8892d00ce 0x7c60f880f10f85) (w 0x2eaa0f9c19716c5 0x65c0098009001e 0x7f40a8420b817a 0x7c20a8c30d009a)) (q (w 0x7ec18b41f182f6 0x2e8a0fdc2f105ea 0x99c37886f50112 0x29dc37a41fd83f6) (w 0x7840ef82870972 0x7f412e82f505e2 0x8360ff82f283fb 0x17c1fe420f840a)))) (q (q (q (w 0xcf41af888703fa 0x225c05889bb06ce 0x87c0cc819d1126 0x22411189b100aa) (w 0x26dc490882b03be 0x13f429a874f11e2 0x227444d87ef0932 0x3c444788291106)) (q (w 0x7c40ad892d13aa 0x7c64f881fa8163 0x882058c17b0161 0x3c444641fd8126) (w 0x2f2058c0b10423 0x47415081c502a2 0x274c337866d0236 0x8045fe411d8596))) (q (q (w 0x1e3c5a04227840a 0x135424887430cde 0x8ae092843714e2 0x20ea116c055112d) (w 0x7140998bef02a2 0x3cc339866f1056 0xa7c14e811b022e 0x45e16589d51122)) (q (w 0x474026801f1469 0x2484415813303be 0x27544488085136e 0x45c12e82670596) (w 0x3c449680b102e2 0x1a845f7883a822f 0x88c02a823d046e 0x77c044821f1362))))) (q (q (q (q (w 0xb2c4ea89211056 0x24b408b811d936e 0x88a058c0b101e2 0xb9410e41178126) (w 0x1f1c20387cc82a3 0xc84440422f974e 0x2902013c001004e 0x3a118cb2503f2)) (q (w 0x8ec0a8423397de 0x274c05e819d0a02 0xcf43d64151856e 0x1fdc46f884309fa) (w 0x20dc45283770f96 0x2f457786f10ab2 0x99c12e81510836 0xcc45224151856e))) (q (q (w 0x5f40ef82ef05ea 0xa740ce84a5032e 0x6c49082b702a2 0xb0c4ea81090116) (w 0x2c40b1815d004e 0x2de2136c7f504a7 0x214c15b841b1592 0x228c467825d0212)) (q (w 0x214a13ac2c313aa 0x3240ce82778212 0x3cc41a898d0602 0x9d414f829d1312) (w 0x94c13682c313aa 0x16742c040b18162 0x5340a482f084a7 0x147c26e81f084db)))) (q (q (q (w 0x11bc09441f184da 0x2f40fc808484f3 0x19b408d82a1038a 0x195c1658b670cde) (w 0xbcc496827904ca 0x2160588149029a 0x5c387849900cd 0x24b44db892103ee)) (q (w 0x5ec0ad80b1029a 0x19e4968265010a 0x5c449680f10239 0x77c116408580ce) (w 0x20ac29a833d0112 0x1fbc44c89210932 0x20a4441889d1136 0x5ec07889b7111e))) (q (q (w 0x9940338171010a 0x24b405884ed04ce 0x20ac0ef89b680cf 0x137407982f501e2) (w 0x7c428f89d5053e 0x24b4058806704da 0x22c0a8801a80cf 0x5744ea81630212)) (q (w 0x21603380270586 0x67410c81df03e5 0xc04084808b0036 0xa7417a82f101e6) (w 0x27541188085053e 0x9c28f82c309ba 0x19e058806702ba 0x9d43fa40858422))))))) (q (q (q (q (q (q (w 0x152c084898e823b 0xcbc06487f513aa 0xbd417883010606 0x57428f84dd023a) (w 0x19e0588067010a 0x2160eb8237043d 0x11cc05a80e50f9d 0x3960ed84ae8163)) (q (w 0x47611e819d0441 0x5460ce87370441 0x26e0cb800f0135 0x56e009800f0275) (w 0x7c64c6830f001d 0x82a0f9c3c30b89 0x1092108c2c7057a 0x7940f9422d861e))) (q (q (w 0xc2c076869083e7 0x846108829e81db 0x33a13ac41705dd 0xc3c57340cf91c2) (w 0x836187820c84f3 0x79a13dc30f08c1 0x83427580610b7e 0x1a4c17886950ab6)) (q (w 0x17d42858311026a 0x8361148abe80c3 0xa72114c3c50b89 0x24007827d82fa) (w 0xd6c28e883884ff 0x794059428986b2 0x29d455c428d85e6 0x2d1c55c420d841a)))) (q (q (q (w 0x26c17a428f880e 0x56c17a42918206 0x2f4108429b8136 0x5d44c68182854f) (w 0x15ea0bac267013a 0x2ef2155c345067e 0x1c09d42ad861e 0x40c14d42af800a)) (q (w 0xace1868bbc8537 0x33600480130199 0x9f213fc10304fd 0x99c108427d8302) (w 0xaf413081648423 0xad61638a9e84c3 0xbbc4c683f502fd 0xb1e5b48a52857b))) (q (q (w 0x22ea108cb1b0421 0x1c12165c8b90b9a 0xb8600780090026 0x3c00480130e05) (w 0x4ac1d984d885cf 0xbb64a8867e8257 0xbe60c883130b19 0xbee14d85291061)) (q (w 0x9fe0cb801304fd 0x36607b80d902c9 0xbf60c6819104a9 0x2d7c09c82ad0089) (w 0xc1c15e897701e6 0x175a17fc2c313aa 0xc5e118820309ba 0x42418ec08b0035))))) (q (q (q (q (w 0xca60bd8bf9064b 0xa840df8317115d 0x2e740a0885105fe 0xbf415e807b04ce) (w 0x216c3f587bf0036 0x22c429884b109a 0x58c19880030212 0x25f44ea815d0652)) (q (w 0xa6a0a0c9b702f6 0x5f217fc0e911ae 0xa7c14e83f501de 0x170c1728ac2862f) (w 0x15942b385290e76 0x3a40cb82ff06aa 0xca6180830304fe 0xbfc0ed85910375))) (q (q (w 0x76e297816504ba 0xcae1fa898d0495 0x2f4418897700cd 0x13a40dd406784ba) (w 0x14a4195806715d2 0x574194833503b6 0x25f4161814113aa 0xf140c34067936e)) (q (w 0xd4c06c41db8682 0x18341a084b107b2 0xb9456285c909b6 0x70c2178bf9066a) (w 0xad413381bf038a 0x62c07b81650542 0xb0c0ae8163031e 0x8a406e806281b3)))) (q (q (q (w 0x3140c3813903ca 0x76c0c583070116 0xb0c4ea80d90a5e 0xdbc37040638a96) (w 0x37608487bf10ba 0x37441a81390519 0x37629782c70b96 0x3740e1c1090035)) (q (w 0x2bb4150811b05ae 0x93c0e581bf0656 0x3640318335044a 0x152c0b1809913aa) (w 0xb0c033818d0316 0x18e4db814112fa 0x19e0c886470b19 0xdba06cc109109d))) (q (q (w 0x96403f86d50456 0x275415e812509e2 0x1ffc3f5885115aa 0x14ac29681091096) (w 0x26dc4be82c302ba 0x18c29680d900c6 0x18e4db832504ee 0x20ca03fcb190925)) (q (w 0x366009800f0012 0x36206ec8df05cd 0x52434a40d9918e 0x58e04d8b328283) (w 0x224a066c7cb0199 0x2d9c08141db8b0e 0x8ae1f0851a8453 0x93e07c80fb0305)))))) (q (q (q (q (q (w 0x3c0cb800904e5 0xa840df80bc832f 0xc1c4bb8bf9053e 0x96e2cc825a84e7) (w 0xb8213bc20304a9 0x286c465428d8fee 0x1c61038070856b 0x2c2085c5270215)) (q (w 0x4cc15940b18516 0xace1aa87f0840f 0x1fa119c5690465 0x30447b407f8b3a) (w 0x16612e80588183 0x1d2170c8fb1391 0x34417940758212 0x7464e981d081a3))) (q (q (w 0x112173c2bb0949 0xd4c5f540458462 0x58e08181628653 0xbf618982fd0f29) (w 0x2422189c3430c41 0x2642195cbf511f2 0x314169432f833a 0x18bc1dc40c583c2)) (q (w 0xc0418188ae8663 0x1e603c82e0866f 0x8631785490041 0x20c457784990191) (w 0xce61608b7885c3 0x27a19ec9370b19 0x2fc37b434984ca 0xbba1aac0ff002a)))) (q (q (q (w 0x26a1abc29d0426 0x8741b6835b83ae 0xd8e132829308a6 0x114a1b2c0bd06ad) (w 0x9a404f4369833a 0xdae4808898813f 0xdc61338a211479 0x9f21bbc0f1112d)) (q (w 0x9f608c8183083e 0x2bb21bcc4f11201 0x15c0ad819d174a 0xbd4185830f0272) (w 0x56e13381df124a 0x22243eb817b02c9 0x5fa0b2c4990956 0xdf617982f104ca))) (q (q (w 0xbd21c0c0f90101 0xe1e0f0838584ca 0x22544458b17110d 0x15604480548713) (w 0xda21c5c7af06b9 0x67410e4369847e 0xdf21c8c23f071b 0x2e44443437d87be)) (q (w 0xe5e20f809c8727 0x88411181c706b5 0x9a4224862a8733 0xfe01f83a084d3) (w 0xe6e2b285670c0d 0x1702058c0b10365 0x217a0d9c3db07ca 0xad4464439d949a))))) (q (q (q (q (w 0x8ae194822a856b 0x230a194c2450f85 0xd4c28d43a18ac6 0xf843bb435386a2) (w 0x1734176850c8757 0x234c55c88e885db 0x24dc06b86908767 0x3a4151861b0286)) (q (w 0x3dc03e81ab0562 0x1f6292806304c2 0x15944e084890af5 0x18f428e40d78ac6) (w 0x986568855107ca 0x146a1dac3511661 0xede1a6834f0a4a 0xee653b82671581))) (q (q (w 0xd721ddc5250a3d 0x144c15985450736 0x75c08142b38a1e 0x9b4179835d84c6) (w 0x1d8a1dec149029a 0x16641de43bf875a 0x8ae115839b0bde 0x23ec1de818b04b5)) (q (w 0x8ae159822b048a 0xeea12dc1f71699 0xbc2115c9b70456 0x8a159c2f306ba) (w 0x107c13e813f03be 0xa8c57680f901ee 0x8e13381ab0e3e 0x4cc098817f1489)))) (q (q (q (w 0xd7649789f484fb 0x5fa0d7c1af05a1 0x249458f805d0262 0xc6e18d885085a3) (w 0xf841a983e51445 0x1ef4292851b06b2 0x2d8a1cdc22b0972 0x24009800f012e)) (q (w 0xeac11f8239048a 0x2a04292851b06b2 0xe6c11584b90f7a 0xb42115c08b136e) (w 0xc7c1cdc1af029a 0xf06011892c877b 0x7dc12d81310305 0xe6c1e0831e8787))) (q (q (w 0x122c51e431f8776 0x3a21cdca91034a 0xac2ce822303ae 0xdec0d6848f0b02) (w 0x77c06581828783 0x160430d8b97091a 0x6842ce8a4b0ce6 0x52c0a7830d01d2)) (q (w 0x32e59083c10786 0x22f445c82cb0b69 0x53c51283b2829f 0x1d144a58a0b0e9e) (w 0xbbc09181d309aa 0x3a20a7c54705e2 0x292c0a78309061a 0x32c216861f0c32)))))))) (q (q (q (q (q (q (q (w 0x94a065c52509da 0x2494496414f8342 0x53c074830d03ae 0x32c23e84831642) (w 0xdec0d685828197 0x4c40bf82ee829f 0x94e0fb825b125e 0x52c186816b0521)) (q (w 0x146c1ac814f04a6 0x8ac06587bd1502 0x32e1dd831f0a4a 0x99c01481a50539) (w 0x696103800e8297 0x32e1dd80cb0779 0x222c5e380230635 0x16042c28ad28047))) (q (q (w 0x96e129837b035a 0x278410e854707f1 0x1eac11281a102d6 0xc3415a804b01b2) (w 0x173412d82f70612 0x12e46584071192 0x2314025820d10a1 0x232c2e680230a4a)) (q (w 0x22cc466888b1192 0x8ac1dd84ed0196 0x16bc11d82508047 0x94c1bd81ad0b02) (w 0xb444be404b860a 0x5841a9804b060a 0x32e1dd80230456 0x62c118815d05bd)))) (q (q (q (w 0xbcc17881e704c6 0x6bc00283050292 0xeec0b083530096 0x12e065822b0046) (w 0x35c065c1490565 0x14940e183050a02 0x8ac1dd80230096 0x94c1cb892c8047)) (q (w 0x26dc1dd80230972 0x9a025c3bb029a 0xc1425c8253072e 0x5341dc8026829b) (w 0x12e43de83bb0096 0x99c136404b8046 0x32a0a6c3bb125a 0x5340e183050a02))) (q (q (w 0xeec292851b06b2 0x8c25c87bd0456 0xf6c4c940238096 0xc14169404b87ca) (w 0x98c135892d1592 0x118c2378a910c4a 0x1494025851b0742 0x25f401183bb03c2)) (q (w 0x118c2378a908047 0x99c13683ba8197 0xea44fb40238046 0x5ae229892e829b) (w 0x6b618387971665 0xbea106c4490c3a 0xb4c13182350476 0xc1c4bb81e11666))))) (q (q (q (q (w 0x934123829a8457 0x18f40d9851c848f 0x98c11d81028367 0x25dc0f08b3305a6) (w 0x16f40ee424d860e 0xeb4256425195b6 0x494115817910ca 0x25f42e880030fea)) (q (w 0x11cc29284cf0176 0x1f02115c92d0046 0xc840f08879077e 0x174400187f5158e) (w 0x5240af80bb12fa 0x13b4496822b0a2a 0x14940b7422b8046 0x2c7c3c2892484a7))) (q (q (w 0x96e1348a770e32 0xa4658f805d1249 0x8e405081dd05f5 0xb8c04f8188856b) (w 0x18c07682fb03e2 0x181c0d78599056a 0x99c23983ab0716 0xf941f085250196)) (q (w 0x1234127873e813f 0x56e0d5815b147a 0x26340f8868d0735 0x99c48f42b584ce) (w 0xb2c07c813a8597 0x56c07682b506ba 0xed414481af00fa 0x32c292851d07ca)))) (q (q (q (w 0x1f425c825a80fb 0xa241da851d013e 0x8ac06580230a4a 0x79c031813e80fb) (w 0x2494148871f013a 0x1f428a831105a2 0x1f6115802304ce 0xdc204fc30f1635)) (q (w 0xbec1278a3d0346 0x12c2e280ed03ca 0x98428e83e507b6 0x32c23982890366) (w 0x1494011822b013e 0x68c12882e28097 0x3ec04e8a3d0422 0xc441d082d1124a))) (q (q (w 0x8c03e804b0a32 0x132c247407d8456 0x20416184b90af2 0x8341a480f904d2) (w 0x99c5b283b5035a 0x149413683070196 0x8ac133802300fa 0x1f4136804a80fb)) (q (w 0x3a2025c22b04ce 0xa44185830f0296 0x11245ba81af0306 0xa7a03ec63f1522) (w 0x27c01489870902 0x99c548807d0972 0x8ac025863f16ea 0xc6444240238046)))))) (q (q (q (q (q (w 0x4400a8a51104e 0xa61a283430016 0xeb43b1815f002d 0x12c2e088a88097) (w 0x1494451851d100e 0xedc31086890052 0xd041a688a1113e 0xd0c1a78011002a)) (q (w 0x13b401183450016 0x1c7c07c817e8017 0x2e4c14f40238546 0xa82014c20b017a) (w 0xa6014819d172e 0x12e11980e7001d 0x67458681cb08a5 0xac111404b8096))) (q (q (w 0x1f613282990302 0x25fa04fc02b023d 0xd1418940cb827a 0x2d4058880081cf) (w 0xfe1c1803e8163 0x2d63e783210fa9 0x2de2016c02d0369 0x2c1a076c2d5059e)) (q (w 0x47e5fc8307059e 0x47c167897706b5 0x47e5fc83071802 0x4ee0f085910b91) (w 0x155a09ec28505b5 0x2f40e381e9065e 0x6ac5b082a3027e 0x56e09a804c8297)))) (q (q (q (w 0x10e20c1c00d1365 0x25d41c441a3880e 0x54e1f4815302ae 0x26841f981550711) (w 0x11ec39c8735128a 0xeb440183e902a6 0x54e26683670b62 0x22620d7c3931269)) (q (w 0xe620d9c42d1522 0x27604e8a91050a 0x148c449839512b5 0xafc0bd80330b06) (w 0x26dc44488030732 0x24b4151892d1122 0x79e2958886836b 0x43c54841e994ba))) (q (q (w 0x43e2c285570cc2 0x7a444989af0b06 0x20ac06f82a30066 0x226c09b8889093e) (w 0xa144f888970046 0x77c12280bd057e 0x214110811d0732 0x200c44288910446)) (q (w 0xa944db8779125a 0x222a0f4c17b0fae 0x95c4ae81e91696 0x161c33082210f32) (w 0x37c15289b7112e 0x82e401817b0fae 0xec01c80b70299 0x44c2dc812b0c62))))) (q (q (q (q (w 0x282c4d08799022a 0x1ce439a895d0d92 0x10dc5a584b50e7a 0x256c0f3403981be) (w 0xe444589f10246 0x8840e982450f86 0x22642a4820b0446 0xafc142889b14ee)) (q (w 0x20a4447818d0322 0xa9444a892d1106 0x26dc3bc84b91126 0x200c0bd87d701be) (w 0xe64db88910732 0x127c44d82bf0731 0x24b44db88910072 0xe1201cc17b0fae))) (q (q (w 0x5f41a482bf13e6 0x26dc0ce88850352 0x4c4129403b925a 0x5f41a4817b0076) (w 0x24b444289b70352 0x594292888c8077 0x5f4132803b1136 0x24b444289b70352)) (q (w 0x27c44f982f4816f 0x5f41a48265033a 0x24b444289b70352 0x5ec01d813e8227) (w 0x6a4442817d0692 0x221a01dc9b7125a 0x4564a6852d075a 0x223408a813b1129)))) (q (q (q (w 0xa0c548842f0a4a 0x1fbc01d883b050a 0x4dc09880c71116 0x2dc08983490246) (w 0x6ac0d4888502fa 0xee49689b7033a 0x8140a18925085d 0x7844c980290b92)) (q (w 0x22441d183ad112a 0x44e092894c816f 0x9741cc808d02e5 0xe0415182a102fe) (w 0x224401481df0076 0x14c449689b7110a 0x225c039899c822b 0xec0438a2f0446))) (q (q (w 0x75c103830d009a 0x2dc29781150316 0x26dc442889107d2 0x1362668531125a) (w 0x21c0c481a9022d 0x4560eb8207061a 0x5fc12e80930731 0x77c04082a30542)) (q (w 0x20ec13e8b088127 0x24c0d4819d0426 0x221444881150052 0xea095c92d136e) (w 0xcc2098c9b703be 0x22643f7889d0956 0xc2418587d71136 0x3dc3378a9105ee))))))) (q (q (q (q (q (q (w 0x29a417784850916 0x2f409880291726 0x26dc448819d1076 0x76c5a44131925a) (w 0xda40e58897135e 0x226c3e1883b0956 0x25fc025808903da 0x3dc112882b0fae)) (q (w 0x8740158485091a 0x26dc44880290446 0x3de49681310702 0x12ac5ce804d0fdd) (w 0x2343eb889b0f86 0xe642a582c900e6 0x3ec12e81030542 0x77c0bf8023112a))) (q (q (w 0x4c41c080f703c2 0x24b44db88851122 0x2872026c52d110e 0x2dc3b184ed09de) (w 0x23410080fb0f86 0x32c111821d1056 0x24b4401838117e6 0x1340eb852d110e)) (q (w 0x22404240f7936e 0x13c43b187c30263 0x2dc01d82070fde 0x221c49689b71006) (w 0xee07b804d0a5a 0x3e414c80b90311 0x13407b81a90076 0xee49689b7110a)))) (q (q (q (w 0x45405c82e905e9 0x2a441b5404d83ae 0x2c2424d82870fe6 0x2fc3eb8355007a) (w 0x22240be81d5062e 0x20ec14b80db0352 0xec2978299009a 0x674442888d1116)) (q (w 0x17da01ec92d136e 0x28c207bc3790366 0x48c07b84910932 0x8cc05182f50fde) (w 0xa64026803d03be 0x221444880db052e 0x222c01d852f1112 0x24b44db819d111a))) (q (q (w 0x15244f38616807b 0x1eb444a84370e9e 0x1f0c0f982591132 0x80c05c8897124a) (w 0xa437c8a0d010a 0x22440ef80911386 0xec444892d136e 0x3e609587ef09e2)) (q (w 0x20ec25c88d9010d 0xe8c216828514a2 0x44c2fb80f71132 0x1f5c06f849b06f2) (w 0x5f4132829f02f6 0x4ac3f7812501f2 0x6ac0ce8893007a 0x26dc40188850352))))) (q (q (q (q (w 0xec2978889125a 0x60201ec88d1116 0xe64048c1170122 0xa84040809304ba) (w 0x104423b40938546 0x10dc24d88970f86 0x27cc3eb823f047a 0x1f449081e31132)) (q (w 0xa545af826704ba 0x222449689b7110a 0x226a07bc0db0076 0xa144d78583021e) (w 0x7841cc8039057e 0x36c08b802b0066 0x22144db892d0126 0x225a07cc2a51122))) (q (q (w 0x1f0c30688931762 0x23c1fb89af1136 0x73416481c707f6 0xd540f680130732) (w 0x1f5c24d80f91056 0xa7402682a502f6 0x222c01d888901ee 0x22144db892d0126)) (q (w 0x14bc01e86e91122 0x22344db888b0076 0x6d404e85568077 0x27c41aa812309ce) (w 0x7a41cc87c303da 0x24b4448829d02f6 0xec29588870a52 0xf606d89b70ef2)))) (q (q (q (w 0x1a1c1c9807b1741 0x4742cb85830f86 0x40c49080330aae 0xa545af826704ba) (w 0x200c4428891007a 0x221c294888d125a 0x75c3bc803b0a56 0xf64db822303be)) (q (w 0xf415181510179 0x26dc448822303ae 0x2340d7403d925a 0x8540bf855717b2) (w 0x221c44281e103be 0x1ab40ac404d80e6 0xbcc04181230eb6 0x87410082370472))) (q (q (w 0x37c24d804d0052 0xa84040817b0fae 0x26dc4018891147a 0x2224295888d125a) (w 0xf4039803b0a52 0x2fc18781fa8053 0x6240ad8aab00fa 0x6440c581d70196)) (q (w 0x24b44db88851122 0x10e1328042809b 0x1f61af89af1721 0x124424c804b1135) (w 0x10240e5807d14ce 0xa740f687c30206 0x20ac0bd897f0112 0x224410e804301fe)))))) (q (q (q (q (q (w 0x2224446892d136e 0x36c29588870a52 0xa401e802b009a 0xffc50c404b8076) (w 0x1f453381a30103 0x27c424d8013039a 0x78c07780bf0fae 0x12c0ef821502fe)) (q (w 0xa406d802b009a 0x2214448803d00e6 0x2224446892d136e 0xec29588870a52) (w 0x29ec04086488027 0x1f0c098882a8053 0x2e840bd89d5054e 0x36c06f81570fae))) (q (q (w 0x222444688031122 0xe4c0ce81a9110e 0x24b44db80130356 0xf601d852b0a52) (w 0x225c20483290051 0x269c53d86490b0a 0x221c444888d007a 0x6ac1c988930332)) (q (w 0x14a449689b70026 0x13aa014c03b0a56 0x99c38a805b0796 0xbd41be8ba3055a) (w 0x2fbc0ef81390466 0x5ec4ea866f1056 0x126c24c87d71136 0x222444688850922)))) (q (q (q (w 0x6740d4803b0a52 0xa449689b70026 0x6600c88988027 0x1caa014c7a908f1) (w 0x22641f984371476 0xa641338393016e 0x26dc06580b90356 0x2224293810b125a)) (q (w 0x4c291888b0a4a 0x13d402380188077 0x56444d889d0dae 0x36c0a382f70616) (w 0x20ec1538233057a 0x1fbc092803b017a 0x248441581df0146 0x200c442889113aa))) (q (q (w 0x1494444892d136e 0xf600985231116 0x13d444a83ad0809 0x1fbc44e81e1024a) (w 0x3fc184830b0086 0xa7c1fa839306aa 0x26dc401825d0142 0x149c0858525125a)) (q (w 0x12e00985231116 0x69401d81250fdd 0x148c44588031122 0x20aa01dc83b0026) (w 0x27cc012803b006a 0x24b44db803d0096 0x11c00c8764806b 0x225c44d84f51376))))) (q (q (q (q (w 0x1543f78147113a 0xc24143830b03be 0xaf40be80ff05ee 0x148c4458889110a) (w 0xa740cc83f5053e 0x24b405083931126 0x4c2938525136e 0x54c02c89b48033)) (q (w 0x2fc0f088950972 0xa7c44980190086 0x21405e883b0142 0x1cc03d81550f86) (w 0x26dc4018891006a 0x1494444810b125a 0x6600985231116 0x52c44c83931169))) (q (q (w 0x26dc44880bf068e 0x148c4458527125a 0x222444d849f0246 0xd63eb80130a4a) (w 0x151c33089e31639 0xe44d785830b0a 0x6a4151802b0066 0x127c1d680351056)) (q (w 0x7840ef889b112a 0xafc14289f103a6 0x26dc12e8b930506 0x1494444810b125a) (w 0xa9400985231116 0x3fa01ac17b0fae 0xa4c05c4039813e 0x1c9c26c403b8196)))) (q (q (q (w 0xbcc21b840b0246 0x1cc44c87c3112e 0x28f411b82390402 0x20ac0d4821d0732) (w 0x42c4488039016e 0x148c44585251112 0xec4f9817b0026 0x24b400c80351076)) (q (w 0x13d42024039936e 0x1cc3f7889d0726 0xc3c05b81230356 0xbd41518a0d061a) (w 0xe413280870086 0x6401a883b13e6 0x42c292892d136e 0x4c291888b0a4e))) (q (q (w 0x127c1d680288033 0x226c03980df112a 0xe643eb81e100fa 0x5ec07081cd0592) (w 0x222408588031122 0x4c291888b0a4a 0x26dc00c819d031a 0x102c1544029925a)) (q (w 0x1f444b87c3086e 0x8fc11e80db1132 0x78c1508aed0396 0x222c00c819d0052) (w 0x1494291810b1112 0x26dc40188850026 0x9940be4013925a 0x66150829f0352))))))))) (q (q (q (q (q (q (q (q (w 0x148c5e181f70275 0x14fc34a40298a4e 0xe61418692806b 0x2b3a01dc3db078d) (w 0x2c1a004c00f0012 0x1654155400f9726 0x4e0788012807b 0x78a023c2391709)) (q (w 0x17c01d404b833a 0xee0dd8b0104f2 0x882026c31105dd 0xc0c009405595c2) (w 0xc3c116803480b3 0x4c03a8988806b 0x17e133803500b7 0xa7c01a80750025))) (q (q (w 0x1a5201aca57017e 0xc3c0f8822d014a 0x64c291803500b6 0x4243a0403594ae) (w 0x149c2d4803f0bd6 0xb644e585430a82 0x80c19a82930aae 0x83c15781690a4a)) (q (w 0x584291853f0d2a 0xabc1b1830f02ce 0x1a54101820f066a 0x17c29181610a7e) (w 0xf2201ac30f006a 0xb9c12f403f8582 0x2f414d81ad0576 0xd202dc30712ee)))) (q (q (q (w 0x1a5402d81910bc2 0xfc04585230a7e 0x2c1a02dc161060e 0x7841a28a69049a) (w 0x285c1838b010052 0xa405889a48053 0x5840b3807b0fda 0x1f040bc80bb0a7e)) (q (w 0x1494291816900b6 0xa608580030642 0xadc01f83650669 0xa6c4b9804a80b7) (w 0xadc02d83050602 0x9c03a88e51162 0xa608485230052 0x5d432881cb1619))) (q (q (w 0x30450b82fd04aa 0x9cc29f854102d2 0x149429188ef17f2 0xc1c588897d0116) (w 0x12e084802910c6 0xd4036803b15ed 0xc1c02581910316 0x149c014886312fa)) (q (w 0xa604581090a46 0x251452a80770675 0x1b6c1d283af1342 0x5645bb80ad0dae) (w 0x49427a840b00f6 0x5a406f87eb0f7e 0xcd43e98225133e 0x1d4085800302ce))))) (q (q (q (q (w 0x214401480010cea 0x2174292884f0a46 0x42441088550116 0x251403b819a806b) (w 0x56436b86db0d9e 0x1ec0b387d301be 0x49427a87bf0816 0xcdc3f581b702d2)) (q (w 0x208401a82f7060a 0x213c42e88551092 0x424292852310a2 0xa4045810b0006) (w 0x6742298096806b 0x8ec0b481ef139a 0x433a80750a4e 0x16a01dc0350052))) (q (q (w 0x482025c1950602 0x274c09282ed14ee 0xa3427a806b0ad2 0x36417f829b01d2) (w 0xec0b0804b01ba 0x403a8035056e 0x42c04580290cea 0x629185270006)) (q (w 0x75c181823505a5 0x19ac09e86728053 0xee1138046806b 0x312023c16700c5) (w 0x17e10280d50406 0xb610f802d0439 0x1a42036c19103d5 0x294a03ac30b14d2)))) (q (q (q (w 0x31c226407783ba 0x2d2a03ec46309c2 0x20624d853912d2 0x2ac29c86bd0ea9) (w 0x21618a80128107 0x2f406e8283053d 0x23602c819d11be 0x2340d488ab06f9)) (q (w 0x14e23280528127 0x14c15d808701b9 0x1bc02d4087833a 0x4c043870300ba) (w 0x237c0d4808d0126 0x372037c2a100bb 0xa0c10e8b970402 0x1740ef806f12fe))) (q (q (w 0xb0418180dc80df 0x22ac00c80130506 0xa45bc401980de 0x99412e8ac9007e) (w 0x22ac00c80130546 0xce200cc05d11be 0x4a02ec1e30052 0x4a037c0dd0582)) (q (w 0xbba037c06f0576 0xa5403781d700b2 0x1be14e80598032 0x4c180898901b9) (w 0x1be02c806f033a 0xa6410e8ac906ed 0x237c455806f04ba 0x4a037c0190086)))))) (q (q (q (q (q (w 0x15c10d80879592 0xbcc17788df1156 0x86c5198012811b 0xa640468b5f0056) (w 0x10c03782ef04ba 0x10e00c88df1156 0x4c18089cd0011 0x10c0eb88df1156)) (q (w 0x2410c829c8013 0x26021805905ca 0x1c0c01180ef06a9 0x77c10c802b16be) (w 0x21a00cc0191156 0x88414e826504ba 0x6402c88ab11be 0x4a00cc0430012))) (q (q (w 0x640d4870300a6 0x10c02c81df0012 0x114c20c82d28013 0x1e9a00cc01103be) (w 0x67402e402381a6 0x540148023031a 0x563e58019002e 0x4b200bc2bb0095)) (q (w 0xadc11a81d70606 0x273409780148033 0x64066823b0582 0xc840014015802e) (w 0x87c0df87788087 0x29a4583404b83c2 0x49c00e40538d26 0x274c081819d04ce)))) (q (q (q (w 0x12cc0a380fe80b3 0x59c29280fe80bb 0xb9402c81c30056 0x22c0e58bf9066a) (w 0xa5412e82650316 0x9c404a406f86ea 0xadc18181f900ca 0x1bc043c103164a)) (q (w 0xa544e9802b04ba 0xac12e808680df 0x2b1a043c29513a6 0x19447a809500ae) (w 0x1740e140579802 0x274c12e8057003e 0x1bc043808b052a 0x7e13382650056))) (q (q (w 0x14045fc82e500b1 0x21c0c5801f0476 0x4c00fc29504ba 0x166132824a80af) (w 0x16402ec0550025 0x9941b6829904ba 0x97402e405980ae 0x274c02c812f0532)) (q (w 0x5040b6405d852a 0x22c1188bf904ee 0x4009406f861e 0x29ec045885c810f) (w 0x1f4c427849b136e 0x21c084885910a6 0x16407980fb00ba 0x2a5c040408d81b6))))) (q (q (q (q (w 0x2fe4428885d00ca 0x26dc295808b0036 0x1f4c42f884f109a 0x99c046810910a6) (w 0x21c02e80fb01b6 0xa5402c80f313a6 0x2fe4032806e8103 0x274c4db801b00df)) (q (w 0x165414a80f30212 0x160c2c0859d01d2 0x97402e80870102 0x16602c80330532) (w 0x12656480490435 0x4a02ec08b0025 0xa6412e82650092 0x16414a89d30022))) (q (q (w 0x2c4400d405780ae 0x12cc33740818252 0x17414a801b0102 0x4cc0b64081936e) (w 0x2fe40328525008a 0x15c4db8081060e 0x164002826501fe 0x23b2022c29513a6)) (q (w 0x16140e5828f04ee 0x894032811b0ce6 0x6c42e884d17f2 0x7c0b3804910a6) (w 0x4414c825d04ca 0xa544e9805d00b2 0x1160848013008a 0x235202bc3070025)))) (q (q (q (w 0x3fa040c22f0f92 0x114002852d008e 0x444e9801f0092 0x97414a829900b2) (w 0x116009801f84ca 0x7616485a10039 0x74150805103a1 0x97413381030592)) (q (w 0x64192401d808a 0x213c27680e2808b 0x252c4f38a1710a2 0x18b4295852d12ba) (w 0x198424b884d0f32 0x12ac2a485870f06 0x1f4c42e885b10b2 0x214c410885f1092))) (q (q (w 0x272c084806310c2 0x1dc39085cb0aae 0xa2c1528293058a 0x64181818b04b2) (w 0x62c03782670116 0x11400c80630326 0x21741958858808b 0x1a1c2c0810910c2)) (q (w 0xd3c5af80fb0066 0xce031862d0ca2 0x2144427836f1201 0x424429885f1222) (w 0x2b7c0198a1709da 0xb1c05980610b96 0x19406d801f02da 0x9cc11281bf0396))))))) (q (q (q (q (q (q (w 0xb0424a8063066a 0xc1c4bb8103007e 0x7e022825d04ce 0x14a44a18145118d) (w 0x24742ff82e10f0e 0xac420a88db0b0e 0x238c09088cf019a 0x90411d80090ac6)) (q (w 0x42400d897300b6 0x7c022825d04ce 0x40200dc335044a 0xcd400d84950486) (w 0x145a00dc04504ba 0x1f4c3f58861073a 0x18c084886310a6 0xc1417b801f04ce))) (q (q (w 0xe4447d80d28067 0xce17280330486 0x236c03585cd0041 0x3a411482b1158a) (w 0x9640818843019e 0x8411d838c8043 0x70c12e82670012 0x6c17b82e50066)) (q (w 0x2372004c01f008a 0x279c3098549073e 0x236c477865f0f32 0x159c2be81090956) (w 0x2bbc12480690aca 0x40c06780e90192 0xa9414982c30582 0x97413382590012)))) (q (q (q (w 0x72004c01f008a 0x2432b82c516ce 0x9fa004c045003e 0xc9400bc017033a) (w 0x3ac32b8b671312 0x92a00dc2c50012 0xc1c00ec98d0182 0xa7c1fa80170036)) (q (w 0xb140758b671312 0xa7a00dc0090cae 0x7600483f5003a 0x5c00e83070649) (w 0x5e004829d1312 0x1e4035804f11bd 0x2fc01283870426 0x29dc06788e50332))) (q (q (w 0x63c0ca85690ac6 0x33200ec8db11c6 0x90446388df028a 0xbd40c181390486) (w 0x250c00e817d03be 0x1fdc27e8a050f6a 0xa7c14e82f7060a 0x29dc06788a707ea)) (q (w 0x63c4c481950ac6 0x15a42b380a911ca 0x238c08488570142 0x741ab8334803b) (w 0x5c467810910ae 0x23ea00bc01b0012 0x57c3fb401d8486 0x237c5d880150ada))))) (q (q (q (q (w 0x23bc49c88db003a 0x2a4084824911ca 0x238c46787df14ee 0x15a40c985650ace) (w 0xb0c152801b0ac6 0x5600b82c10576 0x8c04d832d05dd 0x6616082bb0032)) (q (w 0x1a5200ec10911dd 0x218425586910b5a 0x42442987d3063a 0x7418182ef03fe) (w 0xa9416180150032 0x26004801b002e 0x56294852d0015 0x5e0e089f10135))) (q (q (w 0x34200cc10b0011 0x2ccc56381850292 0x30c43f401b860e 0xa940bd80ed0faa) (w 0x23c10a87c1066a 0x1c045a4401d90ea 0x155c43f89671396 0x8ec033806d0f82)) (q (w 0x88402a82250482 0x2df200fc87110ea 0x84c19a81c1050a 0xcf4316801d003e) (w 0xc1c045871103c2 0x21a400980270052 0x21fa00ec8710a5a 0x5245b28b7f0222)))) (q (q (q (w 0xccc534887d09da 0x2b2413181850246 0x2ccc5638aab05a6 0x21c4437886d003a) (w 0xc1c085852b0a5a 0x9c43a886910d6 0x4c1918321108a 0x6600980190006)) (q (w 0x2e6a00ec64d05f1 0x174388401f8322 0x8e0bc80188043 0xea012c05f073d) (w 0x3940124033807a 0x285c03e8624804b 0x5c201dc30705e2 0x26401b403d847a))) (q (q (w 0x60008008806f 0x159c470800b0d1d 0x25dc0b140098ad2 0x4009400b860e) (w 0x450b8026807f 0x11e00a80458026 0x1265e18a090095 0x12e4d18a0705e5)) (q (w 0x77c4bf817705a5 0xfc31e8026809f 0x166133802680a3 0x99c08182df0109) (w 0x72c4dc816a80b7 0x16c02fc1a10e9a 0x16602c80d70412 0x39c02dc663091d)))))) (q (q (q (q (q (w 0x1861a1833f0556 0x19ba02dc05b0c41 0xb6c02d847d0c3a 0x40c2bd81b10052) (w 0x3f403080d700fe 0x5b202dc26b04ce 0x19940b78b25048e 0x2be4014803480cb)) (q (w 0x120c244862100ca 0x18449781a500b6 0x3f402c807f0206 0x99c06b85250a52) (w 0x4c40b8403584d6 0xb5c4978059834a 0x12ec29280630556 0x16e06b807f0206))) (q (q (w 0x40c03182b700b1 0x101c277852080c3 0x20bc4a987030b9a 0x199403087131066) (w 0x2dc4316805b0b0a 0x9ac294852d0c42 0x1fc0818033004a 0x149401a806301ae)) (q (w 0xce0148058804b 0x40c0128343125e 0xd403180d700fe 0x4401940258a4a) (w 0xce081852500c6 0xcfc08c827b0e7d 0x40c019892f0696 0x9401a80d7002a)))) (q (q (q (w 0x149401a806300be 0x9613385250fea 0x96012814f0411 0xce187822d0d29) (w 0x1954332829f004d 0x160c0e281970066 0x188c24584890af6 0x14400a80250c56)) (q (w 0xfc013402581ae 0x1124135862a806b 0x1c006809680b3 0x16e11e8172801b) (w 0x67c47382050205 0x11f4525405f932e 0x5431f8b7100be 0x14a430780350012))) (q (q (w 0x5740d6405f8a5a 0x16401a85290026 0x4a030c0470c3a 0x1642948035035a) (w 0x23cc55383b080cb 0x19e2ec89070fc2 0x19c47587e3120d 0x72401b4067845e)) (q (w 0x1fd201bc23b037e 0xa9402e85cb00ce 0x4c0af8037066a 0xc4434a898d030e) (w 0x54292806100ca 0x1642968035004a 0x1224245834300be 0xde023861d0c5a))))) (q (q (q (q (w 0x187401b89171479 0x10a201bc48b008e 0x18342f281cf071e 0x18a030c33f0c12) (w 0x175c17282dd172e 0x79402540658d2a 0x141bf83510bda 0x241cc82088097)) (q (w 0x14b4294860f006a 0x12c497802f0c56 0x144292833f00c2 0x14a43078009004a) (w 0xd4345862b0a5a 0x2f74104402f8c42 0x2f04017848f0c56 0x3f2025ca5100b2))) (q (q (w 0x12c002897f00c6 0x194345802f091e 0x14940e381c1039a 0x17c02c8035002a) (w 0x2944310862b0316 0xc1c01e4005806e 0x18c4bf84530622 0x294402c8bc0805f)) (q (w 0x87c0448170807b 0x13c0df8311060e 0xf400881df005e 0x94292806301ea) (w 0x4601b8a51006a 0x1401a8bf90025 0xdc104862a805f 0xf402a805a807b)))) (q (q (q (w 0x3f4018802b005e 0xd400485250022 0x16429685290c1e 0xcd2008c03714a2) (w 0x15c19f80131592 0x14a430780350012 0x1431580590a5a 0x82401b8011091e)) (q (w 0xd2002c0370c56 0x15341e4401180ae 0x4433a80130316 0x8fc4eb402b806a) (w 0xac26583510bda 0x1494294852d0092 0x140c5805f00a2 0x5401a80110d2a))) (q (q (w 0x1423e862b0412 0x82401982cc800b 0x26c02682fa8023 0x80c016402b8206) (w 0xc3c0eb82670d2a 0x14008802b0066 0x11cc01280350012 0x54294852d0c1e)) (q (w 0x5430d8044800b 0xcc01a4009800a 0x1407480150012 0x16cc5a883ee8013) (w 0xc1c30d82748023 0xd141264025942e 0x4c00280090316 0xb6000897c8057)))))))) (q (q (q (q (q (w 0x42015c02b0026 0x2ec01184ad075a 0x1b9c11080730032 0x175c01285cb0476) (w 0x62c2a380150a52 0xac00980010012 0x4c0008027000a 0x11c3238026800b)) (q (w 0x88a002c03f000a 0xabc56b40098122 0xfa400c4007800e 0x5614280388023) (w 0x25e2012c96510f1 0x10c43e402b8602 0x2c1a017c0130002 0x40f08bc50036))) (q (q (w 0x1632018c3070037 0x1040d34033814e 0x234451685d8806f 0x1cc15281590db2) (w 0x1742c6862d0246 0xa407681b90bce 0x2c4183833512ee 0x405a80030002)) (q (w 0x21c4384039800a 0x21ec316840b120e 0xcd415280010b1a 0x21fc3e0805d060e) (w 0x25dc076832106e6 0xc1c19a80050372 0x7f42e880030002 0x262c159892f0dbe)))) (q (q (q (w 0x77c2f382190072 0xc1c4bb802905a6 0x191c01d40398002 0x5c0e082eb0016) (w 0x88200bc30712ee 0xb4c00280170072 0x5e18383350052 0xe63e0807b10d5)) (q (w 0x19d4014854d002d 0x201a00bc307066a 0x400b88690642 0xac32386ba802f) (w 0x90c11d82350016 0x2f1200bc307002e 0x10aa015c3450682 0x14ac1fe8527076a))) (q (q (w 0x78400482170af2 0x14ba004c42f0056 0xc1c3728139010e 0xf637087c08077) (w 0xec0c084dd000d 0xac01885bb0012 0x7840a482ef1556 0x285c2c685df0dca)) (q (w 0x5c18380010152 0xae2003c2430482 0x6f404186e103ea 0x21fc3e080391206) (w 0x1fd4147882510e6 0xc00c80210086 0x259a001c001064e 0x41c00180098086))))) (q (q (q (q (w 0x13b40a4800102da 0x10c01e87f48007 0x175c2e580090042 0x89400080810006) (w 0x1934316826f0482 0x90c183828105e2 0x21c11d800b000e 0x76430640038022)) (q (w 0xda003c1cd0382 0x1c40b682af020a 0x27c400a8149076a 0x153429580070016) (w 0x1dc33a8307066a 0x3c0f0803303be 0xc19a8001023e 0x1e2938307002e))) (q (q (w 0x27c400a84dd0a5d 0x4d45dd4009810e 0x2bc297816d001a 0x7340e0860d0442) (w 0x1c043800916f2 0x3c2a681e10066 0x40018335023e 0x5c18389770cea)) (q (w 0xc0eb801e8007 0xe0168001002e 0x21fa003c43b169d 0x2602180130002) (w 0x2ffc00185df000d 0x1e1678195003a 0x10ba005c60f0aad 0x183c1b0400d8c1e)))) (q (q (q (w 0x5630780b28023 0x3a00bc60f160d 0x183c029400f8c1e 0x16002802e803f) (w 0xca00dc60f0035 0xc009402f8c1e 0xc1c28080108007 0xc64be80118026)) (q (w 0xe9a001c003004d 0xac2f340278002 0x4c00080028067 0x8601f8020806f) (w 0x163401782850021 0x174000800f03ae 0xc2007c035060e 0x7602e8001003a))) (q (q (w 0x174008802b000d 0x25f40008035003a 0x2cdc3be40078002 0x89453485ff03a6) (w 0xadc5fc80150b1a 0x161c00784ad004a 0x6400680270036 0x8401a830700ba)) (w 0x405d80230086 0x1c01680090a52 0x13 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581239),(1,1753270),(2,1761394),(3,16711688307),(4,126458267181171),(5,15705333875),(7,1053948428093350003),(9,192),(10,626472622134709627167352127603),(11,846776797584769139),(15,9335043396581362843763),(16,112),(17,1491025),(20,106665581338797),(22,1581230),(25,129205234172079),(26,252),(27,214),(33,55),(46,241),(58,139104060088490),(134,614090803558139166988571074728),(710,9335151511563211866284),(1018,15033876576),(1185,3514721),(1332,16443154602),(1532,139101174431920)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1872411 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (w 0x2fe40c6810d14d1 0x2c00780150b1a 0xa4003830700ba 0x10c43480350012) (w 0x1fd2003c001005a 0x1e1c4a185250a6e 0x7c2e584ed0bfa 0x784112801700ea)) (q (w 0x8401180070066 0x401a8307005a 0x140014007806e 0x980070002) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h31 h55 h59 h61 h79 h80 h93 h95 h119 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1872411 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3964 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1113 82),Z2014,Z2897⟩,⟨⟨Z318,Z4049,Z318,Z318⟩,(R u82 Z1323 82),Z2200,(R (R Z3199 u61 61) u64 64)⟩,⟨(R Z561 u79 79),(R u93 Z1527 93),Z2349,Z3602⟩,⟨(R u82 (R u65 Z864 65) 82),Z1796,(R (R Z2645 u119 119) u123 123),Z3828⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3981,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1180 u95 95) u119 119),Z2053,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z359,Z4084,Z359,Z359⟩,(R (R Z1392 u95 95) u123 123),Z2235,Z3325⟩,⟨Z615,(R u63 (R u31 Z1572 31) 63),Z2379,Z3661⟩,⟨Z950,Z1850,Z2691,Z3862⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4014,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1216,Z2096,Z2994⟩,⟨⟨(R u65 Z446 65),Z4117,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1425,Z2266,Z3399⟩,⟨Z690,(R u98 (R u65 Z1692 65) 98),(R u111 (R u80 Z2468 80) 111),Z3735⟩,⟨(R u82 Z998 82),Z1892,(R (R Z2747 u119 119) u125 125),Z3901⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4032,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1265,(R u98 Z2145 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z520,Z4148,Z520,Z520⟩,Z1445,Z2309,Z3489⟩,⟨(R u80 Z819 80),Z1751,(R u34 (R u18 Z2561 18) 34),Z3774⟩,⟨(R u93 Z1064 93),(R u98 Z1942 98),Z2788,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3969 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1129,Z2020,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z329,Z4068,Z329,Z329⟩,Z1337,(R u111 Z2207 111),Z3220⟩,⟨Z569,(R u93 Z1532 93),Z2363,Z3616⟩,⟨(R u82 Z902 82),(R u34 Z1810 34),Z2653,Z3832⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3987,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1191,Z2059,(R Z2963 u125 125)⟩,⟨⟨(R Z374 u16 16),Z4094,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1401,Z2241,Z3335⟩,⟨Z627,(R u31 Z1611 31),(R u127 (R u111 Z2420 111) 127),Z3680⟩,⟨Z960,Z1860,Z2695,Z3868⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4020,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1223,Z2106,Z3001⟩,⟨⟨(R u65 Z452 65),Z4128,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1429,Z2271,Z3439⟩,⟨(R u80 Z701 80),(R u34 (R Z1729 u2 2) 34),Z2499,Z3741⟩,⟨(R u82 Z1008 82),Z1901,(R (R Z2752 u119 119) u125 125),Z3909⟩⟩,⟨⟨⟨Z262,Z4037,Z262,Z262⟩,Z1277,(R u98 Z2154 98),Z3117⟩,⟨⟨Z530,Z4158,Z530,Z530⟩,(R u93 Z1481 93),(R u111 Z2317 111),Z3496⟩,⟨(R u80 Z823 80),Z1764,(R u98 (R u82 Z2587 82) 98),Z3789⟩,⟨Z1076,Z1958,Z2795,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3973 u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u31 Z1140 31),Z2028,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z342,Z4072,Z342,Z342⟩,(R u31 Z1352 31),Z2223,(R (R Z3225 u125 125) u128 128)⟩,⟨(R Z587 u16 16),(R u93 Z1536 93),Z2369,Z3632⟩,⟨(R u82 Z910 82),(R u98 Z1827 98),Z2665,Z3839⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3996,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1202,Z2067,Z2968⟩,⟨⟨(R u80 Z399 80),Z4102,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1410,Z2253,Z3342⟩,⟨(R u93 Z650 93),(R u80 Z1646 80),Z2435,Z3686⟩,⟨Z964,Z1868,Z2700,Z3876⟩⟩,⟨⟨⟨Z218,Z4024,Z218,Z218⟩,Z1227,Z2115,Z3015⟩,⟨⟨Z472,Z4135,Z472,Z472⟩,Z1436,Z2294,Z3456⟩,⟨Z722,(R u98 Z1735 98),Z2525,Z3759⟩,⟨Z1021,(R u34 Z1912 34),Z2762,Z3921⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4041,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1297 18),(R u98 Z2163 98),(R Z3121 u123 123)⟩,⟨Z542,(R (R (R u93 Z1496 93) u95 95) u125 125),Z2333,Z3524⟩,⟨(R u80 (R Z827 u79 79) 80),Z1779,(R (R Z2616 u55 55) u59 59),Z3805⟩,⟨(R u18 Z1089 18),(R (R Z1983 u47 47) u55 55),Z2805,Z3948⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3977 u79 79),Z88,Z88⟩,Z1167,Z2043,Z2946⟩,⟨⟨(R Z350 u79 79),Z4076,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1381,Z2229,Z3318⟩,⟨Z595,(R u63 (R u31 Z1560 31) 63),Z2375,Z3642⟩,⟨Z917,(R u98 Z1837 98),Z2680,Z3858⟩⟩,⟨⟨⟨Z146,Z4004,Z146,Z146⟩,Z1212,Z2077,Z2978⟩,⟨⟨(R u1 Z417 1),Z4109,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1415,Z2258,Z3385⟩,⟨(R u93 Z664 93),(R u34 (R u1 Z1666 1) 34),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3721⟩,⟨(R u18 Z981 18),Z1877,(R (R Z2726 u55 55) u61 61),Z3881⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4028,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1235,(R u34 Z2126 34),Z3085⟩,⟨⟨(R Z510 u66 66),Z4140,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1440,(R (R Z2302 u47 47) u61 61),Z3463⟩,⟨(R (R Z746 u16 16) u47 47),(R u98 Z1740 98),Z2541,Z3763⟩,⟨(R u93 Z1057 93),(R u98 Z1932 98),Z2781,Z3927⟩⟩,⟨⟨⟨Z308,Z4045,Z308,Z308⟩,(R u18 Z1308 18),(R (R Z2195 u47 47) u59 59),Z3195⟩,⟨Z554,Z1516,Z2342,Z3553⟩,⟨(R u18 (R u1 Z838 1) 18),Z1791,Z2636,Z3813⟩,⟨(R u82 Z1103 82),(R u111 Z1995 111),(R (R Z2880 u55 55) u64 64),Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3966 u79 79),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1115 82),Z2017,Z2898⟩,⟨⟨Z320,Z4065,Z320,Z320⟩,(R u82 Z1325 82),(R u111 Z2201 111),(R (R Z3200 u61 61) u64 64)⟩,⟨(R Z563 u79 79),(R u93 Z1528 93),Z2354,Z3609⟩,⟨(R u82 (R u65 Z866 65) 82),Z1798,(R (R Z2646 u119 119) u123 123),Z3829⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3982,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1181 u95 95) u119 119),Z2054,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z365,Z4086,Z365,Z365⟩,(R (R Z1393 u95 95) u123 123),Z2236,Z3327⟩,⟨Z618,(R u63 (R u31 Z1573 31) 63),(R u127 (R u111 Z2411 111) 127),Z3665⟩,⟨Z951,Z1852,Z2692,Z3863⟩⟩,⟨⟨⟨Z194,Z4016,Z194,Z194⟩,Z1217,Z2097,Z2995⟩,⟨⟨(R u65 Z447 65),Z4122,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1426,Z2268,Z3424⟩,⟨(R Z694 u16 16),(R u98 (R u65 Z1694 65) 98),(R u111 (R u80 Z2470 80) 111),Z3737⟩,⟨(R u82 Z999 82),Z1894,(R (R Z2748 u119 119) u125 125),Z3903⟩⟩,⟨⟨⟨Z244,Z4033,Z244,Z244⟩,(R u93 Z1268 93),(R u98 Z2148 98),Z3111⟩,⟨⟨Z521,Z4150,Z521,Z521⟩,Z1446,Z2311,Z3491⟩,⟨(R u80 Z820 80),Z1752,(R u98 (R u82 Z2577 82) 98),Z3784⟩,⟨Z1065,(R u98 Z1943 98),Z2789,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3970 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u31 Z1131 31),Z2021,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z330,Z4069,Z330,Z330⟩,Z1341,(R u111 Z2209 111),Z3221⟩,⟨Z580,(R u93 Z1533 93),Z2365,Z3617⟩,⟨(R u82 Z906 82),(R u34 Z1813 34),Z2654,Z3833⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3988,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1192,Z2063,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R Z377 u16 16),Z4096,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1402,Z2242,Z3337⟩,⟨Z633,(R (R Z1632 u16 16) u64 64),(R u127 (R u111 Z2422 111) 127),Z3682⟩,⟨Z961,Z1862,Z2696,Z3873⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4021,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1224,Z2109,Z3003⟩,⟨⟨Z455,Z4129,Z455,Z455⟩,Z1430,Z2275,Z3445⟩,⟨Z707,(R u98 Z1730 98),Z2511,Z3745⟩,⟨(R u82 Z1009 82),Z1903,Z2753,Z3911⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4038,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u93 Z1280 93),(R u98 Z2157 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z531,Z4163,Z531,Z531⟩,(R u93 Z1490 93),(R Z2327 u125 125),Z3500⟩,⟨(R u80 (R Z824 u79 79) 80),Z1765,Z2594,Z3791⟩,⟨(R u18 Z1077 18),Z1959,Z2799,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3974 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1156,Z2030,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z345,Z4073,Z345,Z345⟩,Z1369,Z2224,(R (R Z3226 u125 125) u128 128)⟩,⟨(R Z588 u16 16),Z1539,Z2370,Z3635⟩,⟨(R u82 Z912 82),(R u98 Z1828 98),Z2666,Z3840⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3998,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1203,Z2070,Z2971⟩,⟨⟨Z402,Z4104,Z402,Z402⟩,Z1412,Z2255,Z3368⟩,⟨(R u93 Z652 93),(R u80 Z1649 80),(R (R Z2456 u47 47) u64 64),Z3716⟩,⟨Z966,Z1872,(R (R Z2721 u55 55) u61 61),Z3877⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4025,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1228,Z2117,Z3016⟩,⟨⟨Z489,Z4136,Z489,Z489⟩,Z1437,(R (R Z2297 u47 47) u61 61),Z3458⟩,⟨(R u31 Z736 31),(R u98 Z1736 98),Z2537,Z3760⟩,⟨Z1023,(R u34 Z1916 34),Z2767,Z3922⟩⟩,⟨⟨⟨Z300,Z4042,Z300,Z300⟩,(R u18 Z1299 18),Z2170,(R (R Z3122 u123 123) u128 128)⟩,⟨Z546,(R (R (R u93 Z1497 93) u95 95) u125 125),Z2337,Z3525⟩,⟨(R u80 (R Z828 u79 79) 80),Z1780,(R (R Z2619 u55 55) u59 59),Z3806⟩,⟨(R u18 Z1093 18),(R (R Z1984 u47 47) u55 55),Z2859,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3978 u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1176 u95 95),Z2045,Z2947⟩,⟨⟨(R Z351 u79 79),Z4077,(R Z351 u79 79),(R Z351 u79 79)⟩,(R Z1388 u95 95),Z2230,Z3319⟩,⟨(R u80 Z598 80),(R u63 (R u31 Z1562 31) 63),Z2376,Z3651⟩,⟨Z938,(R u98 Z1839 98),Z2681,Z3859⟩⟩,⟨⟨⟨Z159,Z4008,Z159,Z159⟩,Z1213,Z2080,Z2989⟩,⟨⟨(R u65 Z440 65),Z4110,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1421,Z2259,Z3392⟩,⟨(R Z666 u79 79),(R u34 (R u1 Z1668 1) 34),(R (R Z2461 u16 16) u64 64),Z3722⟩,⟨(R u18 Z983 18),Z1881,Z2732,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4029,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1256 u29 29),(R u34 Z2128 34),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z512,Z4142,Z512,Z512⟩,Z1441,(R u111 Z2303 111),Z3464⟩,⟨(R u80 Z814 80),(R u98 Z1742 98),(R u34 (R u18 Z2551 18) 34),Z3764⟩,⟨(R u93 Z1058 93),(R u98 Z1936 98),Z2782,Z3929⟩⟩,⟨⟨⟨Z309,Z4046,Z309,Z309⟩,(R u82 Z1316 82),(R (R Z2196 u47 47) u59 59),Z3196⟩,⟨Z558,Z1519,Z2343,Z3560⟩,⟨(R u18 (R u1 Z840 1) 18),Z1792,(R (R Z2641 u119 119) u123 123),Z3823⟩,⟨(R u82 Z1107 82),(R u111 Z2002 111),(R (R Z2881 u55 55) u64 64),(R Z3961 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3967 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1120 82),Z2018,Z2901⟩,⟨⟨Z323,Z4066,Z323,Z323⟩,(R u82 Z1329 82),(R u111 Z2203 111),(R (R Z3201 u61 61) u64 64)⟩,⟨(R Z564 u79 79),(R u93 Z1529 93),Z2358,Z3613⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1800 34),Z2647,Z3830⟩⟩,⟨⟨⟨Z113,Z3983,Z113,Z113⟩,Z1182,Z2056,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z366,Z4088,Z366,Z366⟩,Z1394,Z2239,Z3328⟩,⟨Z622,(R u31 (R Z1574 u29 29) 31),(R u127 (R u111 Z2414 111) 127),Z3670⟩,⟨Z952,Z1854,Z2693,Z3864⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4017,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1218,Z2100,Z2997⟩,⟨⟨(R u65 Z449 65),Z4124,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1427,Z2269,Z3434⟩,⟨(R Z695 u16 16),(R u98 (R u65 Z1695 65) 98),(R u80 Z2476 80),Z3738⟩,⟨(R u82 Z1000 82),Z1898,(R (R Z2750 u119 119) u125 125),Z3905⟩⟩,⟨⟨⟨Z249,Z4035,Z249,Z249⟩,(R u93 Z1273 93),(R u98 Z2151 98),Z3112⟩,⟨⟨Z522,Z4152,Z522,Z522⟩,(R u93 Z1478 93),(R u111 Z2313 111),Z3493⟩,⟨(R u80 Z821 80),Z1754,(R u98 (R u82 Z2583 82) 98),Z3786⟩,⟨(R u93 Z1069 93),(R u98 Z1948 98),Z2793,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3971 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u31 Z1134 31),Z2025,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z332,Z4070,Z332,Z332⟩,(R u31 Z1342 31),(R u111 Z2214 111),Z3222⟩,⟨Z581,(R u93 Z1534 93),Z2367,Z3619⟩,⟨(R u82 Z907 82),Z1824,Z2655,Z3835⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3992,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1198,Z2064,Z2965⟩,⟨⟨(R Z378 u16 16),Z4098,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1404,Z2243,Z3339⟩,⟨(R Z639 u29 29),Z1643,(R u127 (R u111 Z2425 111) 127),Z3683⟩,⟨Z962,Z1866,Z2697,Z3874⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4022,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1225,Z2112,Z3004⟩,⟨⟨Z460,Z4132,Z460,Z460⟩,Z1432,Z2276,Z3446⟩,⟨(R u80 Z713 80),(R u98 Z1731 98),Z2512,Z3756⟩,⟨(R u82 Z1011 82),Z1904,Z2755,Z3914⟩⟩,⟨⟨⟨(R Z273 u2 2),Z4039,(R Z273 u2 2),(R Z273 u2 2)⟩,Z1285,(R u98 Z2158 98),(R (R Z3119 u123 123) u128 128)⟩,⟨Z533,(R (R u93 Z1494 93) u95 95),Z2329,Z3505⟩,⟨(R u80 (R Z825 u79 79) 80),Z1769,Z2597,Z3801⟩,⟨(R u18 Z1082 18),(R (R Z1979 u47 47) u55 55),Z2802,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3975 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1158,Z2031,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R Z347 u79 79),Z4074,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1370,Z2226,(R (R Z3227 u125 125) u128 128)⟩,⟨(R Z590 u16 16),Z1541,Z2371,Z3639⟩,⟨(R u82 Z914 82),(R u98 Z1829 98),Z2678,Z3848⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4000,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1210,Z2074,Z2972⟩,⟨⟨Z406,Z4105,Z406,Z406⟩,Z1413,Z2256,Z3380⟩,⟨(R u93 Z654 93),(R (R Z1654 u95 95) u128 128),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3718⟩,⟨Z967,Z1874,(R (R Z2722 u55 55) u61 61),Z3878⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4026,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1231,(R u34 Z2119 34),Z3017⟩,⟨⟨(R Z507 u66 66),Z4137,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1438,(R (R Z2299 u47 47) u61 61),Z3460⟩,⟨(R u31 Z738 31),(R u98 Z1737 98),Z2538,Z3761⟩,⟨(R Z1044 u29 29),(R u34 Z1918 34),Z2768,Z3923⟩⟩,⟨⟨⟨Z305,Z4043,Z305,Z305⟩,(R u18 Z1303 18),(R (R Z2191 u47 47) u59 59),Z3177⟩,⟨Z547,(R (R (R u93 Z1499 93) u95 95) u125 125),Z2339,Z3534⟩,⟨(R u18 (R u1 Z833 1) 18),Z1782,(R (R Z2620 u55 55) u59 59),Z3808⟩,⟨(R u18 Z1095 18),(R u111 Z1986 111),Z2872,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3979 u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1177 u95 95) u119 119),Z2047,Z2948⟩,⟨⟨Z353,Z4078,Z353,Z353⟩,(R (R Z1389 u95 95) u123 123),Z2231,Z3321⟩,⟨(R u80 Z604 80),(R u63 (R u31 Z1563 31) 63),Z2377,Z3652⟩,⟨Z948,(R u98 Z1840 98),Z2682,Z3860⟩⟩,⟨⟨⟨Z173,Z4010,Z173,Z173⟩,Z1214,Z2083,Z2990⟩,⟨⟨(R u65 Z441 65),Z4113,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1423,Z2261,Z3395⟩,⟨Z671,(R u34 (R u1 Z1669 1) 34),(R u111 Z2462 111),Z3724⟩,⟨(R u18 Z985 18),Z1886,Z2733,Z3899⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4030,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u93 Z1262 93),(R u34 Z2131 34),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z518,Z4144,Z518,Z518⟩,Z1443,(R u111 Z2306 111),Z3467⟩,⟨(R u80 Z815 80),(R u98 (R Z1745 u66 66) 98),(R u34 (R u18 Z2557 18) 34),Z3765⟩,⟨Z1059,(R u98 Z1937 98),Z2783,Z3931⟩⟩,⟨⟨⟨Z310,Z4047,Z310,Z310⟩,(R u82 Z1319 82),(R u111 Z2197 111),Z3197⟩,⟨(R Z559 u79 79),Z1520,Z2345,Z3582⟩,⟨(R u82 (R u65 Z859 65) 82),Z1794,(R (R Z2642 u119 119) u123 123),Z3826⟩,⟨(R u82 Z1108 82),(R Z2007 u119 119),(R (R Z2883 u55 55) u64 64),(R Z3962 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3968 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1121 82),Z2019,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z326,Z4067,Z326,Z326⟩,(R u82 Z1332 82),Z2205,(R Z3203 u64 64)⟩,⟨Z565,(R u93 Z1530 93),Z2361,Z3614⟩,⟨(R u82 Z901 82),(R u34 Z1802 34),Z2652,Z3831⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3984,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1189,Z2057,(R Z2962 u123 123)⟩,⟨⟨Z369,Z4090,Z369,Z369⟩,Z1397,Z2240,Z3333⟩,⟨Z625,Z1606,(R u127 (R u111 Z2416 111) 127),Z3675⟩,⟨Z953,Z1855,Z2694,Z3866⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4019,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1222,Z2102,Z2998⟩,⟨⟨(R u65 Z450 65),Z4126,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1428,Z2270,Z3437⟩,⟨(R Z697 u16 16),(R u34 Z1719 34),Z2488,Z3739⟩,⟨(R u82 Z1007 82),Z1900,(R Z2751 u125 125),Z3906⟩⟩,⟨⟨⟨Z261,Z4036,Z261,Z261⟩,(R u93 Z1274 93),(R u98 Z2152 98),Z3113⟩,⟨⟨Z525,Z4156,Z525,Z525⟩,(R u93 Z1479 93),(R u111 Z2315 111),Z3495⟩,⟨(R u80 Z822 80),Z1763,(R u98 (R u82 Z2586 82) 98),Z3787⟩,⟨Z1072,(R u98 Z1950 98),Z2794,(R Z3940 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3972 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u31 Z1137 31),Z2027,Z2912⟩,⟨⟨Z336,Z4071,Z336,Z336⟩,(R u31 Z1346 31),(R Z2220 u123 123),(R (R Z3224 u125 125) u128 128)⟩,⟨(R Z586 u16 16),(R u93 Z1535 93),Z2368,Z3620⟩,⟨(R u82 Z909 82),(R u98 Z1826 98),Z2664,Z3837⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3994,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1201,Z2065,Z2966⟩,⟨⟨(R u80 Z388 80),Z4100,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1407,Z2252,Z3341⟩,⟨(R Z644 u29 29),(R u80 Z1644 80),(R u111 (R Z2430 u79 79) 111),Z3684⟩,⟨Z963,Z1867,Z2699,Z3875⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4023,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1226,Z2114,Z3013⟩,⟨⟨Z471,Z4134,Z471,Z471⟩,Z1433,Z2281,Z3452⟩,⟨Z716,(R u98 Z1732 98),Z2513,Z3758⟩,⟨(R u82 Z1012 82),Z1905,Z2757,(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4040,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1288,(R u98 Z2160 98),(R (R Z3120 u123 123) u128 128)⟩,⟨Z541,(R (R (R u93 Z1495 93) u95 95) u125 125),Z2332,Z3517⟩,⟨(R u80 (R Z826 u79 79) 80),Z1778,(R (R Z2615 u55 55) u59 59),Z3803⟩,⟨(R u18 Z1087 18),(R (R Z1982 u47 47) u55 55),Z2804,Z3946⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z3976 u79 79),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1161,Z2040,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R Z348 u79 79),Z4075,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1375,Z2228,Z3317⟩,⟨(R u80 Z592 80),Z1552,Z2374,Z3641⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1836 98),Z2679,Z3854⟩⟩,⟨⟨⟨Z139,Z4002,Z139,Z139⟩,Z1211,Z2076,Z2977⟩,⟨⟨(R u1 Z414 1),Z4107,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1414,Z2257,Z3384⟩,⟨(R u93 Z663 93),(R u34 (R u1 Z1663 1) 34),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3719⟩,⟨Z970,Z1875,(R (R Z2724 u55 55) u61 61),Z3879⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4027,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1234,(R u34 Z2122 34),Z3071⟩,⟨⟨(R Z509 u66 66),Z4139,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1439,(R (R Z2300 u47 47) u61 61),Z3462⟩,⟨(R u31 Z741 31),(R u98 Z1739 98),Z2539,Z3762⟩,⟨(R u93 Z1051 93),Z1929,Z2778,Z3925⟩⟩,⟨⟨⟨Z307,Z4044,Z307,Z307⟩,(R u18 Z1306 18),(R (R Z2193 u47 47) u59 59),Z3194⟩,⟨Z548,Z1500,Z2341,Z3546⟩,⟨(R u18 (R u1 Z836 1) 18),Z1789,Z2624,Z3810⟩,⟨Z1100,(R u111 Z1993 111),Z2878,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z3980 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1179 u95 95) u119 119),Z2051,Z2958⟩,⟨⟨Z356,Z4080,Z356,Z356⟩,(R (R Z1390 u95 95) u123 123),Z2233,Z3323⟩,⟨(R u80 Z610 80),(R u63 (R u31 Z1571 31) 63),Z2378,Z3656⟩,⟨Z949,(R u98 Z1841 98),Z2690,Z3861⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4012,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1215,Z2093,Z2992⟩,⟨⟨(R u65 Z443 65),Z4115,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1424,Z2265,Z3397⟩,⟨Z676,(R u98 (R u65 Z1689 65) 98),(R u111 (R u80 Z2465 80) 111),Z3733⟩,⟨(R u82 Z997 82),Z1888,Z2736,Z3900⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4031,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1264,(R u34 Z2137 34),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z519,Z4146,Z519,Z519⟩,Z1444,Z2307,Z3488⟩,⟨(R u80 Z817 80),Z1746,(R u34 (R u18 Z2560 18) 34),Z3773⟩,⟨(R u93 Z1063 93),(R u98 Z1938 98),Z2787,Z3933⟩⟩,⟨⟨⟨Z315,Z4048,Z315,Z315⟩,(R u82 Z1322 82),Z2198,(R (R Z3198 u61 61) u64 64)⟩,⟨(R Z560 u79 79),(R Z1521 u29 29),Z2348,Z3601⟩,⟨(R u82 (R u65 Z862 65) 82),Z1795,(R Z2644 u123 123),Z3827⟩,⟨(R u82 Z1109 82),Z2011,(R (R Z2884 u55 55) u64 64),(R Z3963 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
