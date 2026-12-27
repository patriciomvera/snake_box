import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2457767 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 12416622771) (lf 120410684874907) (lf 3219847)) (node (lf 10671562903) (lf 8389107757) (lf 62129454243913) (lf 16644292638)) (node (lf 87971601793174) (lf 50033081278475) (lf 9298276040562678857908) (lf 131956025983066)) (node (lf 10994520700901422022666) (lf 133605092925651) (lf 3522871) (lf 10994520700901422022666))) (node (node (lf 1812062219) (lf 11437260579666835849238) (lf 121510733389981) (lf 119856431841296)) (node (lf 7969822190145161576584) (lf 4094107681) (lf 129758144512170) (lf 1425509)) (node (lf 123705863954589) (lf 14027432139) (lf 1139544861982818492) (lf 16241279077)) (node (lf 12684992683) (lf 14832804051) (lf 3342661) (lf 12684992683))) (node (node (lf 114908697043081) (lf 101717107974297) (lf 15101304993) (lf 15033630744)) (node (lf 102815008792731) (lf 1876173) (lf 62129722695729) (lf 138550679928886)) (node (lf 1417385) (lf 114912858300615) (lf 3350935) (lf 16913465468)) (node (lf 1450033) (lf 119311441748119) (lf 3473755) (lf 1450033))) (node (node (lf 5570453523) (lf 103916399648939) (lf 958565) (lf 138548935098396)) (node (lf 121506572181645) (lf 7047028807) (lf 134706483716307) (lf 126457662455886)) (node (lf 15503646887) (lf 132506252353743) (lf 3178789) (lf 15503646887)) (node (lf 63225878470707) (lf 136903762043033) (lf 3457387) (lf 63225878470707)))) (node (node (node (lf 1368215) (lf 12685090997) (lf 120410617757850) (lf 3359103)) (node (lf 118209782161559) (lf 103916399599773) (lf 136904835670185) (lf 1835043)) (node (lf 1318945) (lf 129206509478091) (lf 16712016089) (lf 1876192)) (node (lf 129205167038635) (lf 133055269994707) (lf 3506491) (lf 129205167038635))) (node (node (lf 5033385995) (lf 828762948696850582) (lf 9298167940976811344076) (lf 128652524994576)) (node (lf 50029859676187) (lf 1441185969645944864) (lf 68727060930667) (lf 16241770610)) (node (lf 123705863938201) (lf 14832771277) (lf 2072817) (lf 16912449637)) (node (lf 11879686285) (lf 16443449557) (lf 3457359) (lf 11879686285))) (node (node (lf 114910844559497) (lf 136901614297241) (lf 1013430876934635680) (lf 16644243480)) (node (lf 102265185861787) (lf 56630687948871) (lf 1657386792259289136) (lf 15369453626)) (node (lf 1876149) (lf 13960339654) (lf 3547567) (lf 1876149)) (node (lf 7583703057) (lf 118761685827734) (lf 3342685) (lf 7583703057))) (node (node (lf 99516339658901) (lf 103366643826858) (lf 2007269) (lf 102265185058846)) (node (lf 8117414157133615939724) (lf 14564270279) (lf 134156727894194) (lf 16644685902)) (node (lf 7046832169) (lf 123709085524113) (lf 3326245) (lf 7046832169)) (node (lf 102816619602099) (lf 136904298930329) (lf 3457393) (lf 102816619602099)))) (node (node (node (lf 10268844169) (lf 16443220149) (lf 68725718605853) (lf 3473791)) (node (lf 14429905047) (lf 1135011022027194524) (lf 59930564976683) (lf 2031651)) (node (lf 2214846489) (lf 128656686547147) (lf 2072701) (lf 16242180210)) (node (lf 128655344107691) (lf 5973385299) (lf 3408193) (lf 128655344107691))) (node (node (lf 112710479126669) (lf 101167352037526) (lf 6376087639) (lf 85772107743256)) (node (lf 50029859659795) (lf 614467) (lf 139104127639757) (lf 113261912113206)) (node (lf 1008894837821505680) (lf 15906480269) (lf 1974497) (lf 16644882534)) (node (lf 15906218125) (lf 1761367) (lf 3424599) (lf 15906218125))) (node (node (lf 936845489248239752) (lf 1116994424494424216) (lf 106994141370980030466244642) (lf 102265050841116)) (node (lf 1286173) (lf 127008023060679) (lf 16174948529) (lf 138550948364346)) (node (lf 100617059377319) (lf 62127843434569) (lf 3244315) (lf 100617059377319)) (node (lf 132503030849705) (lf 123709622509781) (lf 3309923) (lf 132503030849705))) (node (node (lf 1237015) (lf 1548349) (lf 1612345298024710182) (lf 119857371365406)) (node (lf 18144022454287) (lf 14027399305) (lf 68727329415253) (lf 14362124374)) (node (lf 12416589993) (lf 1728595) (lf 3244331) (lf 12416589993)) (node (lf 102266796671155) (lf 51133398278219) (lf 3473779) (lf 102266796671155)))) (node (node (node (lf 13490135177) (lf 31339772796951) (lf 123709890977949) (lf 85771570872336)) (node (lf 6789122479188201341064) (lf 4228341815) (lf 1630361895557480490) (lf 13825851470)) (node (lf 2214830097) (lf 6241755211) (lf 1711436585663037500) (lf 15704342629)) (node (lf 3020251149) (lf 7852466261) (lf 3178821) (lf 3020251149))) (node (node (lf 43432789811215) (lf 3825655849) (lf 6376054815) (lf 102264782405656)) (node (lf 50031738707987) (lf 1679561) (lf 9298240007368016167084) (lf 126456051843126)) (node (lf 352291) (lf 12322848423588720623686) (lf 3227907) (lf 138554169589866)) (node (lf 96768768688294) (lf 12617996333166656897046) (lf 3342681) (lf 96768768688294))) (node (node (lf 3422740499) (lf 11584834534455804051498) (lf 133056612303075) (lf 15369207836)) (node (lf 121506840682651) (lf 15503843527) (lf 63228563054643) (lf 117661569302606)) (node (lf 127005875314855) (lf 114912858316945) (lf 3359007) (lf 127005875314855)) (node (lf 1080961228892078224) (lf 136904298930391) (lf 3457383) (lf 1080961228892078224))) (node (node (lf 30238650327059) (lf 8389107771) (lf 127558852821158) (lf 126454441230366)) (node (lf 86441664369572614550798350) (lf 1663051) (lf 136905641320661) (lf 14630559834)) (node (lf 15637749897) (lf 50033618214931) (lf 3326259) (lf 15637749897)) (node (lf 3825639475) (lf 12765570287955624935450) (lf 3342709) (lf 3825639475))))) (node (node (node (node (lf 1237129) (lf 12685058227) (lf 120960977617098) (lf 3375485)) (node (lf 118208171548823) (lf 8389107741) (lf 13282160193960214593576) (lf 138549069316126)) (node (lf 10738720922) (lf 58829979607051) (lf 16712114393) (lf 16644784218)) (node (lf 10994736873683535806474) (lf 133605361361107) (lf 3359035) (lf 10994736873683535806474))) (node (node (lf 2885804043) (lf 11437260579116744491030) (lf 139103053766813) (lf 15033565200)) (node (lf 7969822190145161560200) (lf 3825606689) (lf 129758144315562) (lf 1876142)) (node (lf 88521357598865) (lf 14832738507) (lf 778303) (lf 16242221170)) (node (lf 11611234445) (lf 16443416787) (lf 3244363) (lf 11611234445))) (node (node (lf 114910844559501) (lf 136901614297269) (lf 15101272273) (lf 15369175064)) (node (lf 120407194837147) (lf 125358554317000) (lf 1657386792527921232) (lf 113262180548666)) (node (lf 1482921) (lf 114363102478534) (lf 3449251) (lf 1482921)) (node (lf 7583703085) (lf 118211661586583) (lf 3490139) (lf 7583703085))) (node (node (lf 15944596496403) (lf 103916399648923) (lf 1876195) (lf 10603487262)) (node (lf 6936696433977169445004) (lf 5973352521) (lf 134706483585203) (lf 128656685744206)) (node (lf 3288670247) (lf 123709085573265) (lf 3227941) (lf 3288670247)) (node (lf 92484965266054652776169490) (lf 123709622493337) (lf 3539307) (lf 92484965266054652776169490)))) (node (node (node (lf 1630359) (lf 12416622741) (lf 1810525) (lf 3383707)) (node (lf 12282224791) (lf 139100906021037) (lf 8855486620552901755048) (lf 15435874339)) (node (lf 18144022470681) (lf 129207314784459) (lf 16712016057) (lf 15436873830)) (node (lf 129205167055019) (lf 133055538430163) (lf 3522875) (lf 129205167055019))) (node (node (lf 15944059559947) (lf 101167352135846) (lf 9298167940976811344028) (lf 131951059927056)) (node (lf 50029725442067) (lf 1441185969377509408) (lf 68726792478765) (lf 2031790)) (node (lf 123705863938193) (lf 15906513101) (lf 2072801) (lf 16913309820)) (node (lf 15906250925) (lf 16443482325) (lf 3490127) (lf 15906250925))) (node (node (lf 114910844690577) (lf 136901614280857) (lf 1859683) (lf 138548666662936)) (node (lf 119857371906203) (lf 118211393167559) (lf 16175177905) (lf 128655343566906)) (node (lf 125356406571176) (lf 13893189830) (lf 3383707) (lf 125356406571176)) (node (lf 97318524526737) (lf 118211594469526) (lf 3318163) (lf 97318524526737))) (node (node (lf 117108525703317) (lf 103366643826842) (lf 1892455) (lf 10603749406)) (node (lf 8117414157133615890572) (lf 15638012103) (lf 134156727763122) (lf 138552290541646)) (node (lf 11879653543) (lf 132506252353681) (lf 3162407) (lf 11879653543)) (node (lf 133602945179827) (lf 136903761928345) (lf 3482023) (lf 133602945179827)))) (node (node (node (lf 11342585993) (lf 9002857885867424759956) (lf 12839352759550854397980) (lf 3506559)) (node (lf 963870386419859607) (lf 516155) (lf 1630362445917470794) (lf 16912449571)) (node (lf 2214846481) (lf 128657491853515) (lf 68727329366109) (lf 2031840)) (node (lf 1417261) (lf 6241820755) (lf 3473729) (lf 1417261))) (node (node (lf 94568470151309) (lf 100617260679318) (lf 6376087631) (lf 86871619387416)) (node (lf 32437673615371) (lf 680003) (lf 139104127639725) (lf 117659958689846)) (node (lf 1008894837821472912) (lf 8707854109071898132620) (lf 138555110064352) (lf 138553901154406)) (node (lf 8707709976289488486540) (lf 52232641470487) (lf 3490135) (lf 8707709976289488486540))) (node (node (lf 936845490254913676) (lf 1531963) (lf 133606435250403) (lf 113260167282716)) (node (lf 85835946946058649289785356) (lf 14430052551) (lf 1990771) (lf 1835075)) (node (lf 11745435815) (lf 62127843434513) (lf 3277083) (lf 11745435815)) (node (lf 132503030849681) (lf 136903762043093) (lf 3342691) (lf 132503030849681))) (node (node (lf 30238650343447) (lf 4094124085) (lf 128108608643271) (lf 15033679902)) (node (lf 18144022421519) (lf 15638143177) (lf 68727329415221) (lf 128657222615126)) (node (lf 11879653513) (lf 50033618231379) (lf 3309867) (lf 11879653513)) (node (lf 133053122248883) (lf 50033349713947) (lf 3178869) (lf 133053122248883)))) (node (node (node (lf 92919001391241) (lf 31339772698647) (lf 139103053766869) (lf 86871082516496)) (node (lf 7969714099905612644488) (lf 4228341791) (lf 130307900137643) (lf 14362722390)) (node (lf 2214797329) (lf 7315497035) (lf 1711436585662906428) (lf 15705350250)) (node (lf 7315234859) (lf 7852499029) (lf 3195205) (lf 7315234859))) (node (node (lf 43432789794827) (lf 3825655833) (lf 6375989279) (lf 113259898847256)) (node (lf 50031738707979) (lf 1745097) (lf 8855504637150434525356) (lf 128655075131446)) (node (lf 417827) (lf 12322848423588720623630) (lf 3260675) (lf 16644964464)) (node (lf 11812593834) (lf 12617996333166656798742) (lf 3359067) (lf 11812593834))) (node (node (lf 5570224147) (lf 11584834534455804051482) (lf 827491) (lf 128653330300956)) (node (lf 103914386186389) (lf 15503909063) (lf 1666395641519816786) (lf 119860592590926)) (node (lf 12282355879) (lf 123709085573321) (lf 3408159) (lf 12282355879)) (node (lf 1466419) (lf 123709622509721) (lf 3342697) (lf 1466419))) (node (node (lf 47830836371475) (lf 68723570860085) (lf 127558852591782) (lf 128653464518686)) (node (lf 86441664369572614550765582) (lf 50033081294923) (lf 136905641320629) (lf 15369715802)) (node (lf 8560118009301034123400) (lf 63227757748243) (lf 3359031) (lf 8560118009301034123400)) (node (lf 7852171315) (lf 12765570287405265141786) (lf 3252619) (lf 7852171315))))) (node (node (node (node (lf 1368201) (lf 12148170901) (lf 120960977617050) (lf 3391869)) (node (lf 12282175639) (lf 103916399665309) (lf 136905372803303) (lf 1425443)) (node (lf 10738720918) (lf 99740291233316286277107722) (lf 16712114361) (lf 138553095848026)) (node (lf 102816082665643) (lf 133605361377491) (lf 3391803) (lf 102816082665643))) (node (node (lf 5033287691) (lf 101717107957927) (lf 123709890928797) (lf 15369109520)) (node (lf 1269787) (lf 1441185969646010416) (lf 129207784521898) (lf 15436464230)) (node (lf 123705863954585) (lf 15906480331) (lf 25636356158) (lf 2031717)) (node (lf 15906218155) (lf 14295916693) (lf 3342667) (lf 15906218155))) (node (node (lf 97317584773257) (lf 101717107875993) (lf 15101272225) (lf 126454038577176)) (node (lf 120409073885339) (lf 1630279) (lf 1657386792527921200) (lf 119859250413626)) (node (lf 1876137) (lf 114363102478534) (lf 3482023) (lf 1876137)) (node (lf 3288670225) (lf 118761685926086) (lf 3539291) (lf 3288670225))) (node (node (lf 29139004497941) (lf 103916399583387) (lf 1908965) (lf 11678236702)) (node (lf 8117288054694580748428) (lf 7047094345) (lf 133605898215603) (lf 131955220676686)) (node (lf 3825541159) (lf 132505178595473) (lf 3260709) (lf 3825541159)) (node (lf 92487031301390908245950482) (lf 136903762026649) (lf 3285391) (lf 92487031301390908245950482)))) (node (node (node (lf 1630375) (lf 16443187381) (lf 68725718605909) (lf 3408255)) (node (lf 14429708439) (lf 139100906021021) (lf 9150666052578913616040) (lf 15704342563)) (node (lf 2214846493) (lf 129207314800843) (lf 136904835801273) (lf 15705309290)) (node (lf 102266259734699) (lf 133055538446547) (lf 3350935) (lf 102266259734699))) (node (node (lf 24740957921293) (lf 101167352135830) (lf 9298167940976811278492) (lf 16644177936)) (node (lf 50031738724379) (lf 1441184869865881632) (lf 68727060930637) (lf 16912859260)) (node (lf 123705863905425) (lf 14027432077) (lf 2040049) (lf 128658296356966)) (node (lf 12684992653) (lf 14832803989) (lf 3342675) (lf 12684992653))) (node (node (lf 792721505079361672) (lf 136901614182553) (lf 63229100089443) (lf 86871887822876)) (node (lf 119859250954395) (lf 127007486189767) (lf 16175145169) (lf 131953878499386)) (node (lf 1368103) (lf 1712209) (lf 3244303) (lf 1368103)) (node (lf 132503030849709) (lf 1777753) (lf 3514795) (lf 132503030849709))) (node (node (lf 116560313385109) (lf 103366643761306) (lf 1612345848116297798) (lf 113260301500446)) (node (lf 1302559) (lf 14564335817) (lf 133605831098546) (lf 119861129461846)) (node (lf 12416524455) (lf 8855378520966094717072) (lf 3309863) (lf 12416524455)) (node (lf 133603213615283) (lf 9150593986187708924056) (lf 3391859) (lf 133603213615283)))) (node (node (node (lf 13490069641) (lf 1499191) (lf 123709890978005) (lf 3539327)) (node (lf 1253401) (lf 516151) (lf 1630362445917470762) (lf 12215238710)) (node (lf 18143888220177) (lf 128657491869899) (lf 68727329366077) (lf 16913268860)) (node (lf 3288703019) (lf 7852433491) (lf 3522881) (lf 3288703019))) (node (node (lf 112161729937549) (lf 1515577) (lf 6376087583) (lf 11678187544)) (node (lf 50029859659787) (lf 811075) (lf 130307900154029) (lf 119858981978166)) (node (lf 1008894837687255184) (lf 1695823) (lf 3162371) (lf 131957099724906)) (node (lf 97318524510375) (lf 52232641372183) (lf 3178841) (lf 97318524510375))) (node (node (lf 936845490254913672) (lf 33539064487979) (lf 128658297356515) (lf 119857237147676)) (node (lf 85837127663781805736280084) (lf 127008023109831) (lf 64329148555315) (lf 15704342595)) (node (lf 127005338443943) (lf 123709085573325) (lf 3375389) (lf 127005338443943)) (node (lf 132503030800529) (lf 119311441764505) (lf 3408231) (lf 132503030800529))) (node (node (lf 47830836387863) (lf 4094124077) (lf 127008828350631) (lf 10604027934)) (node (lf 17044242358287) (lf 15638012041) (lf 13724904574675183108148) (lf 16644751446)) (node (lf 15637815465) (lf 63227757764691) (lf 3162419) (lf 15637815465)) (node (lf 133053390684339) (lf 12765570287955625001034) (lf 3277173) (lf 133053390684339)))) (node (node (node (lf 110511187435657) (lf 11437260579666835947558) (lf 121510733455517) (lf 100065222246416)) (node (lf 7969822190145161576596) (lf 4228309023) (lf 129207851638955) (lf 14631157850)) (node (lf 88521357631641) (lf 6241787981) (lf 1711436585126035516) (lf 16107044965)) (node (lf 7315267629) (lf 6241820693) (lf 3227973) (lf 7315267629))) (node (node (lf 1216014781417381898) (lf 3825639449) (lf 15101305049) (lf 117657945423896)) (node (lf 85232590831888008332066826) (lf 1876169) (lf 9298240007367613317292) (lf 131953610063926)) (node (lf 811043) (lf 12322848423588720590862) (lf 3293443) (lf 138554572243056)) (node (lf 11812593830) (lf 12617996332616565440534) (lf 3391835) (lf 11812593830))) (node (node (lf 3422773267) (lf 11584834534455803985946) (lf 860261) (lf 131951865233436)) (node (lf 121506572230805) (lf 1646665) (lf 1666395641519816754) (lf 15034073166)) (node (lf 127005875364007) (lf 132505178595529) (lf 3490079) (lf 127005875364007)) (node (lf 32439284441139) (lf 136903762043081) (lf 3359083) (lf 32439284441139))) (node (node (lf 47832446984211) (lf 68723570860061) (lf 127008761233574) (lf 131951999451166)) (node (lf 86441664369572064459407374) (lf 58829174317131) (lf 139104664576181) (lf 126458467762266)) (node (lf 1400875) (lf 102158438020455122562727954) (lf 3408183) (lf 1400875)) (node (lf 7852204085) (lf 121510733439179) (lf 3449251) (lf 7852204085))))) (node (node (node (node (lf 1630345) (lf 16443154611) (lf 120960977551514) (lf 3416479)) (node (lf 14429659287) (lf 139100906021045) (lf 136904835915945) (lf 14630469667)) (node (lf 10671571094) (lf 120410416455883) (lf 136905641107641) (lf 1835109)) (node (lf 129204361732267) (lf 119861130461395) (lf 3440955) (lf 129204361732267))) (node (node (lf 2885902347) (lf 100617327796375) (lf 123709890863261) (lf 126453501706256)) (node (lf 32437673631771) (lf 1441185969646010400) (lf 1941613) (lf 15704899690)) (node (lf 123705863954577) (lf 13758980237) (lf 2072825) (lf 2031845)) (node (lf 12685025453) (lf 14832836821) (lf 3440975) (lf 12685025453))) (node (node (lf 114909770817673) (lf 136901614297257) (lf 15101206689) (lf 128653061865496)) (node (lf 120409073901723) (lf 47834058006599) (lf 1657386792527724592) (lf 15033909306)) (node (lf 1482925) (lf 13960339658) (lf 3514795) (lf 1482925)) (node (lf 7583703081) (lf 118761685926038) (lf 3244381) (lf 7583703081))) (node (node (lf 10182981059645284720658) (lf 102816351084699) (lf 1941733) (lf 100066161770526)) (node (lf 8117414157133615939732) (lf 14027399367) (lf 134156727894226) (lf 133054732320846)) (node (lf 3825606697) (lf 123709085556881) (lf 3309861) (lf 3825606697)) (node (lf 92487031319405306755432466) (lf 123709622395033) (lf 3375473) (lf 92487031319405306755432466)))) (node (node (node (lf 108862792450184) (lf 12685058197) (lf 68725718605901) (lf 3441023)) (node (lf 118209782210711) (lf 1135011022429913260) (lf 1925227) (lf 16107044899)) (node (lf 18144022437905) (lf 119860593524939) (lf 1121530463204868280) (lf 16107962480)) (node (lf 128654538801323) (lf 1744981) (lf 3375425) (lf 128654538801323))) (node (node (lf 95118293082253) (lf 828762948696850582) (lf 9298154428528259072156) (lf 138548129792016)) (node (lf 32437673615379) (lf 581699) (lf 132507057873101) (lf 102266795671606)) (node (lf 1008894837821505688) (lf 15906611405) (lf 2040033) (lf 131956831289446)) (node (lf 15906349229) (lf 16443416725) (lf 3408215) (lf 15906349229))) (node (node (lf 936836693155217544) (lf 1116994424628740264) (lf 106993846205060452603936802) (lf 11678220316)) (node (lf 119859250970779) (lf 13893181639) (lf 16175145137) (lf 16644522042)) (node (lf 1324114368224616482) (lf 62127843434573) (lf 3178773) (lf 1324114368224616482)) (node (lf 97318524493969) (lf 1549287205720621080) (lf 3162467) (lf 97318524493969))) (node (node (lf 116560313417877) (lf 102816283967642) (lf 1612345848116297766) (lf 117658348077086)) (node (lf 18144022454295) (lf 15638077641) (lf 2007157) (lf 15034138710)) (node (lf 15637749927) (lf 8855446076609772716176) (lf 3162411) (lf 15637749927)) (node (lf 133603213631667) (lf 1794139) (lf 3424627) (lf 133603213631667)))) (node (node (node (lf 11342651529) (lf 31339772796967) (lf 123709890977997) (lf 83572547584016)) (node (lf 48932092911641) (lf 516127) (lf 1630362445917274154) (lf 12483674170)) (node (lf 2214830105) (lf 5436448843) (lf 1711436585663037532) (lf 15436914790)) (node (lf 4094009387) (lf 6241853525) (lf 3547567) (lf 4094009387))) (node (node (lf 112161730035853) (lf 3825655861) (lf 6376054863) (lf 100065759117336)) (node (lf 50031738740763) (lf 11953940565911115726914) (lf 9298240007368016167116) (lf 15033876534)) (node (lf 319523) (lf 43435743043599) (lf 3187075) (lf 16644915306)) (node (lf 96768768688294) (lf 12617996333166656897094) (lf 3211609) (lf 96768768688294))) (node (node (lf 1812127763) (lf 33539064422427) (lf 133056343867619) (lf 15033663516)) (node (lf 85837127663781805736280076) (lf 14430101703) (lf 64329148424243) (lf 2031683)) (node (lf 12282306727) (lf 132505178595533) (lf 3522845) (lf 12282306727)) (node (lf 1080961229026328744) (lf 123709622509769) (lf 3424615) (lf 1080961229026328744))) (node (node (lf 47832447000599) (lf 4094124061) (lf 127558852821190) (lf 15369224222)) (node (lf 86441664369572614550798358) (lf 8560262142083443769480) (lf 13724936101521842143284) (lf 15034171482)) (node (lf 15637881001) (lf 63228026216531) (lf 3309875) (lf 15637881001)) (node (lf 1482805) (lf 12765570287955625000986) (lf 3309941) (lf 1482805)))) (node (node (node (lf 900812294652559497) (lf 11437260579666835947542) (lf 139103053766861) (lf 102264245534736)) (node (lf 7969822186296669536392) (lf 4094107697) (lf 129758144512202) (lf 1835182)) (node (lf 88521357631633) (lf 7315628109) (lf 16980549821) (lf 16108003440)) (node (lf 11879686315) (lf 14564368595) (lf 3293509) (lf 11879686315))) (node (node (lf 1187857) (lf 3825541145) (lf 15101305041) (lf 119856968712216)) (node (lf 85232590957988797898440714) (lf 1745101) (lf 1974385) (lf 16644489270)) (node (lf 10773348927599370633250) (lf 12322848423038629232654) (lf 3326211) (lf 16644980850)) (node (lf 11745444006) (lf 119311441748167) (lf 3440987) (lf 11745444006))) (node (node (lf 5570256915) (lf 11584834533905444192282) (lf 893029) (lf 16644276252)) (node (lf 121508719730843) (lf 5436416071) (lf 1666395090623021106) (lf 15369617486)) (node (lf 15503581351) (lf 114912858284177) (lf 3522847) (lf 15503581351)) (node (lf 32439284424723) (lf 119311441666201) (lf 3391851) (lf 32439284424723))) (node (node (lf 47832447049751) (lf 8389107765) (lf 1908841) (lf 133051511095326)) (node (lf 88521357615255) (lf 58829979639883) (lf 9150688575524852891828) (lf 128657491050586)) (node (lf 58827831877675) (lf 120410953392339) (lf 3424567) (lf 58827831877675)) (node (lf 7852236853) (lf 121510733373595) (lf 3187075) (lf 7852236853))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb0a3a1c3850789 0xb9c1a3474585da 0x72431647478696 0x1d2e04383c88e93) (w 0x163c2acc60b0ab1 0x163a3a7c0f70e9b 0x2dc07b47518c16 0xd641a34753852e)) (q (w 0x16562a485948eab 0x1b1a3abc1c90555 0x149c3894759816e 0x1d7629587128eb7) (w 0x14923afc3df0585 0x15742a387618c26 0x14923b2c0fb0ec7 0x160a3b3c54b0c12))) (q (q (w 0x172c2b345838c16 0x1da615b813f0b3e 0x100a2ecc5450bb1 0x5bc246476b861a) (w 0x1dbe1c284028edb 0xd243a2c3210e89 0x182430585e68ee3 0xd641af82c28ee7)) (q (w 0x1dd6005810486b3 0x157a178c2f1001d 0x62c0df455f8a92 0x8c23bcc15b0eef) (w 0x7bc134477b82b6 0x1dfe13b865c8efb 0x1e06332818b0cd1 0x1e0e238814d0465)))) (q (q (q (w 0x1abe14982950d5d 0x1e1637784310ded 0xd2a3c3c0b701f1 0x5dc11547718ee2) (w 0x19ca3c4c15908f6 0x188a3c5c6f7086a 0xa4c34b478d8226 0x1e460af847a8f1f)) (q (w 0x4123c9c3630691 0x17fc2ba4795824e 0x4fc0f285610aeb 0x1e6604781068f2f) (w 0x14023cdc2790549 0x160c2c7479d841a 0x1d161cf87448f3f 0xadc2e385fb0b39))) (q (q (w 0x57423c459d8826 0x1e8604181048b8f 0x16a23d1c2930551 0x17342d545a98bd6) (w 0x150e2a1857e8b57 0x16122bfc60b0b75 0x1e9e2ad87a58c0e 0x1ea6363828d0e29)) (q (w 0x1eae20b835b0585 0x101a307c60f0a49 0x1d7a3d6c41f060e 0x10dc37743d587aa) (w 0x1ebe1aa82c28ebf 0x163c2bdc60b0af5 0x16dc300859a8f63 0x17f42d8459b856e))))) (q (q (q (q (w 0x16de0ae82328b63 0x1812300c41f0585 0x151c2ae47b38c0e 0x1576395814a8a8f) (w 0x150609f85410ad1 0x19ca2b4c2950ccd 0x11a4274472b8872 0x1ede06381068f6b)) (q (w 0x15f23dcc18b0945 0x114c250457d8f4a 0x1ef630385bc8f77 0x10ec33245af8b5e) (w 0x9dc33047bf8d32 0x1d4430447c184f2 0xa0c304c5250552 0x193c14186ac8ea3))) (q (q (w 0x199614b86648f87 0x1f1634084350e05 0x1f1e340843b0dd1 0x1f2634084390de9) (w 0x19ea395c72b0ddd 0x1f3633f87cb889a 0x1c443e7c44d0e19 0x1f4e102806e8fa3)) (q (w 0x1f56231846909cd 0xdba309c5cd0c25 0xd241a582ed0642 0x1f5e2a285e885db) (w 0x195c38a84110ded 0x177630585dc8fb3 0x1022305c2d90691 0x17f42f747db86e2)))) (q (q (q (w 0x1f7619083128bdf 0x93a3efc2d70691 0xc42127c141028e 0x1f8620284090646) (w 0xbda3f1c2d7001d 0x82413547e582ee 0x1e7c12d47e78402 0x1b7421986f68fd3)) (q (w 0x1fb62ff85348fd7 0x1fbe09f80010ac2 0x17523f8c6070bd9 0x137c23885ed0c0e) (w 0x2621d9c3b3076a 0x14d400040db81b6 0x2c1a443b58a6e 0x14de2be82228a6b))) (q (q (w 0x19222bec19f0321 0x1e7c12e45d58476 0x1e7e254870e8bdb 0x97a3f9c35d0585) (w 0x162a3fac52303c2 0x118c22b45498a92 0x162e186834a88af 0x1d7c3c2830d0db9)) (q (w 0x15162a285928fef 0x1fe636e843b0ce5 0x6fa3fdc78b061a 0x62c0dd47fd82fa) (w 0x5ac0b987e28fff 0x15162a285e89003 0x106e201841b0c01 0x87a2f4c75f0db9)))))) (q (q (q (q (q (w 0x1782300c2a70f62 0x69c0dd45e18bd6 0x6ea3afc1a10bd7 0x78412d480382d6) (w 0x177e30385de900b 0x962403c3a30711 0x10543d548098a92 0x1d5e29187568f57)) (q (w 0xd22405c4a90a39 0x24083480d888e 0x204625484c6901f 0xd2a2ebc5fd0bad) (w 0x105c16145fd85aa 0x205620b84029027 0x205e004800d0795 0xf2240cc4470209))) (q (q (w 0xc8c202481b801a 0x207e0a381d8903b 0xf22410c3d10791 0xf5c16147458e8a) (w 0xb5c1e5482387a2 0x209e0a08250904b 0x204a414c3a10585 0x1104081482b882a)) (q (w 0xd061a083c4905b 0x1eba417c5e1092d 0x180c28e47af86b6 0x1fb42cc454b8a96) (w 0x1fba2ccc2b70002 0x1c0a3f6c1dd03be 0x18fa418c6e90866 0x8ca419c63b0866)))) (q (q (q (w 0x7bc137483583de 0x18f4218863e906f 0x115623184549073 0x10ae21582bf0859) (w 0x139a216c3d50e95 0x1fa43d143ab8756 0x1ec4155474b84ee 0x207420447b1843e)) (q (w 0x20760f784ec8fd3 0x18322adc6070ab5 0x14941fa883b8f7a 0xbec1808598907b) (w 0xbbc173847a85f7 0x21061888402907f 0x13fa421c283054d 0x9aa422c20709c6))) (q (q (w 0x152c2dd4847818e 0x12a4249454b87ea 0x156e2ad85bc8b77 0x16f61bc83730b31) (w 0xf8e1f383e30585 0xf9e17f80a907f1 0x212614d80a701ed 0xf2a425c75b0e29)) (q (w 0x200c0df484d85aa 0x213e29582909007 0x412258c4b1093d 0x214604081238246) (w 0x41a429c1ef09d1 0x215e06388558116 0x1aaa42cc0c10205 0x30c081485b8a4e))))) (q (q (q (q (w 0x149430985b290bb 0x1d4a42fc3bb0c27 0x183429247638ec6 0x1814303860c90c3) (w 0x145c306c5250c0b 0x16862d082b690c7 0x11e2432c6030a31 0x1492433c477001a)) (q (w 0x14b41b746118c22 0x21ae084810090d3 0x217a2d9c5cd0b65 0x147242fc07f053a) (w 0x1852302c5250c0a 0x97e292825f0a92 0x18542c0c5970b01 0xf1a436c525043e))) (q (q (w 0x1aaa437c3c50016 0x4b422448718a5e 0x21d616b834a90e7 0x41a43bc27d04b5) (w 0x2c11848798016 0x24116487b801a 0x219a43fc22b10fb 0x1fc07b4881890e)) (q (w 0x1dce3b985249107 0x8c2442c81b0465 0x2c119488782e2 0x222e0ac84789113) (w 0x11f2446c2d908f9 0x21823b6c4770eda 0x9742c2c5850c0e 0x223e17c83468c0f)))) (q (q (q (w 0xd1a448c011009d 0x224e16187af0612 0xada40ac30b1029 0xc2c20142b78b3e) (w 0x225622584e68b3f 0x139c27682070a01 0x22660468104912f 0x87a2e1c5cd0b85)) (q (w 0xf4443745cd80fe 0x227604081049137 0xc3c24f489f823a 0x16162c2825a9143) (w 0xfda451c3a710dd 0x20ec1fb48a5814a 0x10543b5483b8a4a 0x22a61648338914f))) (q (q (w 0x3e2455c2d50789 0x11a427f48ad8072 0x1e76234879c89ff 0x12ea280c4690a01) (w 0x119424544bb88ce 0x1236232848c8917 0x12da25ec4670979 0x119c25c44b788ce)) (q (w 0x211623488448973 0xc120c1c1390305 0x117424143058562 0x13de23084f68907) (w 0x79a27ac46109e9 0x4ec0f241e78276 0x78e09d81e283cb 0x6021bec2b306f9))))))) (q (q (q (q (q (q (w 0x4dc0a741818272 0x113e09e844e829f 0x1d4a228c13d08a1 0xb3c1784753886a) (w 0x1e6e149879a85e3 0x1e5a441c29d1105 0xac417d47978276 0xace15985bc8563)) (q (w 0x217dc53d0001 0x14e4000453d8a7e 0x629d80008a73 0x4fa29dc561027d) (w 0x159409f453f8ac6 0x4fe2b3813e8ac3 0x155a292c6150a49 0x17fc2e745578b2e))) (q (q (w 0x15962ff856a8ac7 0x14e22b3c5ff0add 0x17ec29f45398bf6 0x62f280008a7f) (w 0xbea2b0c5e50ac1 0x172c15b42fb8b96 0x15ae2c68578856f 0x113a29ec58d0a79)) (q (w 0xad4228444f856a 0x113e22d844e856b 0x116215ac45b0569 0xe8c422445188c6) (w 0x15be21c888288b3 0x4122bcc43910bd 0x3d419f458d888a 0x16c42d483fb077a)))) (q (q (q (w 0x218430786110f7a 0x16a616d83868b2f 0x21da2dec2ff1151 0x9dc15345cb815a) (w 0x17963b3858e8b9f 0x15da2fdc773098d 0xc1c1a3457785f6 0xeae1d083aa8bff)) (q (w 0x185627483a309d9 0x15023b9c0a50205 0xb641a548458502 0x21de163859890bf) (w 0xaca441c3711129 0x16b244ac03b06a2 0xdc427548a98a7a 0x1da60bf8768915f))) (q (q (w 0x17ea302c4a90c09 0xc8420145fb8952 0x22ce16d83ca9163 0x22d63b0854701ed) (w 0x152a45bc595054d 0xa9a2a5c4a905fe 0x135c1fb48b98bca 0x12f22e5c51b0b96)) (q (w 0x22f625288bb834a 0xb1c15848bf893e 0x230e005834a9183 0x4123d0c1250f41) (w 0xc3445f48c58116 0x231e1b883c6917f 0x172e20880ad0b95 0x52a075c06d01d5))))) (q (q (q (q (w 0xbfc41e46a38d46 0x232604183c8907b 0x225a465c281027d 0x114c24f48cd88a6) (w 0xc7418c8338919f 0x12bc185849e91a3 0xce40128304895f 0xc9c02748d3867a)) (q (w 0x22ce04888b291ab 0x124a46bc2db0791 0x21ba46cc31f0632 0xb441e248db870a) (w 0x13fe10384fe91bb 0x237e23e82eb08f1 0x1402470c0c504d5 0x80c0f942118422))) (q (q (w 0xb0a471c26f04da 0x7b427448e585a6 0x163c15548e789fa 0xafc1c4881491d3) (w 0x9e42f287a291d7 0x23be16483b691db 0x8aa478c311080d 0x107416148f383de)) (q (w 0xcbc45d441d8842 0x60a210c49f094a 0x235a0c1c53f0ae2 0x2341e4453f811a) (w 0x22ee08488988ae3 0x8cc118820103e9 0x23de045816111eb 0x23e61bd807b0779)))) (q (q (q (w 0xf4e1ee83d30585 0x127c25284b50319 0x23ee04888d6896b 0xf961f583e50585) (w 0xa9a1f5c3890805 0x9e43d148fd84f2 0x12c618584b091ff 0x602480c1f304d1)) (q (w 0x136a2b3c53b0ace 0x23ba481c60f0bde 0x9a2309c61306ee 0x3da477c1ef0312) (w 0xca4161490580e6 0x24260f7826a920f 0x242e27d81ed09d5 0xfaa2e5c27d0b95))) (q (q (w 0x6940c6490d860e 0x244615f890c921f 0xd1a489c41d080d 0x71c2a04915861a) (w 0x1fc07d49178386 0x24660fc879681f7 0x13d248dc2cf0691 0xe6415bc2b70bee)) (q (w 0x13e427341ff83fe 0x7fc28b43998702 0xc243aa41ff8a3a 0xd5e1ab87f28613) (w 0x20a228bc07f0ea5 0x58444645f78646 0x1fce16c847a8eab 0x1db2414c39f0715)))))) (q (q (q (q (q (w 0xf223b6c47705e6 0xf54464491d8012 0x247e1bb83b69193 0x8aa490c8710d3d) (w 0xc9c01a492383b6 0x6f40af8454924b 0x23408349278316 0x1afc29786b69253)) (q (w 0x24b629786be9257 0xf2242fc30d10bd 0x12c09a492f85ae 0x24c604080c70206) (w 0x129c25484a30d75 0x24d61ed83c89267 0x9ba49bc18b0d75 0x240de49398316))) (q (q (w 0x24f622984a49277 0x1dc249fc17d0375 0x209416b83c9073e 0x12a449b89329283) (w 0x151440849338d2a 0x2bc059853c8a8b 0xa9c0fe851a9023 0x17b447f493784fe)) (q (w 0x2d417d494384f2 0x109416149458162 0x8f41534947884e 0x80c137423d84e6) (w 0x314136494984da 0xea41cf84e69297 0xe1a4a6c4530753 0x340df494f873e)))) (q (q (q (w 0x254e1d3881292a3 0x15f60de857d037d 0x11e24aac1d30379 0x484081495782aa) (w 0xfec2d783b692b3 0x1284192830e8b5f 0x1c027430f894a 0x233c22988bc92b7)) (q (w 0x219c17982c2917b 0x13a2433c453129a 0x16ea467c1ed09f6 0x5540dc48839106) (w 0x39c0d68034929b 0xf8432041ad81ca 0x6fa4aec23b0e26 0x9c4154495f829a))) (q (q (w 0x1fe443a872a92c3 0x258e048872a90eb 0x1a024b2c4a7098d 0xf4c38949678a4e) (w 0x1e2c1e28875060e 0xb5c384872b0ff2 0x10124b4c72b0ff2 0x7044b0496b874e)) (q (w 0x258629181bd04d6 0xdfc3fc87090ee1 0x25a439583bf0f16 0x17842dd884a877f) (w 0x1c441b884df0be2 0xd74387870d05f2 0x247441f870b0fa2 0xdfc18382c30596))))) (q (q (q (q (w 0xe141df87f90e12 0x1fec395878b12d2 0x16544b0435d90ea 0x68424c818f0bc6) (w 0x1b1c137826b02fa 0x1f441ae81db03c2 0x20fc311870b021e 0xbe41c2871106be)) (q (w 0x24743fd870d0802 0x258c35b842d0c82 0xc1c16182cb0792 0x19cc384896906fe) (w 0x1e2c43a83bf0e56 0x16ec38a410f8ff2 0x1fe408787de86bb 0x25ac161410f8e56))) (q (q (w 0xf2c1e382e90fd2 0x15f4200881685d3 0xc2c0468107018e 0xd7e08787eb0bd2) (w 0x6fc0e0817d1285 0x106c40b8715037a 0x1b1c05287090a46 0x2340828109018e)) (q (w 0xefe08785e90fd6 0x5f413b85ed0f45 0x148c0de81bf0382 0x7043a5441b8212) (w 0x19022f1c1090a46 0x257410e45ed8476 0x5f43fa85870a86 0x1adc0f085e30376)))) (q (q (q (w 0x534006815b0792 0xefc1c287110836 0x1b1c32b808d020a 0x148c05280c70186) (w 0xefe08787eb0bd2 0x161e291823b0c01 0x17a41af83bf1251 0x24a42f4435f821e)) (q (w 0x106c08243bf821e 0x1b1c32b808d102e 0xefc05280c70186 0x1c241af82c306fe) (w 0xd7e08787eb0bd2 0xb4c1e483dd0e25 0xd7c08785e9011a 0x178c49f87f486bf))) (q (q (w 0x1e7c3d443bf83c2 0xbe449884d1092e 0x6f4005834b0692 0x5f43868221029a) (w 0x9ac49c857b0bba 0xa9c0ed858f04de 0x424291823b0b0e 0x41c040864100e2)) (q (w 0x43c1af86c7018e 0xf74045892a87bb 0x43c36380c7020e 0x2504046810e87bb) (w 0xd7c38483dd0f0a 0x15ee384894087bb 0x161e087835f011a 0x24ac0e0823b0f61)))))))) (q (q (q (q (q (q (q (w 0x1904407808b037a 0x9ac038808103b6 0x161c3c280c7020e 0x43c29183dd04e2) (w 0x1e121eec1090d8e 0x41408180c7011a 0xf761ee86c7021e 0x102420383a1120d)) (q (w 0x1fdc2be458785ce 0x23400580090696 0x94c1af85e3821e 0xecc29b45e987ba) (w 0x148c0f0844d077e 0x139c10381f08767 0xecc38883bf89da 0x1c3422a88170dde))) (q (q (w 0x1adc1a5830d0802 0x57c0ad800d0e16 0x30c32b841b029a 0x17a40838105014a) (w 0xf74129835f021e 0xd2c3ee8348821f 0x106e3a283488767 0x43c3c2857b06bd)) (q (w 0xd7c1ee82530bc6 0xd7e1c284ec821f 0xe14273820709d9 0x81c0f884ec840f) (w 0x151447f43dd870a 0x57411845378392 0x178e04689408af7 0xf222f4c95d0d6d)))) (q (q (q (w 0x180616b8825073e 0x1a7a395c11b0ead 0x243c24f410f821e 0xb5423e449f894a) (w 0x1d2e16284708e8b 0x161e1a58587068d 0x1d5e17c84a70945 0x21323c2c1e10439)) (q (w 0x106e16a85fd0836 0x12f200fc047003d 0x2c23e4047835e 0x1e2e04582308bfb) (w 0x11e23cfc3a10711 0x9ec12c4485890a 0x1c0a13dc29903ba 0xa6608784310a5e))) (q (q (w 0x6fc3d4c2670465 0xac01687ee8f63 0x2ac03180d48057 0x128419284a4805b) (w 0xc96164833c8157 0xee23e8c871021d 0xa0c32b47dd80fe 0x1284023826c8fd3)) (q (w 0x202429240478156 0xbec2b947eb84f2 0x1b240a541818302 0x1fbe0c281ba8ae7) (w 0x52a2b4c2970ad1 0x6140a547f58cee 0x56c04282328fef 0x13a430a879c8ff3))))) (q (q (q (q (w 0x1fee229847c8f3b 0x6e2404c20904d1 0x11f2407c17102da 0xe841c3484d858a) (w 0x9ac10081f290eb 0x6600c809a83e7 0x241e0df81870af9 0x9b2259c4b30941)) (q (w 0x1aaa487c1850ebe 0xa5449549318492 0x202610088089287 0x250c4aec15b037d) (w 0x258e092810492c3 0x24c64b089311285 0x1aaa4b0c7270295 0x9144988961030a))) (q (q (w 0x25a64a182410492 0x1e3c4b5c15b0379 0x9144b0819f12d2 0x24c44a182410492) (w 0x25a629586d09263 0x56c4b6c2010465 0x946498878f04a2 0x5c40b681bd0f1d)) (q (w 0x25bc047825092df 0x241c149857284a3 0x944121878f02b6 0xbfc19c425192de) (w 0x94612886ae8ae7 0x250c3c7c15b0f61 0x946128808d020e 0x24a23d8c15b0465)))) (q (q (q (w 0x944438496f8182 0x25c4128869e92e3 0x25c616486b084a3 0xc3a4b9c44d0d71) (w 0x13bc457430f8316 0x25d6254867a915f 0x6f24bbc15f0379 0x6143fa897982a6)) (q (w 0x54c0db497b8376 0xda4161497d839e 0x7343fa436786ce 0x644407497f83a2) (w 0xa344a549818282 0x260e17f86709297 0x10124c2c2ff07f1 0xbcc2464987818a))) (q (q (w 0x11e2286c50d02ee 0x14bc3394989890e 0x15d429d498b8d02 0x26361b183468aeb) (w 0x4124c7c2ef0919 0x7d41154991811e 0x5c04380a09327 0x5d40b781bc802f)) (q (w 0xae4189874682df 0x42e0858904932b 0x28a3c6c78d0ce5 0xf94125890580d2) (w 0x254e1eb8952932f 0x1ec23eec4390fb9 0x10cc1f349998122 0x16f621985bc87cf)))))) (q (q (q (q (q (w 0x1e1a456c43b1159 0x10e447c4787886a 0x8f6149823c91f3 0x225a07dc43901f5) (w 0x118415b48978faa 0x184e2198612856f 0x265a0c0c1390301 0x10c42d741498292)) (q (w 0x23b614988ec8b5f 0x165a3f5c2930fd5 0xa6c3c345978876 0x1e1e218891e8537) (w 0x20f207dc29d01f5 0x69425d483d8866 0x14e42a6803c834b 0x12ee1ff8312807b))) (q (q (w 0x153630a850109d1 0x161a48fc00b08f5 0x119c4504997861a 0x1bac16487329337) (w 0xb1417c85ae933b 0x237c24645af868e 0x634250499f88f2 0x26860ad878a831b)) (q (w 0x268e25080ab0979 0x26960ad808b0451 0x12624b2c7d712c9 0x22411649a785fe) (w 0x26ae0f7879c9353 0x208a4d6c37709b5 0x118c0a549af884e 0x26ce0f4814a9363)))) (q (q (q (w 0x115a2b3c1970acd 0x19401549b582be 0xae06b80d500c6 0x101a031c38509cd) (w 0xa244d94065818a 0x23ca06ac26f04da 0x8b243ec1ef10fa 0x26de00481571366)) (q (w 0x1fd44d982430455 0x6140df49b98cee 0x26f629386829377 0x19924bfc97f0cc9) (w 0x26e24dfc56902b6 0x15a44df8681048e 0xa4c3348665030a 0x1fd412186809373))) (q (q (w 0x1fd40c285ea937f 0x199414986690412 0x9a411289ba8bd7 0x19941498669030a) (w 0x6e2112c9bf0bd6 0x19940b8816d1372 0xb6c23d4225844a 0x8942b445eb88aa)) (q (w 0x15a44ae8664844b 0x268c0d584a09373 0x19a4133887e9377 0x26e42b482250526) (w 0x8ac0b789b290ff 0x15a4112867702b6 0xa4c3348665030a 0x12a44de49bf9372))))) (q (q (q (q (w 0x5f42f885e1092a 0xbb43f045f19372 0xddc28786710a5e 0x137426f84ef06e2) (w 0x62c33d82250be2 0x21fc4dc82930cd2 0x73c33786810cfa 0x26cc048800b12fe)) (q (w 0x8c40de81db03d2 0x19e43e6815b0456 0x89433b89bf0b8e 0x114433f81850ad2) (w 0xa4c33486650316 0x57411545f19372 0x19a443e85f08ccb 0x8962b482250526))) (q (q (w 0x8b411881591365 0xfdc457851a8be3 0x1d9c2e1860310ff 0xb2433648af8ec2) (w 0x26e60f0821e92ff 0x2026404880f1361 0x203e12182471361 0x43a4dec28704d5)) (q (w 0xffc41649bf8a62 0x18f421c8633021e 0xff41a14439868e 0x10e41658823078a) (w 0x105c32184150586 0x14bc08742cb821e 0xb2c3ef88388687 0x2392165c10f087e)))) (q (q (q (w 0x43c3218417082a 0x18ec21b863d1066 0x105c41185710596 0x18f408786431066) (w 0x18ec21b843b0c66 0x1c6c0a542cb8596 0x10e636f814a87fb 0x18ee36e82ff0ded)) (q (w 0x18f603f80730c79 0x1e12321c071078d 0x2dc32647858526 0x10d43364833815a) (w 0x2a432848398866 0x18dc03a86b29383 0x177c24b46378c7a 0x1ace3de83e68c7b))) (q (q (w 0x52a4e1c7090295 0xe1417449c58e2e 0xbac179874285d3 0xbce149861085d7) (w 0x16123a1c07f0441 0x62425945858526 0x26ac28288528967 0x8ec08882a6938f)) (q (w 0x128426589ba9393 0xcc619884bc9397 0x11840b281fd027d 0x273e14b8224939b) (w 0x79427a856b0bf1 0xbfc39641e583f6 0x15ae19e833b0592 0x14a413c147104d))))))) (q (q (q (q (q (q (w 0x21124e8c1b10356 0x272c0dd484584fe 0x245c2fc49d38316 0x275e0ad81b893ab) (w 0x27560fe89d509e9 0x276637a852f0ddd 0x21f24edc08b0465 0x21411849dd9356)) (q (w 0x22360af888c93bf 0x5d40bb893b0af5 0x171e2e3815d133e 0x278623c816f133d) (w 0x78a4f1c7fd0929 0x1c411941e38aea 0x27962f084948aeb 0x275a491c2351245))) (q (q (w 0x2cc1da41d183a2 0x26260aa898893af 0x279e25489e505e5 0x27a62768615070d) (w 0x124628e849107f1 0x21fe3d987bd10fd 0x24322ffc3550bfd 0x275a20bc2bf082e)) (q (w 0xd541f1490d815e 0x27ae149876693af 0x14ea1cac39509ed 0xe7403344f78aca) (w 0xe76149880480cf 0x11bc23882e10905 0x159625484c48907 0xed2402c90d0a75)))) (q (q (q (w 0x163c15249ed80f2 0x13741ca84de854b 0x158c2fc844f072b 0x19ba2b1c53b0a82) (w 0x1e7411649ef8c6e 0x96402e89188f3b 0x137a4f8c29304ba 0x5dc44549f3889a)) (q (w 0x21842ef84989117 0x176c24149f5889a 0x80c104822a93ef 0x79e2bb81e68407) (w 0x2fe29c8551017d 0x24822a8c1c10379 0x27e60a68577837a 0x1740f349fb8382))) (q (q (w 0xa0c329405d8276 0x27f611b853a83cf 0x11ea2cdc59b079d 0xe43b249ff890e) (w 0x280e0e581ba9403 0x175435f4a05830a 0x18dc03b8632940f 0x5440de4a098762)) (q (w 0xa0c39e4a0b839e 0x2a43804a0d8cba 0x76c2c24a0f8cba 0x5660ac89929423) (w 0x12822ccc0b10b31 0xc407249938312 0x2856034809c9427 0x161215bc2e5056d))))) (q (q (q (q (w 0x58422a4a1783c2 0x286e16484709433 0x287614482850fe9 0x1b9637184a90dc9) (w 0x287e0f0837709bd 0x2e605c80bb05f5 0x2ee05a830307f5 0x26a181c19f0295)) (q (w 0x1c7c0a54a218012 0x288e05b86ce8e3f 0x1bec0a54a258e06 0x28a637286ea944f) (w 0x28ae37586e50a39 0x38c07483ad00d9 0xea61d4889680db 0x5624c7c98f0691))) (q (q (w 0x119423b41598286 0xb5616a83c8945b 0xf1c04e83a50fa5 0x19524d4c0891352) (w 0x218a517c8490ea6 0x10841f54a318952 0x1c02519c2bf0616 0x5843c54a359016)) (q (w 0x12dc19589d08f17 0xc8c25d432b8972 0x6c60d88330896f 0x2822198c1371399) (w 0xa4c12d44b9842a 0x976149825c84b7 0xc9212cc29304b1 0x10cc2b94325886e)))) (q (q (q (w 0x2ee21a80ba8977 0x2722085c29d0215 0x4e42b34573852a 0x97e149825e8acf) (w 0x1fb2218c4310ad5 0xa4c303456b8276 0x172e14985ca8c0f 0x1d0a015c1150055)) (q (w 0xa4c4dc4115853a 0x173614e85cc8e87 0x28ca219c4331309 0xafc47844af895e) (w 0x1fb63f083890742 0x19e2478c4a90e19 0x1d4424497f92fe 0x21260ed825a80eb))) (q (q (w 0x268a4c2c2c90df9 0x5744cf41af835e 0x94612889a09373 0xe1440a882310dd) (w 0x237646e82c29393 0x10124e6c1ef13d1 0x4f426f49d18846 0xddc4f94a098276)) (q (w 0x28ce22689a693e7 0x43c51bc1271189 0x33c09081049473 0x1b6a51dc10f019a) (w 0x20e641c86710876 0x10de4ec84370dd1 0x241c298817103b1 0x28e40ad89a1037a)))))) (q (q (q (q (q (w 0x22c08380c7021e 0xe7c1c44a398fa2 0x28fe0f78788947b 0x28e4520c3430f91) (w 0x290e29588be9473 0x18c1e8852b0a01 0xd0c08788db040e 0x56c2be42079472)) (q (w 0x19dc21d86de8a03 0xf241bf88e48877 0x2396087882310de 0xd22522c52b021d) (w 0x43c16b83c90886 0x1f1a221ca390122 0x5c43fb47c78686 0x1f1a523c1bd037e))) (q (q (w 0x31c3cc44438886 0x2926048815b11ea 0x28e4048858d021d 0x110c3db88f51036) (w 0x11541038a390122 0xe14228847c840f 0x81c0b088b305b6 0x1f5447242079472)) (q (w 0x110e0878385102a 0x43c4728a430875 0x43c3d783468877 0xb0415f830b0f7e) (w 0x81c22184570876 0x2aa2c6ca390122 0x56c21d88f50316 0x81c22184570b1a)))) (q (q (q (w 0x1aaa21dca390122 0x110c1a1843b1492 0x26fc51c8091040e 0x8bc2f881f48877) (w 0x123428681430282 0x11ec1eb853108ca 0x10ec0b088fb05b6 0x28e404882070886)) (q (w 0x27620fac343021e 0x2502103c1f50532 0x7d441c82070122 0x19dc21a86fa845f) (w 0x1e62117c1f5045e 0x1f440ad88351476 0x8bc103809103ea 0x18041c58824845f))) (q (q (w 0xd0e1a1883087af 0x7d4103809107ae 0xd0420141f5845e 0x8be1d2809a840f) (w 0x1eba1a0ca2d0ed9 0x222c0ac443586fe 0xb4448e88de82b3 0x10ee458884085a3)) (q (w 0x1f22221c7df0f8d 0x143608784430a5e 0xf661ec87271045 0x1c9c3d7458d821e) (w 0x1634297820706fe 0x43c3e3850d06aa 0x1f14087852f0f92 0x27ba103c10f0a5e))))) (q (q (q (q (w 0x10fc10344b98972 0x81e5208443021e 0x43c222843f9132 0xccc0d180328887) (w 0xd4c2a240338946 0x3fe07f84048a1b 0x27422483ad1025 0x8d45038083024a)) (q (w 0x1c9c10381f5021e 0x210c0e4850c813b 0x49c39d865f0c5a 0x112429881090242) (w 0x20ac103810f0a46 0x1cdc5228741013a 0x110c08786e90e4e 0xce1858032875b))) (q (q (w 0x3fe10380ff078d 0xb0c2c989650065 0xdfc42181c906a6 0x3fc39d865f0c5a) (w 0x14c40848121024e 0x81c08785230892 0x29143a0809d0e4e 0xeb437487271056)) (q (w 0x10dc4188443021e 0x1aaa04ec7df0067 0x3408380c70afa 0xd1c18683490016) (w 0xcc04e89d90532 0x1f7c4ec4033840e 0x81a04ec8310532 0xaf415c88e5011a)))) (q (q (q (w 0x27621b8033013a 0x13c02a81a9006d 0xeb6141880a81ff 0xce04e891b0065) (w 0x27610382d70ae1 0x1b42221c4a9092d 0x194436586cd075a 0x43c29780328a1b)) (q (w 0x7242a2872a8067 0x1cdc291c033069a 0xd54411809c8a8b 0xd0c04ec10f0066) (w 0x14bc14c89d90e4e 0x26fc39d4343821e 0x101c19083108ae3 0x281c2a2862c8b1b))) (q (q (w 0xd9c17388c90596 0x43c19484151056 0xd0c019820703ea 0x163401942cb8ae2) (w 0x46429b42e78686 0x1cdc31686cf0cbe 0xd9c17380c70186 0x43c165843b06fe)) (q (w 0xd0c019834d040e 0x10fa165c7410ae2 0xdb40878207024e 0x12fc16582bd0582) (w 0x43c29580330ae2 0x43c2978727013a 0xd8439d409d886e 0xb2e0878033013a))))))))) (q (q (q (q (q (q (q (q (w 0xb9e32485d50a45 0xb2a194c1251139 0x1cdc0fa86bf05ce 0x43c04e83630c5a) (w 0x81c08783290066 0x14bc087852b0e82 0x30c4ac409d821e 0x43c223889883eb)) (q (w 0x10dc103c033040e 0x229a165c10f0a5e 0x22fc23188930706 0x27410389d90532) (w 0xb2c1ad836106aa 0x115a103c033021e 0x81c1a188bf10be 0xb2c1b08355013a))) (q (q (w 0x1ba019c033021e 0x1be04d80a10416 0xce087852b0065 0x70404ec1bb1241) (w 0x1bac2198704821f 0x28d437f42078e72 0x1ef410383f70533 0x1862103c0330f66)) (q (w 0x19ea165c113021a 0xb9e338866d107a 0xd0e01980b707ed 0x23f21aac0390c5d) (w 0x231c103436d8526 0x43432a420780e2 0x444318437f8ce2 0xa4c50888ae886f)))) (q (q (q (w 0x1cc3a7443b8066 0x266a21fc0330ae6 0x212443f44bf88c6 0xae415d84288a47) (w 0x281c2f2836c8a6f 0x24a22a2c0330526 0x26442a2457181b2 0x14c42158571113a)) (q (w 0x42408145458a5a 0x151645d85448ae3 0x15142b9c5310e29 0x16442c185228a8b) (w 0x2dc21d45238b1e 0x102c2c1c2790d02 0x14b438185450a5a 0x9e421d45458ae6))) (q (q (w 0x16363ea88dc8ae7 0x4122a5c0330a95 0x2b421d40d981b2 0x20b4340459384fa) (w 0x9e421d80a5016e 0xcc291443b8816 0x1c0c21d87128a47 0x1796478870e8877)) (q (w 0x21843d982790a3a 0x102c29780330526 0xdb22a2c43b0a8a 0x1654084811d0bda) (w 0x40c01982930a4a 0xfdc05287991256 0x21843de886f06e2 0x10ac20580330526))))) (q (q (q (q (w 0x19ca2f6c43b0a5e 0x21bc20583710686 0x21843de852f0bda 0xd0e019843b0526) (w 0x1e6221dc52f0875 0x19f206cc08f01b2 0x10ec37b45ed92ea 0x14bc3a043438686)) (q (w 0xd0e1a187150686 0xd0a21bc10d086d 0x2942b9443b887a 0x160c08e80830202) (w 0xe9c1f6842b0816 0x1c0c1a1843b0a6e 0xdb411d89f08107 0x1e942ca81c70386))) (q (q (w 0xa4c430852511da 0x128c0be803304f2 0xf84320870709a6 0x1514296870f1176) (w 0x10a419783230106 0x4761a183a70876 0x7041d3c96b1241 0x148c35b88ff07db)) (q (w 0x9e405b8111087e 0x102c37b86730c82 0x20c08e83e10526 0x16ea041c3430876) (w 0x10ec38a411d85fe 0xb4c21640838106 0x10b629580828687 0x19ca21dc83d0e6d)))) (q (q (q (w 0x1c4a21fc657021a 0x20e0418527085a 0xaaa216c83304b5 0xf9c3404523940e) (w 0x15fc374865f0e6e 0x102c50382ab0b1e 0x14de359886087cf 0x4722a2c5310855)) (q (w 0xdc42ee88970896 0xa0c286854b0c06 0x1b2c36886510d9a 0x281c45c450d8d86) (w 0x45c326454b8066 0x196a2b9c4370c66 0xfdc0548653107a 0x15a417388610f7a))) (q (q (w 0x79c37542e78066 0x1ce429b868283cf 0x218229bc0330506 0x196c17f84a90c7a) (w 0x5f40f385370cc2 0x28340e089210376 0x102c4a1854b07ce 0x14fc47d83e78066)) (q (w 0x14fe215843d0a8a 0x21843de877307ed 0x160e4c880331286 0xdc42c189dd07cd) (w 0x143429f845510de 0x110420580830a8a 0x15ca1f3c42b087a 0x10ac22083e71132)))))) (q (q (q (q (q (w 0x1106220842a87cf 0x14fe019860d1455 0xcc43082071169 0x1984302865a840f) (w 0x1a041038a0f0152 0x14dc32f40a98066 0x102c4a180a903ce 0xf2423a879c8153)) (q (w 0x2a40f780890466 0x2a621587a107b6 0xdc417389ab1351 0x1104054845510de) (w 0x14341f387a107b6 0x102c21585450106 0x19f430683ac8153 0xcc08686830cf6))) (q (q (w 0x177c2778882840f 0xbfc4308a31107a 0x194c32d865d05cf 0xcc4a182070cc2) (w 0x7bc0448884840f 0xf6c3d080a9040e 0x20c205850d07ce 0x226a044c5450856)) (q (w 0x10ac04480a98742 0x81e04186ce8113 0x81c1d6c7b910e1 0x2a4217832f0646) (w 0x273a044c42b0112 0x21c4430894304a2 0x102c2a282990f66 0x1c1432a82830856)))) (q (q (q (w 0xeb2128c0330112 0x2a4217832f0646 0x20c04486c504a2 0xcc17340898856) (w 0x10ac29780888153 0x9ac0f687f68113 0x14c4389425184da 0xb9e0f789988533)) (q (w 0x20d21d6c52d0531 0x22921f3c1610122 0x9c4430826b0f7a 0x139421d80330a7e) (w 0x251a215c3710816 0x10ac393843d05a2 0xb9c21e89430b1a 0x14cc4908427084a))) (q (q (w 0x20c04483ad0d9e 0x121c10989b085a3 0x1e4406e81850a16 0x1394135826905b6) (w 0x121c2f540dd89c2 0xa14144814b02be 0x1b1c437846301ba 0xb6c3c840dd8a5e)) (q (w 0x37606e85090857 0x1bac37186e50929 0x10f60aa89fe885f 0x110616d815f08f9) (w 0x224168808301ba 0x179438a40dd9242 0x1c0c29786f685a3 0x15a421d40dd81ba))))) (q (q (q (q (w 0x11544ee86e912de 0x225c1b886cf0816 0x11541d580830112 0x2a206ec70301ba) (w 0x273c05443ab8d5e 0x1b2c20583ab01b2 0x36636886cd0d86 0x1c3a06ec52f01b9)) (q (w 0x1c3438a85690152 0x36406e86dd12de 0x102c04483ad0106 0x2a417389208153) (w 0x20c04483ad01b2 0x2a406e86f68153 0x3660e081ba8153 0x9a443784e5061d))) (q (q (w 0x139443740dd8316 0x37406f804704de 0x109c29884bf1046 0x11e054818b0112) (w 0x22619783230f71 0x10a406ec3a11145 0x81c05480470112 0x1b1a023c52f1242)) (q (w 0x2482041c0470106 0x37421480830112 0x2482023c0470152 0x14ac02340839332) (w 0x46430d40898e26 0x36415540a98c9a 0x376019883a81b3 0x22206fc9830cf5)))) (q (q (q (w 0x2a2023c0470a4e 0xcc07b40898596 0x3de01983b68153 0x3f207cc03301f1) (w 0xcc1fc40fd8066 0xb2e01983f6840f 0xeea173c03307e9 0xcc1de432f8066)) (q (w 0xede01983b88757 0xcea1dcc03307f5 0xcc19e433b8066 0xce60198338867b) (w 0x1d9219fc033067d 0xcc3a843bb8066 0xfd6019886c877b 0x14921fbc0330ecd))) (q (q (w 0xcc30743f98066 0x10a6019886087f7 0x184221dc0330ec1 0xcc46944638066) (w 0x97e019825e88eb 0x172a25fc0331169 0xcc46844e18066 0x149601989ea8a1b)) (q (w 0x1faa29bc03311d9 0xcc481453f8066 0x42e019810a8a8b 0x16122b4c03310c5) (w 0xcc45745838066 0xbce01982f28b0b 0x12422c6c03313cd 0xcc2fd44918066))))))) (q (q (q (q (q (q (w 0x172e01986088b77 0x27d22eec03310fd 0xcc30345e58066 0x17c60198a008bd7) (w 0x28ba2fdc033142d 0xcc03a46018066 0xce019876280eb 0xcba302c5c30875)) (q (w 0x12e433346078b66 0xdc41d544b98c6e 0xbfc21886f28c13 0x2a43a989c08863) (w 0x183e048892e8c1b 0x10ea06ac0c501a9 0x18c607e86118a8e 0x18de388852f0e7d))) (q (q (w 0xa9231ec7b30851 0x149c27f42a587ee 0x62c40144ff8a42 0x104e2e484128cb7) (w 0x1fb22e4c1c10b95 0x7ec0f1465d84ce 0x78e14984df09b6 0x3720fdc15d08f9)) (q (w 0xddc1dc44db86ee 0x1abe22687368ccf 0xd1a2adc55b0771 0x92c0a546b38626) (w 0x2604490424d849a 0x1bce0df89208dcb 0xed237dc7771241 0xfdc474472b8042)))) (q (q (q (w 0x1d461bb83aa8e9f 0x1806300860d0d89 0x1fba306c7750695 0x62c06c4761839a) (w 0x164e208859281b3 0x280a3b1c4110bb9 0x1fc25f4765830e 0x10c6218833a8ecf)) (q (w 0x10341dc80bb0b31 0x20f416387bd081e 0x2ee17f85970852 0xb1e230845b0a89) (w 0x166609c813d0931 0x165c16382af0175 0x10a42ef859906ee 0xcdc1d540bb85fe))) (q (q (w 0x26d2157c3b901fa 0xfe2163c77703da 0x3644904337916e 0x1666008805481b3) (w 0x284a3b6c82f08c5 0x1d340544427884e 0x1e662f084628e9b 0x1ee625483f710c9)) (q (w 0x120a3dfc15f037d 0x16ac21d4483842e 0x1db617f876c8f8b 0xee20c7c18f04d1) (w 0x1aec3e3c37705fe 0x19fa3e4c6b50d62 0x19b4338867b0f8e 0x1f1e31e851c8cff))))) (q (q (q (q (w 0x16822dec7c50b79 0xaa1a8c351069e 0x104414182ad047e 0x46413b85ca8fa3) (w 0xb24303843a8fab 0x1f1e13c87c68c0f 0x3b44e7810d0b9d 0x1d363a682a68b9f)) (q (w 0x1cec3f5c52f0e1d 0x1fde4e784288fdf 0x251a409c10d0779 0x1c1a442cf859e) (w 0x206e2d9843a902b 0xc9e1f1832712b5 0x11223ccc7990931 0xc9c4c6482387c6))) (q (q (w 0x13a193c3630692 0xb3c1918037102a 0xd244c683270892 0xb3e49081cb06c6) (w 0x2482191c10d0cbd 0x78412f43279272 0xeac1c8837c902b 0xe6c27a432f865e)) (q (w 0x180c13c87c70a32 0x201407c44f587ee 0x157c11b823904ea 0x20961fc874f0b96) (w 0x27b412d82730a75 0x24344fe482d81ea 0x15ac41684bf07ea 0xec2b5c3f90a92)))) (q (q (q (w 0xaac41282750472 0x20961fb858f0552 0x59c10e8255054d 0xa74112425582c6) (w 0x20b619088d4853b 0x14823a3c30d0e8d 0x108c4c384ff0746 0x7042bb43a3851a)) (q (w 0x11a4233852089ff 0x6e40e6814a88cf 0x1b620dcc1e903a2 0x1b9c37186e113e6) (w 0x44433941d18db6 0x1f3c38544698c82 0xd3416884c68db3 0x197423185350fae))) (q (q (w 0x149c4ae87ef0382 0x24843bb852d12d6 0x22c11381ef139e 0x2ec425465d8122) (w 0x19cc38886f70e1a 0x11f41fd85ef03a2 0x273c3bb83b308a2 0x89c0ed892113b2)) (q (w 0x7bc32e800b0122 0xb243a841d18116 0x74629781d0844f 0x12821a2c32d0689) (w 0x184414d465d8316 0x1d43d3842c8537 0x1bbc32b86730dee 0x52a03ac6c70c82)))))) (q (q (q (q (q (w 0x1b1a216c16d0fce 0xb8426146118a5e 0xa7431842df85be 0x5bc245429d81da) (w 0x34406869e85c3 0x78a245c105106a 0x1a9c226846f02d2 0xb415684a71326)) (q (w 0x1a8c3e181930a3a 0x53431a86ab0486 0x8cc11a893102da 0xa4c34b8685045a) (w 0x1ab420886a10d2a 0x1472016c3770c9e 0x1a9c25084a70f86 0x76c13384df089a))) (q (q (w 0x17642f78603005a 0x16fc2bf85950aae 0xddc16585c50b82 0x1ab420883d70d36) (w 0x1a9435481050212 0x304327848b08ae 0x294063869d0116 0x89414986970d2a)) (q (w 0xbc40bb801e805b 0x58423d800f1262 0x41430582d90f16 0x89434a808b005a) (w 0x41c0458694803f 0x89434c885b003e 0x1e3c083401f852a 0x5a60458501005b)))) (q (q (q (w 0x1de43624193891e 0x5a61498169122a 0x22c08387790199 0x1f420f1c3ef01a2) (w 0x16542ab802b038a 0x29432382070b8a 0x1b54045810712c6 0x4640f187190d1a)) (q (w 0x5a41a382f90506 0x1de430f402b8326 0xa4c0c9802b0c52 0x64e04588188057) (w 0x99c0ec81711349 0x6fc0de857d030a 0x716045810702b6 0x8944a181930055))) (q (q (w 0x20640b4402b803e 0x250c01584110116 0x892015c01f044a 0x7120b4c9430116) (w 0x19440c9c7790a62 0xac0b481050242 0x7c4a182250526 0xa4c0c989688057)) (q (w 0x7c11289430056 0x5c4100814a8057 0x56c0de89070466 0x64e14986c91342) (w 0x6fc49882671349 0x64c060813502b6 0x250c0b48107020a 0xae015801f044a))))) (q (q (q (q (w 0x1ea40c8830d0199 0xd1c083815b037e 0x41408f81cb0096 0x894015896b0116) (w 0x1b0a015c943003e 0x7c4a182930f1e 0x22c11281070056 0x273a00fc2251286)) (q (w 0xd2200fc01f01da 0xd22015c34b0642 0x74411840cd801a 0x4d649d8920823f) (w 0x182a0b4c52d0dd1 0x58416c847b099a 0x3400588348323 0x7160ad89208327))) (q (q (w 0x277422a81d18df6 0x14a429681690322 0x20fc285848c82d3 0x24220c8c78908f6) (w 0x13a44e384010a3e 0x7bc1898455103a 0x203c29941e390fa 0x9bc065828d0512)) (q (w 0x162c4f4849d0efa 0xac1a5819103c6 0x24048808b0692 0xab60c9887d03de) (w 0x7bc165c1c50465 0x257449042ad855a 0x6421a3c49d05e3 0xd2c1a381e302c2)))) (q (q (q (w 0x64c0f783490056 0x21f4156852b138e 0x209c523818e8323 0x271c28284fd0a3e) (w 0x1ba20c7c1ef09d2 0x63c22a847b0a16 0x20d404286fb0dbe 0x6440e2887d0326)) (q (w 0x26c43da416982d2 0x20dc0d0842d031f 0x2424104816d03de 0x5b60f7822d0466) (w 0x6ea0c8c41f1221 0xc1c1a541e384ca 0x47c115420985ae 0x55e0ab8247023f))) (q (q (w 0x14c0288011025d 0x4be0c7814a80a3 0x109a0c7c28d11c1 0xae41a1412b8256) (w 0x99609682ce845b 0xca156c4b1095d 0x4e40c140338526 0xae614987d48307)) (q (w 0x1f1a14bc2971025 0xaf411642cf8526 0xaf60408106845b 0xa1e14582871361) (w 0x1e444bb8175131d 0x2614376428b85b2 0x1a0a183c431067a 0x164c32b434386aa)))))))) (q (q (q (q (q (q (q (w 0xd1e38a86c70dee 0x25321aac4bd1141 0x1b0a1ebc95702ea 0x107e33686db016e) (w 0x1db2213c16b110d 0x1bdc36e870d05a2 0x1760fc805c885b 0x10fa218c9cf0b95)) (q (w 0x186a245c10901d2 0x172a257c67d0392 0xa0c36844b18392 0x1022261c7c10ca2) (w 0x16da204c4070f3e 0x112c22b84df03b6 0x343bb44cd89a6 0x1ae403f867889fb))) (q (q (w 0x195c08c86228a0b 0x1f744b885048a17 0x3dc4bf83b701ee 0x24dc0ce853a81ef) (w 0xaa415381670a3a 0x9c0ca8182833b 0x1fd20c1c25b04b2 0x25ec153c1cb039e)) (q (w 0x14bc34045058286 0xfe22bfc4690aaf 0x18f440545938b02 0x155e2ab843e8b7f) (w 0xa9c13482c71375 0x94c3c087ff03a6 0x1a041f48672858f 0x4241008011120a)))) (q (q (q (w 0x1f34446867887d3 0x1db42ef866d092a 0x19ec11284510852 0x233c4c685328b83) (w 0x125424b844b05f2 0x10a43b685df0cda 0x1a0c2f6867b044a 0x155c2828a1d058e)) (q (w 0x31433885c10ce2 0xfa4134826b02fa 0x287416386830bda 0x8962bf85570a0a) (w 0x74c2cc836b0ce5 0x74e2bf8109044a 0xbc0d987610655 0x74c15387f5030a))) (q (q (w 0x141450e82c70212 0x1c41fa41b38aae 0x6ce4b381b283a7 0x26a112c6050865) (w 0x1872105c0a10416 0x1fc2a386b1115a 0xaca153c4bf0876 0x1f1418342b38076)) (q (w 0xc1e0898620858f 0x1aea1b5c1170cad 0x341d943e992e6 0xcfa282c1bf0867) (w 0x206c1d5457f8b56 0x164e2c982228b33 0x277a2e0c9b30465 0x14241a045c58492))))) (q (q (q (q (w 0x44510434188ee 0x3a610780e888ef 0x11a2107c9551241 0x1daa284c109118a) (w 0x265c1c180c9083a 0x140449040c98576 0x314044874e8c0b 0x70411a8a470fce)) (q (w 0x179439b461d837a 0x2c11446318e62 0x5a4204834b04ce 0x8a60ad81bf066a) (w 0x6fc0be801f0c61 0x5a43bc84510eaa 0x1cfc0ad811f066a 0x187408f822905f2))) (q (q (w 0x5a40ad8857003e 0x8d4114461d866a 0x179408982f90e9e 0x1c8c38b871b0cee) (w 0x5f442b801f0c4a 0x56c0de81c1037e 0x5a43bc84510eaa 0x8a6490861d066a)) (q (w 0x3400587a90949 0x217c2c5840908ae 0x129619a8169061a 0x187628883631095) (w 0x1896490817d12b9 0x1c4438686d9092a 0x18c6228875505a2 0x18c231ac39f0135)))) (q (q (q (w 0xd8c23185e10c3a 0x5a4252801f06ca 0x1b641ae461d866a 0x10121aec70f0e1a) (w 0x18c620c8449147a 0x178406a81d506b9 0x179402a846302fa 0x1c24386870b0022)) (q (w 0x102417c86310a12 0x11443aa801f018a 0x5a431b8109094a 0x4407f40d5866a) (w 0x35421f8573082e 0xcd40b488570212 0x21ea06ac2290c3a 0x8a430e8349046a))) (q (q (w 0x3541f6874e81ff 0x35619a80ff003e 0x14401b81a30de5 0x215c21f874f0382) (w 0x3540c8861d01fe 0xde19a8169003e 0x63c4a581a50745 0x3540c884a5006e)) (q (w 0x14ac107833502d2 0x8a430e80cd01aa 0x1c844d686f0806f 0x146230845b0df2) (w 0x199c38283bd0ca9 0xd2c0e88312819b 0x35601b887b0056 0x291c1d981e91111)))))) (q (q (q (q (q (w 0x248407fc15b0ef2 0x19c20b4c52d0e4e 0x5140ec4191860e 0x6fc07f81bd030a) (w 0x3540b4892102b6 0x5dc4d940d5806e 0x3fe23282310466 0x19240a2c1110d01)) (q (w 0x14d416085c082d3 0x282c3bb83630d66 0x1c4c0d1ca0502b6 0x74649080d5006e) (w 0x9240eac77b1241 0xb060e88229810a 0x70428482350e9d 0x56c0de81a3023e))) (q (q (w 0x3540e882c11242 0xde19a801f006e 0x56c01b89071385 0x1d6261807481ab) (w 0x1b449283450069 0x162c14780cf00ea 0x21ec293813303b6 0x5c450589a10456)) (q (w 0xdc2be890701aa 0x1b6284815b037a 0x14d4025804301c5 0x80c0a181bd03b2) (w 0x90c11582050462 0x33c483852d02b6 0x56c2be887b0b16 0xdc03682431342)))) (q (q (q (w 0x76c4d0850900ea 0x90c43d858b0456 0x56c01b857d00da 0x10e0ad85c50a4e) (w 0xbb400780490691 0x10c307809105ae 0x14b4297815b037a 0xe9431a40439242)) (q (w 0x44132805480db 0x1964329807586c6 0x10fc21b80890212 0x2942f540d58c9a) (w 0x1d3c0e0813481c7 0x68e29786568267 0x11e20e8c143103d 0x57c0de8203899e))) (q (q (w 0xb061d4886e851f 0x2782176c0090bf9 0x5e4246430782be 0xd9429a417985ea) (w 0x68e0d1865e85eb 0x21aa0d7c1af0941 0x7243144345814a 0xea600489408747)) (q (w 0x7ec005802d11ed 0x105e04589ce87db 0x15f221bc2010605 0x484462446582ba) (w 0x8cc2138436894b 0x49c08142339342 0x41c20b878e824f 0xa544958417139e))))) (q (q (q (q (w 0x109e0f589e8882f 0x8ca21bc52f0d9d 0x1c40824233836a 0x105c14986ce8a13) (w 0xa4c20b86c70a5e 0x269c34644179242 0x1b722e0c139027a 0x13d2112c70d044a)) (q (w 0x245c26a84f58bf2 0x12a413d84950a7e 0xfe42a482f30bc2 0x171614982790f72) (w 0x13d6149891709e9 0xdb42c180ef043d 0x16042ca823703ba 0x17e613c829307f2))) (q (q (w 0x171426a82b70989 0x1f5c13d84950a7e 0xfe42a482f30bc2 0xa4c13c87b90736) (w 0x9ee25482cf063a 0xc7413d82e50ed1 0x1e6c2dd84c50472 0xfe42ca82f30fae)) (q (w 0xa4c13c87b90736 0x248213dc4a9059e 0x9ec0e085c5127e 0x1cdc39286d70d22) (w 0x1c41a242b78d9e 0xdb410f85830d02 0xadc11b81dd0bf2 0xa4c1fc85810b2a)))) (q (q (q (w 0x172a15bc6cf04f2 0x70408182930212 0x1b3c12b80a5127e 0x1df212bc6ab0d02) (w 0x8f44024293851a 0xb960c587be847b 0x2c425f805b0771 0x1dda18ec43b0b86)) (q (w 0x8ec19b43458012 0x1a4125821289ab 0xde403d82ae8427 0xde610085b6855f) (w 0x21143dc81fd066d 0x5ac23d41fd922e 0x16b4197416b82ea 0x12ee3e284ba82eb))) (q (q (w 0x1922016c08f0059 0x44c29b408f8a5e 0xd1449045b78392 0xe2e1c5886e8b8b) (w 0x18da08ec44d0239 0xd7c31b45f98ff6 0x18b401c86e88bfb 0xeac1bb87028c3b)) (q (w 0x1ce039808e8c63 0x18da276c4ed0c6d 0x13642764635889a 0x20aa26cc3710896) (w 0x1e62023c04705d6 0x11541d9835f0c6a 0x5f40c582670e6e 0xbe419a801f0e62))))))) (q (q (q (q (q (q (w 0x6fa175c2d70696 0xbae39382eb0752 0x1c9c2c585e3019d 0x14843a0435f85ae) (w 0x1374253851509de 0x118c2f785e10926 0x11342fd827107f6 0xf7435f863703c2)) (q (w 0x11541d984b70a02 0xcd400f87310e6e 0xb5c1a582f9014a 0xbae175835f0d9e) (w 0xec401b87670d7d 0x1bd419a801f014a 0x6ea1afc7bf05d6 0xcd400f82710b92))) (q (q (w 0x9a40ed85928753 0x1afc1d48335003e 0xea60df814d12ba 0x2524136875f12c1) (w 0xc8c1af43b19006 0x200c0d38961050a 0x2640b444b78376 0xd7c0848009000a)) (q (w 0x200c4b08201040a 0x12dc13481bf01da 0x44c1af42058762 0x6ec10281cb0c5a) (w 0x258c38942058762 0x4241d480770c92 0x56c37a81050d7e 0x6fc3df82eb0012)))) (q (q (q (w 0x8161d882050d02 0x124c41e85130a89 0xbfc20b84630bc2 0xd7e0c583b085d7) (w 0xea631681130d01 0x28a25bc52b0e81 0x5de0bc848d02ee 0x144e2ab810d0345)) (q (w 0x3aa28ac0770c81 0x185a075c1a9034e 0x18ca0d4c61b0222 0x46e0d4811b0226) (w 0x6a605b827904b5 0x11d4286831b0ad1 0xcf4012853d0b4a 0x9621d85ab0672))) (q (q (w 0xc0605a83010771 0xcea058c0b1055d 0x8dc0c142af9182 0x18da18dc16703c2) (w 0xe1431b433b8f76 0x7ae0f58636870b 0x18da0f6c1ed0c6d 0x13a431b447589f6)) (q (w 0x139e273863689d3 0x18da275c4eb0c6d 0x134c228445388a6 0x1396272863688a3) (w 0x18da1c0c3810c6d 0x134c1c443838706 0xe36269838c8713 0x18da271c4e30c6d))))) (q (q (q (q (w 0x13e431b41ef83de 0x13ee269880689f3 0x18da22bc4d308ad 0x20d431b450d912e) (w 0x15a646686368aaf 0x18da2c9c6150c6d 0x134c1f543998732 0x169626988ea87d7)) (q (w 0x23d21eec3dd0c6d 0x22f431b45c989a6 0x185646786368bc7 0x7ca30bc8670c6d) (w 0x26ac31b41f389a6 0x15362a686368c37 0x18da319c8db0c6d 0x21f431b406380c6))) (q (q (w 0x18f642986368c6b 0x18da326c77d0c6d 0x242c31b464f91e6 0xefe1df86368ca3) (w 0x18da2c2c5850c6d 0xba431b465391de 0x1956473863685d3 0x18da32cc9e90c6d)) (q (w 0x24f431b45dd8bba 0x1a163ce86368cef 0xab234ac9c90c6d 0x277431b42ad89a6) (w 0x56626981588d2f 0x18da1f3c3e70c6d 0x94431b46998ede 0x1a6e41b863684a3)))) (q (q (q (w 0x240234ec4d30fd9 0x242431b469f89a6 0x19fe269867e8d43 0x18da351c7630c6d) (w 0x5b431b412f825e 0x1a9626988e282db 0x18da353c4d31051 0x64c31b4347868e)) (q (w 0x102626984088327 0x18da354ca3f0c6d 0x109c31b42938526 0x1462698050884f) (w 0x18da1f6c4d307d9 0x273431b42c18582 0x32606486368d57 0x18da1c5c4d30715))) (q (q (w 0x1dfc3664047808e 0x344270834689a7 0x1ecc3de87a50d8e 0x1c5437b84170852) (w 0x1f8c21643478cae 0x5f420b81d9008a 0x114400842c808b 0x6f43bb817d030a)) (q (w 0x14b40468105037e 0x31c29384170a5e 0x37437b40459252 0x205c1b8841701bb) (w 0x149c29787d9008a 0x24a406380a512de 0x99c32a812e808b 0x1ffc0dd8455030a)))))) (q (q (q (q (q (w 0xa1c28f84e8825f 0xa5406e41bb84d2 0xb449580a506e2 0x205c0468105088a) (w 0x3448e8929018e 0x52c0d5852081bb 0x98c0f6845908ce 0x1f6409781b50376)) (q (w 0x111435380dd0816 0x340a9891d102e 0x24a4063896f02be 0x376022808d020a) (w 0x163c38987a10a45 0x3740de81c107ee 0x4244958045052a 0xb6016808d020a))) (q (q (w 0xd72022c6a7102d 0xe143f040dd8c76 0x9f4248825c825f 0x1d3a056c0ad0822) (w 0x7841fa41b5940e 0x118c22689e48377 0x7c37086e304bb 0x1aec3b686b084c7)) (q (w 0x100c1cf83ea84fb 0xa560928a06850f 0x251c01880411045 0x114c4e94041803a) (w 0x57c22589e2873f 0x95c12c43eb860e 0x176c241839484af 0x8e42b085410bea)))) (q (q (q (w 0x53c10e4403846e 0xdae1b58640888b 0x46631681190cbd 0x304428850b0a5e) (w 0x1512080c1090202 0x52a22cc3750736 0x257c10e416f82de 0xe7440a82a102fa)) (q (w 0x10a43d283fb0a86 0x105c216446783c2 0x12460c584508907 0x158a270c77708a1) (w 0x1144183450b84ea 0x2484293852905ca 0x1efc248888c8a3f 0x281c04081008923))) (q (q (w 0x25dc0e082a50b96 0xa964a182710203 0x18c2080c9430201 0xfd40ed8847109a) (w 0xfec2d88a070d7e 0x11444a1808113b2 0xbfc381452985ca 0x42439b80cd03ce)) (q (w 0x41405280c70182 0x33621487bd020e 0x276406680710a51 0x6f40e082e51286) (w 0x1244152810102be 0x31c21640cd8a3e 0x7640058795020e 0x6f4242847d02fa))))) (q (q (q (q (w 0x26244a18491037e 0x334172815f08a2 0x13841f641018a3e 0x406490810102ba) (w 0x1c9a0f3c4a904b9 0x10644c342a58a5e 0xa96152870885cb 0x183a1f6c81b076d)) (q (w 0x39404443c18782 0x2dc2ad442d8212 0x162c30244858ea6 0x10c2248c3c1006e) (w 0x14ac07284318986 0x39601a8713101a 0x109c24e898d0e25 0x7040728a0b0296))) (q (q (w 0x6f4280895d120e 0x10c01b80cf1242 0xe9415f88750012 0xf04248838d070e) (w 0xe0c1614043854a 0x14d40158451107e 0x396152847d0b16 0x21423487930235)) (q (w 0x121436340438086 0xd8c43943c18dee 0xcd400f8598884f 0xb1403889d906e2) (w 0x15da021c0430786 0x7cc372448583a2 0x93c242884f0296 0xe0c22380a3035a)))) (q (q (q (w 0x1ebc1b08401074a 0xac3d589d706c6 0x2404985350696 0x10c005858b0006) (w 0x21a20f9c52f054a 0x7cc29a83890576 0x291a127c00b0056 0xb84287857d0496)) (q (w 0x93c1b28921054a 0x241c484fb0576 0x24c1f285350b16 0xa94021800b0056) (w 0x143c271826a849f 0x12c4365823504e2 0x1cd41d185370e9e 0x1c3a170c7390c52))) (q (q (w 0xcd400f85510b76 0xb8438a834d0012 0xd5c177878d1242 0xe0c29382c306b2) (w 0xcd400f83e5049e 0xac0f9858b0126 0x2c1a584010a6a 0x7cc38982a50086)) (q (w 0x14d4268893a83e7 0x3940f9424f9242 0x6b20f9c00b0012 0x166a0d6c2bf0742) (w 0xedc173831f0902 0x16cc2e184c70992 0xb861fb843b0bce 0x19e433e8671095e)))))))))) (q (q (q (q (q (w 0xb9e1b886750cd6 0x10b405181290c01 0x764067803502e2 0x24ec0df8345033e) (w 0x240388335003e 0x10ec2a389210006 0x14d41a682e7074a 0xafc18980090bf2)) (q (w 0xe3c005834b05f2 0x253c43a838d070e 0x2764049809503e6 0xcd400f80710086) (w 0x28c1b785348147 0x7cc1c382bf0576 0x13fc17040a3849e 0x1c2c36987070e1e))) (q (q (w 0xbe418985f90dee 0x7c29a834b069a 0x27641b88071066a 0xe3404a800b0012) (w 0xbd41c3838f057e 0x28c4a78875084e 0x10e021809303e6 0x1c41e04093810e)) (q (w 0xf0c1a582f90b8a 0x28e1b880430ce6 0x11a20cfc49d0de5 0xf0c2c580a30126) (w 0xf0c1a540938086 0x1ff424c40a38086 0x1b6421485df0e1a 0xcd400f84510e8a)))) (q (q (q (w 0x28c00482f91242 0x28e02183850126 0x10c05183c30765 0x10d41a440938126) (w 0x24c02183c30766 0x70421840a3854a 0x111c0de842d035a 0x6fc0c380350a56)) (q (w 0xe941ad85f706c6 0x33c15287770f5e 0xac1a5858b0eee 0x2405189210692) (w 0xd604980430786 0x10044614043811a 0x10c1c684470206 0x7c42a64043806a))) (q (q (w 0xecc0e8849d0316 0x2c0de81bf0696 0xd8c295852f0012 0x1ebc021838306c2) (w 0x22c29a8921054a 0x8d41154043806a 0x28e04580348127 0x8ec19a801f0265)) (q (w 0x10c32080a30d6e 0xc4a099c0350102 0x39423e838d08a6 0xac1a5808d0012) (w 0x1152015c0350016 0x74a072c34b033e 0x164c32081db012e 0x24ac0218335003e))))) (q (q (q (q (w 0xd404080a30266 0x1c419a801f07da 0xe1c1c689d906e2 0x196200fc035011a) (w 0x1004081404383b6 0xd2c01580e5003e 0x42401a80090016 0xa94161401f8266)) (q (w 0xd615283d48057 0x1dc2040c2a50f5d 0xa941f1408d854a 0x28e1528568812f) (w 0xf4a072c2a50295 0xa9420e4133854a 0x6b615283e48297 0x106a0f8c2a51281))) (q (q (w 0xa942c341f3854a 0x93e15286168457 0x26ca161c2a506cd 0xa944db42e1854a) (w 0xba615282e885cf 0x244a177c2a50d29 0xa9412842f5854a 0xc4e152882a84a3)) (q (w 0x251a18fc2a5135d 0xa941264345854a 0x9961528264849b 0x6e2181c2a50605) (w 0xa944cb41b9854a 0x8ce152823286af 0x32203ac2a500e9 0xa9402340c9854a)))) (q (q (q (w 0x1061528040808f 0x5ba1acc2a512a5 0x22a41be416f854a 0x181c2cc839100be) (w 0xeec25f80210592 0x172c1cd89d4854b 0xd6e3dc85bf066e 0x1e32157c2af0679)) (q (w 0xb9c08f433d8366 0xb52173c1470486 0xb5609988ab003e 0xd864bb84d10c15) (w 0x1b4a1b2c3850581 0xb5c04643678a5e 0xd9e1b386d6811b 0x3921b7c52713a5))) (w 0x62c32a84b307ae 0x1bec453073e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134346),(11,7969961814928823419033),(12,7969898751338826875028),(15,14161666199),(18,170160459416566384387424135450640213360658),(21,14228750536),(22,118210050777247),(25,409860003831472150),(26,119311441690777),(27,117661637238967),(30,23576488605835282576695306),(32,68007981018575742002372745),(33,1017933376915390515),(34,981904030208155763),(35,8597196169775274377330),(40,1666451723256750181),(46,34456821090474779031592970),(49,1099002568590942322),(50,990912328102273181),(51,10183021592041931055122),(54,7859263322892843270280),(55,65289816399338940839149704),(57,1013393482733314071),(58,1013423726350508177),(64,123709286916303),(65,14429905074),(68,86871888756769),(70,119311441756367),(71,15100739608),(73,100617260679225),(75,123709622419609),(78,1441962),(81,76171477279255118197964914),(84,10551816850933027127318),(85,129207784546474),(86,940939013525403961419945697309),(88,7018560560291902968517783527350291),(92,14942272563558670942235),(93,309519770386672096487546535967),(95,222849156487367541195838472202),(100,71032472535644281364529266),(102,614088082847680097930114752627),(106,711654508266266652),(108,11806974655895043506208),(109,467996951341241270804879163528),(110,60152678570769512973785292026827137131),(111,8634058098081557733406),(113,85216178167850),(114,12081004712),(116,66497598520821549844570252),(117,544757696995631995089851752600),(123,846820507706706249576388157522),(124,10551816850933027127310),(125,10551929453568162258958),(126,10551816850382935736334),(127,8597025012095827361942),(128,8523359635189951357043),(133,10551785325185745502233),(135,1392689),(138,11437373169657520111647),(140,136349912006689),(141,86871620321313),(142,896306371617738378730550288463),(143,1121499123901980838),(145,87421443293329),(147,123705729695889),(149,8301958157414907936913),(151,8634062633025789968498),(153,136903762043084),(154,1441943),(159,14905419600110310195234),(162,136350045315097),(164,75263159357832243644145800),(165,121510733349021),(167,161635054714919),(171,136901748514985),(172,8523413677836462268531),(180,136350046289953),(181,127006882013353),(182,842273745968218226),(183,128105185665196),(186,1010262439420710375717817466898),(187,614090803631881119930512515220),(188,136355549880457),(192,2435231450700189941770),(193,6368939089060312379133258705018920),(198,8707921672960638042284),(199,1139531114798792861),(200,981871589849776161),(201,109413957820530),(206,64475265903537215234865255472750149664),(207,129207851638950),(209,1277980),(210,1080994218401956011),(212,11585118278274758623263),(214,136903761952921),(215,9298240006267967348906),(216,138554573168781),(217,6899870500373311791134),(218,9150404799259163885600),(220,72844680538322124993282214),(221,4243030392569445408790),(226,1499303),(232,131953543487632),(233,680077632351952946),(234,12349530262),(241,851283145722814619),(242,4317051569788667977746),(243,37783175123059703584112682),(245,100617462112370),(246,102816485367922),(247,102816619585650),(248,14430101654),(249,127008023109782),(250,123709756268701),(253,1040455772025577647),(254,67959316865511071794808827680395640864),(255,63140865383266934065693321275441217602),(257,1085494518957351078),(258,1117006519592149162),(259,1558296054712582170),(260,120410953343181),(261,7969808679346279465096),(263,16174596241),(264,1135043461982617789),(265,75264635128894884081279129),(274,70730425516592935480049690),(275,103367400792108542871592982),(276,16711606425),(277,120410416431258),(278,14430052505),(279,65289853522512868277403784),(281,6752305564330484818070),(286,435578046347533668746836626380672779640857),(294,136901614207129),(295,1058472920589369458),(296,6936818041063652671602),(298,6491138614733418638985928229855264),(299,777501304934493963482025934875),(300,1414163272303001642),(301,1414163272303001626),(302,4243237584543737692202),(303,32438948806682),(305,70730646877534465519370282),(306,1013423727491358865),(317,20771479611373917140677596261791432738),(318,579418204780369403677260562474),(323,8117553800061971415155),(325,1117024664487059631),(327,132506655146159),(329,9334894775044075135090),(330,9150598470542459920441),(331,68722698215453),(332,2031857),(333,3357586677029776121870),(334,247715023680618510),(338,155185874952025959905368638676399080857622),(339,510086307623423279368828608538),(342,8670987648570161209459),(343,55497297290311987246705503494408912910),(344,247615514018881117783834509330),(345,16617195862012035674647215643683971087),(346,194621209395299),(347,9150639005135713214519),(348,32438814482449),(350,10671571097),(352,9298276030116445962354),(353,123709286916241),(355,579425459663930040273724751886),(357,12282380438),(359,68726725247035),(360,1135039063198007405),(362,1121523315238363340),(367,1657386792527667271),(368,842273747646120104),(370,1013430326775996573),(371,136901748514997),(372,986406526230118514),(373,37783175096033157212422223),(374,15503999127),(375,1058469622188793970),(376,1499306),(377,3473467),(378,986399382491603098),(381,1823994135250616330),(384,12765556771658379026443),(385,98967926169768),(386,12175328519691929477130),(387,1117024664487215279),(388,129206509478033),(391,8670987648019868377263),(393,123709890977992),(397,6368961373795883989433495803322417),(398,3357640721874572009491),(399,1013431426757615773),(401,136349911097375),(402,12322888959833724805134),(403,129205167079578),(404,15100797081),(405,9298240007368015610001),(407,846853145309220564801958363154),(408,1819518574713471015),(411,34088887451680),(412,1504246261309063238),(413,1062978720179241074),(414,8264983614370068307998),(415,1504245711217672206),(416,1080990919330308294),(417,9297870661063897899023),(418,123709890822301),(419,1135030266030932124),(424,123314603015258981840576578),(426,623994324019996184319509495980),(427,129207314800794),(428,1013431426891849943),(429,2535583484941518327435183064891424),(430,896344759624742164817232420938),(431,1117021912754938010),(432,132506654990511),(434,9298276030116714438770),(435,67),(437,123155772538913),(438,1441220604195176480),(439,1121525514999652527),(444,8523229028602338467990),(446,1058472918575865970),(447,981871590655082529),(448,118211795902578),(449,120410819158130),(450,120410953375858),(453,981903480452710515),(458,112443752373284640605503538),(460,1121520566459342962),(462,11585073225236054728730),(465,1053921485226065969),(467,1499312),(468,136350046224417),(469,1540278906820018198),(470,241),(472,1116995523670524058),(473,128657491878086),(474,1751936541212688394),(476,1558295504352788506),(477,279240771163570190),(478,562984041503260701),(479,1017928976990388338),(492,123709622509772),(494,8338914727845095194738),(499,1040449723973427314),(500,8634112154473641828406),(501,109416937341175416155373675),(506,279253966913945622),(507,3383358),(508,3539006),(509,3440702),(510,1053941280395296874),(513,4126125166682962754164105734556009662746296354),(516,986405979695562867),(521,15052962048396000591900),(523,63),(527,8043708259925788049435),(528,9298240006267967611082),(531,8302025743848468324497),(532,3407934),(533,127558852731055),(535,896344759624742151614636867626),(537,128657491878055),(539,15101018170),(540,927840490828922958),(541,3506238),(542,1121523314097250473),(543,123155906789409),(544,127008761372847),(545,13356005721448724906026),(546,767611684168092490685460398120),(551,194620672491619),(552,15705333875),(553,129208120270962),(554,15705358563),(555,15436898419),(556,4243192540849809039422),(561,3473470),(562,1053969318881452207),(563,52894747638532595771514906),(564,123155906756641),(570,136905640812658),(571,7969745628951496261777),(577,76171182126842491329691690),(581,67707963312575267686416417),(582,1117024664621220008),(591,1058470170803519662),(594,123707340349597),(602,8670987640872774353070),(603,16644841596),(604,963870386419859479),(605,3948013103325702045758),(606,1135039063399170220),(607,279240771163602966),(609,138550948626493),(614,111834013960417611940257874),(617,1080966175620202557),(618,279256165937053721),(620,97863179329587),(621,4243165518152533000218),(625,134704335839346),(626,124808731189362),(627,134155586912370),(628,134155586650226),(629,134154512908402),(630,124258908258418),(634,2535583484941555220921680679804962),(635,10884029392041627942946),(636,136905641074802),(638,129205972459695),(639,1359921),(640,128655344197807),(642,1053962173465092266),(644,10738720791),(645,4125806660891960694058131874778857705832775714),(646,9298276030116244635762),(649,10604478497),(650,1008889885253623831),(651,86441553801713007995387935),(657,96723215973969593140379680),(658,3383355),(667,68723436552224),(668,1787965338231652362),(669,14315123789751604543522),(670,1842008533760098314),(671,68723436568618),(675,3514655),(676,3547451),(677,9150404799259163983904),(678,9298276030114096889970),(680,11745411121),(683,842273746773524594),(684,3383583),(686,1135006073687965820),(687,3547423),(689,503638508409663170661393010583121042931746),(690,13577366650333239771184),(691,30225396254380090508771338),(693,1115127104774112050517557689388554705292091402),(695,10551929453568162258970),(696,10671570977),(697,86871888822305),(698,100617260679191),(699,1441958),(700,396364600662482975),(701,1040432681274695830),(702,128655344132262),(703,1932087675817869326),(704,3547447),(705,32989308665882),(706,440744437123730365029233950746),(710,4612194984015730008106),(714,3547457),(715,225331384312137681361747558431),(716,391858252256100374),(718,247616118703174372530829410332),(719,1058466873409683661),(720,15052993570294320398402),(722,8670983144970533838963),(724,1040451374918820039),(725,3514703),(727,515045625596097268704669745178),(728,3449175),(729,3514711),(731,563012079787958289),(734,32342566113845914806902846),(735,4612194984015327379516),(736,1630431714076123171),(737,3514715),(738,15772115095),(739,9150666051479267631279),(740,837770147146154099),(741,34088887386144),(742,11437373169657520209951),(743,1441184320109928477),(746,136349642858551),(747,3449191),(748,3481959),(750,1032495794575179479632694444058),(751,3416427),(752,3481963),(753,76171182131349938308202610),(754,4243233078743140909098),(756,1008925627972501561),(757,32989308600346),(758,8855491084563197567006),(759,3449203),(760,2914864804417272725521),(764,1058472919313989746),(765,517946946456313882),(766,1017933926738837618),(767,123709756661965),(771,3800425643785434152982),(772,1540347076876484630),(773,15503851727),(774,113813010776223),(776,16711630906),(777,34760417753075723381891134),(778,1121520564580032626),(781,76171477238698530483658866),(782,1117005966949474319),(786,1499179),(793,120411020517490),(794,102816686727282),(797,1008926177123721291),(798,1099002566443196530),(801,118761685925911),(806,846779546565165170),(807,842274297670320242),(808,1121511768487010418),(809,8670816494190054449266),(812,1017933376915914866),(813,129205167055017),(814,1062978719843836079),(818,1040432681274720431),(819,12765664862997775466522),(827,1058472919582457970),(831,7018293144695921463842028973703194),(834,76171477238696330990370930),(843,9298276030114566692978),(844,990912328974811250),(845,842273747041992818),(846,8634062632476034154611),(847,6936818044912748806259),(848,846779546565034098),(849,1032495794575179479080858001434),(850,842273197286178931),(852,8523287577596651708530),(853,8338910223695779127410),(855,1117021358166696035),(876,1053968771675218019),(889,1392806),(893,15772115110),(911,1080962878159519856),(917,14351864145614947368975),(929,11437499272096421175318),(931,129207314800841),(932,136349106446385),(933,1612398074918617126),(934,18740564065534770753519638),(935,34088618950688),(937,10551947470165694996502),(939,129204025663563),(940,1008908577219534875),(941,2072800),(942,2072824),(943,12685009069),(946,129204361732241),(950,3984978655114472964138),(953,10738720795),(954,13355974815),(955,129205167055014),(961,108205613165563492789141574),(962,11437499272096421175334),(963,12618090910408166268998),(966,123155906691105),(968,127558852591791),(970,123705729663121),(971,282280554095039643588122443794),(972,481939041164967978),(973,1441220604195176496),(977,1441184870067208224),(978,3416379),(982,1139531116141191322),(984,100617260753046),(987,120409073901718),(988,4612208498113751007292),(991,15503581354),(996,7018293144695921571928420030791706),(997,8633787858466026315806),(1001,116560246309013),(1003,3481969),(1004,1135030266030686301),(1005,120410080493651),(1007,14430109903),(1008,1053962723422486682),(1010,65289669010057027776749704),(1011,102816753819802),(1012,123155772317757),(1013,16712073328),(1015,1966192),(1016,3416435),(1017,127558852665510),(1019,3408030),(1020,100617260753049),(1023,129205167063215),(1025,11745444009),(1028,8375664084311025746090),(1032,15089733922307694649371),(1034,517946396431958042),(1035,14430126247),(1040,1013428127954157718),(1042,16616952421096962606098828193041743903),(1046,923349534779777160),(1054,3948017612972844769342),(1057,11806479191216153165853),(1061,1835132),(1064,10671562897),(1066,12282224794),(1068,102815075917981),(1070,120407261962397),(1071,129208120205519),(1079,14497276114),(1083,16617114724944771795730637837180223498),(1084,13355966618),(1088,136904701657257),(1094,127008761307311),(1095,13960339531),(1096,936836693692129420),(1098,153824247044126197521193770264095659122703),(1102,10738720921),(1103,10671595673),(1104,8707921672962785788108),(1110,86441110967250403264249873),(1117,14429708321),(1122,12282232991),(1125,122106119917489475364913186),(1131,127008090284182),(1132,1630361895557636173),(1135,127008761258150),(1148,12618090908207934595091),(1151,1441220604195110944),(1155,102266326851750),(1158,14351864159359312584731),(1159,102816082665626),(1163,15089945614031377539106),(1164,282280554205729115229634494482),(1165,13960339657),(1166,118761685827751),(1167,127558852329623),(1168,174),(1169,100616454479923),(1171,1022419931562893483),(1173,1490998),(1174,15100985398),(1177,61057653792546199937327158),(1178,1013428126947156118),(1180,1058448728716075162),(1186,14942272563556993196059),(1188,102816485294234),(1189,1139531114798727325),(1192,13356097706),(1201,123705729687702),(1205,12282364079),(1206,833266548525547670),(1211,15503589551),(1212,11812593833),(1214,96218677321873),(1219,990912328639144093),(1221,1294366),(1222,123708951314577),(1226,128657491878089),(1228,118209782366383),(1230,9298194954321929101383),(1231,9150666051479267508390),(1232,101167352111263),(1233,9298240006267967209642),(1235,13355924648408021327914),(1244,74962256293718160435437736),(1246,1139513522210095258),(1249,123157383315624),(1250,1035926881885814886),(1253,1135036313881682090),(1256,1139531116342124698),(1257,1135036313881764015),(1260,1753174),(1261,100617260679327),(1270,117570471175457090184601610),(1275,123323641973908741550309414),(1276,1441831),(1277,401447),(1282,102816082665617),(1283,136351656902713),(1284,203417369329699),(1290,65288783476248604570755222),(1292,128658095661223),(1293,13208332681419566997542),(1295,111829881506892948957519927),(1297,1116994968276426779),(1298,1117012566837813275),(1299,981883686357368922),(1300,9298240005716868702286),(1305,109412029908202684592807978),(1307,123707340349585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457767,get4 s2457767 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457767 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x186a1c4c0c702d9 0x114c2e3438d9012 0x16542a882aa871f 0x55e0ab80e48737) (w 0x57c49042e785ce 0x267a1cfc5f902bf 0x114c25e8141001a 0x2ac19d85310743)) (q (w 0x14ac2978453073e 0x14bc2d480a28677 0x2282051c52b073e 0x114c05182bf05b2) (w 0x14c42f1439f873e 0xe7c24d852b057e 0x3e2051c0a30676 0x248205ac03b016a))) (q (q (w 0xa2431a8157071a 0x55e3268293050a 0x392149c4190891 0x62c32d890f1292) (w 0x454010805c857f 0x16042b780fb0446 0xfd202ec3670abe 0x248219dc64100ee)) (q (w 0xe96229839f8882 0xb6c1a084e50795 0x1c40f9434191ae 0x155c2298a18876f) (w 0x1ec21e0c0850d56 0x1cac2da43c383de 0xac41e7833f0772 0x286c34542b186ce)))) (q (q (q (w 0x21da1e5c137027a 0x29415f43d386ce 0x105c06c43d58ade 0x105c269833681b3) (w 0x88c17d833087af 0x105c1b3807f0b9a 0xf8e20b84288663 0xaba1f2c41709a9)) (q (w 0xabe20b843b0b56 0xaba1f6c41709b5 0x10402942af869a 0x1061b1826500aa) (w 0xaa2132c4170555 0x105c05442a9882e 0x3e620b80f88153 0x87a07ec41701f9))) (q (q (w 0x105c110421f882e 0x87620b821c8443 0xeea111c4170445 0x105c1de42ab882e) (w 0xef620b88428777 0x165a1fac41707e9 0x105c1fb4401882e 0xfe620b83f887ef)) (q (w 0x10ea1fdc41707f5 0x105c231441b882e 0x10a620b883c883b 0x2216c3670a71) (w 0xd9c17d400186ce 0x10c61b3853c85f7 0xed221ac3670b41 0x105c25f43b586ce))))) (q (q (q (q (w 0x110620b88ac8877 0x16720ffc36703fd 0x105c309444786ce 0x12161b3894488c7) (w 0x602248c3671021 0x105c2c2418186ce 0x126e20b85ca8933 0x2432257c36713d9)) (q (w 0x105c2f244b186ce 0x2fe1b380be8967 0x2e225fc4170be1 0x105c29140b986ce) (w 0x134620b874e8993 0x134e20b83670ad5 0x209226ac4170c0d 0x95226dc367082e))) (q (q (w 0x105c05d4255882e 0x138620b87b88177 0x1e621a8c36706a1 0x105c3b644fb882e) (w 0x148e20b85bc8a3f 0xb1a01ec3670079 0x105c15342c7882e 0xcde20b8336854f)) (q (w 0x67214dc4170535 0x105c112419d882e 0x9ee1b3827a844b 0xc7211ec3670479) (w 0x105c0fe431d882e 0x14a620b854a83fb 0x920e9c41703a5 0x12ea012c367082e)))) (q (q (q (w 0x105c05844bb882e 0x6d620b81b48163 0x16620f3c41703cd 0x105c0dd4535882e) (w 0x119e20b84668377 0x97229cc4170b7d 0x105c13e425d882e 0x111620b844484fb)) (q (w 0xa9222cc41708b1 0xd6a152c367082e 0x105c1cd435b882e 0x2d620b80b486cf) (w 0x1721cdc4170e99 0x105c19d405d882e 0x105e01689208677 0xd6620283590c65))) (q (q (w 0x332075c14701d5 0x5842e4402d805a 0x51e1b88534819b 0x20b229ec7490935) (w 0x1d7c49045418022 0x124c0cd81808a87 0x24820cdc2ff134e 0xf9c1e044938afa)) (q (w 0x68422a86a1018a 0x9142a6855d0312 0x55c31a82490482 0x3b408885130c96) (w 0x62c490418983de 0x9063ff89208343 0x11540ae836707f1 0x1b4430d82351242)))))) (q (q (q (q (q (w 0xe340d381e2848b 0x24840c582691272 0x62e12286d103de 0x69e32981a70481) (w 0x2941cd80710785 0x614134869b04e2 0x62c12182470aba 0x7bc1298635046a)) (q (w 0x141c1e441e39242 0x28640c9863d0d56 0x90c2ae81a70aae 0xe24129818b048e) (w 0x18d40f186830116 0x1a0c045816c8317 0x1c520b6c18b0312 0x45c045864b12c6))) (q (q (w 0x1a0c0b680c10cc2 0x24620b6c18b0312 0xbfc3754189832a 0x8c40b880e48317) (w 0x56c483896d037a 0x69e0ad87770462 0x1a4c054823f0479 0x9d4341864b0e52)) (q (w 0x126c26884370a6e 0xfdc1fc858f0abe 0x22c03881bd0382 0x56c3bb81a7010a) (w 0x1e6c491853e83c7 0x163c08886390c96 0x78c297868107ee 0x6f40e081bf02fa)))) (q (q (q (w 0x1ddc0d380850116 0x106a0d3c52b02b6 0x2440f841e38b66 0x8fe0d38920847b) (w 0x916342844b0f05 0x9e12c802704b5 0x91e2c182190875 0x9d42ec85ef0805)) (q (w 0x10741fd84d1089a 0x1c7439a85370936 0x7cc4ec42498d1e 0xed429d41f380e2) (w 0xd9e22983be84b7 0x106a1c4c40b07d9 0xfe21c6c2c90afe 0xde42bd439b8b02))) (q (q (w 0xf06011803c86f3 0x82a0e5c1cb0f19 0x13aa1e1c0870022 0x2482100c20d0402) (w 0x6dc490420d8516 0x1bc11783c6836f 0x8be0a6822280df 0x661ef80870031)) (q (w 0x1320e5c1cb1241 0x124a026c055065a 0x144c4c3881705de 0xd202ac3851176) (w 0x154234878d0a82 0x18cc45d81090d32 0x52c1ef846880ab 0x144c3198055063e))))) (q (q (q (q (w 0x8b40a540559176 0x52e45d8469087e 0x15cc16980871269 0x22ec0a584190626) (w 0xa2e018804e8297 0x15cc177c11b07b2 0x4240a5844907b6 0x3a409543139176)) (q (w 0x205436740e98062 0x31400185c91256 0x6fc0be80e9014a 0x14c07581d701ca) (w 0xc41898013000a 0xf441ec85730236 0x14c4297844907b6 0x52c02a88bb0212))) (q (q (w 0x424145803480ab 0x11a43c68011087e 0x1f92095c8bb00aa 0xbc01580e505a6) (w 0x1ac027802f8062 0x4ac1e1809b0142 0x10fc3c680870022 0x22ec084805508d2)) (q (w 0x4ae084889080ab 0x1e34224822d0689 0x4ae45d81090256 0x11241a28015009d) (w 0x42409584690236 0xe2c023404f9176 0xb4c00a82f70fbe 0x46c2248425068a)))) (q (q (q (w 0x15445d810908d2 0xd140708018802b 0x1ac01740198892 0x441e180a10136) (w 0x5404380190f1a 0x5645d8109009e 0x224043801100dd 0x22ec08480150ae6)) (q (w 0x1e34008828a802b 0x4241ed8035087e 0x5200cc0151176 0x15cc084846905de) (w 0xcca017c8bb0032 0x33c3bb83150656 0x3ac0eb80e501d2 0xbc009800500a6))) (q (q (w 0xc7c01885310fbe 0x46c29583d107b2 0x5400c84690ae6 0x4e45d810900aa) (w 0x22ec08d89350f19 0xb0a00ac003000e 0x5400884691042 0x4c45d80070006)) (q (w 0x23c29781448007 0x5c418140139176 0x248400ac1bd037e 0x28449a800d0033) (w 0x4241ed80870416 0x2482009c0130006 0x72c072402f92f2 0x1341e180a102e2))))))) (q (q (q (q (q (q (w 0x26c035822d0056 0x10fc2348003010e 0x22ec00981090f1a 0xc1f087128007) (w 0xe00988bb08d2 0x17ea009c1cf1241 0xadc3a040318986 0x17ec15081ba806b)) (q (w 0x13632d8920808f 0x1402027c1b31241 0x1b41c34053806e 0x41202ac0030212) (w 0x168c182406d803e 0x784111408f885a 0x3864878920819f 0x2482074c1cd1241))) (q (q (w 0x94449040eb830a 0x51621e89208257 0x52e34382a50df9 0x13620c2c27907c9) (w 0xd7c49041b383b6 0x6fe0ae8920837b 0x24820e6c3071241 0xafc49041cf87aa)) (q (w 0x5460a8892083af 0x2482116c37d1241 0x55449042518cca 0xa2e4d0892082ab) (w 0x53e0a782fb0ad9 0xc6a150c7590ded 0x92c50a429f853e 0x5660ac89b88497)))) (q (q (q (w 0x33a15bc50b0551 0xddc17540cf80fe 0x1f2c33886830cf6 0xa7c1b642bf8cde) (w 0x1e941fb858f0a6e 0x2ec35a42d387c6 0xe2422442eb8d76 0x1e1c29a83cd01de)) (q (w 0xddc20d85b30212 0x7ee0fd892085df 0x15ba17bc3450891 0x106c2a386b70542) (w 0x15bc3e442fb93b2 0xc1600a857a8607 0x1c54386827906b5 0xc4e34487070e1e))) (q (q (w 0x9ea18dc07f0875 0x1fc495431f89ea 0x1cc415286e88657 0x13dc222432d8d22) (w 0xad421885d28667 0x5741bc830486bf 0x576511843b00e2 0x6a2182c453051d)) (q (w 0x9e41ce43798086 0x27621bec6bf0e82 0x24821c4c07f074a 0xedc019415d82ba) (w 0x16bc1a4438b8d9e 0x1d4c28b81f2873b 0x1afc1be85890a8e 0x12bc29d41f3816e))))) (q (q (q (q (w 0x9d41398023038e 0x97c26d829b0066 0x1afc39d81e10b06 0xce05b87250d22) (w 0x97e01d81c709a5 0xa640ae80330d9d 0x1c0a019c7030dd2 0xe2c17d415d82ba)) (q (w 0xa6e381815d0066 0xcc367852b03e5 0xce381829b02ba 0x116403883d30a69) (w 0x27640ac844b099a 0x2c418089210006 0x16cc1fc855f0dd2 0x1fc4504841b0b86))) (q (q (w 0x27641bb80ed0fee 0xee402883190006 0x1fdc1f685c30fe2 0xddc14c80ed0836) (w 0xc4ec86cf016e 0x11a0acc7030066 0x276403f86cf016e 0x56449587030006)) (q (w 0x10431c41598066 0xb3417b415d8c3e 0xd8c1ce8349079a 0x3540ae80b70c5a) (w 0x276408480ed06ee 0xc088810d0226 0x1c4c0ac83350066 0x644020863e81ab)))) (q (q (q (w 0x56438980d506fe 0x3b401981090222 0x3561c789208067 0x44622e845f0989) (w 0x24820acc88d1241 0x1194490415d8b8e 0xa6401980d50323 0x7ce1f5892081ab)) (q (w 0xce01980a30e25 0xd2051c44b0cb1 0x24ac389873b0a56 0xce14c80d50066) (w 0x70406ac9771241 0x158c13983368537 0x71c2a487f1053e 0x136c1fc87f70386))) (q (q (w 0x1a4435f873b03c2 0x1d02166c0ed0e4a 0xbde39286bf05a6 0x97a17dc3051241) (w 0x136c155825f8386 0x1a4435f873b0603 0xd8449043058e4a 0xd8611f87128633)) (q (w 0x1b3c166851105ed 0x11ac1b082990dd2 0x5040c642cd891e 0x5842fc899f0742) (w 0xe3c229849f0616 0x1c4c14c81418a56 0xd9a0b0c2cd0066 0xc14367418d8706)))))) (q (q (q (q (q (w 0xf744ec832b0a62 0xcc166816108a6 0xcc42f86e90e26 0x21604280cc82c3) (w 0x2140b080ed02d1 0x33650381ba810b 0x4423b891f0135 0xda4161806b02ee)) (q (w 0x33420c80970892 0x24ac03f83a90d9e 0x14c44ec8109010a 0x1694076810d0346) (w 0x1c4c01981610006 0x3b41d4816080d7 0xc1c18584b4810b 0x2141618449049e))) (q (q (w 0x14c40848141031a 0x43438981a30832 0x1ac229803302c2 0x9dc12385ce8067) (w 0x1ae1fb858f014e 0x10ea029c0531241 0xcc0c840858922 0x1cec01a892c8137)) (q (w 0x1c4c01982990eba 0xd439d409b8136 0x33625481f2806b 0x25aa0a0c2250ded) (w 0x12ac24a41618382 0x12dc389417782fe 0xb4c0d386be82ff 0x1b3c4908725091e)))) (q (q (q (w 0x120416f846c8323 0x7f446c84f1086a 0x12a4226853909c2 0x17840b381910e6e) (w 0x14dc19b87d70bb2 0x1b3c39d827905e6 0x1c4c39286910e62 0x6460bf809b0532)) (q (w 0xa92029c30d00a5 0xba20d3c38d01ea 0x7ac00a41bb8122 0x2440ad89990462) (w 0x97c26d40159242 0x7ae03881f082b7 0x520f9c17d021d 0x91c19b41fd8322))) (q (q (w 0x2dc0fe82258d7e 0x5fc36782790e06 0x59c03d818883fb 0x10ec2f58583066e) (w 0x8540fe89d90a6e 0x1c0c13c80b7044a 0x5fc0c887250d9e 0x102c141819c816f)) (q (w 0x15c20383b5017e 0x69c15282f90052 0xfdc301858f07de 0xa40474057814a) (w 0xa6192833f062e 0x1ba2047c0a50375 0x101c17c81a700a6 0x1cc432f87130832))))) (q (q (q (q (w 0x276405283ef0d22 0x1462029c0a7011e 0x14a047c46108be 0x1b3c05b81910136) (w 0x654047879680a7 0x59c301807b03f2 0xcdc21d85830bd6 0x544ec853707ee)) (q (w 0x854367827900a6 0x276200ac17f0322 0x21c17440538636 0xcdc4958247014a) (w 0xa6401a407b84f2 0x1fc15286e906ae 0x144434887310d7e 0x281c03d89d907de))) (q (q (w 0x543678279066e 0x64405b809b02fe 0x1b3c13c8225014a 0x1c0a00ac17f002a) (w 0x107c03dc731044e 0x16cc4ec80ed01de 0xaba053c0030836 0x118c177839701e6)) (q (w 0xb241f682270162 0x1a4439887030dd2 0x170c2d9854713b2 0xfec2f780510836) (w 0x1c4c05380b78006 0x223a053c09b002a 0x1c0c316866706c6 0xc20d85c313b2)))) (q (q (q (w 0x5408980a7144a 0x1d5c28e40a78e26 0x26c39840bf840e 0xe3444a83388313) (w 0x14620c8c2c90772 0x128c03f84a703ca 0xbfc1f887370a6a 0x2c4164819105f2)) (q (w 0x16ac2a383f70c06 0x1c9420d85c30b66 0x646206840f0d22 0x12640c880410dd1) (w 0x6a42f581db02fa 0x14ac39d874104f2 0x5a43168a250a62 0x44c4ec81090d9e))) (q (q (w 0x1c4c07680a70a26 0xc1fc85490312 0x5d2020c703002a 0xeac01d80610862) (w 0x1862d9854701fa 0x29407786090809 0x92053c00313b2 0xdd426b835109c2)) (q (w 0x3f41d5803b0862 0x106c2d988f90a8e 0xbe41438292804b 0x3cc192838d069a) (w 0x1cec0538583004a 0x9e420c85310592 0x1cc436783230dd2 0x276408487250d22)))))))) (q (q (q (q (q (q (q (w 0x16cc2d5804107de 0x26c00a80030836 0x24aa012c17f0e26 0x184038807f048a) (w 0xb24053858303b6 0x1b3c374802504f2 0xfbc4ec86910e62 0xfec2eb841b0b66)) (q (w 0x68c20c809b0006 0x1043898015021a 0x18b2012c17f0a22 0x94084816900ea) (w 0x5408980ed0e26 0x169c2d8832e802b 0x2bc24880290b5a 0x276416480ef01e2))) (q (q (w 0x71c13240258006 0x58447f40298472 0x18616987048083 0x1c5203ac421080d) (w 0x163c49085270082 0x10636380150a4a 0x29e38c82d30e71 0x151c0ad849101f1)) (q (w 0x163434940ed8836 0x3c609c813d0d1a 0x88c0b28137029d 0x2be0f08743015e) (w 0x282079c2dd0055 0x53411082350012 0x93c01588df003a 0xd2a00ec4530616)))) (q (q (q (w 0xbe425940fd92a2 0x44e09e835e821b 0x3263a380c90055 0x188209ec2ed0209) (w 0x2b63178619015a 0x267438283530975 0x53e39e862f0dd6 0x24820adc1871241)) (q (w 0x1e44490415382a6 0x596401892082c3 0x24820b4c9271241 0xc3c490417592fa) (w 0x61e3fc892082ff 0x24820c4c8091241 0x10ac4904191940a 0x67632e8920832b))) (q (q (w 0x24820d3c7bf1241 0x13f449041b98372 0x71e28289208377 0x24820f2c2331241) (w 0xa3c49041f993a6 0x81e1d8892083fb 0x2482102c2051241 0x5bc490422588ce)) (q (w 0xb6016892082df 0x2482118c33d1241 0x3f4490423386de 0x9163b2892081fb) (w 0x114a127c00313b1 0x32212fc44b143e 0x5434040c98612 0xa1e138849a84cb))))) (q (q (q (q (w 0x2272147c14d0de5 0x4d43ca4293852a 0xdb41498528855f 0x9e41fb858f042a) (w 0x724157862c8527 0x22742ea42af8382 0xa4c08482af0f36 0x1d041fb858f0e76)) (q (w 0x1a0436787130eba 0xb0e14c8293802a 0xb36230845b09b9 0x1c5216ec5270585) (w 0xfec2f782cd05a6 0x1b1c0f082dd091e 0xb3c205848a85bf 0x12840d784a70362))) (q (q (w 0x14fc2fd817d014a 0x1b1c0f0871504f2 0x6be16f845705ba 0x42408180a50449) (w 0x9e43b985fa8363 0xb740d786c70e2a 0xb0c29782df0212 0x89629782c2835f)) (q (w 0x23c2db83010079 0x91c05982ab0c06 0x9e41fb858f06da 0x21408989f6807b) (w 0x91c059803d0e5e 0x85c09d83fb0bae 0x8dc0c181df0432 0x14dc0b383f90a92)))) (q (q (q (w 0x180c047858f06da 0x1c54339827907ee 0x1b1c0d782dd091e 0x2144322403d844a) (w 0x174c15a846f0c4e 0x72427a89170982 0x23c1fd85d7091e 0x1c3c1fb860304f2)) (q (w 0x8dc0c1813b042e 0x14dc1b6808f0472 0x1c543638279030a 0xf40d782dd091e) (w 0x15241fb86030b1e 0xf6161852f07f2 0xc3430680c90f19 0x77c1e040858212))) (q (q (w 0xa840d4829d0bd6 0x1524344867300fe 0x1bdc01f827907f2 0xb7436387150f1a) (w 0xf40428335049e 0x67c1a5403f835e 0x1b40058009077e 0x6bc10a803f020a)) (q (w 0x3ca004c03d0212 0x12b420584470b3e 0x13bc27c85190a36 0x160a01fc08f07de) (w 0xfc27581db004a 0x15e429a83710722 0x9e4387867300fe 0xfdc301848f07de)))))) (q (q (q (q (q (w 0xb2428980d10e2a 0x175c36e83cb0e16 0xf3a012c24f07f6 0x10c423685b90902) (w 0xa740d983730076 0x6a405885790a6a 0x1c3c339807f0542 0xb241e580250dee)) (q (w 0x1c5423486dd012a 0x6bc16e870b0d8e 0x15242af803d049e 0x106c2e185b307f2) (w 0x2416183fb0bae 0x227442e836a8013 0x27ec11040258212 0x190428a823b0f36))) (q (q (w 0x9438a8347113e 0x93c16e80090d8e 0x16041fb858f007a 0x26161852f07f2) (w 0x2201dc0110291 0xa92004c2c30a5a 0x1a0c399803d80fe 0xfe1fd85d70796)) (q (w 0x1f405e80010aa5 0x15241fa8583004e 0xcc340400187f2 0x4dc19940278012) (w 0x1e1413a827302c6 0xfe42c0833709a2 0x7841fd85ef059a 0xa7c34882b68067)))) (q (q (q (w 0xb4c0198239046e 0x163c2a485ef059a 0x78429283f907f6 0x24235848f0d9e) (w 0x2160d886c680db 0x1422047c06d004e 0x2e402340958212 0x287c22785d1012a)) (q (w 0x123c0fa86910e06 0xfec2f7824f08d6 0xdf40528126812b 0x152404a875d0232) (w 0x1b4004821507f2 0x9e367808f004e 0x2422982fb0399 0x1b62938027804e))) (q (q (w 0xcc34982390ac5 0xb3412c82d304ea 0x11ac24786c703c2 0xfe42a4806d0012) (w 0x7dc0be83fb0bde 0x14b44d1888101ca 0x23e013806d0012 0x10fc0d682ed0495)) (q (w 0x23c084802508d2 0x24013888101ca 0x941cf82ac804b 0x2943ed40258012) (w 0x17bc0f0881509be 0x11cc1e2408f87f6 0x8d427783710a1e 0x7843a184dd09be))))) (q (q (q (q (w 0x17bc1fc85810896 0x1274047409587f6 0x88a047c44b02fa 0x23c0d340b9851e) (w 0x9601280090d8e 0x564047c25f0ded 0x1b1c1fd85ef0012 0x2416a89d9004a)) (q (w 0x190c04a40bd804e 0x112c26f83710266 0x2561fd85ef03c2 0x2544ec837700c1) (w 0x24247844b09be 0xfec2f782cd00da 0x1b41aa802703c2 0x18605e80250d8e))) (q (q (w 0x93c004808f1141 0x12f401283fb0bde 0x2f403086c700da 0x14fc0be80aa80c3) (w 0x17bc37b825f0e2a 0x1b1c0f0824f07f6 0x1b4004806105be 0x96013852d004a)) (q (w 0x6c40ad81cb0139 0x14bc16f80250d8e 0xa6c29b4025804e 0x9c36385270e2a) (w 0x186013852f0012 0x19dc03a817d01c5 0x114c293818d003a 0x85400480250212)))) (q (q (q (w 0x9c03083f90b02 0x741bc86f6803b 0xe2413c83f90a92 0x262c3c684690e2a) (w 0x9400184530a4e 0x1843638009004e 0x940048453027a 0x9c29780610212)) (q (w 0xf12004c0270a5a 0xb5c104801f0266 0x96132801d83e2 0xe52013c52704c9) (w 0x17cc269844d02ee 0x12c405980af046e 0x1fc07d856f0b9a 0x177c1fc85810abe))) (q (q (w 0x17bc0f082cd07c6 0xa4339806187f6 0x29c1fb858f01e2 0x14fc12a806080db) (w 0x1cbc39e867d0492 0x163c053806d0d1e 0x7841fc858107ee 0x944ec86c7004e)) (q (w 0xe4c20940258012 0xb3c07684df05fa 0x1c3c36e86d906ba 0x1ac34482d10e2a) (w 0xb341f783e30bbe 0x241fd85ef03c2 0x29c36380270ce6 0x2401286c7004e))))))) (q (q (q (q (q (q (w 0x1c540d486f6804b 0x78401283f90a92 0x9633980270d8e 0x4dc19880b3008d) (w 0xfe42c0807f019e 0x2013c1e1049e 0x198c13c827b0546 0x5dc27980270cfa)) (q (w 0x137450f83e30bbe 0x113426f837b059a 0x93c0f083fb0bde 0x1b1c21f80d11096) (w 0x24012870d0e16 0x9629386ce8003 0xecc40a80a510f1 0xc2013c1c702fa))) (q (q (w 0x8ba018c0a50186 0x24083849300e2 0xd60048034808f 0xc41fc8581008d) (w 0x1b1c3ad81e10002 0x400480268063 0x29a013c0310d8e 0x1d6c018802701ba)) (q (w 0x241f185df0d8e 0x14ac000c001010a 0xc613f8566804f 0xd2023c52f04c9) (w 0x601380010a5e 0xfe42a482570bf5 0x227c32f402783c2 0x9c2ea868104ee)))) (q (q (q (w 0x9e23580330136 0x9a019c1230c45 0xd600080250a4e 0x14bc030c09b0d01) (w 0x940d880010eb6 0x184400a4025806a 0x7cc29f40158cd2 0x10dc36340358a6e)) (q (w 0x78401a871480d7 0x9a01ac06b004a 0x403580350a5e 0xa8c2e68672804f) (w 0x93c27084f304f6 0x17bc16683f90b02 0x14fc09c827907f6 0x1c3438781e10e2a))) (q (q (w 0x9c00a80250012 0x14bc0308000802b 0x10dc0424001802a 0x200ac0270002) (w 0x600a80270362 0x243ad806b0626 0x1c40198672802b 0xfd419d85cd0392)) (q (w 0xc7c11b81dd0f36 0x1c1c38782d10e2a 0xfe42c785810d12 0x54127870d07ee) (w 0x1ac00080090eb6 0x429782928003 0x2629687128003 0x600085310002))))) (q (q (q (q (w 0x1ada00ac15f0fe5 0x435f40258002 0xe9c0f286f2804f 0x24ac019c08b038a) (w 0x24aa01ac00104ca 0xe8c29b40618002 0x104339406b8e72 0x8d41454025804a)) (q (w 0x149c38a836d0083 0x1b1c1fb858f0e26 0x9601280010d6e 0xae432f406d847e) (w 0x940fa82af0c5a 0x9451b82650d9e 0x1ba2013c265004e 0x14bc012407580f6))) (q (q (w 0x11e023802480f7 0x1af40fa804107ad 0x11c0128001004e 0x2b2013c0250a5e) (w 0x130c03587a30392 0x180c1fc85490b2a 0x28dc20d85c307ee 0x9c03686cf0a56)) (q (w 0x940238061094a 0x2312012c07b0e76 0x449580278212 0x11e01282650083) (w 0x4495822908d1 0x11c2978047004a 0xd2000c0250082 0x94c000c0010a5a)))) (q (q (q (w 0xd60eb8000804b 0x1060d183bb0e29 0x27406280478382 0x1c4c29381a1006a) (w 0x3140eb40618002 0x18600080610a26 0x2035c1c10369 0x79c3a0406d840a)) (q (w 0x21639d807b8e62 0x22e38582d104b9 0x1022047c6a50001 0x1a0a04ac72f021a) (w 0x22c386409b83ce 0x5f4030875b0117 0x2ae0f48000814f 0x2056c1ed0001))) (q (q (w 0x68400040af850a 0x2f606280008167 0x2061c0c70001 0x30400040c584ce) (w 0x31e13480008183 0x2064c26d0001 0xa3400040cf84d6 0x376137800081a3)) (q (w 0x2071c1ef0001 0x98400040eb81d6 0x3c6144800081db 0x2079c5570001) (w 0x1854000410d82d2 0x46601281808227 0x2091c17f0001 0x38400041338df6)))))) (q (q (q (q (q (w 0x4ee4a5800081c3 0x209ec7e70001 0x24cc000414985c2 0x58e326800082b7) (w 0x20b4c64f0001 0x26f400041778ca2 0x6060c4800082ff 0x20c1c1910001)) (q (w 0x4ac00041858d2e 0x19603280008257 0x20c4c69b0001 0xc9c000418d8d3e) (w 0x6760ce80008323 0x20cfc2410001 0x364000404d809a 0x63e0c7800081b3))) (q (q (w 0x208fc11f0001 0x64c00041a18372 0x13e02780008327 0x20d4c6a90001) (w 0x3fc00041ad8376 0x6be0fc800081ff 0x20d8c6ab0001 0x17140004037806e)) (q (w 0x6d60de80008367 0x20dcc2070001 0x216400041bb9292 0x7261728000837b) (w 0x20e5c4170001 0x404000402d805a 0x75e11880008203 0x20eec2330001)))) (q (q (q (w 0xb9c00041df845a 0x55e0ab800083c3 0x1720f2c7b70001 0x73c000405d804a) (w 0x60b68000839f 0x15a0b6c0250335 0x940184057804a 0xc60b280e4804b)) (q (w 0x16402d83e909bd 0x384018405980f2 0x15bc052805b8376 0xbe407e40798d6e) (w 0x195c087829681c3 0x23c05e85270e2a 0x29e38980a70ce6 0x27440d284e30a41))) (q (q (w 0x3440c784230f5a 0x110c3a040d1817a 0x140c05040fd8e6e 0x13a409880710972) (w 0x29406280bd0876 0x1c3416884968143 0x10742f0822b05f2 0x4c405086728263)) (q (w 0x4c0b8852702fa 0x39400e802f02e6 0x18422a87130226 0x4ba050c0eb014e) (w 0xcb2097c5fd018a 0xfbc35f868100fe 0x4c017413193b2 0x284097813082cb))))) (q (q (q (q (w 0x4c60308455014e 0x1b7438a80570add 0x19cc38587070d12 0x27641fc855f0d6e) (w 0x4c422a8527025e 0x15e05380610142 0x1e433940a180da 0x744ec83f90abe)) (q (w 0x18ca00ec0570142 0x115403183650a06 0x15e3ad80a700c2 0x1c2c344803d0db9) (w 0x27641f786b70ce6 0x76053801d00ae 0x14cc28980d10275 0xf6030801d014e))) (q (q (w 0xb243f0807f028d 0x1c2c36e80bd009e 0x24ac12785130f1a 0xf601e801d00c2) (w 0xbd4244815302f5 0x10742f0849705f2 0x934009801b0952 0x11a43c687eb017a)) (q (w 0x39429387150a26 0x44c386817d01d6 0x3c40ba80e48037 0x144c3c680bd0192) (w 0x7401e81130036 0x6e0308455014e 0x78200ec23d006d 0x6c389803781d6)))) (q (q (q (w 0x1cc200dc01b05e2 0x6a01ec4df0d5e 0x15da00dc7130a5a 0x11448e404f8866) (w 0x79c3604045801a 0x21439b40578d72 0x5f4059848280c3 0x276402286f280c7)) (q (w 0x170c1fc855f0606 0x5f407040458836 0x7c046886e80f3 0x98a042c39903e2) (w 0x29401a408d9452 0x29e0d683c88143 0x1b6a050c0a10151 0xec01840a98296))) (q (q (w 0xc612280b30612 0x17a410d874b0791 0x28406c89d900e2 0x16542af85d9039e) (w 0x6bc22583f9083a 0x19cc35b87130a4e 0x1e41ae403b8e16 0x12142b740798116)) (q (w 0xa0413f89d9027e 0x1c5403c835b010a 0x1c1c33987130a4e 0x1c3422a86f70d12) (w 0xa420e85e10abe 0xec1fc85950e1e 0xd6a03cc6b70036 0x149c38a8483004a))))))))) (q (q (q (q (q (q (q (w 0x2d418e816d0db2 0xa403c86dd0c76 0x10742ca855f0bc2 0x1c4c01d870d07f2) (w 0x1c1c339870f0d6e 0x9600d86f70d12 0x11a421f80310f19 0xc601281090e26)) (q (w 0x5344e18013036d 0x17641b8847102ee 0x112c22b841d0a6a 0x1b7429382c9035e) (w 0x2cc3c68031048a 0x93c03f870b0e26 0xc635b8673004a 0x154072837702ed))) (q (q (w 0x1c00581650a6a 0x93c0c183b3058a 0xb8c1a782b28077 0x148c26a838d0802) (w 0xec36e863b0592 0xc438684690f1a 0x1bdc012824f00fe 0x19cc38587070d12)) (q (w 0x6c38986b70e1e 0xc622b8122804b 0x74004c0090049 0x6c22b8123004b) (w 0x6240ab80ca8077 0x2400d80b30076 0x1cdc3128a328077 0x178439887030dd2)))) (q (q (q (w 0xec004801b083a 0x20c0d84079804a 0x115403c80e3010b 0xee004801b0076) (w 0x100203cc44d02d9 0x75c164837705fe 0x1c3438586f70dba 0x2d403c408b849e)) (q (w 0xc7420e85470bc2 0x1c3431d86dd0836 0x22c339870b0dee 0x6c22b81dd004a) (w 0x43c15440258076 0x29413886a30b22 0x58c0ab80010346 0x38c05985270322))) (q (q (w 0x422a80848003 0x94071801b0dee 0x11a2000c0090076 0x940718001030e) (w 0x12c08240018012 0x1341a481b303b2 0x2740d584cb035a 0x115c059819d0062)) (q (w 0x6e3ba83b28013 0xdaa012c07103c9 0xee08481bd113a 0x6e08281b30035) (w 0x19040e0823b09a1 0x30c08382bd026a 0xeca025c6b70002 0x1e608380350016))))) (q (q (q (q (w 0x27643ad87d907d9 0x30405286f70396 0x216000804b00f2 0x177424d80c5021d) (w 0x1f6414180a507c6 0x195c04285270e2a 0x438980790182 0xac203cc04b0dee)) (q (w 0x1dc03e82e308b2 0x12ec21485ab0b86 0x1c3420d86d90a6a 0x1adc018837708c6) (w 0xb2437b86890e0e 0xd6a03ec70b0dba 0xd4064870d04e2 0x18c38786890e0e))) (q (q (w 0x72c4ec807d0a5a 0x1c5403c87130002 0x2fa03ec04b0eb6 0x3043ec81410fd2) (w 0x170c301807d014a 0x1c54031841b07ee 0x1bdc03c852d0eb6 0x12e00087130096)) (q (w 0x12a03cc0c30205 0x1342025c0010076 0xa2c01b8235021e 0x9c00087130096) (w 0x182000c0010096 0x5f4059852b0a62 0x401bc08f004f 0x18629583648097)))) (q (q (q (w 0xae040891b0055 0x1f620a83830809 0x403e85ff0055 0x41c283588057) (w 0x21610884e88103 0x14ac22a807d019e 0x22e0258001006a 0x28a4254803f0d81)) (q (w 0x101c20581fe807f 0xbe418b82e30e82 0x44401f8497098e 0x178439d873701ee) (w 0x10742f386030b66 0x7041f783f70836 0x2b4072802f0a62 0x5f43f083710116))) (q (q (w 0x276401a852b01d6 0x4025802b0102 0x14ac000403f8372 0x19e404d867a8097) (w 0x1c140f386fe8117 0x9c000409b8dfa 0x26e04d8700804f 0x19ec3368a330ce1)) (q (w 0x9c0dc40bf8cf2 0x3460ad827c8193 0x24b206cc0ad02fd 0x276420d854701f6) (w 0xcbc1f980fc81c3 0x4dc02f84310b5a 0x3ec02e85350042 0x151c1fc807f0ade)))))) (q (q (q (q (q (w 0x10742f0841b0b66 0x24b434080218e76 0xecc16282d713b2 0x12c0be80c90002) (w 0x17202fc0b3007e 0x3c64fc805d80fe 0x34635a80d10d81 0x4aa042c0ed0109)) (q (w 0xb041c08085005e 0x32405984550096 0x276407883f8805f 0x324017873b01a2) (w 0x17c18a804b02fa 0x147a017c0b3007e 0x1a0c33686710bda 0x4a43e940d18cf6))) (q (q (w 0xf6c0438017013e 0x33c0b981710992 0xb041c080850256 0x8dc46540178382) (w 0x121401482a909a2 0x4440548137133a 0x1fc2b7805d0042 0x24b400b89d90e76)) (q (w 0x17c068802f0382 0xfe42c785e70a8e 0x402583f70836 0x11540be80c9007e) (w 0x6e400085310166 0x1aec02b86bc802f 0xa6045867c8043 0x18ac31481e70c4d)))) (q (q (q (w 0x4b4037402f8686 0x1cc1ed802f0022 0x3e421d844100e2 0x15bc4ec841b0a8e) (w 0x14ac010808d0052 0x272a010c41b0a8e 0xbe22b809d0096 0x82a01fc02700d9)) (q (w 0x4b41488935000e 0x1cc4ec83db0c3a 0x150c03880f90ade 0x42c03340578d7e) (w 0x66435f80d701a6 0xed408c854f032e 0x7dc01081390046 0x10ec02c8057031a))) (q (q (w 0x1554052800101f2 0x17bc20d854707ee 0x9c017803f07f6 0x5c05e804b0346) (w 0x8600085310d02 0x112006c00d0de5 0x9c00b80a50062 0x863408021007e)) (q (w 0x2764052856f1259 0x294000843b03d6 0x5c340841b0a8e 0x15642c784c88047) (w 0xf6c34080730142 0x7040d980a7125a 0x1a02013c001033e 0x9c017c92d00a6))))) (q (q (q (q (w 0x9e00b80a50002 0x24b2002c0050265 0x294018c43b00fe 0x9c22a806113b2) (w 0x1a0400080170042 0x14ac105854c807f 0xf6c49a8129000e 0x1e21d807100e6)) (q (w 0x19b433880df0771 0x32c1b8892d000e 0x29420d85c309da 0xc44ec4007818a) (w 0x5f429580d08063 0x8422a80070062 0x2940118027007e 0x42988001002e))) (q (q (w 0x1cc0068934800f 0x421d8071125a 0x1a040038017014a 0x400b80a5005e) (w 0x3605e8512800f 0x8d450380db018d 0x534111811503b6 0x2cc1fc85810266)) (q (w 0x24ac127810900fe 0x144c00281b30d02 0x252002c007036a 0x23a00bc00300f6) (w 0x14c439b801702fa 0xeac16283b2802f 0x106c03f83770b66 0x24ac12780290136)))) (q (q (q (w 0x5c010c53102fa 0x400380050a56 0x1c2958017038e 0x109a00bc0050002) (w 0x22404b898d07fe 0x42ff80bd0ae6 0x8c01081c68047 0x1c2958005002e)) (q (w 0xebc28640178002 0x46c02a80e709ce 0x5cc009800b068a 0x13c07283b3132a) (w 0x144c32c80ad01da 0x42402d802b01d6 0x14ac00284550006 0x8600b8001000e))) (q (q (w 0x2f432c80c5038d 0xc00b80210a26 0x5e0028455000e 0x5c00380030d39) (w 0x2ec3994021800a 0x23404d8a330047 0x2fc29585310e6e 0x1784003824f0002)) (q (w 0x840028017083a 0x840be81b88043 0x3405b867e8043 0x106c2e18021014a) (w 0x5c003824f0002 0x78c07b4021800a 0xc441908449079a 0x10640e4806506e2))))))) (q (q (q (q (q (q (w 0x144c12781090002 0x5e0038005002e 0x9e075816501c9 0x196405683a90372) (w 0x11540038003002e 0x2e200bc021000a 0x1fc32c81db018a 0x2f41fc85810d02)) (q (w 0x115401080170a26 0xc127892b000a 0xafc3364005800e 0x8c39640078cf2) (w 0x5e04d808d044e 0x16000852f0009 0x1400080c3006d 0x494035804e8043))) (q (q (w 0x12011c0090036 0x10440c5402f8206 0x3041f686670346 0xef432f4037814a) (w 0xbc0a78121052a 0x8c3818037024e 0xfdc20d858f0b86 0x24298852b0e6e)) (q (w 0x72c4ec80010042 0x1dc3244009800a 0x16541de899c8043 0x940d183f90a6a) (w 0x1434090829506e2 0x1f422a852b00f2 0x4061802b006a 0x2400281cb13b2)))) (q (q (q (w 0x76c1cd821c8047 0x2cc0ec8543018e 0x14c4099814d009a 0x6cc3ca8963140e) (w 0x4059892b013a 0xca40004025800a 0x10c10f402b800a 0xfe42c089d90042)) (q (w 0x74a010ca070d7e 0xac01040358086 0x115401180090396 0xba004c005004a) (w 0x412010c0090212 0x281c01a40238366 0x414038807508aa 0x8c20d85b31256))) (q (q (w 0x30c00481090036 0x72c4ec802b0042 0x16000852f000a 0x1c7c21c811d0ab9) (w 0x2651389c507fa 0x6e002823f0001 0xf200ec01d0009 0x1f84041837103b6)) (q (w 0x1404083fb0bde 0x12c34e81848043 0x740108455000a 0x24c19b40218036) (w 0x2ac00c81d48047 0x140e280830122 0x240fb825a804b 0x126c0a881670386))))) (q (q (q (q (w 0x1fbc05a8023066e 0x170420d854701d6 0x26c046841d0bc2 0x2da004c27102fa) (w 0x16cc127801701de 0x5f400480178836 0x6c41fd85ef00a2 0x714011400988aa)) (q (w 0x9c400480b1049e 0x23404d8001019e 0x106c2e185b30a8e 0x115400281b102fa) (w 0xe41a982c68013 0x6c400480068047 0x84025802508aa 0x2600d8005003a))) (q (q (w 0x240a481650c59 0x6c4003808d0046 0x5f4075804b004a 0x1fbc00d801d08aa) (w 0x14bc0dc8021000a 0x1e00085310002 0x71400685750875 0xa400380c5014a)) (q (w 0x6c002817d0096 0x10ec03882ca8013 0xa4004801d002e 0x3140be80a50002) (w 0x12c00d8005000e 0x1154002804b030a 0xbc400085310036 0x6000852f000a)))) (q (q (q (w 0x1e00088550009 0x1c0e280c513b5 0x71437980050002 0x4c1d44001800a) (w 0x83400040058aee 0x2627f849a800f 0x4e22881cd0001 0x33c138829b0935)) (q (w 0x55400240178002 0x33c28980af01ca 0x37400b800101d6 0x4e0598012800b) (w 0xd0416d816b0269 0x10bc25f862c802f 0x107407085e101ea 0x1c4c29580d10062))) (q (q (w 0x13943f080170752 0x8340e680270896 0x3b400980ad0256 0x14000817d0166) (w 0xe7c34e400580b6 0x5e05984510002 0x6e36082eb0d61 0x1200ec45103f9)) (q (w 0x2cc00e40058532 0x1a009c0010026 0x3a00ec0010632 0x5e4340843b00e2) (w 0x2940af819505b6 0x1a02010c001000a 0x844ec86bf0636 0x432010c005014a)))))) (q (q (q (q (q (w 0x8e0fe8195099e 0x8c4ec82a70ce5 0x14052815f041e 0x40108531003a) (w 0x1b7405189a6803b 0xc295870d0dee 0x1c1406687008043 0x269c39b40238dfe)) (q (w 0x1964225842f0046 0x1784001800102fa 0x8405980c5083a 0x5f4003841d0bc2) (w 0x74002800d018a 0x1e32001c0b30026 0x57c0018531041e 0x582001c001003a))) (q (q (w 0x69c0004005899e 0x1142001c003000f 0xc0ae81bf0266 0x4f400c40138002) (w 0x134200ec1bf02d2 0x123415d8387001a 0x13fc0d4847b0402 0x20c00e81930032)) (q (w 0x4c0718169046a 0x360008003037e 0x11e40fd800b01fd 0x6fc05980eb08a2) (w 0x80a009c0010006 0x68407482510302 0x340df8013036e 0x4d2009c0010006)))) (q (q (q (w 0x4c0798193000a 0x400181bf001a 0x1c142b287008007 0x1fc29a83770dfe) (w 0xfdc06885e70036 0x27640e0847f058a 0x35423c847d002e 0x149c0af8159073e)) (q (w 0x11440be80010006 0x11c06a40058166 0x14bc29380bd001b 0x160018001000a) (w 0x1144293815900c5 0x429780050166 0xbb404c40058006 0x1e34126801100d2))) (q (q (w 0x14084843f08d2 0x114444080e50a5e 0xc00080b301d6 0x22002c001034e) (w 0x1f8427280cf04e2 0x5140aa82d90906 0x5f407580e51102 0x77c001852f0a4e)) (q (w 0x2602d8001000a 0x400184870029 0x120c05e80408023 0x2204008810d0382) (w 0x149c0be80eb01ca 0x140ef80030a5e 0x1e00380090002 0x40af80270de5))))) (q (q (q (q (w 0xc29780070f1a 0x3c02481d0800f 0xb642bb860b003e 0xa1c095400982be) (w 0x3c0e0810c801f 0x1c08981430376 0x120a007c0050006 0x2bc05e80c702fa)) (q (w 0x2429380ad0a5e 0x1c0bb81df001e 0x3400280010006 0x400185270a5e) (w 0x11a40578212801b 0x2b423a800d0a26 0xc002852f000e 0x62002c0030a5a))) (q (q (w 0x6fc001811f0486 0x5aa001c001000a 0x734083810d0016 0xc00080eb01ca) (w 0x1cea002c001034e 0x9c409385710a7a 0xb406c812b0a66 0xc00080050286)) (q (w 0x1e07581a6800b 0x258c264400d8002 0x42439b84fb0c76 0x3940b5800b020a) (w 0x704225817d0186 0xfdc2c781cd021a 0xb40ef81a7041a 0xc0008005001a)))) (q (q (q (w 0x14ac01d84c88017 0x21441fb858f0382 0x69c0e6810d03a2 0x3e00180010016) (w 0x134408b89a70c8d 0x281c007842f0046 0x178400581d110a2 0x43422581c1083a)) (q (w 0x69c10681cd02fa 0x30401681df0346 0xc00080050186 0x40038100800b) (w 0x512003c0030396 0x400280e510f2 0x2005c0eb0006 0x15c424d400f8536))) (q (q (w 0x50c0958271001e 0x69c00180070016 0x54031400b8002 0x14bc061800d02de) (w 0x2c00080050a4e 0x24031400d8006 0x14bc061800d02ee 0x149c001800b000e)) (w 0x40d38001000a 0x18033075a 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h32 h48 h55 h59 h60 h61 h67 h71 h95 h96 h97 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457767 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R u82 Z1316 82),Z2320,Z3868⟩,⟨(R u67 Z543 67),(R u32 Z1515 32),Z2653,(R Z3979 u60 60)⟩,⟨(R (R Z773 u95 95) u111 111),Z1867,Z3017,Z4129⟩,⟨(R Z1044 u23 23),Z2093,Z3579,(R Z1044 u23 23)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1366 u59 59),Z2364,Z3908⟩,⟨Z616,(R u32 Z1618 32),(R (R Z2748 u119 119) u125 125),(R Z4026 u23 23)⟩,⟨Z807,(R u98 Z1932 98),(R Z3228 u125 125),Z4147⟩,⟨(R u82 Z1107 82),(R u98 Z2148 98),Z3641,(R u82 Z1107 82)⟩⟩,⟨⟨Z392,Z1423,(R u128 Z2477 128),(R Z3931 u48 48)⟩,⟨Z647,(R u98 Z1740 98),Z2872,Z4049⟩,⟨(R u82 Z906 82),Z1985,Z3328,(R Z4167 u60 60)⟩,⟨Z1182,Z2200,Z3738,Z1182⟩⟩,⟨⟨(R u1 Z426 1),Z1478,(R u34 (R u18 Z2561 18) 34),Z3960⟩,⟨Z715,(R u34 Z1802 34),Z2946,Z4108⟩,⟨(R u67 Z963 67),Z2045,Z3488,(R u67 Z963 67)⟩,⟨Z1248,Z2259,Z3806,Z1248⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R u82 Z1325 82),(R (R Z2328 u111 111) u125 125),Z3880⟩,⟨Z548,Z1534,Z2693,(R Z3999 u48 48)⟩,⟨Z777,Z1881,(R u128 Z3114 128),(R Z4134 u48 48)⟩,⟨Z1058,(R (R Z2114 u73 73) u97 97),Z3595,Z1058⟩⟩,⟨⟨(R u1 Z212 1),(R Z1388 u95 95),Z2376,Z3913⟩,⟨Z622,(R (R u32 Z1630 32) u64 64),Z2755,(R Z4031 u23 23)⟩,⟨Z816,(R u98 Z1942 98),(R u128 (R u127 Z3292 127) 128),Z4151⟩,⟨(R u82 Z1114 82),(R u98 Z2157 98),Z3684,(R u82 Z1114 82)⟩⟩,⟨⟨Z398,Z1430,(R Z2483 u111 111),(R Z3938 u60 60)⟩,⟨(R (R Z665 u69 69) u73 73),Z1763,(R (R Z2884 u55 55) u64 64),Z4058⟩,⟨(R u82 Z914 82),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3339,(R u82 Z914 82)⟩,⟨(R u32 Z1202 32),(R (R Z2221 u111 111) u123 123),Z3749,(R u32 Z1202 32)⟩⟩,⟨⟨Z497,(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3965⟩,⟨Z721,(R u98 Z1827 98),(R (R Z2960 u123 123) u125 125),(R Z4112 u60 60)⟩,⟨(R u18 Z983 18),Z2055,Z3496,(R u18 Z983 18)⟩,⟨Z1262,Z2268,Z3829,Z1262⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R u82 Z1332 82),Z2339,Z3884⟩,⟨(R u67 Z558 67),(R Z1552 u96 96),Z2710,(R Z4013 u60 60)⟩,⟨(R u32 Z783 32),(R (R Z1901 u69 69) u97 97),Z3177,(R Z4138 u48 48)⟩,⟨(R (R Z1074 u69 69) u81 81),(R u34 Z2119 34),Z3615,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨Z288,(R (R Z1392 u95 95) u123 123),(R u63 Z2394 63),Z3918⟩,⟨Z631,(R u34 (R u1 Z1666 1) 34),Z2787,Z4038⟩,⟨(R Z827 u96 96),(R u98 Z1950 98),(R u128 (R u127 Z3298 127) 128),(R Z4156 u60 60)⟩,⟨(R u82 Z1121 82),Z2170,Z3719,(R u82 Z1121 82)⟩⟩,⟨⟨(R Z402 u71 71),(R Z1446 u96 96),Z2513,Z3945⟩,⟨Z671,Z1780,(R u128 Z2905 128),Z4064⟩,⟨Z948,Z2017,Z3445,Z948⟩,⟨Z1215,Z2250,Z3773,Z1215⟩⟩,⟨⟨Z512,Z1500,(R (R Z2620 u55 55) u59 59),Z3971⟩,⟨Z726,(R u98 Z1838 98),Z2971,Z4116⟩,⟨(R u82 Z1007 82),Z2064,Z3521,(R u82 Z1007 82)⟩,⟨(R (R Z1282 u73 73) u81 81),Z2281,Z3839,(R (R Z1282 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z1344,Z2359,Z3896⟩,⟨Z612,(R u63 Z1566 63),(R (R Z2726 u55 55) u61 61),(R Z4022 u23 23)⟩,⟨(R u32 Z791 32),(R u34 Z1910 34),(R (R Z3199 u61 61) u64 64),Z4143⟩,⟨(R u18 Z1082 18),(R u34 Z2131 34),Z3632,(R u18 Z1082 18)⟩⟩,⟨⟨Z309,(R u32 Z1399 32),(R u63 Z2401 63),Z3924⟩,⟨Z637,(R u98 Z1735 98),Z2801,Z4044⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1979 u55 55),Z3321,Z4161⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2193 u59 59),Z3732,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z420 1),(R Z1469 u61 61),(R (R Z2539 u81 81) u97 97),Z3954⟩,⟨Z701,(R u67 Z1791 67),Z2932,Z4103⟩,⟨Z952,Z2041,Z3460,Z952⟩,⟨(R Z1234 u96 96),Z2255,Z3789,(R Z1234 u96 96)⟩⟩,⟨⟨Z524,(R u32 Z1504 32),(R (R Z2642 u119 119) u123 123),Z3975⟩,⟨Z748,Z1852,Z2994,Z4125⟩,⟨(R u82 Z1012 82),Z2077,Z3561,(R u82 Z1012 82)⟩,⟨(R u18 Z1290 18),(R Z2300 u61 61),Z3849,(R u18 Z1290 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R u82 Z1319 82),(R (R Z2323 u111 111) u125 125),Z3873⟩,⟨Z545,(R u32 Z1516 32),(R Z2673 u60 60),Z3980⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),Z1872,(R u128 Z3109 128),(R Z4131 u60 60)⟩,⟨(R Z1046 u23 23),Z2096,Z3589,(R Z1046 u23 23)⟩⟩,⟨⟨(R u1 Z206 1),(R Z1367 u59 59),Z2365,(R Z3909 u48 48)⟩,⟨Z617,(R u32 Z1623 32),(R (R Z2750 u119 119) u125 125),(R Z4027 u23 23)⟩,⟨Z808,(R u98 Z1936 98),(R u63 Z3246 63),Z4148⟩,⟨(R u82 Z1108 82),(R u98 Z2151 98),Z3665,(R u82 Z1108 82)⟩⟩,⟨⟨Z395,Z1424,(R u128 Z2478 128),Z3933⟩,⟨Z648,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2880 u55 55) u64 64),Z4053⟩,⟨(R u82 Z907 82),(R (R Z2005 u111 111) u119 119),Z3333,(R u82 Z907 82)⟩,⟨(R u32 Z1197 32),Z2211,Z3739,(R u32 Z1197 32)⟩⟩,⟨⟨Z460,Z1479,(R u98 (R u82 Z2577 82) 98),Z3961⟩,⟨Z718,(R u34 Z1810 34),Z2948,Z4109⟩,⟨(R u18 Z971 18),Z2046,Z3491,(R u18 Z971 18)⟩,⟨Z1256,Z2262,Z3809,Z1256⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u82 Z1328 82),Z2329,Z3881⟩,⟨(R u67 Z555 67),Z1535,Z2696,Z4005⟩,⟨Z778,Z1886,(R u128 Z3115 128),(R Z4135 u48 48)⟩,⟨Z1064,(R (R Z2115 u73 73) u97 97),Z3596,Z1064⟩⟩,⟨⟨Z249,(R (R Z1389 u95 95) u123 123),Z2378,Z3914⟩,⟨Z625,(R (R u32 Z1631 32) u64 64),Z2762,(R (R Z4032 u23 23) u60 60)⟩,⟨Z818,(R u98 Z1943 98),(R u128 (R u127 Z3293 127) 128),Z4152⟩,⟨(R u82 Z1115 82),(R u98 Z2160 98),Z3686,(R u82 Z1115 82)⟩⟩,⟨⟨Z399,Z1436,Z2488,Z3939⟩,⟨(R (R Z666 u69 69) u73 73),Z1777,(R u128 Z2900 128),Z4060⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3341,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1211,(R (R Z2222 u111 111) u123 123),Z3756,Z1211⟩⟩,⟨⟨Z498,(R (R Z1496 u95 95) u125 125),Z2594,Z3967⟩,⟨Z723,(R u98 Z1828 98),(R (R Z2961 u123 123) u125 125),Z4113⟩,⟨(R u82 Z997 82),Z2057,Z3498,(R u82 Z997 82)⟩,⟨Z1265,Z2269,Z3830,Z1265⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z1337,(R Z2351 u48 48),Z3885⟩,⟨(R Z561 u73 73),(R u63 (R u32 Z1557 32) 63),(R (R Z2721 u55 55) u61 61),Z4015⟩,⟨(R u32 Z785 32),(R (R Z1903 u69 69) u97 97),Z3194,(R (R Z4139 u48 48) u60 60)⟩,⟨Z1076,(R u34 Z2122 34),Z3617,Z1076⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z1393 u95 95) u123 123),(R u63 Z2396 63),Z3919⟩,⟨Z632,(R u34 (R u1 Z1668 1) 34),Z2788,Z4039⟩,⟨(R Z828 u96 96),Z1955,(R u128 (R Z3316 u96 96) 128),Z4157⟩,⟨Z1126,Z2183,Z3722,Z1126⟩⟩,⟨⟨(R Z403 u71 71),Z1447,Z2525,Z3949⟩,⟨Z692,(R u67 Z1781 67),Z2912,(R Z4085 u48 48)⟩,⟨(R u67 Z949 67),Z2021,Z3446,(R u67 Z949 67)⟩,⟨Z1218,Z2252,Z3774,Z1218⟩⟩,⟨⟨Z518,(R u32 Z1501 32),Z2623,(R Z3972 u48 48)⟩,⟨Z729,(R u98 Z1839 98),Z2972,Z4119⟩,⟨(R u82 Z1008 82),Z2065,Z3524,(R u82 Z1008 82)⟩,⟨(R (R Z1285 u73 73) u81 81),Z2294,Z3842,(R (R Z1285 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨Z184,Z1349,Z2361,Z3897⟩,⟨Z613,(R u63 Z1569 63),Z2736,(R Z4023 u23 23)⟩,⟨(R u32 Z794 32),(R u34 Z1911 34),(R (R Z3200 u61 61) u64 64),Z4144⟩,⟨(R u18 Z1083 18),(R u34 Z2134 34),Z3633,(R u18 Z1083 18)⟩⟩,⟨⟨Z315,(R u32 Z1400 32),(R u63 Z2402 63),Z3928⟩,⟨Z638,(R u98 Z1736 98),Z2802,Z4045⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1982 u55 55),Z3323,(R Z4163 u60 60)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R Z2195 u59 59),Z3733,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z421 1),(R Z1470 u61 61),(R u34 (R u18 Z2551 18) 34),Z3956⟩,⟨Z703,(R u67 Z1792 67),(R (R Z2933 u59 59) u61 61),Z4104⟩,⟨(R u67 Z960 67),Z2042,Z3462,(R u67 Z960 67)⟩,⟨Z1235,Z2256,Z3800,Z1235⟩⟩,⟨⟨Z525,Z1507,(R (R Z2645 u119 119) u123 123),Z3976⟩,⟨Z749,Z1854,Z2995,Z4126⟩,⟨Z1021,Z2080,Z3572,Z1021⟩,⟨(R u18 Z1297 18),(R Z2302 u61 61),Z3854,(R u18 Z1297 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R u82 Z1322 82),(R (R Z2325 u111 111) u125 125),Z3874⟩,⟨(R u67 Z546 67),Z1532,Z2678,(R Z3981 u23 23)⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),Z1877,(R u128 Z3110 128),Z4132⟩,⟨Z1051,Z2102,Z3591,Z1051⟩⟩,⟨⟨(R u1 Z207 1),Z1369,Z2368,Z3911⟩,⟨Z618,(R (R u32 Z1628 32) u64 64),(R (R Z2752 u119 119) u125 125),(R Z4028 u23 23)⟩,⟨Z810,(R u98 Z1937 98),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),(R Z4149 u60 60)⟩,⟨(R u82 Z1109 82),(R u98 Z2152 98),Z3670,(R u82 Z1109 82)⟩⟩,⟨⟨Z396,Z1428,(R u128 Z2480 128),Z3934⟩,⟨Z654,Z1746,(R (R Z2881 u55 55) u64 64),Z4055⟩,⟨(R u82 Z909 82),(R (R Z2006 u71 71) u111 111),Z3335,(R u82 Z909 82)⟩,⟨(R u32 Z1199 32),(R (R Z2217 u111 111) u123 123),Z3741,(R u32 Z1199 32)⟩⟩,⟨⟨Z471,Z1481,(R u98 (R u82 Z2583 82) 98),(R Z3963 u23 23)⟩,⟨Z719,(R u34 Z1811 34),Z2958,Z4110⟩,⟨(R u18 Z972 18),Z2047,Z3493,(R u18 Z972 18)⟩,⟨Z1259,Z2265,Z3823,Z1259⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R u82 Z1329 82),Z2335,Z3882⟩,⟨(R u67 Z556 67),Z1536,Z2699,Z4007⟩,⟨(R u32 Z780 32),Z1892,Z3117,(R Z4136 u48 48)⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z2116 u73 73) u97 97),Z3613,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨Z261,(R (R Z1390 u95 95) u123 123),Z2379,(R Z3916 u60 60)⟩,⟨Z628,(R (R u32 Z1632 32) u64 64),Z2767,(R Z4033 u23 23)⟩,⟨Z821,(R u98 Z1944 98),(R u128 (R u127 Z3295 127) 128),Z4153⟩,⟨(R u82 Z1119 82),(R u98 Z2161 98),Z3706,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z400 u71 71),Z1440,Z2499,Z3940⟩,⟨(R (R Z669 u69 69) u73 73),Z1778,(R u128 Z2902 128),Z4061⟩,⟨Z917,Z2011,Z3385,Z917⟩,⟨Z1212,Z2223,Z3763,Z1212⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R (R Z1497 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3969⟩,⟨Z724,(R u98 Z1836 98),(R (R Z2964 u123 123) u125 125),Z4114⟩,⟨(R u82 Z998 82),Z2060,Z3505,(R u82 Z998 82)⟩,⟨Z1268,Z2275,Z3835,Z1268⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z1341,Z2356,Z3886⟩,⟨Z565,(R u63 (R u32 Z1560 32) 63),(R (R Z2722 u55 55) u61 61),(R Z4017 u23 23)⟩,⟨Z788,(R (R Z1904 u69 69) u97 97),Z3195,(R Z4140 u48 48)⟩,⟨(R u18 Z1077 18),(R u34 Z2125 34),Z3619,(R u18 Z1077 18)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1394,(R u63 Z2398 63),(R Z3922 u23 23)⟩,⟨Z633,(R u34 (R u1 Z1669 1) 34),Z2789,Z4040⟩,⟨(R Z829 u96 96),Z1958,Z3317,Z4158⟩,⟨Z1156,Z2188,Z3725,Z1156⟩⟩,⟨⟨(R Z404 u71 71),Z1452,(R (R Z2537 u81 81) u97 97),Z3951⟩,⟨Z694,Z1789,Z2921,Z4093⟩,⟨Z950,Z2039,Z3451,Z950⟩,⟨Z1227,Z2253,Z3786,Z1227⟩⟩,⟨⟨Z519,(R u32 Z1502 32),Z2636,Z3973⟩,⟨Z735,(R u98 Z1841 98),(R Z2989 u60 60),(R Z4122 u60 60)⟩,⟨(R u82 Z1009 82),Z2067,Z3553,(R u82 Z1009 82)⟩,⟨(R (R Z1286 u73 73) u81 81),(R Z2297 u61 61),Z3847,(R (R Z1286 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨Z185,(R Z1363 u59 59),Z2362,Z3901⟩,⟨Z614,(R u63 Z1572 63),Z2745,(R Z4024 u23 23)⟩,⟨Z804,(R u34 Z1916 34),(R (R Z3201 u61 61) u64 64),Z4145⟩,⟨(R u18 Z1089 18),(R u34 Z2135 34),Z3635,(R u18 Z1089 18)⟩⟩,⟨⟨(R (R Z323 u3 3) u23 23),(R u32 Z1406 32),(R u128 Z2473 128),Z3929⟩,⟨Z640,(R u98 Z1737 98),Z2805,Z4046⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1983 u55 55),Z3325,Z4164⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R Z2196 u59 59),Z3735,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z423 1),(R Z1471 u61 61),(R u34 (R u18 Z2557 18) 34),Z3957⟩,⟨Z704,Z1799,(R (R Z2934 u59 59) u61 61),(R Z4105 u48 48)⟩,⟨Z961,Z2043,Z3465,Z961⟩,⟨Z1236,Z2257,Z3801,Z1236⟩⟩,⟨⟨Z528,Z1510,(R (R Z2646 u119 119) u123 123),Z3977⟩,⟨Z750,Z1855,Z2998,Z4127⟩,⟨Z1023,Z2089,Z3574,Z1023⟩,⟨(R u18 Z1303 18),Z2307,Z3861,(R u18 Z1303 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R u82 Z1323 82),(R (R Z2326 u111 111) u125 125),Z3875⟩,⟨(R u67 Z547 67),Z1533,Z2682,Z3997⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z1880,Z3113,(R Z4133 u48 48)⟩,⟨Z1053,(R (R Z2112 u73 73) u97 97),Z3593,Z1053⟩⟩,⟨⟨(R u1 Z211 1),Z1381,Z2370,Z3912⟩,⟨Z621,(R (R u32 Z1629 32) u64 64),Z2753,(R Z4029 u23 23)⟩,⟨Z812,(R u98 Z1938 98),(R u128 (R u127 Z3291 127) 128),(R Z4150 u60 60)⟩,⟨(R u82 Z1113 82),(R u98 Z2154 98),Z3683,(R u82 Z1113 82)⟩⟩,⟨⟨Z397,Z1429,(R u128 Z2481 128),Z3935⟩,⟨Z660,Z1751,(R (R Z2883 u55 55) u64 64),(R Z4056 u48 48)⟩,⟨(R u82 Z910 82),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3337,(R u82 Z910 82)⟩,⟨(R u32 Z1200 32),(R (R Z2219 u111 111) u123 123),Z3745,(R u32 Z1200 32)⟩⟩,⟨⟨(R Z483 u2 2),Z1490,(R u98 (R u82 Z2586 82) 98),Z3964⟩,⟨Z720,(R u98 Z1826 98),(R (R Z2959 u123 123) u125 125),Z4111⟩,⟨(R u18 Z981 18),Z2052,Z3495,(R u18 Z981 18)⟩,⟨Z1260,Z2267,Z3826,Z1260⟩⟩⟩,⟨⟨⟨(R (R u67 Z139 67) u71 71),(R u82 Z1331 82),Z2337,Z3883⟩,⟨Z557,(R Z1548 u96 96),Z2700,Z4009⟩,⟨Z782,(R (R Z1900 u69 69) u97 97),(R Z3121 u123 123),(R Z4137 u48 48)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2117,Z3614,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨Z287,(R Z1391 u123 123),Z2380,Z3917⟩,⟨Z630,(R u34 (R u1 Z1663 1) 34),Z2782,Z4034⟩,⟨(R Z826 u96 96),(R u98 Z1948 98),(R u128 (R u127 Z3296 127) 128),Z4154⟩,⟨(R u82 Z1120 82),(R u98 Z2163 98),Z3718,(R u82 Z1120 82)⟩⟩,⟨⟨(R Z401 u71 71),(R Z1442 u96 96),Z2511,(R Z3943 u23 23)⟩,⟨(R (R Z670 u69 69) u73 73),(R u67 Z1779 67),(R u128 Z2903 128),(R Z4063 u60 60)⟩,⟨(R (R Z940 u3 3) u23 23),Z2014,Z3412,(R (R Z940 u3 3) u23 23)⟩,⟨Z1214,(R (R Z2249 u48 48) u60 60),Z3765,Z1214⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R Z1499 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3970⟩,⟨Z725,(R u98 Z1837 98),Z2965,(R Z4115 u48 48)⟩,⟨(R u82 Z1000 82),Z2063,Z3517,(R u82 Z1000 82)⟩,⟨Z1274,Z2276,Z3837,Z1274⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z1343,Z2357,Z3895⟩,⟨Z584,(R u63 (R u32 Z1563 32) 63),(R (R Z2724 u55 55) u61 61),(R Z4018 u23 23)⟩,⟨(R u32 Z789 32),(R u34 Z1906 34),(R (R Z3198 u61 61) u64 64),Z4142⟩,⟨(R u18 Z1081 18),(R u34 Z2128 34),Z3620,(R u18 Z1081 18)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u32 Z1395 32),(R u63 Z2399 63),Z3923⟩,⟨Z634,(R u34 (R Z1729 u2 2) 34),Z2800,(R Z4041 u48 48)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1971,Z3318,(R Z4160 u60 60)⟩,⟨(R (R Z1176 u71 71) u95 95),(R Z2191 u59 59),Z3726,(R (R Z1176 u71 71) u95 95)⟩⟩,⟨⟨(R u1 Z417 1),Z1455,(R (R Z2538 u81 81) u97 97),(R Z3952 u48 48)⟩,⟨Z695,(R u67 Z1790 67),Z2922,(R Z4099 u60 60)⟩,⟨(R u67 Z951 67),Z2040,Z3458,(R u67 Z951 67)⟩,⟨(R Z1230 u96 96),Z2254,Z3787,(R Z1230 u96 96)⟩⟩,⟨⟨Z522,(R u32 Z1503 32),(R (R Z2641 u119 119) u123 123),Z3974⟩,⟨Z747,Z1850,(R Z2991 u60 60),(R Z4124 u48 48)⟩,⟨(R u82 Z1011 82),Z2076,Z3560,(R u82 Z1011 82)⟩,⟨Z1288,(R Z2299 u61 61),Z3848,Z1288⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z1364 u59 59),Z2363,Z3902⟩,⟨Z615,(R u32 Z1617 32),(R (R Z2747 u119 119) u125 125),(R (R Z4025 u23 23) u48 48)⟩,⟨Z805,(R u34 Z1922 34),(R u128 Z3216 128),Z4146⟩,⟨(R u82 Z1103 82),(R u98 Z2145 98),Z3639,(R u82 Z1103 82)⟩⟩,⟨⟨Z353,(R u32 Z1411 32),(R u128 Z2475 128),Z3930⟩,⟨Z643,(R u98 Z1739 98),Z2859,(R Z4048 u60 60)⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1984 u55 55),Z3327,(R Z4165 u60 60)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2198,Z3737,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z424 1),(R Z1473 u61 61),(R u34 (R u18 Z2560 18) 34),(R Z3959 u60 60)⟩,⟨Z707,(R u34 Z1800 34),(R (R Z2938 u59 59) u61 61),Z4107⟩,⟨(R u67 Z962 67),Z2044,Z3467,(R u67 Z962 67)⟩,⟨Z1247,Z2258,Z3803,Z1247⟩⟩,⟨⟨Z531,(R u32 Z1513 32),Z2647,Z3978⟩,⟨Z751,Z1866,Z3015,Z4128⟩,⟨Z1032,Z2091,Z3575,Z1032⟩,⟨(R u18 Z1306 18),Z2311,Z3866,(R u18 Z1306 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
