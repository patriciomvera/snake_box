import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s2001133 : Store4 := (node (node (node (node (node (lf 155655) (lf 3825655859) (lf 1657386792527921200) (lf 12885884992)) (node (lf 10403111059) (lf 106115490054320) (lf 3350935) (lf 10403111059)) (node (lf 6509813785) (lf 1080987069898653896) (lf 3178857) (lf 6509813785)) (node (lf 4094042157) (lf 123709890863261) (lf 10940039198) (lf 4094042157))) (node (node (lf 11208417415) (lf 101717040857256) (lf 1099011914909499570) (lf 1876088)) (node (lf 819742003734659206) (lf 1630279) (lf 3359023) (lf 819742003734659206)) (node (lf 417827) (lf 16443416787) (lf 3416479) (lf 417827)) (node (lf 1071953480082833550) (lf 123709823844560) (lf 12483584058) (lf 1071953480082833550))) (node (node (lf 7453250302387237781643) (lf 1126003273486385306) (lf 8121131065) (lf 7453250302387237781643)) (node (lf 120409073885339) (lf 8560262142083443769480) (lf 3473729) (lf 120409073885339)) (node (lf 1876149) (lf 15101272277) (lf 131951059927056) (lf 1876149)) (node (lf 132504104607919) (lf 15235342503) (lf 119858445107246) (lf 132504104607919))) (node (node (lf 96217938911367) (lf 139100906021037) (lf 1711436585126035516) (lf 96217938911367)) (node (lf 990895282651873428) (lf 183623811153934) (lf 3359067) (lf 990895282651873428)) (node (lf 15637749927) (lf 68725987057755) (lf 983064) (lf 15637749927)) (node (lf 102816619585683) (lf 199018853187658) (lf 133053121708086) (lf 102816619585683)))) (node (node (node (lf 1335431) (lf 101717107957911) (lf 1085498367919587504) (lf 15369715802)) (node (lf 14161240211) (lf 581699) (lf 3383707) (lf 14161240211)) (node (lf 1946361873) (lf 12470512450370236071954) (lf 3457387) (lf 1946361873)) (node (lf 11879686285) (lf 9298167940976811344076) (lf 105563719991326) (lf 11879686285))) (node (node (lf 109962438189190) (lf 1414163272303001642) (lf 68727597867093) (lf 138554572243056)) (node (lf 50031738724379) (lf 1630343) (lf 3522863) (lf 50031738724379)) (node (lf 1466531) (lf 16443482325) (lf 3383707) (lf 1466531)) (node (lf 62126769446959) (lf 827491) (lf 15033720928) (lf 62126769446959))) (node (node (lf 918828892453707914) (lf 68723839311931) (lf 16980599027) (lf 918828892453707914)) (node (lf 120407194820747) (lf 14631403723) (lf 3293509) (lf 120407194820747)) (node (lf 100617059377319) (lf 1558296054712647754) (lf 10469212184) (lf 100617059377319)) (node (lf 106114751733905) (lf 127558517047462) (lf 131953073193006) (lf 106114751733905))) (node (node (lf 114910844559501) (lf 106115557073053) (lf 139104664395965) (lf 114910844559501)) (node (lf 1288046537603203086) (lf 6510223437) (lf 3539291) (lf 1288046537603203086)) (node (lf 12416524425) (lf 68725718605853) (lf 95667980976156) (lf 12416524425)) (node (lf 6863008549520194945170) (lf 1941613) (lf 119859250413626) (lf 6863008549520194945170)))) (node (node (node (lf 89070240874630) (lf 101167352037526) (lf 134706483585203) (lf 138553095848026)) (node (lf 1237015) (lf 11953940565911115726914) (lf 3522847) (lf 1237015)) (node (lf 6509797393) (lf 133605361361107) (lf 3375473) (lf 6509797393)) (node (lf 15906218125) (lf 9298154428528259072156) (lf 131951999451166) (lf 15906218125))) (node (node (lf 10403029131) (lf 103916399648939) (lf 1135041812513980596) (lf 10403029131)) (node (lf 87421711769747) (lf 14027399367) (lf 3359035) (lf 87421711769747)) (node (lf 1384611) (lf 14564253847) (lf 10939924496) (lf 1384611)) (node (lf 62125695639569) (lf 1876195) (lf 16241680498) (lf 62125695639569))) (node (node (lf 3154255887) (lf 68723839311917) (lf 16846315707) (lf 3154255887)) (node (lf 8043618172539944263818) (lf 15906480331) (lf 3408207) (lf 8043618172539944263818)) (node (lf 11745419399) (lf 1126020867820241098) (lf 12214255640) (lf 11745419399)) (node (lf 8855301943827497320616) (lf 66528037642313) (lf 102266795671606) (lf 8855301943827497320616))) (node (node (lf 936845489248256136) (lf 9298023808194401697964) (lf 1139548160517701820) (lf 936845489248256136)) (node (lf 10671538318) (lf 7583965201) (lf 3473761) (lf 10671538318)) (node (lf 3959775243) (lf 139103322218715) (lf 119857237147676) (lf 3959775243)) (node (lf 12685058227) (lf 139104127393965) (lf 133053390143546) (lf 12685058227)))) (node (node (node (lf 10134560903) (lf 66524816023607) (lf 133605898215603) (lf 15033368672)) (node (lf 100615985488007) (lf 1745101) (lf 3326245) (lf 100615985488007)) (node (lf 6510092313) (lf 1744981) (lf 3187075) (lf 6510092313)) (node (lf 1360113478899384334) (lf 123709823844560) (lf 11677319203) (lf 1360113478899384334))) (node (node (lf 13624270987) (lf 138001260109979) (lf 991287) (lf 13624270987)) (node (lf 102814874558611) (lf 15638077641) (lf 3522875) (lf 102814874558611)) (node (lf 1482921) (lf 14497136790) (lf 105562780467216) (lf 1482921)) (node (lf 106114751783081) (lf 15638225095) (lf 100067235512366) (lf 106114751783081))) (node (node (lf 87420906365063) (lf 106115557187741) (lf 68726792364093) (lf 87420906365063)) (node (lf 121508719730843) (lf 15906611405) (lf 3162451) (lf 121508719730843)) (node (lf 3288670247) (lf 1126020317460381850) (lf 15033171992) (lf 3288670247)) (node (lf 92487031301390908245950482) (lf 16175145129) (lf 123157516910646) (lf 92487031301390908245950482))) (node (node (lf 3422773267) (lf 4362543153) (lf 3195139) (lf 3422773267)) (node (lf 4362330141) (lf 132506252353737) (lf 3195235) (lf 4362330141)) (node (lf 783720904639398026) (lf 139103053766813) (lf 131951865233436) (lf 783720904639398026)) (node (lf 16443187381) (lf 16175194287) (lf 123158187999296) (lf 16443187381))))) (node (node (node (node (lf 9518817198302440800262) (lf 3825655847) (lf 1657386792527724592) (lf 138551351017536)) (node (lf 12013723795) (lf 12953551032) (lf 3482023) (lf 12013723795)) (node (lf 4362330129) (lf 1008921229187940496) (lf 3342697) (lf 4362330129)) (node (lf 11879686315) (lf 139103322218653) (lf 95668115193886) (lf 11879686315))) (node (node (lf 13355901063) (lf 105565532881064) (lf 1126033512673722546) (lf 16913309820)) (node (lf 1269787) (lf 1468213065706651654) (lf 3408175) (lf 1269787)) (node (lf 811043) (lf 14832836821) (lf 3473789) (lf 811043)) (node (lf 1071952929991475342) (lf 1859683) (lf 12885426211) (lf 1071952929991475342))) (node (node (lf 112709673787531) (lf 1126002723126591642) (lf 8121032793) (lf 112709673787531)) (node (lf 102815008776339) (lf 1663051) (lf 3522881) (lf 102815008776339)) (node (lf 1026919682631073954) (lf 15101272265) (lf 133050571571216) (lf 1026919682631073954)) (node (lf 132503030849681) (lf 16040648871) (lf 123156980039726) (lf 132503030849681))) (node (node (lf 783705509597364358) (lf 139100906021021) (lf 139105067180253) (lf 783705509597364358)) (node (lf 990895282651873420) (lf 183623811121166) (lf 3391835) (lf 990895282651873420)) (node (lf 12416589993) (lf 53332555816989) (lf 16912449560) (lf 12416589993)) (node (lf 133603213631667) (lf 199018853187626) (lf 12214796342) (lf 133603213631667)))) (node (node (node (lf 1204363) (lf 101717107859607) (lf 1085498367919390896) (lf 131956025983066)) (node (lf 14161436819) (lf 680003) (lf 3359007) (lf 14161436819)) (node (lf 4362313753) (lf 14698586323) (lf 3506539) (lf 4362313753)) (node (lf 15906250925) (lf 8265136760400524181660) (lf 119857371365406) (lf 15906250925))) (node (node (lf 1138699) (lf 1414163272303001626) (lf 68727597867061) (lf 16241328242)) (node (lf 50031738740763) (lf 1646665) (lf 3162419) (lf 50031738740763)) (node (lf 1859747) (lf 14832803989) (lf 9663873040) (lf 1859747)) (node (lf 62125695688721) (lf 860261) (lf 1876003) (lf 62125695688721))) (node (node (lf 1171471) (lf 68723570860085) (lf 16980599003) (lf 1171471)) (node (lf 120409073901723) (lf 13691871370) (lf 3211591) (lf 120409073901723)) (node (lf 12282306727) (lf 1558296054712647706) (lf 10603446296) (lf 12282306727)) (node (lf 132504104607913) (lf 130857454583974) (lf 133052584837166) (lf 132504104607913))) (node (node (lf 792713258540826760) (lf 139101174472877) (lf 1139548161054703836) (lf 792713258540826760)) (node (lf 87421577519247) (lf 6510223433) (lf 3318163) (lf 87421577519247)) (node (lf 15637881001) (lf 68725987057693) (lf 100066027552796) (lf 15637881001)) (node (lf 8929061900174174208146) (lf 8389533805) (lf 123157785346106) (lf 8929061900174174208146)))) (node (node (node (lf 2617368583) (lf 100617260679318) (lf 138005018599635) (lf 15369764960)) (node (lf 100615985488019) (lf 1679561) (lf 3178789) (lf 100615985488019)) (node (lf 6510092317) (lf 16309248211) (lf 3408241) (lf 6510092317)) (node (lf 1433647) (lf 1843297) (lf 133051511095326) (lf 1433647))) (node (node (lf 11476770955) (lf 103916399648923) (lf 1103514964915290292) (lf 11476770955)) (node (lf 87421711769739) (lf 14564270279) (lf 3391803) (lf 87421711769739)) (node (lf 1417379) (lf 14161600663) (lf 95667175669776) (lf 1417379)) (node (lf 62126769446929) (lf 1908965) (lf 983075) (lf 62126769446929))) (node (node (lf 3154370575) (lf 68723839311901) (lf 16846119099) (lf 3154370575)) (node (lf 8043618171440365453450) (lf 14832771277) (lf 3457359) (lf 8043618171440365453450)) (node (lf 12282290311) (lf 990912328639266970) (lf 12482723864) (lf 12282290311)) (node (lf 8855234388183685070992) (lf 66528037642281) (lf 105565330604086) (lf 8855234388183685070992))) (node (node (lf 936845489248239752) (lf 9298010295745849426076) (lf 1139544861982818492) (lf 936845489248239752)) (node (lf 87421510402190) (lf 62128917192721) (lf 3490145) (lf 87421510402190)) (node (lf 90067113590792198824411146) (lf 123709890977949) (lf 123155772080156) (lf 90067113590792198824411146)) (node (lf 16443154611) (lf 1080994217999302828) (lf 12483231802) (lf 16443154611)))) (node (node (node (lf 10134610055) (lf 66524816023577) (lf 1126034063570518226) (lf 138553498501216)) (node (lf 10671546503) (lf 1876173) (lf 3211559) (lf 10671546503)) (node (lf 6510092305) (lf 7852433491) (lf 3219847) (lf 6510092305)) (node (lf 1360112928808026126) (lf 15101296856) (lf 11678277678) (lf 1360112928808026126))) (node (node (lf 11476885643) (lf 846779546229620890) (lf 942135) (lf 11476885643)) (node (lf 120407060603027) (lf 14027399305) (lf 3350935) (lf 120407060603027)) (node (lf 1876137) (lf 14094483606) (lf 119856431841296) (lf 1876137)) (node (lf 97318524493969) (lf 15637995687) (lf 102266258800686) (lf 97318524493969))) (node (node (lf 96216999387271) (lf 139101174472891) (lf 1711436585663037532) (lf 96216999387271)) (node (lf 121508719730829) (lf 14832738445) (lf 3277139) (lf 121508719730829)) (node (lf 7046832169) (lf 1810525) (lf 1875992) (lf 7046832169)) (node (lf 102816619602099) (lf 15638012073) (lf 12214640694) (lf 102816619602099))) (node (node (lf 5570256915) (lf 1441187618913452080) (lf 3260675) (lf 5570256915)) (node (lf 6509813789) (lf 123709085524113) (lf 3260771) (lf 6509813789)) (node (lf 837764100167843978) (lf 139103322218709) (lf 133051376877596) (lf 837764100167843978)) (node (lf 12685058197) (lf 1958063) (lf 15369502784) (lf 12685058197))))) (node (node (node (node (lf 1138823) (lf 3691405351) (lf 132507057660081) (lf 1876035)) (node (lf 14161207443) (lf 12953551024) (lf 3514795) (lf 14161207443)) (node (lf 6509813777) (lf 1080978823225868432) (lf 3359083) (lf 6509813777)) (node (lf 12684992683) (lf 139103053717661) (lf 100066161770526) (lf 12684992683))) (node (node (lf 13356032135) (lf 1531963) (lf 2007157) (lf 133057014022256)) (node (lf 32437673631771) (lf 1646791) (lf 3457327) (lf 32437673631771)) (node (lf 1368227) (lf 16443449557) (lf 3506557) (lf 1368227)) (node (lf 1450033) (lf 13060808269526108487714) (lf 12886237248) (lf 1450033))) (node (node (lf 112710479093899) (lf 1548349) (lf 8121032761) (lf 112710479093899)) (node (lf 120407194820755) (lf 745547) (lf 3178821) (lf 120407194820755)) (node (lf 1368103) (lf 123159866671304) (lf 9664659472) (lf 1368103)) (node (lf 106114751766673) (lf 130857454813382) (lf 11677769774) (lf 106114751766673))) (node (node (lf 1187857) (lf 106115557138589) (lf 139105067180221) (lf 1187857)) (node (lf 990895282651824268) (lf 183623408467982) (lf 3473755) (lf 990895282651824268)) (node (lf 11879653513) (lf 68725718605909) (lf 86871887822876) (lf 11879653513)) (node (lf 133602945163411) (lf 199018852991018) (lf 138550679928886) (lf 133602945163411)))) (node (node (node (lf 1335435) (lf 101167352135846) (lf 1085498367650955440) (lf 133055537627226)) (node (lf 99516339626131) (lf 811075) (lf 3408159) (lf 99516339626131)) (node (lf 6509797401) (lf 16309199059) (lf 3539307) (lf 6509797401)) (node (lf 12684992653) (lf 9298167940976811344028) (lf 123155906297886) (lf 12684992653))) (node (node (lf 1812062219) (lf 1414163272302936090) (lf 139104664576213) (lf 138554706460786)) (node (lf 50031738707987) (lf 7047028807) (lf 3277107) (lf 50031738707987)) (node (lf 434217) (lf 14564352199) (lf 85771570872336) (lf 434217)) (node (lf 62125695672337) (lf 893029) (lf 1876131) (lf 62125695672337))) (node (node (lf 25840603766799) (lf 68723570860077) (lf 16980598971) (lf 25840603766799)) (node (lf 120409073868939) (lf 14027432139) (lf 3342663) (lf 120409073868939)) (node (lf 100617059360903) (lf 1558296054712582170) (lf 1335320) (lf 100617059360903)) (node (lf 132504104607889) (lf 130857051930790) (lf 11677925422) (lf 132504104607889))) (node (node (lf 936828446616682632) (lf 139101174472861) (lf 1139548161054703804) (lf 936828446616682632)) (node (lf 10671571094) (lf 7584096337) (lf 3375457) (lf 10671571094)) (node (lf 1400875) (lf 123709890978005) (lf 102265050841116) (lf 1400875)) (node (lf 4094074931) (lf 139104396091597) (lf 15369453626) (lf 4094074931)))) (node (node (node (lf 4764852231) (lf 1515577) (lf 138005018599603) (lf 131956428636256)) (node (lf 10671546515) (lf 1745097) (lf 3195173) (lf 10671546515)) (node (lf 4362280977) (lf 16309182611) (lf 3457393) (lf 4362280977)) (node (lf 1360113478899417126) (lf 1585320401323098192) (lf 10604183582) (lf 1360113478899417126))) (node (node (lf 10403045515) (lf 138001394393267) (lf 1135041811574325428) (lf 10403045515)) (node (lf 102815008792731) (lf 15638012103) (lf 3473723) (lf 102815008792731)) (node (lf 1482915) (lf 14497235142) (lf 100065222246416) (lf 1482915)) (node (lf 106114751783085) (lf 1941733) (lf 1335416) (lf 106114751783085))) (node (node (lf 87420906365067) (lf 106115557187765) (lf 1135045111048782010) (lf 87420906365067)) (node (lf 8043618172539877081226) (lf 15906513101) (lf 3490127) (lf 8043618172539877081226)) (node (lf 6715398561535624495238) (lf 1126020867820241050) (lf 12885426200) (lf 6715398561535624495238)) (node (lf 8855301943827363070096) (lf 13282196222757233557544) (lf 12214362166) (lf 8855301943827363070096))) (node (node (lf 1204243) (lf 1581121) (lf 2056431) (lf 1204243)) (node (lf 2080612377) (lf 132506252353741) (lf 3514795) (lf 2080612377)) (node (lf 102815948431499) (lf 139103053766869) (lf 10469810204) (lf 102815948431499)) (node (lf 12685090997) (lf 1135037413527748780) (lf 138550948364346) (lf 12685090997)))) (node (node (node (lf 11208351879) (lf 106115288719541) (lf 1126034063570518194) (lf 16108003440)) (node (lf 12282224791) (lf 1876181) (lf 3309863) (lf 12282224791)) (node (lf 319523) (lf 14564368595) (lf 3375485) (lf 319523)) (node (lf 1071953480082866342) (lf 15101296848) (lf 12214255651) (lf 1071953480082866342))) (node (node (lf 13624369291) (lf 1126003273486450858) (lf 8121131113) (lf 13624369291)) (node (lf 102814874558603) (lf 15638143177) (lf 3375425) (lf 102814874558603)) (node (lf 1482925) (lf 1777753) (lf 123154966773776) (lf 1482925)) (node (lf 132503030849705) (lf 16040878279) (lf 105564793733166) (lf 132503030849705))) (node (node (lf 96217938927759) (lf 103916399665309) (lf 1711436585663037500) (lf 96217938927759)) (node (lf 846763051944411276) (lf 15906480269) (lf 3293523) (lf 846763051944411276)) (node (lf 11879653543) (lf 53332555817045) (lf 16107044888) (lf 11879653543)) (node (lf 133602945179827) (lf 1080992018976014504) (lf 15369420854) (lf 133602945179827))) (node (node (lf 10134659219) (lf 106115557171377) (lf 3293443) (lf 10134659219)) (node (lf 2080579601) (lf 132505178546321) (lf 3309923) (lf 2080579601)) (node (lf 3288703019) (lf 123709890928797) (lf 10469965852) (lf 3288703019)) (node (lf 16443220149) (lf 1974385) (lf 131954281152576) (lf 16443220149))))) (node (node (node (node (lf 1204359) (lf 3691307031) (lf 1085498367919587536) (lf 123159932829786)) (node (lf 12013756563) (lf 12953518256) (lf 3547567) (lf 12013756563)) (node (lf 6510092319) (lf 1728595) (lf 3391851) (lf 6510092319)) (node (lf 12685025453) (lf 139103053652125) (lf 102265185058846) (lf 12685025453))) (node (node (lf 110512261177481) (lf 33539064422427) (lf 68727597867123) (lf 16107110512)) (node (lf 50029859676187) (lf 13490512007) (lf 3506479) (lf 50029859676187)) (node (lf 1400995) (lf 14564368533) (lf 3539325) (lf 1400995)) (node (lf 35737416622097) (lf 133056209641634) (lf 14631067738) (lf 35737416622097))) (node (node (lf 918828891648401546) (lf 35738222026781) (lf 66528306077785) (lf 918828891648401546)) (node (lf 102815008776331) (lf 120410282221707) (lf 3195205) (lf 102815008776331)) (node (lf 10846928731713944436742) (lf 1794139) (lf 138548129792016) (lf 10846928731713944436742)) (node (lf 132504104607917) (lf 130857454813350) (lf 15369355310) (lf 132504104607917))) (node (node (lf 114910844559503) (lf 139101174472885) (lf 139105067049149) (lf 114910844559503)) (node (lf 1302559) (lf 1712209) (lf 3490139) (lf 1302559)) (node (lf 15637815465) (lf 68725718605901) (lf 10940022812) (lf 15637815465)) (node (lf 133603213598867) (lf 199018181902378) (lf 105565599039546) (lf 133603213598867)))) (node (node (node (lf 1335443) (lf 101167352135830) (lf 1990771) (lf 14630715482)) (node (lf 116560313360530) (lf 696393) (lf 3473695) (lf 116560313360530)) (node (lf 4362313745) (lf 14295916691) (lf 3285391) (lf 4362313745)) (node (lf 15906349229) (lf 9298167940976811278492) (lf 15369224222) (lf 15906349229))) (node (node (lf 9597722763) (lf 1414162721943142426) (lf 139104664576181) (lf 16912449656)) (node (lf 50031738707979) (lf 7047159881) (lf 3309875) (lf 50031738707979)) (node (lf 10773348927599370633250) (lf 14564352151) (lf 86871082516496) (lf 10773348927599370633250)) (node (lf 62126769446953) (lf 958565) (lf 16107462768) (lf 62126769446953))) (node (node (lf 2080514063) (lf 68723570860061) (lf 16846315739) (lf 2080514063)) (node (lf 8043618172539944263826) (lf 14832738507) (lf 3359055) (lf 8043618172539944263826)) (node (lf 12282355879) (lf 1558295504352788506) (lf 11677319192) (lf 12282355879)) (node (lf 7084346957107568115856) (lf 1908841) (lf 138550143057966) (lf 7084346957107568115856))) (node (node (lf 936845489248256140) (lf 7084401006900703232156) (lf 1139548161054572732) (lf 936845489248256140)) (node (lf 10671571086) (lf 6510223377) (lf 3408225) (lf 10671571086)) (node (lf 3959808043) (lf 123709890977997) (lf 105563585773596) (lf 3959808043)) (node (lf 12416622771) (lf 139104396091565) (lf 131953878499386) (lf 12416622771)))) (node (node (node (lf 9597689991) (lf 35737953558553) (lf 138005018468531) (lf 133055940280416)) (node (lf 12282159251) (lf 1876169) (lf 3309861) (lf 12282159251)) (node (lf 6509764625) (lf 1089990970819895442) (lf 3482023) (lf 6509764625)) (node (lf 1360113478899417102) (lf 123709890961617) (lf 138549069316126) (lf 1360113478899417102))) (node (node (lf 11476787339) (lf 138001394393259) (lf 991347) (lf 11476787339)) (node (lf 120407194837147) (lf 14564335817) (lf 3506491) (lf 120407194837147)) (node (lf 1417385) (lf 14497235094) (lf 102264245534736) (lf 1417385)) (node (lf 97318524526737) (lf 2007269) (lf 16912769148) (lf 97318524526737))) (node (node (lf 96216999387275) (lf 106115557187757) (lf 2072701) (lf 96216999387275)) (node (lf 121506572230797) (lf 14027432077) (lf 3539279) (lf 121506572230797)) (node (lf 1384489) (lf 1126020867820175514) (lf 14630469656) (lf 1384489)) (node (lf 1466419) (lf 16175145161) (lf 119858981978166) (lf 1466419))) (node (node (lf 3422740499) (lf 4362575921) (lf 2048238) (lf 3422740499)) (node (lf 2080612369) (lf 123709085556881) (lf 3162467) (lf 2080612369)) (node (lf 102816082649227) (lf 139103053766861) (lf 15369207836) (lf 102816082649227)) (node (lf 12416622741) (lf 1974511) (lf 119859653066816) (lf 12416622741)))) (node (node (node (lf 13355835527) (lf 106115288719529) (lf 1126034063570387122) (lf 16242221170)) (node (lf 12282159239) (lf 125358554317000) (lf 3326251) (lf 12282159239)) (node (lf 352291) (lf 14832804051) (lf 3391869) (lf 352291)) (node (lf 1071953480082866318) (lf 15101264080) (lf 12215148598) (lf 1071953480082866318))) (node (node (lf 13624500363) (lf 1126003273486450842) (lf 8121131097) (lf 13624500363)) (node (lf 120407060603019) (lf 14564270217) (lf 3408193) (lf 120407060603019)) (node (lf 1876141) (lf 66526963769369) (lf 15369109520) (lf 1876141)) (node (lf 106114751783057) (lf 16040878247) (lf 11677491246) (lf 106114751783057))) (node (node (lf 96217938911371) (lf 103916399599773) (lf 1711436585662906428) (lf 96217938911371)) (node (lf 990878240020267148) (lf 183623811153990) (lf 3342675) (lf 990878240020267148)) (node (lf 12416524455) (lf 53332555817037) (lf 16241279000) (lf 12416524455)) (node (lf 133603213615283) (lf 7315677227) (lf 131953610063926) (lf 133603213615283))) (node (node (lf 10403094675) (lf 106115490054320) (lf 3326211) (lf 10403094675)) (node (lf 4362330137) (lf 132506252353681) (lf 3342691) (lf 4362330137)) (node (lf 4094009387) (lf 139103322218701) (lf 138548935098396) (lf 4094009387)) (node (lf 1499191) (lf 1657386792527921232) (lf 133053792796736) (lf 1499191))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16f2318c3130669 0x14e2319c1ab0366 0x18ce31985330352 0xa7a31ac2ed05bd) (w 0xa8419a4637856e 0x130e24384c28c73 0x12c2250c5290941 0x5841ee44b18a52)) (q (w 0x18ee189835082c3 0x144231ec2cd0c6d 0x121c248463f8a52 0x190625085108923) (w 0x14f2321c16f032d 0x42322c1070206 0x12aa323c12903ce 0x4bc0ec84930a32))) (q (q (w 0x12ae04e80f28927 0x10d2324c24904f5 0x92c22e464b83f2 0xadc19c464d8856) (w 0xf0c19c464f8562 0x7bc0f4465188ee 0x195625884bc8ca7 0x195e24184a50331)) (q (w 0x4232cc14f078d 0x196e2db85cf00be 0x134a279c4f509e5 0x72c14344d38a2e) (w 0x135627a84d48cbb 0x148425f44a7894e 0x2fc00844bf8a3e 0x14a427040bb8176)))) (q (q (q (w 0x12da32fc4ed017f 0x14842594485890a 0x139a330c48d096f 0x2ec2f44485890a) (w 0x169c00840bb8b42 0x30405c80bd0b4f 0x2fc28e40bb8176 0x19962db80108cc7)) (q (w 0x422d2c5a50021 0x168400845a98b52 0xdfc1bd829e8b43 0x129624184a48ccf) (w 0x11b232bc6570981 0x5041da83b704de 0x2c0674669827e 0x16b400840cf81a2))) (q (q (w 0x11aa2d6c29f01a3 0xd4431e83b5076e 0x18f62258371073a 0x42245c63f0915) (w 0x121c254459f8b3e 0x19ae0a782128953 0xa7a336c3fb08ed 0x148428f437786ee)) (q (w 0x19be0da81428a3f 0x19c61da83b708d9 0x16de31185b70285 0x19ce2c284390b29) (w 0x120609784810931 0x19ba24cc05f01dd 0xedc20e466f8372 0x90a33bc3b10ceb))))) (q (q (q (q (w 0x12842764679806e 0x49409482128cf7 0x31c02f80f28cfb 0x180421b85fe8cff) (w 0x174c21c86008d03 0x176421c86188d07 0x1a1e06280ec8d0b 0x13b4344c529099d)) (q (w 0x138a346c2e30d17 0x70431444e38a42 0x134c247468f8b9e 0x71c142469185c6) (w 0x83234ac26b0d27 0x83234bc1250252 0x1a5c0a7866f03e2 0x53c1fd83ca8cdf))) (q (q (w 0x1a660a781a28d2f 0x1a6e12482470afd 0x422cdc59b0021 0x29c303467d8cfa) (w 0xedc20d469d8ae6 0xc3c19b469f8762 0x9540ed823c8d43 0xadc15e840c8d47)) (q (w 0x1a9e24185148d4b 0x15cc30d83690c0d 0x141629485048d53 0x14a6127816f0459) (w 0x1aae09b813d0441 0x1ab6019803700d5 0xd541ac82cf0595 0x1ac60fa82728d5f)))) (q (q (q (w 0x8fa359c3b507e9 0x8aa35ac1ef03ea 0x147c28946558caa 0x1ae60c1817a8d6f) (w 0x12cc35dc5210945 0x85c10c85608967 0x17cc0b785cc842f 0x121e24384b88433)) (q (w 0x133a25cc4b10a39 0x120c26044cf8c7e 0xdd41bb44838a2a 0xdde192843286eb) (w 0x12d4260c5170a11 0x11c40fe846a8a2b 0x1af60b783e48c7f 0xf9428ac5150459))) (q (q (w 0x148629085068d7f 0x65a202c40507e5 0x1aec28346418c82 0x1aee19484708a0f) (w 0x1316262851909b1 0x150215fc2bf00e5 0x6a40d3c5c9034e 0x18cc0d344d98326)) (q (w 0x1b061f58460834f 0x1b0e227831306b1 0xa7a362c3eb0805 0xc8c14f46c786de) (w 0xd041a1829e8d93 0x1b3609b82228d97 0x1b1a367c31f053d 0x12940cb46d186da)))))) (q (q (q (q (q (w 0x153400846d3896a 0xa1c0fa82848a9b 0x122428e84608dab 0x724014806c8913) (w 0xa0a36bc05500de 0x1b6632981e903e2 0x11a623481fd0869 0x1b6e19b831f0735)) (q (w 0x882098c1310021 0x1b76142828302c6 0x3ba36fc2f9053d 0x78c10946e180aa) (w 0xe7c169839a8dc7 0x3bc04080f08dcb 0x11d40f182428dcf 0x11d412b82408dd3))) (q (q (w 0xe7415b839a8dd7 0x1bbe192846a8ddb 0x1bc609d8027053d 0xe361c68299071d) (w 0xd521c7c3290835 0x108a379c359059e 0xe7237ac45103c6 0xac41e546f785ee)) (q (w 0xf416546f98572 0x10ca165c35506a2 0xfd237dc1f30822 0x122427043f585b2) (w 0x72c20444898692 0xb84345839489c3 0xfac1f0468b85da 0x1b7e17a86de8dfb)))) (q (q (q (w 0x1bfe16280a70699 0x1034203818b07e9 0x142428b84e48e03 0xb141f383490a13) (w 0x1c0e22884768a2f 0x1c1629580f70a91 0xa2383c44908d5 0x5e039806f002e)) (q (w 0x1002384c3610699 0x78c20e41af835e 0x6be1e981ae8e17 0xa0a1e9c1010a9d) (w 0xf4c2c1470d84da 0x1c3e19f854e87a7 0x1c462de81190a9d 0x15a225fc4bf08c1))) (q (q (w 0x8c19b4713849e 0x8f42dd4715866a 0x84238bc245049e 0x842011c0250046) (w 0x87c106471982c6 0x10f621e845a8e37 0x1c761ff86b708b5 0x5861e281610799)) (q (w 0x14ca38fc44108b9 0x2ac11747218212 0x1c96173839c8e47 0xd32393c04f0b05) (w 0xd1419a47298156 0x132626482908e57 0x106c21181f30869 0x131626282908e5b))))) (q (q (q (q (w 0x1c1a273c4f509cd 0x11ac2e744f586f6 0xe7a397c35b06c2 0xa02398c39d0646) (w 0xd4078473382d6 0x4a40f5473581da 0x556092815483d7 0xe9a219c3b70865)) (q (w 0x49c0bd43a78256 0x5e6093817882f7 0x7a2218c3b70861 0xedc32541e98252) (w 0x10d61db84348c97 0xf721f9c3b507e5 0x4a432943dd8766 0x69e13a81a68ca7))) (q (q (w 0x1ae21bbc3b706ed 0xedc37d46b9824e 0x11a619484688df7 0xf52151c2890545) (w 0x4840ec43d58756 0xa2e145830883b3 0x51a0b9c11f02e5 0x48c1d2411d823a)) (q (w 0xc261da8404828f 0x124a1d2c1290db1 0x9f433744058242 0x19be1be839a8927) (w 0xa23ec47d0005 0x11e4001447f88fe 0xe23d800288f3 0x4ba23dc495025d)))) (q (q (q (w 0x131c148412f892e 0x125628c84f68523 0x11e224bc51b09f1 0x146c23d44798a36) (w 0xa4628d829088f7 0xa263c50f09f5 0x13ac26e40038a1e 0x11f6275847c89bb)) (q (w 0x127a264c4eb0991 0x12ec23f449f8976 0x496092801088ff 0x4209ac1350021) (w 0x49c008412b8256 0x4a60948010824f 0x42099c1330021 0x16c400844bb8b02))) (q (q (w 0x13de2d7801089d7 0x4227cc5670021 0x14c400844fb8b6a 0x2600481428023) (w 0x50a006c00d0285 0xa340a3400f801e 0xec41d341438752 0xa3619086fa828f)) (q (w 0xc221d3c3b708d1 0xaa4094430985aa 0x138c268408b8116 0x143e104865288d3) (w 0x4a228cc44908ed 0x117a28dc00d0012 0x14c61ad83810e26 0x5e22b3c03b02f1))))))) (q (q (q (q (q (q (w 0x1606121823f030a 0xe3a113c22707c9 0xc84211438f863e 0x28c0774321883a) (w 0x11da2d7c34d0096 0xef423b45b187ee 0xc7c1c785b5866a 0xd042da46d98646)) (q (w 0x1aca2dac5c7053e 0x1bee203840d0316 0x106c36c83250735 0x16d62e3829f0b6a) (w 0x1b66237818f07e5 0xc342da44f589ea 0xe7a2dac5c7053e 0xcd415082df05ce))) (q (q (w 0x2a41a684e509a6 0xc8c1be831f0ad2 0x1c4e16285bb06b6 0x2a423086630699) (w 0xa1a39bc24f06d2 0x69407883cb0416 0x100c150804b079e 0x144c16f82e107fe)) (q (w 0x144e285852109aa 0xe6a39cc2690509 0xa7c389873b8682 0x113c2e084510b8e) (w 0xda437f45b58b6a 0xa841d181608e27 0x1a2428282df07c2 0xbdc31984030a22)))) (q (q (q (w 0x78c38b473d85ce 0x1c5e230816d0b72 0x2542cd86e10e41 0x28c07780ed0036) (w 0x7ec0474721869a 0x3b406f80e300fa 0x50c23f84fe80fb 0x1cfe1c086f683f7)) (q (w 0x15a439f80fd0a65 0x5e23a0c54f01ea 0x10e438b4743806e 0x2fc260851d07ca) (w 0x17342a7872109ca 0xfac1b487370b76 0x1d042c182c50b92 0x11a41a747178b6a))) (q (q (w 0xcec025830705c2 0x166c154809b01e2 0x1f405180b30162 0xe04392839d05ae) (w 0x1d042c187170ad2 0x1c5e16285b50532 0x137a390c0a301c5 0x16c438b472588fe)) (q (w 0x3c004859a8e2f 0x4242b44741801a 0x16f23a2c53304da 0x11c42a78745022a) (w 0xdfc17b82d50a66 0xe742da87170b9e 0x16d438b85cf06fe 0x14cc084854e8e2f))))) (q (q (q (q (w 0xfac2e4840b039a 0xb6423a82c50e6e 0x16ec1c0856905a6 0x16d422485cf08a2) (w 0x110432447458e2e 0x14742058531034a 0x13a405f85c90986 0xb1439b834d07d6)) (q (w 0xb4c16c835b0b9a 0x14c61c085690152 0x16d429887450b79 0x16ec22485cf08ea) (w 0x582298c71708a2 0x2cc1d18063003e 0x274078807d0dfa 0x160a289c3eb0a26))) (q (q (w 0x16e42a7851301fa 0x1cf439b85690872 0x14cc2e483eb058a 0xb9c17b82d705ea) (w 0x11d42da82990b8e 0x11442dd84490b9e 0xe7429885cd0e2e 0x24c10742f58a62)) (q (w 0x14841f0451383ca 0x1c5e12d84708a63 0xdbc22782cd0c75 0xb362da82f50b82) (w 0xbd42e0836f0739 0xcea166c2cd0b6a 0xaa419d42f5862a 0x18ee12282848b6b)))) (q (q (q (w 0xa8416f473d834a 0x1d1e21b85cc8e8b 0x14c426847498b96 0xfac16284888a63) (w 0x11841f4840a8e97 0x74092474d834a 0x1d4602c80f08e9f 0xcdc38a80810b35)) (q (w 0xa0c0c381d28ea7 0x95c1424755850e 0xfac1ff4757838e 0x1d6e36c846a8eb3) (w 0xf1a3aec0a306ad 0x87c0e9475f8416 0x1d8e0fe84328ec3 0x23a3b2c1a50509))) (q (q (w 0xcea03fc0e300fe 0x1d8c2384767803e 0x1b64397446b88d6 0x171c14f842d06b6) (w 0xa2c00a87248db3 0xd34170817100f6 0xf9c16f85bb0692 0x107c1d181e3058a)) (q (w 0x10e42dc830d0836 0x13b434480bf0a0a 0xc6421686d9072a 0x16642df85c7053e) (w 0x172417685cb0b9a 0x1b6604e83d282e3 0x22c1094725866e 0x27439a86510672)))))) (q (q (q (q (q (w 0x10e42dc872507a6 0xa3c145408b8b9a 0x11fc26684df0546 0xd3400a802d00f6) (w 0xcd21e9c6350692 0x11fe1a482a1060e 0x1c42266c5c70e81 0x11fc16f44df84da)) (q (w 0xa2a328c689017e 0x5415144c5898a 0xbb417086350547 0x1cbe0a283c68e4b) (w 0x1c423a0c4f30729 0x22c2e14711839a 0xe141c3829e8117 0x5c414c8344870b))) (q (q (w 0x17342e1833d086e 0x50c29841718b9e 0x132426584fd0e4a 0xc8c37742918522) (w 0x22c2d88170870f 0xe1c235408b8b82 0x112421b85ca82e3 0x22e2e685cf0116)) (q (w 0xc5a1c3c47f0c69 0x11ae19c8335010a 0xa941fb83d70789 0x14c638785cc88ff) (w 0x9b4377c1cd0509 0x4342de85330ad2 0x1022392c119022e 0xb7a3b1c40b0572)))) (q (q (q (w 0x1a2a151c2e10546 0x1a2405f82c507a6 0x16fc176839509da 0xf4e29887470b32) (w 0xa7c22d83ed0b9d 0xfa42e383190636 0x1c96392854e8637 0xb400a807b03f5)) (q (w 0xb841a6834907c2 0x1a2405f850505be 0x7ee162839509da 0x2ac2b4807d0b05) (w 0xe8c37a85bb0e6e 0xb7428285cf07c2 0xa7c28e83ed05b2 0xc1c26283190636))) (q (q (w 0xd341a480a300f6 0x172c2df85c50b8e 0x10a422d431987d2 0x50c27e808b0992) (w 0x2fc260851d07c2 0x16fc2e2831909ca 0xfa41a383930b9a 0xf5c28c86fa8633)) (q (w 0xbac17483190526 0x16fc1f481fb05ce 0xb141fb85310b32 0x17242e684390b72) (w 0x7ee3a385cb07a6 0x132c145828f0545 0x1ec001847909b6 0xd341a4802d002a))))) (q (q (q (q (w 0x1a2405f82df05c2 0x102a001c39509da 0xb9c17785330e22 0xfdc16281fb0006) (w 0x16fc29883d30b92 0x106a001c7470b32 0x1ee224842d061a 0xc1b087250b9d)) (q (w 0x16fc2e2829083f7 0x22c1f482ab058a 0xd7c3a383470726 0x1724001836106ba) (w 0x137c238408b83f6 0x173c2b4808b0892 0xc1ad836106c6 0xa1a001c7470b96))) (q (q (w 0x27c2da408b839a 0xa46159834483f7 0x25c20f833b064a 0x7ec2cd808705d3) (w 0xd441aa803d0ea6 0x16e42e5844f0626 0xe4c2e68439086e 0xf600185c106b6)) (q (w 0xcd2175c4810a05 0x113c2d84319854a 0xd1e21b85cb0637 0x147c1f5843d07fd) (w 0xe5427884ef0d4e 0xf41a385c905da 0xd1e00185c10b9a 0xa6416187450e55)))) (q (q (q (w 0xd7616583510526 0xdd415286d90675 0xe54276868906ba 0x173c18d85c905da) (w 0x172c2278313068e 0x171c21c84370b72 0xc2e083930b9a 0xe2e6870f007a)) (q (w 0xf1a01ec1530425 0x1c0a15ac3cd056a 0x7f421a431b8dd2 0xd761548338868f) (w 0x83a1afc0bd0481 0x1b7c1ce4375810e 0x11aa214c73b07a7 0x1bea21ec2950562))) (q (q (w 0x131614983f707ae 0x134c04e872705c1 0xd2421c84e50b72 0xc1c18985c1058a) (w 0xac43278533066a 0xe7c1ad82e705f6 0xb341a185cd0736 0xe00185c30e92)) (q (w 0xd7226dc1e30419 0xa9c19c44df8136 0xb842678402854f 0xf14012815489df) (w 0x7bc0f54025878e 0x54c278c2130422 0x27c1ae45038132 0xc8c16986368a63)))))))) (q (q (q (q (q (q (q (w 0xf3e1e783c48a67 0xe1a2b4c1e10425 0x197c1a64387817e 0xe1e34483868b07) (w 0x8fa2ccc18901c9 0xbb43ac459b83c6 0x16ee12b82808b6b 0x8fa262c6df0989)) (q (w 0xa541c545bf8106 0xc5404b83368b87 0x171e18a83368b8b 0xc5a2e4c01b06b9) (w 0xaf40b045cb863a 0xa641f94637878a 0x1b66323823e8cbf 0xe7a374c09301d9))) (q (q (w 0x121411646f58d96 0x1bee2278476890b 0x142a387c44d08ed 0x62c23644d589aa) (w 0x8404281248e23 0x178c19f8550810b 0x1c9e058859e8e4b 0x178a395c1150aa1)) (q (w 0x1a341ca421b8436 0x1d1615e83448d1b 0x15423a3c03b024d 0x42c2a84749821a) (w 0x9fe355827e8ea7 0xa7a393c0b30e4d 0x167a3b4c38106fa 0x1dae2ee800f001a)))) (q (q (q (w 0x1daa3b6c0c10481 0xe8c1e7476b8012 0x16e02d81a0879f 0xe523b7c1c3033d) (w 0x1b1a2c1c0ab0b06 0x1ae40d146c78646 0x2d407746b98342 0x31c061859e8ee3)) (q (w 0x1dae2ee876a8ee7 0x8fa39cc1c50e71 0x994141477583ce 0x9a4132876a8eef) (w 0x111e223845a8ef3 0x1b023bdc1870815 0x12e612785290972 0xce2294c2530ac9))) (q (q (w 0x4a2042c335010a 0xf9a3bec0830036 0x12a40cb45158a2a 0x1b140b786408eff) (w 0x1e062e583388c83 0x7a23c1c0830251 0x1e16211841b03e6 0x108a343c0950d0d)) (q (w 0x7ce189841b03e6 0xc4c0f981e90845 0x4be0d6812e83e7 0x68a0d6c14f0421) (w 0x155a3c3c127024a 0x12cc11447898232 0x141e28383e48967 0x15323c5c09501d9))))) (q (q (q (q (w 0x324077478d812a 0x1e46152829e8f1f 0xe2a0f9c44f03e5 0x1e4e237846d05b2) (w 0xf323cac1ab0a6d 0xce23cbc01d003e 0xc8c19b4799854a 0x2643c1430f861e)) (q (w 0x11c23cdc211041a 0x2cc07743f187e2 0x144029852e8f3b 0x162408285388f3f) (w 0xbb417047a18bf2 0x1e9602985888f47 0x13aa38bc44d0e2d 0x1e9e30f800d0012))) (q (q (w 0x5ee0ce818502f5 0x17b400680090b41 0xd3423482e08f53 0x49c092819c8f57) (w 0x1d3a3d6c00d0012 0x1d3e0cf819d006a 0x1eb23d4c00f0f51 0x3425d47ad801e)) (q (w 0xb823d7c58f0012 0xbc416286c5099e 0x163c00787ae899f 0x3400785a48f5f) (w 0x192a3d8c5fb0012 0x16923d9c41d0642 0xfe40ce47b580c2 0x103416a86b28f6f)))) (q (q (q (w 0x18409a42d58812 0x17c3da46b380be 0x30c06385a48f6b 0x1eee0fa823c8f73) (w 0x1ef60b1815f0339 0x10ca3dfc2a10799 0x21c10946bb8d76 0x7be0f787ba8f83)) (q (w 0x15fa218c6bb0861 0x34a1b1c36106c6 0x132409746bb8626 0x120427f8142825f) (w 0xb7e16282de8903 0x1e2a264c2c505c1 0xb5c07247bb8162 0x1e2a3e1c381073a))) (q (q (w 0x27433e478b8186 0x5360a682128f8b 0x19f2168c2d10d95 0x1f1e04e805500b2) (w 0x19f400f878103f5 0x1dd23e4c0c70196 0xdac308477588a2 0x9021b1c3630ae2)) (q (w 0xdae06380ef006e 0x1f2e1cd86e50721 0xdac077877d047d 0x1f3608485348efb) (w 0x11a3e7c2d907e5 0x1f4606e80e105b6 0x1f4e14982950721 0x11ba1b1c3630d51)))))) (q (q (q (q (q (w 0x1aa6236846f8f9e 0xa7a3e7c1150a95 0x6823eac2f705f6 0xc0a3ebc01b0042) (w 0x98c3b647d98532 0x131614a84c48edb 0x1f6e2c9843b0b09 0xd323eec1190a95)) (q (w 0xaf41ee47df858a 0x4b40ec47e182d6 0x11f424e84af023a 0x8a4116801300f2) (w 0x12842588195032e 0x4e0b7827b097a 0x12c40cb802d0459 0x9ec00984bd0942))) (q (q (w 0x5bc1f1401382de 0x1594086854a805b 0x4b618a842280f3 0xa1a1f1c1250f35) (w 0x1f04374447d843e 0xa64182449d8126 0xfec34c44af852a 0xdbc16383528d33)) (q (w 0xde01b819c86a7 0x844106808303d5 0x9a413287ae8f37 0xde01b81a08f83) (w 0x1f8e0e581c70f5d 0x8323f2c2ff0f3d 0x19f211ac79b046a 0x27425580c70186)))) (q (q (q (w 0x14bc08d858c8957 0x71c3b546458c8a 0x7243b547e78396 0x1f540e9476b838a) (w 0xd0c36347e98dbe 0xc260c583088d8f 0x1e821fac3b507e9 0x3c28d46458c8a)) (q (w 0x1db6226876c8a37 0x10f20a6c09f0299 0x1a7c396443d856e 0x140e00385028e5b) (w 0x11da36bc0050dad 0x112427a47a187f2 0x1fae35585ba89eb 0x10723d4c5ed0f51))) (q (q (w 0x1d9a190c321086a 0x2c43e844358036 0x2360058265011a 0x1d9e10e82670501) (w 0x1eb23e8c2ef0a8d 0x1cda3f6c21f043a 0x87426647ef858a 0xed420444cd843e)) (q (w 0x6c10847f18766 0x1fd605886e88fe7 0x1ed404981e50425 0x1fde086856e8f6b) (w 0xf723fcc03b0e9d 0x1ba215ac3c7056a 0x1e72049c09306ea 0xbac1ea437580be))))) (q (q (q (q (w 0x1ba61df841c85d7 0x14f21f1c09907c5 0x17407847fb85e2 0x1ffe08b854a8ffb) (w 0x13ea400c14f0419 0x200e004800d001e 0xb141f348058c42 0x1a8c2b3823e900f)) (q (w 0x8f22b3c255027a 0x78c3d946a388a2 0x142628483e69013 0x1b2a405c14b09b5) (w 0x3c095480d8702 0x203e1d88009001a 0x183a0edc1db0a35 0x106a408c57d06d2))) (q (q (w 0x1adc36248138626 0x78c35146b78d82 0x96405c823a8d47 0x136c010820e8477) (w 0x1134236481583c6 0x12ee01a84ba902f 0x1b22218c431102d 0x1b2619b833b0566)) (q (w 0x11be226846f102d 0x1134218865f0865 0x743f9443388de 0x12ee00d84ba88df) (w 0x10ce219818b0861 0x203a32fc1ab0a5d 0x5e23dec1ef0f7a 0xfc36147f387f6)))) (q (q (q (w 0x26c3c648198076 0x195e32b827a8f1b 0x156c006800f0a99 0x49a40dc55b0012) (w 0xc8240ec00f0012 0x15c240fc21f101e 0x141c3214821814a 0x113411e450782de)) (q (w 0x20960b782289047 0x181a35fc16f0d7d 0x2ac4104827858a 0x20ae1fb80249053) (w 0x1c52411c25b1045 0x10dc27d46cf8d9e 0x3c004882d89d6 0x71c1db81f9001a))) (q (q (w 0x11d4270840908e6 0x874415482f8892 0x20aa401c1471006 0x10dc3d34831828e) (w 0x200c418821d001e 0x3c00485a89007 0x4342954833801a 0xc402341118222)) (q (w 0x200a023c0e501c2 0x20d61da81630382 0x51c401815f078d 0x18ac21d85e29007) (w 0x10dc21c85e0906f 0x10dc2af4837906e 0x185c21b86189073 0x200c3f688369077))))))) (q (q (q (q (q (q (w 0x15923f6c3b508ea 0x183a401c0a90156 0x1fb2306c60d086e 0x112441783ef106a) (w 0x20be23284088fdb 0x1bfa41ac47504fa 0x18242bb84a309c6 0xe0c3f28667032e)) (q (w 0x14f241ec35b05f2 0x20f441fc0fd0202 0x7340d2844b0fc6 0x11343d4816f1036) (w 0x3400847e3838e 0x12c3af80f0907b 0x20ce30988328ebf 0x1d7c1ca867b032d))) (q (q (w 0xcfe173835b067e 0xb1405480510f55 0x199c30485770a7e 0xcfc41982f90706) (w 0x206c0b787e3100a 0x113410e84cd0f52 0xd6c22481470896 0x7040e681a509c2)) (q (w 0x101c1738409038e 0x11d441a87ed08c6 0x138420481c1004a 0x11d441a87ed08c6) (w 0xa0219fc449028e 0x118e19f8475105e 0xa0a266c4370c2d 0x3c3d3461784ce)))) (q (q (q (w 0x1b4e369822c8cf7 0x1d7e0b788030fca 0x129e0cb84a705c1 0x7040e584491061) (w 0x10dc2f947a788c6 0x185c3d447e38be2 0x11943af84068fdb 0x1fb4141824504da)) (q (w 0x71c0e0800308ea 0xcfc23181a50396 0xcc41074465889a 0x99c23381eb0736) (w 0xcfc22682830126 0x11240a38475078a 0x8b2232c46503d7 0xa0c122826d1042))) (q (q (w 0x13432184a3096e 0x14ec0b781eb0b16 0x113400184650bd2 0x7340d2833f0896) (w 0x1e9c41d84630382 0x1cbc0ca41eb8892 0x11960b784b5094a 0x8bc0eb809d041d)) (q (w 0x15ea117c16f08ca 0x8bc054857d086e 0x11240a384751056 0x70400181cb034a) (w 0x1f8c19f870d08c6 0x112c306844d0892 0x4142c9422f8892 0x4142ca433f8a86))))) (q (q (q (q (w 0x73419f84370a8a 0x112423181eb045e 0x1bcc364835483d7 0xadc318422f8626) (w 0xc9432542b78562 0x17e407f8558867f 0x136431985fc88c7 0x119e25f864888cb)) (q (w 0x74225fc16303a1 0x746037806d02ca 0x5d612b81750d45 0x1dba26cc1e3083d) (w 0x714142460d80ba 0x1b3609e86cc8d93 0x3b2379c4850699 0x1d7e05a872f8efa))) (q (q (w 0x1202259c4b30329 0xe52213c4270856 0x174077442b888e 0x120605986e0888f) (w 0x19223b7c2590ebd 0x1984074477d834a 0x8435c4661845a 0xc9e19380e48d73)) (q (w 0x1e9e1ce830908e5 0x8160ca82050451 0x812114c2c50d7d 0x12ca102c4a10962) (w 0x12f432482010406 0xa7a100c249040a 0x80e20586a505b2 0x80a102c2ff0739)))) (q (q (q (w 0x14c33042038646 0x12ce333839a85b3 0x1e0a352c2c50de5 0x6b410680370fae) (w 0xb1425341ad829e 0xf5c17e840c8faf 0x1006222840085fb 0x832206c52107cd)) (q (w 0x1af20f8c1f103ea 0x5243cd4445858a 0x1af60b786d28293 0x15021afc17706bd) (w 0x1f5a177c2ef05da 0x86c2a846d380a2 0x20e42b04217842e 0x1f8e21b86208437))) (q (q (w 0x205a3f6c00d1039 0x19ea40bc3b7076a 0x494106467b8c3e 0x102c1698302841b) (w 0x52c3cd481d8ec6 0x15ac21c857c8f37 0x24007883c9043 0x4a6094820c905f)) (q (w 0x6541d1840d0945 0x3c27c4195828a 0x13da106c00d0012 0x10360068009001e) (w 0x15ba3dfc1450f7d 0x5bc391483181f6 0x5bc28487288e47 0x63e0c784088a13)))))) (q (q (q (q (q (w 0x183c204c4390bad 0x4f413386a8906b 0x197e32f85909077 0x18ba41ec16f0bdd) (w 0x1902420c5e50872 0x210e29e87fb00a2 0x161c2cb86410b21 0x1e563ca85ee908b)) (q (w 0x211e2e884390be5 0x1b22424c51d0d81 0x4042aa484b84ae 0x41c3ee484d820e) (w 0x177c21c86268fbb 0x72410e8804909f 0x21461428283038a 0x3c00680090b4d))) (q (q (w 0x40407d854890a7 0x103203cc07901f7 0x10dc2c9440d8c3a 0x214e304885290ab) (w 0x205c0ed87ed1045 0x205e29f882e83b7 0x4442a481170a59 0x9ae13586c88223)) (q (w 0x1b260e281cd0819 0x1ffa33dc4370cf5 0x40429547ff820a 0x1972411c7ff0a5e) (w 0x2d4120465d843e 0x38c195808e905f 0x99442940dd81ba 0x4e43cd40e384d2)))) (q (q (q (w 0x1e6e1e1833a8657 0xef432583250c61 0xc4c22787b3083e 0xa6419482ca90af) (w 0x6ac32048598c96 0xbce02682f310b7 0x217610e851b103d 0xa0242fc3bb0675)) (q (w 0x218623a81c7031e 0xa1a192c3250841 0x52c38d48638392 0x219e1ec82d490cb) (w 0x4aa40fc21d103d 0x8fc0408869813e 0xc84407825702ea 0x78c22885678ace))) (q (q (w 0x1b8c1df880890d7 0x21b60f18451041e 0x21a2435c70310d6 0x19ec4024869812e) (w 0x1892438c73910df 0x14c0cc4625886e 0x21ce0b785f48333 0x19f2316c4370c59)) (q (w 0xcaa278c4f102a6 0xecc1e2432b843e 0x1896312862690eb 0x4e40a582350b61) (w 0x8d610f81cb0502 0x1462140c2ed0c49 0xfdc387487787ee 0xef403d834490f3))))) (q (q (q (q (w 0x1ee19b833b0566 0xcea388c7110d51 0x1f02148c3370522 0x21ee080828310c6) (w 0x87410f87390f5d 0x1ffc297810110f6 0x219a3ffc10100f2 0x1e20e5c1370396)) (q (w 0x14ac431881b04ca 0x4141418287030e 0x62c0e948638ffe 0x151407b857c90cf) (w 0x1574179852a90f7 0x152a179c5530ac6 0x1a4a431c7ff10c6 0x87440d869384d2))) (q (q (w 0x21f63ff8863043e 0x206c2a5873905e5 0x218c43e821f043a 0x1ffc2a580fb0ffe) (w 0x41429542f38e1a 0x87410f881b0e72 0x3ec3ff854b05e6 0x158207dc7ff0a96)) (q (w 0x202c43542f38ffe 0x3ec0c984370abe 0x20e2431c7ff05e6 0x87c179819310d6) (w 0xbce3ff80fb10c6 0x20e60a58167078d 0xa0a106c5770419 0x3ee07d82f304b6)))) (q (q (q (w 0x414295873900f1 0x3ec10e821f1036 0x3ee3ff854b0ffe 0x105c28d829d0521) (w 0x41604e820f03ba 0x844430841710bd 0x16c404e8105041e 0xe4c07d83f70396)) (q (w 0xbce04e80ec820b 0x3ec22a8111016e 0x20e2082c1050b62 0x84220ac475082a) (w 0x4143aa814b013a 0x182a082c0fb0326 0x11bc09447ff8d82 0xf8c07680f10166))) (q (q (w 0x1543c743e38a26 0x1e3e04c87508a27 0x1f1c42fc09d01e1 0x41407d809310c3) (w 0x3ec3fa87c4820b 0x21ae05982f290c7 0x2413485990509 0x23c14982970712)) (q (w 0xce421a830d068a 0x1fd410f821d0726 0x3c400f80ed016e 0x41443588630132) (w 0xf04192409981f6 0x15c2192c33b0522 0x1a7c1174599888a 0x218e22783130192))))))))) (q (q (q (q (q (q (q (q (w 0x21ae10983bf0f65 0xa1243ec4190791 0x18a0c7c1c7031e 0x1aec0fd41c7806a) (w 0x3c401a81c7000e 0x3ec0c9809d01da 0x4cc42e40998132 0xa2068c0d1043e)) (q (w 0x1ae035806f0576 0xc542e283250939 0xe4c04e886103ca 0x3b204cc0fb0132) (w 0x1fd404e84f10166 0x3b40e380f08577 0x9a44374325813a 0x2cc077802f01ba))) (q (q (w 0xc92134c7f5105a 0x3ec0c9882d8a06 0x1a1c22a485d8132 0x3ec04c85b110c2) (w 0x1e3c134487f90ba 0xcf4140868c84d3 0x22419d83370542 0x3c4343804b06c6)) (q (w 0x9a404e886101da 0x87c04c885d10fe 0x3ec1c98105043a 0x41602885448133) (w 0x1e5c109823901e5 0x113c409423982a6 0xa0622884d884d3 0x12ea232c19308c9)))) (q (q (q (w 0x72436444bb81d6 0x131614b84c489b3 0x1962346c4510e15 0xfe4306465987f6) (w 0xbf61fb82fc8c1b 0x1ef2046c13d0119 0xfec0d646c987f6 0x13d61bd84f4835b)) (q (w 0xbaa385c4511011 0x113421842eb8756 0x48e09184268757 0x8e2213c44d0865) (w 0x20425d423988ea 0x8be227822e8863 0x48a216c42d09e9 0x9242334123875e))) (q (q (w 0x80e3f88202875f 0x19f2219c21d10dd 0x1e2c0768239018e 0xa543ec4239813a) (w 0x3b43e480f088cf 0x60c37544bb8f16 0x7c3c044f58b76 0x12ec04c45bb886a)) (q (w 0x34225dc0fb013a 0x5d411f81530186 0x1b8c107881f04ae 0x27425d845103c6) (w 0x154a04cc0fb0132 0x5e2068c537022e 0x1a8c142836b0306 0x11f20bac44904b6))))) (q (q (q (q (w 0x87430b447d8392 0x62c3e387608977 0xeac3c58283050a 0x3a0c5c4bb04b6) (w 0x9ac23e8291053a 0x140c27881c70112 0x3c401a84bb0316 0x19f20c5c09d01da)) (q (w 0x3c401a809308de 0xa12049c09d01da 0x1044136846d10ce 0x74189821301a6) (w 0xd43e3867d086a 0x87c04e80ed01e2 0x1ea148c4490126 0x14640ba8291062a))) (q (q (w 0x3a03dc09d0316 0x16c427881eb0766 0x3b407880350976 0x1a54049821f013a) (w 0x1ee03d887910ee 0x64c1c980fb0132 0x5d624085a881f7 0x8ea0c5c0a90afd)) (q (w 0xc9c1cd423b83c2 0x3f42ab432786fa 0x14b21d5c58b0a76 0x2ac35e441181fa) (w 0x11be382854a88db 0x13c62cb80f50afd 0x185e2c880f50af1 0x95612b82551009)))) (q (q (q (w 0x95e39c82651009 0x3d420846eb8afa 0xddc3d3441188de 0xbc432043778736) (w 0x113c37486fa8e0b 0x1e0605484b88ec3 0xafe1cf82bf002d 0x1a8c142818303b5)) (q (w 0xad20edc4bb04b6 0x1b123dec14f07f6 0x874141448b8916 0xec440784930f93) (w 0x6d60da81b90f7a 0x5ea249c1bf0c75 0x53c1fd8285006e 0x185c2ae417b836a))) (q (q (w 0x13c627885628c2f 0x151231dc0f50ae5 0x217c2ca47d981fa 0x522026c04b009a) (w 0x1fc3e141498272 0x34a03fc6cb0702 0x1c1239ac0ed0e6a 0x51c3de47058356)) (q (w 0x21b443285669013 0x1c0c0f1845107f6 0x1c0e42185ea8acf 0xd46189844f06a1) (w 0x1afc1ad83630586 0x93c05283eb0972 0x204e2b985eb0b1a 0x197c29782f11089)))))) (q (q (q (q (q (w 0xda43c0465f8f3e 0x207e2c385650b16 0x82420d83bd0675 0x17c2421c85710b2) (w 0x12a40cc4845886e 0x157c07a857a8333 0x24c42bc855086e 0x7ec2e5835c90b3)) (q (w 0x3c443080cb038e 0x71e04e878b01da 0x21560e3841110a9 0x87442a884b10dd) (w 0x11da425c859043e 0x22422a833b0786 0xc94430849d018a 0xf0e281809d01da))) (q (q (w 0x115605280530d79 0x71410687a9049e 0x1b2c36d41c5834a 0x215a36dc2f70faa) (w 0x1642425c84b0786 0x204c30a481f903e 0x11d437448138c36 0x215607a85528dd3)) (q (w 0xfac2bc445588aa 0x15b40cc850d0b32 0xb620ccc81f08aa 0x15fc4398597014a) (w 0x51404881990bea 0x7c40fe820f0ec2 0x6940c3827303ba 0x24c1418287048a)))) (q (q (q (w 0x1aec21a41878006 0x10820ccc035000e 0x79419d83c1067e 0x19f418a849d0b8a) (w 0x3b407880350332 0x104440f4199813a 0x165c07b854683fb 0x210a07bc1fd0afe)) (q (w 0x7f637d8313089e 0x3a2139c8550ad9 0xa8413986911052 0x1f54365830d066a) (w 0x24404f806b0096 0xafc17382f70db6 0xa14358818d027e 0x87c10e881f038a))) (q (q (w 0x13c400180fb1026 0x61c0cc81fd01ee 0x212c035c5670006 0x8dc0c286b081ef) (w 0x6d41438285033a 0x3dc0a7866d07f6 0x7ec21b84ea81ef 0x2f42668327062e)) (q (w 0x60c11d80dd0182 0x87c10e81d30312 0xa0c00180fb050a 0x87410f887104b2) (w 0x3dc2b382590506 0xfac16285068183 0x61e3cf88450756 0x61c21b81ab0a85))))) (q (q (q (q (w 0x17c442d8542830f 0xdcc1ce82e7086e 0x1e7c07d84cd030e 0xaec312862d0006) (w 0x1eba0c3c0c101ee 0x19ea0c6c7c10f92 0x6d6219828304ca 0x61c39c80c10656)) (q (w 0x21f4109418781ee 0xd740a982a90fc2 0x2cc078867d086a 0x27404987f501da) (w 0x7ee32f8590838b 0xcc4199866f0e59 0x122c07442378792 0xe7406f82e70146))) (q (q (w 0x1b2c0478381008a 0xef420c83350682 0x37e0488703046e 0x8de2b180fd0a8d) (w 0x8ee2ae80fd0a81 0x1e7c0fd823701be 0x105404f84770252 0x1c6c0b3821103ca)) (q (w 0x9940d2813b0296 0x71414182870eaa 0x133c2f440df8006 0x1e6414f414b8a6e) (w 0x82404787c30d96 0x192c20d87b3062a 0xe7c17386408423 0x826104841f065e)))) (q (q (q (w 0x82419d841910d5 0xc9c3258211077a 0x9f40e98189027e 0x87c0e2879f043a) (w 0x11b4071420988ee 0xc6414f40e3848a 0x104c3e186cb0423 0x82c04b82b5011e)) (q (w 0x1b943c8408f88ea 0xc9c047807f0672 0x74c0c48209027e 0x1c0c0a580e3050a) (w 0x7ec0fe879f043a 0x71407d80df043e 0x2ac114407f8006 0xa1429d824507d6))) (q (q (w 0x1fc0d287950356 0x3ec06f81fb03fa 0x7ec11b8003038a 0x7ec11d8003038a) (w 0x1d7203fc1c50006 0x1af4161844f06e6 0xfac029850701c6 0x13643d485b71066)) (q (w 0xa1c1228265034a 0x141a047c7390506 0x2ac16286bf0e7a 0x16dc42983eb00a6) (w 0x8740fe87a9081a 0x11f439c818d011e 0x3ec0c381c500fe 0x1fe07b80c10006))))))) (q (q (q (q (q (q (w 0x23e10f81b90359 0x37e03f80c19012 0x37c071c56702f5 0x3f42b0407f80fe) (w 0x11f412a40df8a8a 0x71c2ca80df10a2 0x24436d839c81bf 0x29425c866106b6)) (q (w 0x151442882450dd6 0x8642ca80530e0a 0x173431386210786 0x18bc06f85f30656) (w 0x1fc2e680fb0c32 0x1360268704814b 0x37e04981c50331 0x11f412b806b0149))) (q (q (w 0x17cc026854510a2 0x18bc2e680a50ace 0x304026c07f0c4e 0x186a026c04d01c6) (w 0x1dda035c5cf01f6 0x1f24402407f843a 0x29632e875704aa 0xf0c2d881470471)) (q (w 0x102c0c886b08183 0xbf417f8287002e 0x38e1fb86ef039a 0xe7c1ce81cd0405) (w 0x3de1fb87e50f3e 0x8d442586930369 0x131414f414b809a 0x21ea0bdc36d06de)))) (q (q (q (w 0x3ec30c80a501c6 0x1fc40240a5809a 0x52c2ca80a50d26 0x13411a80c10006) (w 0x3061c7872c814b 0x5bc12788270de5 0x15cc30383630d3a 0x3ec2f5806b0b1a)) (q (w 0xda4352406b8006 0x162c0b7824f1006 0x52e2c385650b2e 0x101424d80010239) (w 0xb2000c12108f6 0x56400083a9075a 0x8b40cd818103da 0x12940b786430e46))) (q (q (w 0x123424784b70a42 0x19f44078796805b 0x66405880350d26 0x24c07680f1043a) (w 0x4761fb81cb013a 0x1ac07184110295 0xfdc37d80030396 0xb6055802c80d7)) (q (w 0x141c0a184590a11 0xa1425681a5098e 0x1dc12281ed03b2 0x2ac0b78723045a) (w 0x66c3df82e480ef 0x1dc25a84a509a6 0x2ac01680e9058a 0x20cc429816f01ee))))) (q (q (q (q (w 0x1ea40c685b7101e 0x474035869300fe 0x72c37d800301f6 0x29420783f70ace) (w 0x522016c04d03fe 0x614142406b843e 0x23c0d6821d0f5a 0xfe43f8814f0f6e)) (q (w 0xb6026802d0382 0x14ba026c1d70e45 0x104423785650212 0x1fe05487de80ef) (w 0xa0c213821f03b5 0x23e25d825b050a 0x11f42b987391065 0x16342ac883f01ea))) (q (q (w 0x12ec00180fb00f6 0x9ac437407b805a 0xcac01684bb105a 0x9b41bb8284814b) (w 0x9ac03b40e38706 0xcac05280e310de 0xb404784bb00f6 0xc543cd849c814b)) (q (w 0x1dc071c09d0522 0xb4052808f0a32 0xa14184847081ef 0x4861c1826d073a) (w 0x83440d80f50f5d 0x48407b847d04d6 0x29428c844901c6 0xb403d84bb011e)))) (q (q (q (w 0x51c03587bc80f7 0x1ec1fd85190e1e 0x199c214406b805a 0x3ec25d86951066) (w 0xfdc28c82350006 0x16c40f583d70766 0x1eb203dc06b005a 0x1ec0e087670d2a)) (q (w 0x14640f582350766 0xb403583f70b62 0x17140f282e880d7 0x1f742c4407b862a) (w 0x14e2052c84d011f 0x4642a940e3822e 0x1c2c09440f78bce 0x120427b40fb8256))) (q (q (w 0x31c05e85648243 0x38e07185548253 0x1f120a4c8310b11 0x41c2b2414b818a) (w 0xb7a0a4c1490226 0x31c27d418188d2 0x3240a541878186 0x21c04484228297)) (q (w 0x46c08c852a8313 0x163c08385fa831b 0x6b600385ba8323 0x4b20dac4130b61) (w 0xed4203412d83ca 0xfd420541c58766 0xb1c0668356838f 0x76643a863683a7)))))) (q (q (q (q (q (w 0x51c095886905e9 0x78c0638678828f 0xeec10941db8956 0x7ae19b8339082e) (w 0xa7a0f6c8610649 0x1c120fdc3430c42 0x32c39741fd80a2 0x82e087852a8413)) (q (w 0xb2a106c09b0ea1 0x87622782990622 0x87e08581150a59 0x1522114c0950b8d) (w 0x4542ae420b8416 0x6cc35b42358a82 0x8e612986c0846f 0x153411dc1150021))) (q (q (w 0xe9c325828284ab 0x9ce3c8863084af 0x15b42f782390be9 0x1b5411082868473) (w 0xc7c194842084fb 0xaee241827a8523 0x1b8210ec6d10439 0x1a6400142bf818e)) (q (w 0x34c04a830e8597 0x1adc20640d38f96 0xbe417d8249034e 0x1e1c09a81330cca) (w 0x3ac2d685a10262 0x16b2075c2e70136 0xce4078801f803e 0xdf405880eb0c9e)))) (q (q (q (w 0x3ae169835b01a6 0xbfc105c21f0415 0x5bc00142d98166 0x213a0d1c1a305d3) (w 0x6940cf80030352 0x1a6c32a827a833f 0x154c085856c85eb 0xf040d1822c85fb)) (q (w 0x75c25e82910962 0xbf434d82f504f6 0xcd410b82d9033e 0x1f2c078831f013a) (w 0x3ac059803b006a 0x28c228844908ea 0x88414140eb873e 0x26c09881350b4a))) (q (q (w 0xce20cfc0f1013a 0x67c218864f003e 0x34c1be80b101b2 0x1a0a00fc2d301ce) (w 0xec005874f0382 0x67e08286bc81a7 0x10e429a80510d79 0x93c420419f833e)) (q (w 0x21cc36941a39042 0x67a116c5470c22 0x1f7a0cfc2ff0346 0xb662f481818302) (w 0x1a0c0d281cb04f9 0x28c0698003033e 0x93c35b40d38166 0x6fc2b786030bfa))))) (q (q (q (q (w 0x15f20cfc74f034a 0x72e31786270972 0x17942b584b90bbd 0xbd63ef861084fb) (w 0xc0e5843904f9 0xb640698305033e 0xc7c04e83350542 0xd43e987cb01e2)) (q (w 0x7c00580b30076 0x112423a835b01d6 0xb4c17380a308a2 0x4ac148401f873e) (w 0x25404d80d38f06 0x7c22480ed0f96 0x49437c85ac81d7 0xe7c07680950136))) (q (q (w 0x11d4075837d0702 0x62c30840eb803e 0x62e16782c8824b 0x67e29a84390a89) (w 0x87c0e5c10f0a91 0x12a4321419f833e 0x211c17382e309ae 0xee40c782d5034a)) (q (w 0x67c34183a50522 0xc7c16683350542 0x1264182809d0096 0x1b9407680ef0f96) (w 0x112423a87d3073e 0x3ac370800b08a2 0x5bc253418f803e 0x17b40d2819f858a)))) (q (q (q (w 0xb9c36f87f10c12 0xbd41a587fe84fb 0xf12164c51f09c6 0xae415883350826) (w 0x9f4167c305059b 0xe7c24c804b0006 0x63c1be879d0702 0x11d400f80eb0dc2)) (q (w 0xfac3f7401f88a2 0x15bc2fb860301d7 0x3ac2c8418f8bfa 0x155a13ec58b0aca) (w 0x9f407a861701d6 0x15b405382d881d7 0x1da053c5870bd2 0x6042b842d985fe))) (q (q (w 0x13c413e882901d6 0xcd415080a705b2 0xe7c3e582e7063e 0x7c228844906b6) (w 0xb6621c8620814f 0x2ac1a543058bba 0xc3623a82cc8613 0xe7c18683050ed1)) (q (w 0x13c2a3430d814e 0xe7c17387d505c2 0x2ac1a684e509a6 0x188c2cb8611058a) (w 0xb1402787aa861f 0x18242c7853f0156 0xe7c17386df05fe 0x1622188c37d06b6)))))))) (q (q (q (q (q (q (q (w 0x1f54297806b0f9e 0xb3a18bc37d0b1e 0x92442442cf88ea 0x1ac3ef85fb017e) (w 0x1f54304861d0156 0xd6c1cf8317059e 0xc44186838106fa 0xd6c187801f014e)) (q (w 0x29c1be801f0892 0x1da4166839e803f 0x11d4053801f0bda 0x2740f5401f88a2) (w 0x130c3be840a814f 0xd2424484e907d2 0xb920f5c24908ea 0xb3634480bf0b5e))) (q (q (w 0x12f428e874d0c91 0xb32167c24908ea 0x7ac16783070c72 0x1a0c41a82c5042e) (w 0x1c041ad81eb814e 0xb362248475038a 0xe9414882570841 0xcd419b83b9012a)) (q (w 0x95e05384510892 0x14408284390a69 0xd2427484a90c86 0xc1c186c835058a) (w 0xc1ad80a704ae 0xfd420581a50382 0x7c1c682cd0d26 0x112423a81c50e02)))) (q (q (q (w 0x1a4c0e681c6814f 0x8060b78200838f 0x1c0405381c703d5 0xe3423a835b038a) (w 0x34a053c449003e 0xc7c2408337012a 0x29c169838908ce 0x112400f838d09be)) (q (w 0x34e1628650814f 0x7ae30d811b0c05 0x20740d2822d0d1d 0x1f440f5869307ea) (w 0xff41c684750a8e 0x8a433241eb8c36 0x7ac12bc48109be 0x7c1c68451014e))) (q (q (w 0x23c2c640a78892 0x156441f858c811f 0x7c05381eb9046 0xc3e08385f6859b) (w 0x17da0c0c0ab0301 0x118a188c6070f12 0x7c047c08f014a 0xa442d640a7814e)) (q (w 0x343b1851b05a6 0x71c0078009101e 0x1b541fa82d502d6 0x73439c808b0fe2) (w 0x29c004c44908ea 0x112400f838d059a 0x9243fd8236801f 0x22e2fc86150a7a))))) (q (q (q (q (w 0x92408d86c10a81 0x2cc24c8632814f 0x29c2fe85a50d8a 0x17da053c5110a3a) (w 0x29a0e3c53b0236 0xbbc0e384df01a6 0x34c42440a78116 0x16a41768249038f)) (q (w 0x12042d384f70b4a 0xd6c11484df014e 0x7c224800f071a 0x1ca433186c0814f) (w 0x181c413858d0492 0x71a11bc5f90c2a 0x41c2c881c785da 0x92c17542918492))) (q (q (w 0x1b040be815b055a 0x1b142da83e50856 0x1a9c26084ed0a3a 0xfac27280bf0302) (w 0x17f42d1872905da 0x5f616282910b12 0x5f40c0c30f0b15 0x3c1ad80a7046e)) (q (w 0x95c2cb40a7803e 0x180c08d81070a8e 0x7c1c680a70c36 0x12c38240a78892) (w 0x1e7429e817d8006 0x16a405984810932 0x48417742578c2a 0x1ac41a412185da)))) (q (q (q (w 0x150408b855c8523 0x1b02156c4f70902 0x147420182cd8e7a 0x14ea16ac3eb0a22) (w 0x12043ce849902fa 0xb5406985a70166 0x95c09082ad09be 0xa090c22909be)) (q (w 0x111436087fb0926 0x2fc260851d05aa 0xfac394817d89ca 0x185430388270b1a) (w 0x1644080855c855b 0xbb406982d485df 0x4042ab42ef85de 0x48415682ef0b16))) (q (q (w 0x486224838d06b6 0x151c32d81ab0459 0x137c33284810f3a 0x8b622884490452) (w 0x8b42cb81010ac5 0x48430d862905da 0x7c1c6800f014e 0x137c2d0400f8892)) (q (w 0x29e22882290902 0x14dc05381070b0d 0x17ac2f3838d0236 0x3c2288449003e) (w 0x29c00480d0814f 0x3c00f85eb071a 0x179a053c4510892 0xb5436286c104ee)))))) (q (q (q (q (q (w 0xbb406985110a3a 0x17a42fa80a70bde 0xd6c00f800f0bd6 0x24a007c4510892) (w 0x26c27c401f8332 0x2a40768499012a 0x8dc30d40a78146 0x20d403f882081a3)) (q (w 0x210416780bf00ff 0x1da400f8683042e 0xd6c1cb8343038a 0x3c228844908ea) (w 0xe24149834481a7 0xc8c22480d30243 0x1b0442740d3801e 0x141a0ccc0bf0a3a))) (q (q (w 0xc02583eb0352 0x2a405380ef0af2 0x1ff411a40a78146 0x147404e80030d82) (w 0x1bcc05f819902de 0x92416280a70fbe 0x8b60858570814f 0x1772053c0a70aae)) (q (w 0x88c04982778872 0x1da40fd81410276 0xc8c1ad80a70702 0x42c2bf40938686) (w 0x188c2b18769014f 0x1da2049c3430126 0x24c111c18f0bf6 0x111c00140938686)))) (q (q (q (w 0x14143ef84450146 0xfac360851d017e 0x17e430a808b0492 0x34c049861b0c0e) (w 0x22e007844906b6 0x24e16288030de5 0x24c2c580f90ae1 0x3d42c440d38d36)) (q (w 0x34a167c56f0aaa 0x70c00182cf02de 0x714101876900ee 0x34e1ad83970686) (w 0x80c37981c305d1 0x191416982490156 0x181c2fc88270b1a 0xd6c06983890c36))) (q (q (w 0x3fc2a440d38646 0x13c4075827d05ab 0x163c07f855a81d7 0xd0c11180eb0ed2) (w 0xd6c04580d301a2 0x22e007844908ea 0x346054824f0de5 0x208441a80eb858a)) (q (w 0x1443bf84e88447 0x184409285470fbe 0xc08e816f0446 0x1da40d281cd0382) (w 0xe5c1a181c50406 0x1144224847506b6 0xc8c2248121001e 0x66208ec08b001e))))) (q (q (q (q (w 0x1ac03f82238346 0x93e035884080ff 0x1ac13b407f80fe 0x7ee1c0876903f6) (w 0xc8c1ad834300fe 0x5f61f5817c80ff 0x3b404a809b04ad 0x18540be87df0146)) (q (w 0x1fc1c6861b0c0e 0x3c224835b023a 0x1f7c41a407f8116 0x9f403588290446) (w 0x1da40e68076823b 0xe5c1a181c50406 0x240f5417d88ea 0x26224817d071a))) (q (q (w 0xd0c0fd811d09e1 0x186a08ec32306b6 0x1fc004811d055a 0x3c224835b0116) (w 0xc8c1c981208013 0x22e08c856280ff 0x1124004807f001d 0x17dc12487fe8013)) (q (w 0x4763a0852480ff 0x5f6305807f05da 0x1644176811d0d81 0x160a08ec249020e) (w 0x4742fe858905da 0x129a08ec17d058a 0xc8c09041c580a2 0xb1411387de8243)))) (q (q (q (w 0x1b120f5c505017e 0x10e42e841fb859a 0x17cc224801f0447 0x11442f683430ed2) (w 0x95e1918344844f 0x89c1c48293044e 0x1124004800f0646 0x17b43b482fc844f)) (q (w 0x11d438082bd0e8a 0x3c2f685330646 0x114400484490bce 0x8e4331871284ef) (w 0x17aa156c5f50ada 0x9dc156880d020e 0xd6c2f382270b0e 0x17a422485ed001e))) (q (q (w 0x88a007c4510012 0x3c22885f300d6 0x3e2d880098012 0x924049c16f0125) (w 0x5641038000844f 0x14c32180e90336 0x121c2ba85650e46 0x92c12684a90922)) (q (w 0x5bc04984e901a2 0x103c40182c50fbe 0x24e00484768003 0x34614982950711) (w 0x6342ac81150a79 0x63610c86a482b3 0x66e05584850611 0x1f7a103c3a30181))))))) (q (q (q (q (q (q (w 0x2a612480a90332 0x1d2a108c69f0421 0xe0413bc211060e 0x924054882106fa) (w 0x37c054c683109e 0xd6c00782250012 0x2a61ad80a8855b 0xdf41c0824904ed)) (q (w 0xab413e85910b12 0x9de007800906b6 0xa13ec0ff0a55 0x89e11382ad8cda) (w 0x14c16542cd86b6 0xce404880e90096 0x10741d88769054a 0x8ac22f81d7084a))) (q (q (w 0x5b424684870a3a 0x66c16484e9017e 0xe0410883070612 0xd6c12482cd06fa) (w 0x2ac073800f0012 0xc0ab87bc80a7 0x116c12683a30246 0x14743a583e1088a)) (q (w 0x139405f83070982 0xb141f587df0422 0x17f4300837d0702 0x2ac0548053031e) (w 0x3c004835b04ee 0x2a611280de80a7 0x2a42c580ff0aad 0x3c02985f7106a)))) (q (q (q (w 0x1a140e3884e80a7 0x9241ad80a90337 0x10fc221871c838f 0x16541f582ed04ef) (w 0x8dc08e81070b22 0x4720e3c35b038e 0xbb41f580a904ee 0x17e42fe86010d06)) (q (w 0x16d2054c35b038e 0x5f429186a70886 0x181c305807f0c1e 0x3c1ad80530152) (w 0x1a9c3b286c480a7 0xd2424484e5048a 0x8441cf830705ce 0x1cdc410837d0702))) (q (q (w 0x1ac42783eb058a 0x14c007800906b6 0x10ac2d982ea80ff 0xffc36282af02b6) (w 0x13b4288851d072a 0x93417683eb03d6 0x66c342884f0496 0x3c1ad807f00d6)) (q (w 0x14e029829100a6 0xc8203fc2fb073d 0x3aa054c1410762 0x3ae1128579107a) (w 0xf842da82a1079d 0x1a2428286a705be 0xfac176851d0a46 0x143a08ec2c50d82))))) (q (q (q (q (w 0x13420e415b8106 0x142427483a3090e 0x13605582c50fbe 0x196c04880e90b2d) (w 0x171434c82130096 0x75c4208531029e 0x5b4439822b0006 0x13a43798491090e)) (q (w 0x49434d82f5058a 0x14c308822506b6 0x158c07f85968123 0xa9419c8841013a) (w 0x14c31180910ed2 0x244045861a8123 0x93a045c0530c06 0xeba029c08b00a6))) (q (q (w 0x3ac0d4821707d6 0xc2d8818f01be 0x894004835b0cda 0xe4c1fb80d28117) (w 0x244113818e8123 0x14c004835b0116 0x155c11685f68117 0x1872045c08b0123)) (q (w 0x9243a583c507ee 0x1a7c2fd8307065a 0x20341d883b30c12 0x14c004835b0116) (w 0x2ae07c82d48117 0x16c407587811041 0x19b40018001003e 0x22c1ad8291044a)))) (q (q (q (w 0x1ac0f440018012 0x1a7c054801f862a 0x203400040a98282 0x894004808b0152) (w 0x484029400180a6 0x1a12000c0010117 0xfac22240a980d6 0x37e16286fc81a7)) (q (w 0x158c053824f0c05 0x43118053101a 0x2743c240018116 0xc32029c229066e) (w 0x27418382ad08ca 0x1f54158864f066a 0x3c1128669073e 0x19a4333837b06b6))) (q (q (w 0x400482250706 0x22c03f80768117 0x8941c186690cce 0x208203bc0010012) (w 0x1a14341808b8226 0x4ec1d98024814f 0x19b40f640258762 0x29c074c4df0452)) (q (w 0x1582075c0770012 0x13b41ca87250872 0xbb41628119070e 0x3a442786830d0a) (w 0x27441a40e986b6 0x18241c282a50672 0x3c03b800901d2 0x1632074c00101d6)))))) (q (q (q (q (q (w 0x5242fc857301f2 0x3a403b808e81d7 0x3a614985c280ef 0x17e2090c09f054d) (w 0x19ca071c15901c6 0x1072026c835009a 0x5041d8869f003e 0xef4029401f8cce)) (q (w 0x4443424053866a 0x7a420e812b0dae 0x1e4c16982db04ce 0x137c029831f0716) (w 0x8a40358009044a 0xd6c02640538a32 0x14c156806b0012 0x403b8225003e))) (q (q (w 0x5bc28b404d8012 0xe8c0018053906a 0x7a4183841d07f6 0x1cd4158809d066a) (w 0x8941148519073e 0x20c05041259076 0x20e19b8715083e 0x7a420e83a300a5)) (q (w 0xc0418307062a 0x1ac41d82250cda 0x3c02680e9024a 0x2403b800106b6) (w 0x1c4413f86a8809b 0x3c026806b04da 0x136004800100ee 0x10bc1d3806b0db9)))) (q (q (q (w 0x1360008077009a 0xdfc00f83b7053d 0xd0c333401f86f6 0xc8c074834480a7) (w 0x134334805300ef 0x20e11280090002 0x11fc0d281950795 0xe1410182bd0566)) (q (w 0x5bc16280250a66 0x129a012c00307ee 0x217c02587c70ff6 0x28407f858c8143) (w 0x1a5c00181a902de 0x24413868500f6 0xe1415e82b30ab2 0x13430985f90c2a))) (q (q (w 0x40418383001e 0x50c08f83e68143 0x2bc056849708f2 0x1f7c14480150996) (w 0x2fc28286350546 0x1a2c1ca84ed0d12 0x5642782c505da 0x1f7442f87c702b1)) (q (w 0x12c42f87a4815b 0x2b42fe82c50d16 0x5403d86970006 0xd1415582bd0566) (w 0xcf4004840f06b6 0xe0c007804d0646 0xc4405080010106 0x20e00080830706))))) (q (w 0x1dc00fc343003d 0x894000804d0106 0x7c05440778012 0x20c02682250012) (w 0x1ac012401f8002 0x403b804d0f42 0x12c0090106 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1135040711592984635),(1,1425454),(4,138005018550490),(6,1026919682631073931),(7,133606837821658),(8,657604719695413264),(9,18942837739919233370488918268981927970),(10,4868228949508665721915834125320251),(11,7674746351356946292876),(15,1094496220116418619),(17,109413756493959),(18,8966203108843703722043),(22,16913014967),(27,1071953480082833547),(30,100617260548231),(35,66498447197157976588845200),(38,1094496220117401659),(41,1139536065151607001),(45,8781442908838572466311),(53,1581239),(59,1094496220116910139),(60,10604478561),(61,1126033512539283603),(62,8117522242974917017740),(63,123709555286161),(65,1094496220117205051),(66,118760544723082),(69,100066027905089),(70,7121258451406152687760),(71,15033958558),(72,119859653607514),(73,133606636495066),(76,1135013221251162159),(82,12886196321),(83,123158188703900),(84,15033966688),(85,10469515295),(93,707150362641645626),(95,3383643),(96,9298285046662287827154),(103,981886983952629915),(104,1135030266232520905),(105,13356005721447651041327),(110,6936786505969716838540),(111,1630371792168960091),(113,15033958544),(117,123158188507292),(123,105565599309882),(125,76171292595615206279823494),(130,79172890648591),(136,10470162529),(142,71935698462048953664495676),(144,118760746180743),(145,4612231018310374096936),(147,94018043199622),(148,842258351797813276),(149,124804368777350),(150,1126033512673501331),(151,153824246902122092289668271055942659096593),(152,92918531571846),(153,95117554827398),(154,99515601338502),(161,23757471843),(163,1022425979346305158),(165,986388934379659398),(166,100617260753031),(170,819750800968704134),(172,15033565249),(173,102266997989527),(176,8855509137451392762054),(184,9335178534260622196953),(185,10994520702001000833034),(186,67705712670180088998838368),(188,95669055742090),(189,9298244506019237175515),(192,981890282487029850),(195,842260551895662712),(196,1126033512673271955),(197,14832845003),(198,460566287314947657519390482458),(200,125906967576673),(204,12803121351128945229884),(207,3357667741824142663694),(209,1135007172124975163),(211,1080959577744744497),(214,1089990966658588807),(215,13577348635934797078569),(218,133606837870803),(226,2951812344557387202577),(229,85766269239313),(232,594274090083935937876026572940),(233,9224362949183079407755),(236,1080994767621005510),(237,75566829685807892564893830),(246,824254399991922822),(247,1126002723596443818),(248,103916131229862),(249,8966135553747634798738),(253,114861530536291476970373200),(254,563012079788089361),(256,4611978784842451386415),(258,132506252443793),(259,9298285046661952192611),(260,1126020315983863967),(261,10470162497),(262,10671497351),(264,9224466530325711438028),(267,12214345785),(268,102266259308587),(269,1982488),(270,8966144564247639269576),(271,85771571175449),(273,102266796187706),(279,1094500068474699926),(282,131951059927105),(284,940910601038799641240698101818),(285,5387097863744825860121),(298,657604719695413313),(299,123160135147720),(308,134156727894235),(309,139101174341777),(313,8966144560948903051468),(318,79169199530000),(320,1099011913835569335),(325,1522279351851835410),(326,16443400371),(328,14631313498),(346,1080994767620604070),(347,133605361328329),(349,1661864000654606384),(351,102815008694411),(359,105563720745024),(360,1067478471113646283),(364,1876023),(377,12282224794),(382,102265050898490),(386,1876150),(397,1094477526070542490),(400,9298285046662287491250),(419,138554908508349),(424,133605428519114),(425,8302021236950171861131),(430,14496743559),(431,9224218816400803995787),(437,1126003273486295179),(442,96217939026059),(450,1139536064882999453),(454,1135030266232520860),(455,1126033512673812693),(467,16443482301),(489,1085492869623152852),(490,1621361843598065704),(494,131957033337000),(497,8965946382770263793802),(504,9335178522163913654445),(505,131957301805228),(512,13577348635934797013040),(516,119858982232154),(532,132506453811420),(533,7708187196958688130282974519984208),(534,9335147007962980720844),(538,14094033031),(542,133055538405577),(562,1080969473349263407),(565,1089990971088339142),(576,87421711687819),(586,3187043),(591,3350827),(592,3383599),(595,2951812344557387202574),(599,131955691233424),(600,3383611),(601,1139536065151566024),(604,37783101241481424533692442),(607,8855301948225745174700),(608,3481963),(609,3547457),(612,183624549400590),(618,2974031),(621,1094477526137757862),(622,3318099),(623,14496817287),(624,8892402629997260972201),(625,3416411),(627,3514715),(631,4169450593403546238990),(633,3514721),(634,8818412964777934823578),(635,1080944184179867760),(636,702641815480746012),(637,80273610948728),(641,1089973376687267975),(642,3383659),(649,120407194738827),(650,3615895137808806133786),(652,16980533486),(656,3416427),(660,5829873757557927419934),(664,14497013895),(678,80273610948632),(691,1135040709713682615),(692,842273746773524627),(704,9224214307853307166858),(717,9224466514930870706330),(719,819735405792378934),(720,837749804301860922),(722,864771402066083904),(724,1008886590141939808),(726,7822338331537795268742),(728,2048241),(730,1657393389933232225),(731,1135006073687965820),(735,9224218816399394660499),(738,133605159788691),(740,14496686215),(741,1089990971155439762),(774,1085463728873529489),(792,133605361385670),(797,1008892084880662553),(798,9335065931624279081170),(799,1139548160517701813),(800,37783101187438229072502798),(801,1360119526280519694),(802,123158188507280),(803,1094477525801844870),(804,11806479192865622130736),(806,14020088512500382261301),(809,837771247731761298),(811,19647258430254539801411598),(812,127558516924591),(818,1134987379708313724),(819,1139536065151606984),(821,100617260753046),(822,2048175),(823,123709555384477),(824,139105000005820),(825,12215107614),(826,1126033512875180210),(827,137455262802098),(830,824241204979908742),(831,842269348257251467),(832,16241918016),(833,12886392896),(834,15033876576),(835,14698143891),(836,3383631),(838,1099011914909311159),(843,127556637876399),(844,100617059385486),(848,118761551216787),(849,1094478076094898346),(851,3481969),(852,9335178535360401997996),(853,12416630957),(854,792727552393306248),(855,1126020317459988618),(857,815247750492995727),(858,1126002723596443802),(859,4612194975768184848432),(860,71937949244078813296541831),(864,1711436585461579836),(865,133605361270938),(866,1657393389933035568),(867,1026944424931451097),(868,75566239389998634444882090),(869,125359426838732),(870,12886417581),(871,8412710711890152063111),(872,1026944424931451080),(874,12953493680),(876,75566829690313690879967366),(878,106115490037940),(879,1085492869623087313),(880,87421510361227),(881,1094477526070509718),(883,10671513742),(884,1099011915781652647),(886,15101296841),(887,132504104698001),(888,954875282531164297),(889,27808651491857247890653210),(890,125359426765004),(891,123709823754385),(894,1630371792168960074),(895,1558296054712229917),(899,1139544862452711644),(900,12765709902292852490266),(901,9298253512116429856951),(902,139101174431901),(904,9335178535360401998001),(906,14497235079),(907,1139540462862344379),(908,824256049930616982),(911,14020088512500382269497),(912,990895282651758619),(915,6715331001493094449206),(917,100059920646161),(918,9298285046662287753426),(919,1126003273486295194),(920,15101239504),(921,1049444828667314345),(923,4612172457219889520669),(925,15101296853),(927,123708816728209),(929,95669055742095),(931,94018647244934),(932,100062068129821),(933,4612194975768923226172),(937,100059920646173),(940,1657393389933232208),(941,9335178535360402260172),(943,1126003273486295197),(948,1026944424931295389),(949,7121262966551994310710),(950,1139531114798727325),(951,1126006022265364637),(952,102815008792718),(953,6899902026121131114550),(954,1094478076094660755),(955,106115221594269),(956,7121294492848293650486),(957,8892402629995650326701),(961,98416425255046),(962,75566829861463123251609746),(965,12550660243),(966,87421308977176),(967,100615985438855),(971,130857051480199),(974,87421711663243),(975,86871082655759),(976,16779190447),(977,1504264404458881038),(979,9335151503315935133873),(984,864790096045736000),(986,601696894284332867983982583872),(988,7084391984856363483200),(989,10671595667),(990,1080988167665213608),(993,1013422628717961364),(995,824246152782291087),(998,819734300642746393),(1002,1026944424327389329),(1003,3357667735776761561102),(1004,79172890517529),(1005,133053122068510),(1006,10603995201),(1007,190221686366234),(1009,1876083),(1011,8892199938323725557814),(1012,564568667813847565138505597096),(1013,869297544634957997),(1014,1026919682631098536),(1016,132507124932784),(1017,131403183644810),(1018,100615985537171),(1019,864776896872185881),(1020,8781442908837834277003),(1024,101167352135855),(1027,199018182041642),(1029,1094477526137757865),(1030,1026944424931434653),(1031,124806650757288),(1032,981870489063325789),(1034,1094477526137757831),(1035,810742502202146832),(1036,133605361016971),(1037,98967590600728),(1040,12215091228),(1041,10604380257),(1042,1414163272303001647),(1045,8892375602898583011496),(1047,9224218816400468467869),(1050,14631223386),(1051,1982646),(1052,1071980968410489001),(1053,9335178535360402038965),(1056,16912924796),(1059,12483739706),(1063,16107618416),(1065,981883686357368922),(1071,12282224782),(1072,100615985447057),(1073,1094495116645810315),(1076,124806851911818),(1083,16980533489),(1084,16980517051)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2001133,get4 s2001133 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2001133 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x94035840f0029 0x9b433883850556 0xcf4004835b00ee 0x7c0008083009a) (w 0x414880828003 0x1cb41d180de8003 0x1d2c28e83070a0a 0x179c2f782530472)) (q (w 0xf200ac5f50ada 0x7e3c581ed013a 0x43c2a682bf0a55 0x1b8410f40258216) (w 0x942a484f90252 0x1d2c2b1402581ce 0xc1c02c821f046a 0xaa404d833b01e2))) (q (q (w 0x159201ec78b004a 0xf4026c54b0216 0x82a01ec6830156 0x9404d80f100b2) (w 0x20e34180778f16 0x1a0c05585290b2d 0x13201ec03d0106 0x7c026c2cf0156)) (q (w 0x54336803d03c6 0xd6c0048001001e 0xcd41de8092802b 0x5418f838f0682) (w 0x56048838d0012 0x42f9802d0445 0xef4060401f802a 0xc7c1a0803d866a)))) (q (q (q (w 0x1b04122836a8107 0x141404d851d0256 0xe8c1de86fd0676 0x7ba048c78b0e5a) (w 0x1b7414183e502da 0x1394049c2450982 0x24418383490e96 0x210442783eb058a)) (q (w 0x11dc2b3808306b6 0x662041c38d0012 0xb1437f84e50126 0x213c410867307d6) (w 0xd6c2b380831082 0x5400f800f0012 0x7c0168834803f 0xbc40e24015802a))) (q (q (w 0x11942fe8539058a 0x2740ed867c803f 0x20e1af86d8805b 0x3ec36681770d91) (w 0x84c26d80970e16 0x2460f1814f029a 0x20d202dc15100b5 0x191c2c040938122)) (q (w 0x54c04f86e28143 0xec05c8126813f 0x48a055c6a30b36 0x147406f845b035e) (w 0x139405f86a70982 0xb143a5834904a2 0x203410840ad87d6 0x16d2057c37d0702))))) (q (q (q (q (w 0x13cc288851d0856 0xbb41f5850b0a0a 0x2fc10380de817f 0x2b418380af0bd6) (w 0x17d42f385ef0be6 0x37a060c35b0bda 0xd2442784e50982 0xd6c1d18841058a)) (q (w 0x2b431040df860e 0x7a056c5fb0c3a 0x65c25084bd04f6 0x5a435684650f3e) (w 0x5b44058215097e 0x97c0018243001a 0x2ac05e824504ba 0x37c04f809d028e))) (q (q (w 0x2bc15284190672 0x19b41d8880d0ed2 0x1e7c0b687d6801b 0x195a00fc72f0482) (w 0x1040258683042e 0x7c12280db0462 0x2f40aa81390642 0xf240a280850042)) (q (w 0xb9c3ea82b908ca 0xdf43368003073e 0x1da41528339001a 0xd6c42080ad101a) (w 0xdf4006872d060e 0x1a341d380aa803f 0x3400f8021813e 0x4dc0c18016801b)))) (q (q (q (w 0x2f405a87f30c8a 0x191200bc23f047a 0x90c3a180ef03a2 0xb6c00b80d904be) (w 0xc7c20c838905a6 0x3443368477007a 0x3c0c580c1001a 0x95c0048001002a)) (q (w 0x62c060800d01a2 0x240008015001e 0x464240854c802f 0x137c342868302b2) (w 0x7c0528684803f 0x1cb418a8021068a 0x340688017071e 0x5400080090182))) (q (q (w 0xf32006c00f0316 0x5e1fd82a902a2 0x191c05c81270479 0x861af8083003f) (w 0x28400fc0bd003d 0x1060908408807b 0xb02041c0ab1069 0xbc41ed853b004e)) (q (w 0x97c35b885305ce 0x104041824504ba 0xa9404985c10352 0x18241ad880d0ed2) (w 0x183c30585f70c22 0x2840ed8180804f 0x20d4048809f0176 0x342f480270c0e)))))) (q (q (q (q (q (w 0x3c00a80010012 0xe7c35587e8801b 0xc140b1837d101a 0x211c12c82850506) (w 0x5ca013c06b0cda 0xc5424f85a10056 0xe3c396801709fe 0xf941d1814302fe)) (q (w 0xfac08e80bf0dfa 0x17bc2f985eb058a 0x64c207835b0bea 0x6e4399402b87f6) (w 0xaa40a883cb07ba 0xfec01582590042 0x2644234021804e 0x372015c5eb0006))) (q (q (w 0xf412080330eea 0x96400f823f03be 0x9c06880210056 0x340048001001e) (w 0x1b4411401f802a 0xd742e482d30032 0x95c34280d10d9e 0x6604f80d101ae)) (q (w 0x13d2019c2570e29 0x106409b81610442 0x90411f817903be 0x27c00282590032) (w 0xcc00480010056 0xe2414d80d10552 0xac3b78033063e 0x5401380d10042)))) (q (q (q (w 0x24000800f001a 0x160068291003e 0x3614d829d0711 0x92007c001108d) (w 0x3e42ca401589be 0x10e42be8601002a 0xb640298211062a 0x14007837b06fe)) (q (w 0x3e42c240198012 0x14c1088315002a 0x642ee856b0ba6 0xdec1bf800f0012) (w 0x165200ac0a7000a 0x161200cc619020e 0x6421c85d9020e 0x3c13180090ebe))) (q (q (w 0x1a0c00280150706 0x1aa438887ea802b 0x10bc36e401984b6 0x542d8825b0032) (w 0x3e0048005001e 0x5600082fd0bcd 0x541c180f70bd5 0x1d1a000c0050002)) (q (w 0x14c2cd86a30242 0x1a341db83a70cce 0xb40264015825a 0xec4029809f0b8a) (w 0x3c0028009002a 0x1b3440a40158002 0xec351401982f2 0xb4075401f8b36))))) (q (q (q (q (w 0x3c0008015013e 0x2400a807b0012 0x53400c4015801e 0x98c05586a3003e) (w 0x2400081e3002a 0x3c035800f000a 0x10e421d862a8003 0x53404b8126800b)) (q (w 0x6c0d640098426 0x15ec05887c6801f 0x42c07880ed0a86 0x1ac2ff855f022a) (w 0x5600285e1013a 0x157c00a80ff0b25 0x142f0806b0bfe 0x661f7877a802b))) (q (q (w 0x90a010c00b0ff1 0xe72012c1e10102 0x1fc25940278faa 0xb61ad87de8057) (w 0xce08881590bf1 0x166a01ec26107e1 0x114c104404188a2 0x20e257807c80f7)) (q (w 0x122042c05302e1 0x1260388073005e 0xc02038c0810b7d 0x98c41740738cde) (w 0xdfc226803c8103 0x2460c88612807b 0x1fb2049c2f105c5 0x1c204cc15f0d6a)))) (q (q (q (w 0x19d2050c025030a 0xc6c0c28099101e 0x7d40af81e308a2 0x1a8c03881268133) (w 0x2843f9407188a2 0x960058451004a 0x83c10980990081 0xefc0c4404183c6)) (q (w 0x114401282130082 0xa34121402583c6 0xd5c0e9803f0eb6 0x266066837106aa) (w 0x20200fc451003d 0xa642164081889a 0x16e1fd805a8143 0x1ca038c01f00e1))) (q (q (w 0x4aa039c299052a 0x8bc19d80c50552 0xd5a052c31310c6 0x112c1b8808505a2) (w 0x187c0008706810b 0xb2053c3b7076a 0xb9c251839d09c6 0x1562016c19f0c86)) (q (w 0x132055c0790c76 0xc407240ad81c2 0x1542018c0d5019e 0x79c21140af8872) (w 0x57438c40b9862a 0xc601880ac8177 0x2b61f084d505c1 0x2f606480c50b49))))))) (q (q (q (q (q (q (w 0x9ea05fc1a90005 0x148c26186a70802 0xbfc03940c18a4e 0x1cfc37a86cb0faa) (w 0xdb41a1827280e7 0x163c00086d106de 0x1da4035804c819b 0x3343ed40cf8b1e)) (q (w 0x441b40cd819e 0xe0c2bb8666819f 0x724378804881a3 0x1ac13686dc8093) (w 0xaec20140d583f2 0x366085856081af 0x155206dc6c30001 0x3762a485590226))) (q (q (w 0xe7206fc10b0ae5 0x10dc30040e18ed2 0x274020868081d3 0xf1c0b582b48083) (w 0x3de21b857c81d7 0x13ea07cc40f106d 0x7ca07dc09b012a 0x8bc05280c50196)) (q (w 0x3163368218814b 0x113c1ac803901dd 0x29407d80c90626 0x10ec00a84390c42) (w 0x6342f940a583fe 0x2cc05884fa81ff 0x1e1423a81d88163 0x1a12083c32f0662)))) (q (q (q (w 0x446410810f821a 0x5400081070736 0x43a083c1ff0876 0x20840c381070852) (w 0x1584000879d01de 0x3c404d809501f6 0x294310843b002a 0xca083c43903fe)) (q (w 0x10a4010860d0382 0x20440d1800101fe 0x61c058803b0be6 0x3c4051809b01f6) (w 0x29441a862101de 0xfdc28c88410872 0x860ff843b002a 0x210410c83fb0a31))) (q (q (w 0x5421c86fd100e 0xce16281ff0876 0x151408281ab0059 0x28433680270006) (w 0x1f7c40888410892 0x444019850b09ce 0x61c2b085f30002 0x3c4051809b0162)) (q (w 0xe8c010862701de 0x188421d8015020e 0x10e40ff80a5106a 0x180406c88208043) (w 0x17cc0b687170102 0x2b40cf84a707d2 0x9c2a282f10356 0x19b40008003058a))))) (q (q (q (q (w 0x29441a86210142 0x84025843903fe 0xff421d80150892 0x5b4040808a8067) (w 0x148438b88070c02 0x1e8c05684d107d2 0x5400082c505da 0x10e405288350876)) (q (w 0xcc34280210096 0x314403408183fe 0x2043d184d10a42 0xb1402580330d0a) (w 0x29441a84390042 0x10ec00a844903fe 0x13ec0c480ec8067 0xe8c224843901f6))) (q (q (w 0x20621d80150066 0x6ac27783df094d 0x22e2a2800305e2 0x286025805500be) (w 0x20400b80590115 0x12c01983a30142 0x20d421c8021058a 0x213a00bc1ff014a)) (q (w 0x10ec00a801710ee 0x6d421a401783fe 0x10ec00a80210f2e 0x45c2b0403387ee) (w 0x431084290d0a 0x29421c843b002a 0x28c076408183fe 0x134427187090117)))) (q (q (q (w 0xc5419d82a105ca 0x15434280fb09f6 0xcc0408545040a 0x8416280010096) (w 0x20d421c843b002a 0x7fc00b8841014a 0x17cc22880b88067 0x148437e80d30746)) (q (w 0xcec15082e509a2 0xc07d84fb062a 0x12c02e805900aa 0x10ec00a8021058a) (w 0x5c42080a5106a 0x10e4019862703fe 0xa2c045834e80b3 0xf5427d828f00ea))) (q (q (w 0x1374280875900c2 0x3ec27185110006 0x6c40d584fd092a 0x50c05084d10d12) (w 0xbc405684c909de 0x189c1f580590a8a 0xb1400b88410066 0x29441a80210096)) (q (w 0x10ec0ff84390b2a 0x3c2010c0e7002f 0xf4409740338136 0x2060a7856880eb) (w 0x22e03587b90081 0x1552050c06b0d01 0x29629c858901fa 0x1ac3da40ad80d6)))))) (q (q (q (q (q (w 0x16f40a780a1015a 0x1b0c2fb40ad80d6 0x24c2688521100e 0x1e0c01d803f0542) (w 0xe8c34b88010046 0x20e405d816702c6 0x14e405085fd03aa 0x68434c818302da)) (q (w 0x16f41fd814f015a 0x36c214402380d6 0x45c2fc806b0bf6 0x155429c803b007e) (w 0x28405686990046 0x774004806b0b7a 0x60c01181bd0f62 0x53c05686990342))) (q (q (w 0x1ac05085bd07f6 0x27402785888047 0x68403580bb009f 0x24e1fd814f0096) (w 0x1ec40ee804f0cd5 0x1a640d081830126 0x53c29c80230096 0x28403585bd07f6)) (q (w 0x206406d80308047 0x15c34c803b007e 0x27404b886900e2 0x7dc33581f1029a) (w 0x774400814f01d6 0x6dc0dd87b10142 0x1ac2de81c307f6 0x79400440318046)))) (q (q (q (w 0x67401b805b0b4a 0xfec05080230062 0x2603585bd029e 0x2ba011c4370029) (w 0x72a018c56100d6 0x13bc1f4847104c6 0xde0d482f100a2 0xb1401b80270a55)) (q (w 0x21201bc5550ab6 0x134065878d045e 0x155c04c81790eda 0xd04333803d006e) (w 0xfdc018855d0a9e 0x156c365866d08ee 0xcbc37140378686 0x7c1a382810dd2))) (q (q (w 0x27c0f180250a9a 0x10e42a88437002a 0x15841a08477006e 0x7c2288022803f) (w 0x5bc28a401f8ac2 0x153c05183a30492 0xb1c357872d0aaa 0xc4c035866d0586)) (q (w 0x542a8844f06a2 0x1b2c22b84370872 0x7c2a985610682 0x961a1855b0da2) (w 0x10dc00a83130c79 0x942b185610682 0x15842248022804b 0x129c028852a806f))))) (q (q (q (q (w 0xe742ad82e70faa 0x19b42a7816f0352 0xb1400f85530682 0x156c33380250aae) (w 0xdc01885550686 0x641ec881a8077 0xfb4238863f080e 0xec2ae83f70dbe)) (q (w 0x1b2c1a18667006e 0x10a200cc3410ab6 0x401140378ab6 0x942b080370047) (w 0x30438f80d6806f 0x154400482490366 0x14ac0fe82f10872 0xfac39b854900e6))) (q (q (w 0x642b180370aba 0x154c0128557058a 0x262b0855b003e 0x110422e82790181) (w 0x7e31880008033 0xc7c00f817b08d5 0x86a00fc399066a 0x7c15286d10002)) (q (w 0x7e004855b0732 0x156c10e80010735 0x1b7c17c821b0012 0x86c43b855b003e) (w 0x204298854c803f 0x242a8809d0cfe 0x19b42288004804b 0x137c2a64025804a)))) (q (q (q (w 0xee00480c3006f 0xec079800700c5 0x96012878d00ca 0x3cc01285c90a99) (w 0x963c680090076 0x14ac106878b0a99 0x36c1cd4025804a 0x2742a8843b002a)) (q (w 0x2407780ed0072 0x1542012c025018e 0x1b4201dc0e7002e 0x217c01d403d856e) (w 0x1636180048077 0x1544002819f0aad 0x153c0d382f105e6 0x15402f80350a56))) (q (q (w 0x157401d804b0072 0x942a98555003e 0x143c680ec800b 0xcdc0448036803f) (w 0x7c00480050f1a 0x14ac2ad8072800b 0x14026854b0206 0xf400040058aaa)) (q (w 0x960188004803f 0x120410687bb0a99 0x156413a80dd0fba 0x114400a403582b2) (w 0x194c04380ec806f 0x20ea01cc06b02b6 0x155201dc449085e 0x9f4297403f806a)))))))) (q (q (q (q (q (q (q (w 0x454081854a809f 0xda441a404f809e 0x174428988410972 0x167c01d884f0ad6) (w 0x26c0e680730ee6 0x1b9c07885350146 0x1a1400b867301de 0x5201dc14100d6)) (q (w 0x113c00a40518626 0x16e20f801480af 0x5202fc4490029 0x1b8c00a40638e0e) (w 0x206207850280e3 0x52042c40f0879 0x1a3400a408784d2 0x24e1f180148113))) (q (q (w 0x52007c40f001d 0x103c2e540018002 0x26633b8014812f 0x5201ec03d0029) (w 0xec00a401f803e 0xd608c8034802b 0x154201dc20d02e9 0x1d4c2e9409f8f9a)) (q (w 0xa7c16b807c8143 0x1bb41ce8341015b 0x1762057c0b706e6 0xe14333856b021a) (w 0x12042cf40b18bba 0x15ac05cc20d0f76 0x45c08685850a6a 0x14c03f40bb8202)))) (q (q (q (w 0xe0c2b581090a6a 0x154405880bb0bb2 0x1bdc36540538bba 0x434058c5d90056) (w 0x154402985dd0ad6 0x39416e83f28177 0x1dac0fc81f708e6 0x9ac38682850dde)) (q (w 0x46405840c184da 0x14c2ee80c10ba6 0x1e9a058c0bb0aa2 0x45c2ec826d01aa) (w 0x2c429a80530aa2 0x14e13682850e1a 0x14d4029872b0ba5 0x4242a840538162))) (q (q (w 0x2c429a80530ad6 0x161407a855080a7 0x2ee3a485d88163 0x4342ec873b004d) (w 0x27c2b585dd0aa2 0x2ec2b540c18ad6 0x3041b780ce8177 0x10dc00f40c38176)) (q (w 0x14c2ee83910e62 0x178c06180bb0182 0xdb417d8048803f 0x1aac110801f0da2) (w 0x3042ee82870daa 0x5200fc0c30176 0xe44398806701f2 0x39c1c980c100a6))))) (q (q (q (q (w 0x1dac06180650176 0x5600f81bf0b72 0x54368834300fd 0x27c05d80c10bba) (w 0x2842b580b10ad6 0x177403940158ad6 0x2032024c015003f 0x1792032c0150bba)) (q (w 0x1474288805303f6 0xc7423a805a813f 0x27c2ef83d309c2 0x118422f83e9084a) (w 0x3e402985e50bba 0x16e28e839d05ce 0x27e2ee80650851 0x1d64362864d00e9))) (q (q (w 0x16c1b3836507d6 0x16742ed85110a3a 0x175c08a85d30baa 0x17942ee8015015e) (w 0xb9c2f1815700a6 0x154407e8585073a 0x1c9c025803280b7 0x1a241a080ad0992)) (q (w 0xb9c04f85df00b6 0xe403286ed073a 0x1de412c816b0ba2 0x174c1428287048a) (w 0x161405785d7022a 0x542a8853501fa 0x7f42f240338bba 0x6e42e885b900a6)))) (q (q (q (w 0x5436e877904b2 0x174c01987e70bbe 0x15440248535022a 0x178c1b980228067) (w 0x8e01980150736 0x161408b80b90a69 0x8c019c5d90202 0xa12011c0150aa2)) (q (w 0xcc00a403984ca 0x2e400a40338aa2 0x1dc435c80f08093 0xfec1ba86b30b3e) (w 0x1bd2029c023002a 0x11c1be80530fd2 0x7dc3e18049011a 0x542ee82650eee))) (q (q (w 0xcc011813d0272 0x4540398534808f 0x177402380498ba6 0x11e0198551002a) (w 0x154400a85dd0091 0x5402380390066 0x7c01940238046 0x8c2c280fd0a6a)) (q (w 0x11ca00ac0150aa2 0x46401f401f81a2 0x2ac03c858c8047 0x120410685a48067) (w 0x46406f40398f76 0x11c3fb85f8808f 0x32c007403f807e 0x6c00e80710082)))))) (q (q (q (q (q (w 0x6e01085d2801f 0x22c00d400f801e 0x12042d6400f801e 0xec421b80888037) (w 0x188a00ec621076e 0x9141248247003e 0x7e1da83b7052e 0x43f88205039d)) (q (w 0x188421b865907ee 0xecc09f813b0762 0xfac00c80128083 0x188421b80a70b6e) (w 0x7c0ff86050b56 0x50409d87b10bda 0x10430e801d027e 0xec41d986590006))) (q (q (w 0x10430e87bd017e 0x50409d87b10762 0x21a009c305027e 0xec400983b7086e) (w 0x1e8441540138c42 0x22409d83b30762 0xedc1d887e3006e 0x1fc40e183028033)) (q (w 0xa6c14b83f9080e 0x7e00983b50766 0x5bc37987210aed 0x341b08113058a) (w 0x184c3f180570c12 0x16dc3d882490026 0x360a0813f0276 0x2442bb879d0125)))) (q (q (q (w 0x12f432482150226 0x2640eb88250962 0x1ec412480130c26 0xc09f81410276) (w 0x3410085dd0fc6 0x6940e7806900ce 0xed41d984070fe2 0x1ec400c85ed04e2)) (q (w 0x50409f813b0b6e 0x361fb801f0006 0x19c41378379014d 0x1f8c02f801980c6) (w 0x4fc1db8141044a 0x17b200fc00d076a 0x36006801f10f2 0x4fc1db81410031))) (q (q (w 0x663f1805f076a 0xecc1d886590609 0x1fd43c7801a803f 0x2442ee8577102e) (w 0x6a410081130236 0x642db801f0006 0xa7414d82970bda 0x4fc0a0813b0f62)) (q (w 0x3430e80130c26 0xc12006c305003a 0x1cc006c00d00d6 0x6600686ca8027) (w 0x1f5200dc00d0851 0x34406401d801a 0xde0068768803f 0x9a015c00d0055))))) (q (q (q (q (w 0x3437a4027801a 0x11e00680e08083 0x2b201ec00d0079 0x340574049801a) (w 0x3600686c680a7 0x5a027c04f0149 0xc403580150202 0xc60128558802f)) (q (w 0x2a201dc7bb0075 0x8400a4057802e 0x202dc06b0043 0x7c03e405f8876) (w 0x4242a240638682 0x15a032c4370afa 0x3d441040578026 0x33437b406780d6))) (q (q (w 0x332034c3430032 0x19c034839b00fe 0x5c018805b0066 0x1f642ca403380ae) (w 0xc402d80330872 0x5e0358015002e 0xc619c80970675 0x3b4109823300f5)) (q (w 0xc407c81530102 0x1e154809b000e 0x3b405a8077001d 0x3e04d801701e2) (w 0x17f42fb82f1033d 0x119402585e70a72 0x14dc016853a8063 0xc2328031022a)))) (q (q (q (w 0x12c03080250036 0x83407880e30002 0x28c007809b002e 0x26c154833b00a2) (w 0x1e04d80ed000e 0x82c29c81090add 0x134009804e801f 0x23c0038017005b)) (q (w 0x23a003c007002e 0xe6a016c017005a 0x192018c37300a6 0xe7c1b6803d003a) (w 0x1692019c0250736 0x3401383530416 0x1c01983410032 0x3600b80310d0e))) (q (q (w 0x2f427c810b0009 0x5c00680c9016e 0x3e2006c687000e 0x3402880070296) (w 0x4c4085881a804f 0x1c27c81350266 0x144c10540318d0e 0x144c29c40318062)) (q (w 0x15bc2d280250212 0x1a1c00380170062 0x1bb402480468063 0xc2c013803106e6) (w 0x8c2d2400d801a 0x1a1c00380170b52 0x38a011c02d001a 0x3400b80230a26))))))) (q (q (q (q (w 0x5c01f400d805a 0xe2013c03b0047 0x9c0118017006a 0x1bc0b280288047) (w 0x8c071402780da 0xda014c0170047 0x641cd8001010a 0x3e00780248063)) (q (w 0x3a018c0170062 0x114031400f802e 0x8ec2d240338166 0x1eec1d080090066) (w 0x10400380170702 0x4540024009801e 0x1c00b85a50022 0x6c04140058f76))) (q (q (w 0x441c080308023 0x14059879d005e 0xa4006800f0012 0x6000839c800b) (w 0x7c074810b01ed 0xe7c0008017073a 0x16400a4001804a 0x1a82004c6e710c2)) (q (w 0x6a4320400f812a 0x16942d0866509ee 0x12c02e8003001e 0x5c00e802b0012) (w 0x6417f82e7000e 0xa4006800105ee 0x17c1cd4001800a 0x2c4308015001a)))) (q (q (q (w 0x1400082f70032 0x10c01340038052 0x1c1cf83430032 0x14000800300aa) (w 0x4c02640018052 0x5c0278001002e 0x400b808f0002 0x3b404e80208003)) (q (w 0xe0168001018e 0xb43c582550b49 0x1600380170002 0x1e2c2d2801300ed) (w 0x1c00b8001005a 0xb40118003000a 0x2e 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h39 h53 h59 h76 h95 h97 h107 h111 h115 h117 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2001133 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u59 Z1345 59),(R (R Z2881 u55 55) u64 64),(R Z4077 u124 124)⟩,⟨(R u65 Z443 65),(R (R Z1654 u95 95) u128 128),Z3328,(R u65 Z443 65)⟩,⟨(R u16 Z784 16),(R Z2058 u103 103),Z3793,(R u16 Z784 16)⟩,⟨(R u18 Z1087 18),Z2370,Z3962,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1444 u76 76) u124 124),(R Z2962 u123 123),(R Z4150 u124 124)⟩,⟨(R Z559 u76 76),Z1746,Z3536,(R Z559 u76 76)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2151 98),Z3875,(R u18 (R u1 Z838 1) 18)⟩,⟨(R Z1180 u95 95),(R (R Z2487 u80 80) u128 128),Z3986,(R Z1180 u95 95)⟩⟩,⟨⟨Z244,(R Z1497 u95 95),(R u59 Z3075 59),Z244⟩,⟨Z654,Z1850,Z3617,Z654⟩,⟨(R u82 Z914 82),(R u107 Z2250 107),Z3914,(R u82 Z914 82)⟩,⟨Z1217,(R u115 Z2636 115),Z4024,Z1217⟩⟩,⟨⟨Z343,Z1535,(R (R Z3201 u61 61) u64 64),Z343⟩,⟨(R Z720 u80 80),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3733,(R Z720 u80 80)⟩,⟨(R u82 Z1000 82),Z2332,(R (R Z3938 u76 76) u124 124),(R u82 Z1000 82)⟩,⟨Z1273,(R (R (R u53 Z2721 53) u55 55) u61 61),Z4047,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1370,(R Z2907 u128 128),Z4126⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1663 1) 34),Z3341,(R u65 Z450 65)⟩,⟨(R u16 Z788 16),(R Z2088 u43 43),Z3806,(R u16 Z788 16)⟩,⟨(R u82 Z1114 82),Z2376,Z3966,(R u82 Z1114 82)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R (R Z1469 u31 31) u61 61),Z2977,Z4164⟩,⟨Z628,(R u115 (R u107 Z1792 107) 115),Z3543,Z628⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2160 98),Z3881,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1191,(R u34 (R u18 Z2551 18) 34),Z4000,Z1191⟩⟩,⟨⟨(R Z298 u66 66),Z1504,(R u127 Z3151 127),(R Z298 u66 66)⟩,⟨Z659,(R (R (R Z1899 u97 97) u103 103) u117 117),Z3639,Z659⟩,⟨Z948,(R (R Z2297 u47 47) u61 61),(R Z3918 u76 76),Z948⟩,⟨Z1225,(R (R u115 Z2644 115) u123 123),Z4030,Z1225⟩⟩,⟨⟨Z395,Z1540,Z3222,Z395⟩,⟨(R (R Z750 u31 31) u47 47),(R u39 Z2013 39),Z3741,(R (R Z750 u31 31) u47 47)⟩,⟨(R u82 Z1010 82),Z2339,Z3943,(R u82 Z1010 82)⟩,⟨Z1282,Z2753,Z4055,Z1282⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1392 u95 95) u123 123),Z2948,Z4132⟩,⟨Z512,(R u34 (R Z1729 u2 2) 34),Z3467,Z512⟩,⟨(R u16 Z792 16),Z2096,Z3826,(R u16 Z792 16)⟩,⟨(R u82 Z1121 82),Z2380,Z3977,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1478,(R Z3013 u124 124),(R u65 Z225 65)⟩,⟨Z645,(R u98 Z1826 98),Z3589,Z645⟩,⟨(R u82 Z901 82),(R u107 Z2205 107),Z3899,(R u82 Z901 82)⟩,⟨Z1201,(R u98 (R u82 Z2577 82) 98),Z4012,Z1201⟩⟩,⟨⟨(R u39 Z310 39),Z1515,(R u127 Z3163 127),(R u39 Z310 39)⟩,⟨Z668,(R u98 Z1937 98),Z3682,Z668⟩,⟨(R u115 Z962 115),(R Z2323 u111 111),(R Z3923 u76 76),(R u115 Z962 115)⟩,⟨Z1230,Z2664,Z4034,Z1230⟩⟩,⟨⟨(R Z404 u80 80),Z1548,(R Z3227 u128 128),(R Z404 u80 80)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u39 Z2021 39),Z3761,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R u53 Z1043 53),Z2358,Z3951,(R u53 Z1043 53)⟩,⟨(R u82 Z1319 82),Z2799,Z4062,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1401,Z2958,(R Z4139 u124 124)⟩,⟨Z555,(R u98 Z1739 98),Z3496,Z555⟩,⟨(R u16 Z796 16),Z2117,Z3866,(R u16 Z796 16)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2482 u111 111) u128 128),Z3981,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z233 65),Z1492,(R u63 (R u59 Z3025 59) 63),(R u65 Z233 65)⟩,⟨Z650,(R u98 Z1837 98),Z3596,Z650⟩,⟨(R u82 Z907 82),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3903,(R u82 Z907 82)⟩,⟨Z1213,(R u115 Z2623 115),Z4017,Z1213⟩⟩,⟨⟨Z331,Z1529,Z3197,Z331⟩,⟨Z707,(R u98 Z1948 98),Z3697,Z707⟩,⟨(R u18 Z971 18),(R Z2328 u111 111),(R Z3931 u76 76),(R u18 Z971 18)⟩,⟨Z1259,(R u115 Z2680 115),Z4041,Z1259⟩⟩,⟨⟨(R u1 Z423 1),(R u16 Z1623 16),Z3319,(R u1 Z423 1)⟩,⟨(R u16 Z780 16),Z2054,Z3767,(R u16 Z780 16)⟩,⟨(R Z1072 u117 117),Z2365,Z3957,(R Z1072 u117 117)⟩,⟨(R u82 Z1329 82),(R u127 Z2841 127),Z4070,(R u82 Z1329 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u59 Z1350 59),(R (R Z2883 u55 55) u64 64),Z4078⟩,⟨(R u65 Z446 65),(R (R (R Z1655 u80 80) u95 95) u128 128),Z3335,(R u65 Z446 65)⟩,⟨(R u16 Z785 16),(R Z2059 u103 103),Z3800,(R u16 Z785 16)⟩,⟨(R u82 Z1103 82),Z2371,Z3963,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1446 u76 76) u124 124),(R Z2964 u123 123),Z4152⟩,⟨Z618,(R (R Z1770 u43 43) u51 51),Z3538,Z618⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2154 98),Z3877,(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1181 u95 95),Z2488,Z3987,(R Z1181 u95 95)⟩⟩,⟨⟨Z277,(R Z1499 u95 95),(R u59 Z3079 59),Z277⟩,⟨Z656,Z1852,Z3619,Z656⟩,⟨(R u82 (R Z916 u66 66) 82),(R u107 Z2254 107),Z3915,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1218,(R u115 Z2639 115),Z4025,Z1218⟩⟩,⟨⟨(R Z349 u103 103),Z1536,Z3211,(R Z349 u103 103)⟩,⟨(R Z721 u80 80),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3735,(R Z721 u80 80)⟩,⟨(R u82 Z1007 82),Z2333,(R Z3939 u76 76),(R u82 Z1007 82)⟩,⟨Z1274,(R (R (R u53 Z2722 53) u55 55) u61 61),(R Z4048 u124 124),Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1375,(R Z2909 u128 128),Z4129⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1668 1) 34),Z3460,(R u65 Z452 65)⟩,⟨(R u16 Z789 16),(R u107 Z2091 107),Z3808,(R u16 Z789 16)⟩,⟨(R u82 Z1115 82),Z2377,Z3971,(R u82 Z1115 82)⟩⟩,⟨⟨Z194,(R (R Z1470 u31 31) u61 61),Z2978,(R Z4165 u124 124)⟩,⟨Z634,Z1799,Z3553,Z634⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2161 98),(R Z3895 u76 76),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1192,(R u34 (R u18 Z2557 18) 34),Z4002,Z1192⟩⟩,⟨⟨Z300,Z1507,(R u127 Z3153 127),Z300⟩,⟨Z660,(R (R (R Z1901 u97 97) u103 103) u117 117),Z3644,Z660⟩,⟨(R u115 Z952 115),(R (R Z2299 u47 47) u61 61),(R Z3919 u76 76),(R u115 Z952 115)⟩,⟨Z1226,(R (R u115 Z2645 115) u123 123),Z4031,Z1226⟩⟩,⟨⟨(R Z400 u80 80),Z1541,(R Z3224 u128 128),(R Z400 u80 80)⟩,⟨Z761,(R u39 Z2016 39),Z3756,Z761⟩,⟨(R u82 Z1011 82),Z2345,Z3944,(R u82 Z1011 82)⟩,⟨Z1286,(R u53 Z2755 53),Z4056,Z1286⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1393 u95 95) u123 123),Z2955,Z4134⟩,⟨Z550,(R u98 Z1735 98),Z3488,Z550⟩,⟨(R u16 Z793 16),(R u107 Z2102 107),Z3827,(R u16 Z793 16)⟩,⟨Z1129,Z2435,Z3978,Z1129⟩⟩,⟨⟨(R u65 Z226 65),Z1479,(R Z3015 u124 124),(R u65 Z226 65)⟩,⟨Z646,(R u98 Z1827 98),Z3591,Z646⟩,⟨(R u82 Z902 82),(R u107 Z2211 107),Z3900,(R u82 Z902 82)⟩,⟨Z1202,(R u98 (R u82 Z2583 82) 98),(R Z4013 u124 124),Z1202⟩⟩,⟨⟨(R u39 Z320 39),Z1516,(R u127 Z3166 127),(R u39 Z320 39)⟩,⟨Z669,(R u98 Z1942 98),Z3684,Z669⟩,⟨(R u115 Z963 115),(R Z2324 u111 111),(R Z3924 u76 76),(R u115 Z963 115)⟩,⟨Z1231,Z2665,Z4035,Z1231⟩⟩,⟨⟨(R Z405 u80 80),Z1551,(R Z3229 u128 128),(R Z405 u80 80)⟩,⟨(R (R Z776 u95 95) u111 111),Z2031,Z3762,(R (R Z776 u95 95) u111 111)⟩,⟨Z1044,Z2359,Z3952,Z1044⟩,⟨(R u82 Z1323 82),(R Z2802 u117 117),(R Z4063 u124 124),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1413,(R Z2959 u123 123),Z4140⟩,⟨(R u107 Z556 107),(R u98 Z1740 98),Z3500,(R u107 Z556 107)⟩,⟨(R u16 Z797 16),(R u34 Z2125 34),Z3868,(R u16 Z797 16)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3982,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1494 u95 95),(R u63 (R u59 Z3031 59) 63),(R u65 Z237 65)⟩,⟨Z651,(R u98 Z1838 98),Z3613,Z651⟩,⟨(R u82 Z909 82),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3908,(R u82 Z909 82)⟩,⟨Z1214,(R u115 Z2630 115),Z4018,Z1214⟩⟩,⟨⟨Z332,Z1530,(R (R Z3198 u61 61) u64 64),Z332⟩,⟨Z717,(R u98 Z1949 98),Z3703,Z717⟩,⟨(R u18 Z983 18),Z2329,(R Z3933 u76 76),(R u18 Z983 18)⟩,⟨Z1262,(R u115 Z2683 115),Z4042,Z1262⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1628 u31 31) u64 64),Z3323,(R u1 Z424 1)⟩,⟨(R u16 Z781 16),Z2055,Z3771,(R u16 Z781 16)⟩,⟨(R Z1074 u117 117),Z2367,Z3958,(R Z1074 u117 117)⟩,⟨(R u82 Z1331 82),(R u127 (R u115 Z2850 115) 127),Z4072,(R u82 Z1331 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u59 Z1356 59),Z2901,Z4088⟩,⟨(R u65 Z447 65),(R (R (R Z1656 u80 80) u95 95) u128 128),Z3337,(R u65 Z447 65)⟩,⟨(R u16 Z786 16),(R Z2060 u103 103),Z3801,(R u16 Z786 16)⟩,⟨(R u82 Z1107 82),Z2374,Z3964,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1447,Z2965,Z4162⟩,⟨Z621,(R u115 (R u107 Z1780 107) 115),Z3540,Z621⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2157 98),Z3878,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1182,(R Z2512 u51 51),Z3988,Z1182⟩⟩,⟨⟨Z282,Z1500,(R u59 Z3080 59),Z282⟩,⟨Z657,(R u53 (R u39 Z1866 39) 53),Z3632,Z657⟩,⟨Z917,(R (R Z2275 u76 76) u124 124),(R Z3916 u124 124),Z917⟩,⟨Z1222,(R (R u115 Z2641 115) u123 123),Z4026,Z1222⟩⟩,⟨⟨Z353,Z1538,Z3212,Z353⟩,⟨(R Z723 u80 80),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3738,(R Z723 u80 80)⟩,⟨(R u82 Z1008 82),Z2335,Z3940,(R u82 Z1008 82)⟩,⟨Z1277,(R (R (R u53 Z2724 53) u55 55) u61 61),Z4049,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1389 u95 95) u123 123),(R Z2910 u128 128),Z4130⟩,⟨Z491,(R u34 (R u1 Z1669 1) 34),Z3462,Z491⟩,⟨(R u16 Z790 16),(R u107 Z2093 107),Z3809,(R u16 Z790 16)⟩,⟨(R u82 Z1119 82),Z2378,Z3972,(R u82 Z1119 82)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1471 u31 31) u61 61),Z2997,Z4166⟩,⟨Z637,(R u34 Z1802 34),Z3559,Z637⟩,⟨(R u18 Z891 18),(R u107 Z2198 107),Z3896,(R u18 Z891 18)⟩,⟨Z1198,(R u34 (R u18 Z2560 18) 34),Z4004,Z1198⟩⟩,⟨⟨Z308,Z1509,(R u127 Z3154 127),Z308⟩,⟨Z664,(R u98 Z1932 98),Z3651,Z664⟩,⟨Z960,(R (R Z2300 u47 47) u61 61),(R Z3921 u76 76),Z960⟩,⟨Z1228,(R (R u115 Z2646 115) u123 123),(R Z4032 u124 124),Z1228⟩⟩,⟨⟨(R Z401 u80 80),Z1542,(R Z3225 u128 128),(R Z401 u80 80)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u39 Z2019 39),Z3758,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨Z1023,Z2356,Z3945,Z1023⟩,⟨(R u18 Z1293 18),Z2793,Z4058,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1394,Z2956,Z4137⟩,⟨(R u107 Z551 107),(R u98 Z1736 98),Z3489,(R u107 Z551 107)⟩,⟨(R u16 Z794 16),(R u107 Z2106 107),Z3829,(R u16 Z794 16)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2456 u47 47) u64 64),(R Z3979 u124 124),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z231 65),Z1480,(R Z3017 u124 124),(R u65 Z231 65)⟩,⟨Z647,(R u98 Z1828 98),Z3594,Z647⟩,⟨(R u82 Z903 82),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3901,(R u82 Z903 82)⟩,⟨Z1210,(R u98 (R u82 Z2586 82) 98),(R Z4014 u124 124),Z1210⟩⟩,⟨⟨Z328,Z1527,(R Z3175 u117 117),Z328⟩,⟨Z670,(R u98 Z1943 98),Z3686,Z670⟩,⟨Z964,(R Z2325 u111 111),(R Z3925 u76 76),Z964⟩,⟨Z1234,(R Z2671 u51 51),Z4036,Z1234⟩⟩,⟨⟨Z406,Z1606,(R u127 Z3254 127),Z406⟩,⟨(R u16 Z778 16),Z2051,Z3763,(R u16 Z778 16)⟩,⟨Z1057,Z2361,Z3953,Z1057⟩,⟨(R u82 Z1325 82),(R Z2804 u117 117),Z4064,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1421,(R Z2960 u123 123),Z4146⟩,⟨(R u107 Z557 107),(R u98 Z1742 98),Z3505,(R u107 Z557 107)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2145 98),Z3873,(R u18 (R u1 Z833 1) 18)⟩,⟨(R Z1177 u95 95),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3983,(R Z1177 u95 95)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1495 u95 95),(R u59 Z3073 59),(R u65 Z238 65)⟩,⟨Z652,(R u98 Z1839 98),Z3614,Z652⟩,⟨(R u82 Z910 82),Z2223,Z3909,(R u82 Z910 82)⟩,⟨Z1215,(R u115 Z2632 115),Z4019,Z1215⟩⟩,⟨⟨Z334,Z1532,(R (R Z3199 u61 61) u64 64),Z334⟩,⟨(R Z718 u80 80),(R u98 Z1950 98),Z3704,(R Z718 u80 80)⟩,⟨(R u82 Z997 82),Z2330,(R Z3936 u76 76),(R u82 Z997 82)⟩,⟨Z1265,(R Z2699 u124 124),Z4043,Z1265⟩⟩,⟨⟨(R u65 Z434 65),Z1643,Z3325,(R u65 Z434 65)⟩,⟨(R u16 Z782 16),Z2056,Z3773,(R u16 Z782 16)⟩,⟨(R u18 Z1077 18),Z2368,(R Z3959 u124 124),(R u18 Z1077 18)⟩,⟨(R u82 Z1332 82),Z2859,Z4075,(R u82 Z1332 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u59 Z1361 59),(R Z2906 u128 128),Z4124⟩,⟨(R u65 Z449 65),(R (R (R Z1657 u80 80) u95 95) u128 128),Z3339,(R u65 Z449 65)⟩,⟨(R u16 Z787 16),Z2064,Z3803,(R u16 Z787 16)⟩,⟨(R u82 Z1113 82),Z2375,Z3965,(R u82 Z1113 82)⟩⟩,⟨⟨Z186,Z1455,Z2966,(R Z4163 u124 124)⟩,⟨Z622,(R u107 Z1781 107),Z3542,Z622⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2158 98),Z3879,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1190,(R (R Z2539 u97 97) u117 117),Z3998,Z1190⟩⟩,⟨⟨(R Z296 u66 66),Z1503,Z3085,(R Z296 u66 66)⟩,⟨Z658,Z1887,Z3633,Z658⟩,⟨(R Z941 u51 51),Z2276,Z3917,(R Z941 u51 51)⟩,⟨Z1223,(R (R u115 Z2642 115) u123 123),Z4027,Z1223⟩⟩,⟨⟨Z389,Z1539,Z3213,Z389⟩,⟨Z724,Z2011,Z3739,Z724⟩,⟨(R u82 Z1009 82),Z2337,Z3942,(R u82 Z1009 82)⟩,⟨Z1280,(R (R (R u53 Z2726 53) u55 55) u61 61),Z4050,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1390 u95 95) u123 123),Z2912,(R Z4131 u124 124)⟩,⟨(R (R Z509 u66 66) u76 76),(R u34 Z1720 34),Z3464,(R (R Z509 u66 66) u76 76)⟩,⟨(R u16 Z791 16),(R u107 Z2094 107),Z3823,(R u16 Z791 16)⟩,⟨(R u82 Z1120 82),Z2379,Z3974,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1473 u31 31) u61 61),Z2998,(R Z4167 u124 124)⟩,⟨Z638,(R u34 Z1813 34),Z3560,Z638⟩,⟨(R u18 (R Z900 u2 2) 18),(R u107 Z2200 107),Z3897,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1200,(R u34 (R u18 Z2561 18) 34),Z4010,Z1200⟩⟩,⟨⟨(R u39 Z309 39),Z1510,(R u127 Z3162 127),(R u39 Z309 39)⟩,⟨Z667,(R u98 Z1936 98),Z3680,Z667⟩,⟨(R u115 Z961 115),(R (R Z2302 u47 47) u61 61),(R Z3922 u76 76),(R u115 Z961 115)⟩,⟨Z1229,Z2647,Z4033,Z1229⟩⟩,⟨⟨(R Z403 u80 80),Z1547,(R Z3226 u128 128),(R Z403 u80 80)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u39 Z2020 39),Z3759,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u53 Z1038 53),Z2357,Z3946,(R u53 Z1038 53)⟩,⟨(R u82 Z1316 82),Z2794,Z4061,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1400,Z2957,Z4138⟩,⟨(R u107 Z554 107),(R u98 Z1737 98),Z3495,(R u107 Z554 107)⟩,⟨(R u16 Z795 16),(R Z2115 u97 97),Z3830,(R u16 Z795 16)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2472,Z3980,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z232 65),Z1482,(R u63 (R u59 Z3019 59) 63),(R u65 Z232 65)⟩,⟨Z648,(R u98 Z1836 98),Z3595,Z648⟩,⟨(R u82 Z906 82),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3902,(R u82 Z906 82)⟩,⟨Z1211,(R u98 (R u82 Z2587 82) 98),Z4016,Z1211⟩⟩,⟨⟨Z329,Z1528,Z3177,Z329⟩,⟨Z706,(R u98 Z1944 98),Z3688,Z706⟩,⟨Z970,(R Z2326 u111 111),(R Z3930 u76 76),Z970⟩,⟨Z1235,(R u115 Z2679 115),Z4040,Z1235⟩⟩,⟨⟨(R u1 Z420 1),(R u16 Z1620 16),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),(R u1 Z420 1)⟩,⟨(R u16 Z779 16),Z2052,Z3765,(R u16 Z779 16)⟩,⟨Z1063,Z2363,Z3954,Z1063⟩,⟨(R u82 Z1328 82),(R u127 (R u115 Z2837 115) 127),Z4069,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1425,(R Z2961 u123 123),Z4148⟩,⟨(R u107 Z558 107),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3525,(R u107 Z558 107)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2148 98),Z3874,(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1179 u95 95),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3984,(R Z1179 u95 95)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1496 u95 95),(R u59 Z3074 59),(R u65 Z239 65)⟩,⟨Z653,(R u98 Z1840 98),Z3615,Z653⟩,⟨(R u82 Z912 82),Z2242,Z3911,(R u82 Z912 82)⟩,⟨Z1216,(R u115 Z2633 115),Z4020,Z1216⟩⟩,⟨⟨Z340,Z1534,(R (R Z3200 u61 61) u64 64),Z340⟩,⟨(R Z719 u80 80),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3706,(R Z719 u80 80)⟩,⟨(R u82 Z998 82),Z2331,(R Z3937 u76 76),(R u82 Z998 82)⟩,⟨Z1268,(R u53 Z2707 53),Z4046,Z1268⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z1653 u80 80) u95 95),Z3327,(R u65 Z437 65)⟩,⟨(R u16 Z783 16),Z2057,Z3774,(R u16 Z783 16)⟩,⟨(R u18 Z1081 18),Z2369,Z3960,(R u18 Z1081 18)⟩,⟨Z1341,(R (R Z2880 u55 55) u64 64),Z4076,Z1341⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
