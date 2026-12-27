import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2573322 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 16443220149) (lf 129758144315562) (lf 17314168838)) (node (lf 14429659287) (lf 4228309039) (lf 3277089) (lf 14429659287)) (node (lf 87421510402190) (lf 113813078204559) (lf 3539307) (lf 87421510402190)) (node (lf 128655344107691) (lf 12765570287955625001034) (lf 119858981978166) (lf 128655344107691))) (node (node (lf 112161730035853) (lf 1515577) (lf 1666395641519816754) (lf 112161730035853)) (node (lf 7969822190145161576596) (lf 14228750536) (lf 3162419) (lf 7969822190145161576596)) (node (lf 1417385) (lf 133605361361107) (lf 3375485) (lf 1417385)) (node (lf 25841409253391) (lf 121510733455517) (lf 1753174) (lf 25841409253391))) (node (node (lf 95668115996815) (lf 33539064487979) (lf 16443654356) (lf 95668115996815)) (node (lf 12550660251) (lf 729161) (lf 3178821) (lf 12550660251)) (node (lf 126455515512999) (lf 52232775721043) (lf 133050571571216) (lf 126455515512999)) (node (lf 3288702993) (lf 194621209395299) (lf 3288702993) (lf 3288702993))) (node (node (lf 1728667) (lf 33539064504349) (lf 3227907) (lf 1728667)) (node (lf 1302559) (lf 129207314784459) (lf 3244381) (lf 1302559)) (node (lf 15637749897) (lf 1777753) (lf 126454307012636) (lf 15637749897)) (node (lf 133602945179827) (lf 1908841) (lf 133602945179827) (lf 133602945179827)))) (node (node (node (lf 92919001391241) (lf 30239992635415) (lf 893035) (lf 92919001391241)) (node (lf 12282224791) (lf 1548473) (lf 3309861) (lf 12282224791)) (node (lf 18144022437905) (lf 113813011087502) (lf 3457393) (lf 18144022437905)) (node (lf 4094042157) (lf 121510733439179) (lf 113262180548666) (lf 4094042157))) (node (node (lf 25839664226311) (lf 3825655849) (lf 134156727894226) (lf 25839664226311)) (node (lf 32437673631771) (lf 56630687948871) (lf 3408183) (lf 32437673631771)) (node (lf 1368103) (lf 16309215443) (lf 3383707) (lf 1368103)) (node (lf 11142112669538808283150) (lf 121510666272924) (lf 1785946) (lf 11142112669538808283150))) (node (node (lf 2214731791) (lf 11584834534455804051498) (lf 206715971502136) (lf 2214731791)) (node (lf 1286173) (lf 13490512009) (lf 3162439) (lf 1286173)) (node (lf 3825541159) (lf 48934106488855) (lf 102264782405656) (lf 3825541159)) (node (lf 11879702673) (lf 16242262243) (lf 11879702673) (lf 11879702673))) (node (node (lf 117108525703317) (lf 4094124061) (lf 3350935) (lf 117108525703317)) (node (lf 17044242358287) (lf 128657491853515) (lf 3309923) (lf 17044242358287)) (node (lf 58827831877675) (lf 48934106505241) (lf 102265185058846) (lf 58827831877675)) (node (lf 12550856883) (lf 860201) (lf 12550856883) (lf 12550856883)))) (node (node (node (lf 1812062219) (lf 11437260579116744491030) (lf 892973) (lf 1812062219)) (node (lf 1253401) (lf 12416589985) (lf 3309867) (lf 1253401)) (node (lf 88521357598865) (lf 630801) (lf 3424627) (lf 88521357598865)) (node (lf 11611234445) (lf 120410617757850) (lf 126456320278586) (lf 11611234445))) (node (node (lf 43432789794827) (lf 11511025036863824265240) (lf 133605831098546) (lf 43432789794827)) (node (lf 32437673615371) (lf 118211393167559) (lf 3211577) (lf 32437673615371)) (node (lf 56628540203047) (lf 6241853525) (lf 3506559) (lf 56628540203047)) (node (lf 96768768688294) (lf 6376087583) (lf 1917034) (lf 96768768688294))) (node (node (lf 1237141) (lf 103916399648939) (lf 208914994790460) (lf 1237141)) (node (lf 51131384569883) (lf 1663051) (lf 3440975) (lf 51131384569883)) (node (lf 12416524455) (lf 12617996333166656798742) (lf 126454038577176) (lf 12416524455)) (node (lf 32439284441139) (lf 1612345848116068390) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 30238650343447) (lf 12685107357) (lf 3514795) (lf 30238650343447)) (node (lf 86441664369572614550765582) (lf 761933) (lf 3424615) (lf 86441664369572614550765582)) (node (lf 10994736874783114616842) (lf 119311441764505) (lf 1294366) (lf 10994736874783114616842)) (node (lf 1482805) (lf 59930564976683) (lf 1482805) (lf 1482805)))) (node (node (node (lf 5033517067) (lf 101167352135846) (lf 202317388120112) (lf 5033517067)) (node (lf 119309428072601) (lf 178126521466952) (lf 3440943) (lf 119309428072601)) (node (lf 10805813401) (lf 63228026216531) (lf 3424633) (lf 10805813401)) (node (lf 15906349229) (lf 6241869853) (lf 1687630) (lf 15906349229))) (node (node (lf 96217938927759) (lf 12416622745) (lf 7852679253) (lf 96217938927759)) (node (lf 102815008792731) (lf 117661570236615) (lf 3506491) (lf 102815008792731)) (node (lf 127005338443943) (lf 14832836821) (lf 119856431841296) (lf 127005338443943)) (node (lf 1450033) (lf 1859683) (lf 133056611369066) (lf 1450033))) (node (node (lf 1269911) (lf 103366643826842) (lf 25636356158) (lf 1269911)) (node (lf 8117288054694580748428) (lf 12175328513094859710474) (lf 3490135) (lf 8117288054694580748428)) (node (lf 11879653513) (lf 972895731106496662) (lf 102265050841116) (lf 11879653513)) (node (lf 1378164161762459699) (lf 127558852821158) (lf 1378164161762459699) (lf 1378164161762459699))) (node (node (lf 47830836371463) (lf 851282596235411612) (lf 3408159) (lf 47830836371463)) (node (lf 88521357582479) (lf 15906611405) (lf 3359083) (lf 88521357582479)) (node (lf 129205167038635) (lf 1794139) (lf 100067235512366) (lf 129205167038635)) (node (lf 12416622771) (lf 1630361895557480490) (lf 12416622771) (lf 12416622771))))) (node (node (node (node (lf 1543626759) (lf 9002857885867424759956) (lf 1062978719843958954) (lf 1543626759)) (node (lf 100615985504407) (lf 4228309023) (lf 3178789) (lf 100615985504407)) (node (lf 1318945) (lf 13893189830) (lf 3285391) (lf 1318945)) (node (lf 1417261) (lf 12765570287955625000986) (lf 1490998) (lf 1417261))) (node (node (lf 1171471) (lf 31339772813337) (lf 1666395641519685682) (lf 1171471)) (node (lf 7969822190145161576584) (lf 1630279) (lf 3277107) (lf 7969822190145161576584)) (node (lf 1482921) (lf 14698586323) (lf 3391869) (lf 1482921)) (node (lf 11142112670088899674150) (lf 121510733389981) (lf 126458199326806) (lf 11142112670088899674150))) (node (node (lf 113260302041231) (lf 33539064487963) (lf 16443408564) (lf 113260302041231)) (node (lf 14698143899) (lf 860233) (lf 3227973) (lf 14698143899)) (node (lf 126456052383911) (lf 48934106587207) (lf 85772107743256) (lf 126456052383911)) (node (lf 11879702701) (lf 133606435250403) (lf 11879702701) (lf 11879702701))) (node (node (lf 1728691) (lf 4094124085) (lf 3260675) (lf 1728691)) (node (lf 18144022454295) (lf 129207314800843) (lf 3318163) (lf 18144022454295)) (node (lf 8560118009301034123400) (lf 5973401685) (lf 133051376877596) (lf 8560118009301034123400)) (node (lf 12550840499) (lf 860263) (lf 12550840499) (lf 12550840499)))) (node (node (node (lf 110511187435657) (lf 11437260579666835947558) (lf 7315742765) (lf 110511187435657)) (node (lf 14429708439) (lf 12685025441) (lf 3326245) (lf 14429708439)) (node (lf 1297054836503805968) (lf 647245) (lf 3482023) (lf 1297054836503805968)) (node (lf 90673421238059478307651596) (lf 120960977617098) (lf 117660227125306) (lf 90673421238059478307651596))) (node (node (lf 25840603766799) (lf 3825655833) (lf 134156727894194) (lf 25840603766799)) (node (lf 50029859676187) (lf 47834057990151) (lf 3424567) (lf 50029859676187)) (node (lf 30239724216359) (lf 16309248211) (lf 3408255) (lf 30239724216359)) (node (lf 97318524510375) (lf 121510263619740) (lf 126458467762266) (lf 97318524510375))) (node (node (lf 97316511015049) (lf 11584834534455804051482) (lf 206715971371064) (lf 97316511015049)) (node (lf 33537319477275) (lf 15638143177) (lf 3342663) (lf 33537319477275)) (node (lf 3825606697) (lf 52232641470487) (lf 113259898847256) (lf 3825606697)) (node (lf 11879686289) (lf 1892455) (lf 11879686289) (lf 11879686289))) (node (node (lf 117110136316053) (lf 4094074909) (lf 3416479) (lf 117110136316053)) (node (lf 86440483642843358226989070) (lf 128657491869899) (lf 3342691) (lf 86440483642843358226989070)) (node (lf 32438747488267) (lf 5973401625) (lf 113260301500446) (lf 32438747488267)) (node (lf 133603213631667) (lf 15638249672) (lf 133603213631667) (lf 133603213631667)))) (node (node (node (lf 2885804043) (lf 101717107957927) (lf 130307900154029) (lf 2885804043)) (node (lf 48930482233367) (lf 1515697) (lf 3375405) (lf 48930482233367)) (node (lf 10805829785) (lf 1728595) (lf 3252619) (lf 10805829785)) (node (lf 15906218155) (lf 1810525) (lf 128655343566906) (lf 15906218155))) (node (node (lf 25840603750407) (lf 12416639157) (lf 2007157) (lf 25840603750407)) (node (lf 50029859659787) (lf 127007486189767) (lf 3359035) (lf 50029859659787)) (node (lf 56628540137479) (lf 14564368595) (lf 3539327) (lf 56628540137479)) (node (lf 96768768688270) (lf 6376054863) (lf 1982578) (lf 96768768688270))) (node (node (lf 1269909) (lf 103916399583387) (lf 208914994659388) (lf 1269909)) (node (lf 51131384602653) (lf 50033081294923) (lf 3490127) (lf 51131384602653)) (node (lf 11342766217) (lf 12617996332616565440534) (lf 128653061865496) (lf 11342766217)) (node (lf 63225878454323) (lf 1612345298024710182) (lf 63225878454323) (lf 63225878454323))) (node (node (lf 47830836387863) (lf 103916399665309) (lf 3547567) (lf 47830836387863)) (node (lf 86441664369572064459407374) (lf 14832738507) (lf 3457383) (lf 86441664369572064459407374)) (node (lf 10994736881380184383498) (lf 119311441666201) (lf 126454441230366) (lf 10994736881380184383498)) (node (lf 3825639475) (lf 1630362445917470794) (lf 3825639475) (lf 3825639475)))) (node (node (node (lf 95118293082253) (lf 101167352135830) (lf 1990771) (lf 95118293082253)) (node (lf 119309428007049) (lf 1679561) (lf 3457327) (lf 119309428007049)) (node (lf 10805813393) (lf 1522279352254496851) (lf 3449251) (lf 10805813393)) (node (lf 1433647) (lf 6241820701) (lf 126457662455886) (lf 1433647))) (node (node (lf 113810124972175) (lf 12416524441) (lf 958549) (lf 113810124972175)) (node (lf 12550643867) (lf 126457663258823) (lf 3522875) (lf 12550643867)) (node (lf 127005875314855) (lf 16443449557) (lf 1179664) (lf 127005875314855)) (node (lf 3288719405) (lf 63229100089443) (lf 3288719405) (lf 3288719405))) (node (node (lf 1466519) (lf 103366643761306) (lf 3162371) (lf 1466519)) (node (lf 8117414157133615939732) (lf 12175328519691929477130) (lf 3359067) (lf 8117414157133615939732)) (node (lf 15637815465) (lf 118761685926038) (lf 113260167282716) (lf 15637815465)) (node (lf 1378164162030895155) (lf 1044962122311188646) (lf 1378164162030895155) (lf 1378164162030895155))) (node (node (lf 47832447049751) (lf 4228341815) (lf 3473695) (lf 47832447049751)) (node (lf 87971601793174) (lf 14832738445) (lf 3391851) (lf 87971601793174)) (node (lf 129205167055019) (lf 51133398278219) (lf 1425454) (lf 129205167055019)) (node (lf 12685058227) (lf 129207851638955) (lf 12685058227) (lf 12685058227))))) (node (node (node (node (lf 2617368583) (lf 1499191) (lf 129207784521898) (lf 2617368583)) (node (lf 118208171548823) (lf 4228243487) (lf 3195173) (lf 118208171548823)) (node (lf 18144022470681) (lf 13893189774) (lf 3375473) (lf 18144022470681)) (node (lf 3288703019) (lf 12765570287955624935450) (lf 126456051843126) (lf 3288703019))) (node (node (lf 25839664226315) (lf 3825655861) (lf 1666395090623021106) (lf 25839664226315)) (node (lf 7969822190145161560200) (lf 47834058006599) (lf 3309875) (lf 7969822190145161560200)) (node (lf 1482925) (lf 133605361377491) (lf 3416479) (lf 1482925)) (node (lf 11142112670088899674126) (lf 121510666338508) (lf 128657222615126) (lf 11142112670088899674126))) (node (node (lf 113261375783055) (lf 33539064422427) (lf 7047159865) (lf 113261375783055)) (node (lf 120409073901723) (lf 14564270279) (lf 3293509) (lf 120409073901723)) (node (lf 126456052433063) (lf 48934106587159) (lf 86871619387416) (lf 126456052433063)) (node (lf 97318524526737) (lf 15705358563) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 10537345173) (lf 33539064438813) (lf 3293443) (lf 10537345173)) (node (lf 18144022454287) (lf 119860593524939) (lf 3514795) (lf 18144022454287)) (node (lf 1400875) (lf 48934106603545) (lf 95668115193886) (lf 1400875)) (node (lf 133603213615283) (lf 7047274537) (lf 133603213615283) (lf 133603213615283)))) (node (node (node (lf 109962438246537) (lf 11437260579666835947542) (lf 7315742765) (lf 109962438246537)) (node (lf 14429905047) (lf 1548465) (lf 3211559) (lf 14429905047)) (node (lf 88521357631641) (lf 647241) (lf 3359091) (lf 88521357631641)) (node (lf 11879686315) (lf 120960977617050) (lf 119859250413626) (lf 11879686315))) (node (node (lf 43432789811215) (lf 3825639449) (lf 134156727763122) (lf 43432789811215)) (node (lf 32437539397643) (lf 56630687883271) (lf 3473719) (lf 32437539397643)) (node (lf 56628540153895) (lf 5973385299) (lf 3441023) (lf 56628540153895)) (node (lf 97318524510351) (lf 6376087639) (lf 128657491050586) (lf 97318524510351))) (node (node (lf 97316510998665) (lf 11584834534455803985946) (lf 206715166064696) (lf 97316510998665)) (node (lf 51129505521691) (lf 14564270217) (lf 3162443) (lf 51129505521691)) (node (lf 7046897705) (lf 12617996333166656897094) (lf 119856968712216) (lf 7046897705)) (node (lf 11879653521) (lf 1612345848116297798) (lf 11879653521) (lf 11879653521))) (node (node (lf 1237015) (lf 12685107381) (lf 3449251) (lf 1237015)) (node (lf 86441664369572614550798358) (lf 630859) (lf 3359079) (lf 86441664369572614550798358)) (node (lf 58827831894059) (lf 5973385241) (lf 117658348077086) (lf 58827831894059)) (node (lf 16308953267) (lf 15638003880) (lf 16308953267) (lf 16308953267)))) (node (node (node (lf 2885902347) (lf 101717107859607) (lf 15906472108) (lf 2885902347)) (node (lf 84628054252200188107210772) (lf 1515681) (lf 3359023) (lf 84628054252200188107210772)) (node (lf 10805829777) (lf 50033618231379) (lf 3375481) (lf 10805829777)) (node (lf 12685025453) (lf 6241869909) (lf 133053390143546) (lf 12685025453))) (node (node (lf 43432789794823) (lf 12416639145) (lf 958579) (lf 43432789794823)) (node (lf 50031738740763) (lf 127008023060679) (lf 3391803) (lf 50031738740763)) (node (lf 10847144907794660253702) (lf 14832804051) (lf 86871082516496) (lf 10847144907794660253702)) (node (lf 96768768655502) (lf 6376054815) (lf 128658296356966) (lf 96768768655502))) (node (node (lf 1466517) (lf 102816351084699) (lf 208914457788476) (lf 1466517)) (node (lf 121508719730829) (lf 58829979639883) (lf 3342675) (lf 121508719730829)) (node (lf 15637749927) (lf 119311441748167) (lf 133051108442136) (lf 15637749927)) (node (lf 63225878470707) (lf 127008828350631) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 47832447000599) (lf 12685058205) (lf 3383707) (lf 47832447000599)) (node (lf 88521357615255) (lf 15906480331) (lf 3506535) (lf 88521357615255)) (node (lf 102816082665643) (lf 119311374647496) (lf 128653464518686) (lf 102816082665643)) (node (lf 4094107701) (lf 1630362445917470762) (lf 4094107701) (lf 4094107701)))) (node (node (node (lf 112711552966797) (lf 101167352037526) (lf 64329148424243) (lf 112711552966797)) (node (lf 6789122479188201341064) (lf 1745097) (lf 3506479) (lf 6789122479188201341064)) (node (lf 10805780625) (lf 133605092925651) (lf 3187075) (lf 10805780625)) (node (lf 26941189349415) (lf 6241755165) (lf 128656685744206) (lf 26941189349415))) (node (node (lf 113811198713999) (lf 833265998702641304) (lf 958517) (lf 113811198713999)) (node (lf 14698127515) (lf 126458200129735) (lf 3350935) (lf 14698127515)) (node (lf 127005875364007) (lf 16443482325) (lf 126453501706256) (lf 127005875364007)) (node (lf 3288719401) (lf 194620672491619) (lf 3288719401) (lf 3288719401))) (node (node (lf 1728663) (lf 102816283967642) (lf 3187075) (lf 1728663)) (node (lf 8117414157133615939724) (lf 120410416455883) (lf 3391835) (lf 8117414157133615939724)) (node (lf 12416524425) (lf 118761685827734) (lf 119857237147676) (lf 12416524425)) (node (lf 102816619602099) (lf 127558852591782) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 10671562903) (lf 4228341807) (lf 3490079) (lf 10671562903)) (node (lf 87971601793166) (lf 1695823) (lf 3441003) (lf 87971601793166)) (node (lf 102266259734699) (lf 51133398278171) (lf 102266795671606) (lf 102266259734699)) (node (lf 16443154611) (lf 129758144512202) (lf 16443154611) (lf 16443154611))))) (node (node (node (node (lf 4764852231) (lf 31339772796951) (lf 1941613) (lf 4764852231)) (node (lf 118209782161559) (lf 12685090977) (lf 3260709) (lf 118209782161559)) (node (lf 18144022470673) (lf 13893157006) (lf 3441009) (lf 18144022470673)) (node (lf 4094009387) (lf 12765570287405265141786) (lf 128655075131446) (lf 4094009387))) (node (node (lf 17043571204103) (lf 31339772715033) (lf 133605898215603) (lf 17043571204103)) (node (lf 1269787) (lf 56630687899719) (lf 3359031) (lf 1269787)) (node (lf 12081004712) (lf 14698602707) (lf 3359103) (lf 12081004712)) (node (lf 11142112670088899641358) (lf 121510666338460) (lf 133055269191766) (lf 11142112670088899641358))) (node (node (lf 1140973581) (lf 32439015923739) (lf 206715971502168) (lf 1140973581)) (node (lf 14698373275) (lf 15638012103) (lf 3342661) (lf 14698373275)) (node (lf 1384489) (lf 52232775720983) (lf 100065759117336) (lf 1384489)) (node (lf 11879702697) (lf 16242229475) (lf 11879702697) (lf 11879702697))) (node (node (lf 99516339658901) (lf 4094124077) (lf 3326211) (lf 99516339658901)) (node (lf 18144022421519) (lf 128656686547147) (lf 3162467) (lf 18144022421519)) (node (lf 32438747504683) (lf 5973401673) (lf 100066161770526) (lf 32438747504683)) (node (lf 16308936883) (lf 860233) (lf 16308936883) (lf 16308936883)))) (node (node (node (lf 109962438312073) (lf 11437260579666835849238) (lf 893005) (lf 109962438312073)) (node (lf 118209782210711) (lf 1548449) (lf 3244331) (lf 118209782210711)) (node (lf 10805829789) (lf 647185) (lf 3391859) (lf 10805829789)) (node (lf 12684992683) (lf 120960977551514) (lf 1523770) (lf 12684992683))) (node (node (lf 25840603750411) (lf 3825541145) (lf 1099011914909499570) (lf 25840603750411)) (node (lf 50031738724379) (lf 12027736546106405347334) (lf 3522871) (lf 50031738724379)) (node (lf 30239724199943) (lf 6241820755) (lf 3473791) (lf 30239724199943)) (node (lf 96218744414351) (lf 6376087631) (lf 1884262) (lf 96218744414351))) (node (node (lf 792721505079361672) (lf 11584834533905444192282) (lf 208914994790492) (lf 792721505079361672)) (node (lf 51129237069845) (lf 15638012041) (lf 3244363) (lf 51129237069845)) (node (lf 11879653543) (lf 12617996333166656897046) (lf 1245208) (lf 11879653543)) (node (lf 1466419) (lf 1612345848116297766) (lf 1466419) (lf 1466419))) (node (node (lf 17044108140551) (lf 12685107373) (lf 3482023) (lf 17044108140551)) (node (lf 86441664369572614550798350) (lf 6241755211) (lf 3408231) (lf 86441664369572614550798350)) (node (lf 58827026554891) (lf 5973286937) (lf 119857371365406) (lf 58827026554891)) (node (lf 16308986035) (lf 1925227) (lf 16308986035) (lf 16308986035)))) (node (node (node (lf 5033385995) (lf 100617327796375) (lf 860209) (lf 5033385995)) (node (lf 119307817394313) (lf 103366442483872) (lf 3408175) (lf 119307817394313)) (node (lf 88521223381137) (lf 63227757764691) (lf 3408249) (lf 88521223381137)) (node (lf 15906250925) (lf 6241869901) (lf 119860592590926) (lf 15906250925))) (node (node (lf 43433863667727) (lf 12416639129) (lf 7852679221) (lf 43433863667727)) (node (lf 10671595675) (lf 127008023109831) (lf 3473723) (lf 10671595675)) (node (lf 100617059377319) (lf 16443416787) (lf 102264245534736) (lf 100617059377319)) (node (lf 96218677297294) (lf 6375989279) (lf 133056342933606) (lf 96218677297294))) (node (node (lf 1728661) (lf 103366643826858) (lf 778303) (lf 1728661)) (node (lf 6936696433977169445004) (lf 50033081278475) (lf 3424599) (lf 6936696433977169445004)) (node (lf 12416589993) (lf 118761685926086) (lf 86871887822876) (lf 12416589993)) (node (lf 1378133375436881971) (lf 127558852821190) (lf 1378133375436881971) (lf 1378133375436881971))) (node (node (lf 30238650327047) (lf 12684992669) (lf 3522841) (lf 30238650327047)) (node (lf 88521357615247) (lf 13758980237) (lf 3539303) (lf 88521357615247)) (node (lf 129204361732267) (lf 119311240331416) (lf 133051511095326) (lf 129204361732267)) (node (lf 7852204085) (lf 1630362445917274154) (lf 7852204085) (lf 7852204085)))) (node (node (node (lf 112161729937549) (lf 100617260679318) (lf 1666395641519816786) (lf 112161729937549)) (node (lf 7969714099905612644488) (lf 1745101) (lf 3522863) (lf 7969714099905612644488)) (node (lf 160532187676712) (lf 14430150867) (lf 3219847) (lf 160532187676712)) (node (lf 26941189349391) (lf 12839352759550854397980) (lf 133054732320846) (lf 26941189349391))) (node (node (lf 113811198828687) (lf 1531963) (lf 134706483601589) (lf 113811198828687)) (node (lf 120409073885339) (lf 5973286983) (lf 3547567) (lf 120409073885339)) (node (lf 100067236446375) (lf 14832803989) (lf 128652524994576) (lf 100067236446375)) (node (lf 3288719377) (lf 194621209362531) (lf 3288719377) (lf 3288719377))) (node (node (lf 1466523) (lf 1548349) (lf 3195139) (lf 1466523)) (node (lf 8117414157133615890572) (lf 129206509478091) (lf 3490139) (lf 8117414157133615890572)) (node (lf 15637881001) (lf 118211594469526) (lf 1277980) (lf 15637881001)) (node (lf 12282405043) (lf 127008761233574) (lf 12282405043) (lf 12282405043))) (node (node (lf 12282175639) (lf 4228341791) (lf 3522847) (lf 12282175639)) (node (lf 87971601760398) (lf 12322848423038629232654) (lf 3457387) (lf 87971601760398)) (node (lf 128654538801323) (lf 51133398212635) (lf 113261912113206) (lf 128654538801323)) (node (lf 16443187381) (lf 129758144512170) (lf 16443187381) (lf 16443187381))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16ee29d81bf0af5 0x1262276c52909d9 0x16ba2dec4f10a36 0x16412c45bf87c6) (w 0x170e28d85188b83 0x141e28c851b0a0d 0xf5a28cc0b50b1d 0xdcc15045c58786)) (q (w 0x125629484948b8f 0x16422e4c3e3088d 0x11622e5c5ab016a 0x173e23885cd8a62) (w 0x174e07885d188fa 0x149e23a852708b1 0x14a428a45d58a2a 0x176601183048baf))) (q (q (w 0xf342edc4ed0a29 0x12ca2eec3e30b92 0x138c24444b38a52 0x177e14c811f098a) (w 0x13ca2f0c5d50895 0x17961e985e388de 0x129a2f3c5d50b91 0xb8c1c544a78bae)) (q (w 0x17562ea84488baf 0xfb22f4c2b70605 0xc941c545eb82aa 0x1fc0f6821a8bdb) (w 0x17c616f83048bdf 0x6da23fc47308fd 0x4c40d145f382f6 0x17de0f5821a8beb)))) (q (q (q (w 0x11ea2fcc1eb04ad 0xc1a23dc49b0a16 0x16407e45fb8546 0x1b410d45fd81fe) (w 0x1806061838c8bff 0x180e2d083ad0b51 0x15c2302c0b501dd 0x692303c5a90762)) (q (w 0x1474250460982da 0x47c0ec84830943 0x182e047810083b3 0xc741ad833b0851) (w 0x183e0ff84428c1b 0x10f621e826308a1 0x18460de83e90831 0x130a309c29501fd))) (q (q (w 0xe7c14c84e10a26 0x130e01f80fc873f 0x12aa269c4e509a5 0x9ec2b4446d88da) (w 0x136e29484da8957 0x11e4270c5250969 0x136e26d852088f3 0x171a296c52d08b1)) (q (w 0x11bc24d45c786e2 0x185e1d985a08c2b 0x15ea24ac4950a41 0x186e2cc8619807e) (w 0x135a30ec4a7041d 0x142c29744d78a36 0x126e22c849b0c3f 0x11cc24f4621834e))))) (q (q (q (q (w 0x188e2928522893f 0xa62238c47108f9 0x11a4245447d8982 0x1f407d4469823e) (w 0x15c2312c0c10917 0xfc0804627876a 0x18ae27084a88c53 0x3ea316c3c307fd)) (q (w 0x149426e462f8186 0x18c61e1843089bb 0xc1a319c2b7060d 0xf8c1e846358562) (w 0x189e31385a08c6f 0x18e62bb83bb0ae9 0x16cc31dc3bb0b61 0x157c05585a88c7b))) (q (q (w 0xdc418f835a8c7f 0x14c62728530863f 0x190613681dd04ad 0x1fc321c1e90435) (w 0x142623785088c8b 0x191e2af83990b51 0x145427cc52909f1 0x9a40b6824c8a53)) (q (w 0x484092823c8c93 0xb441898390847b 0x144628d85108c97 0x16ae2c081310b55) (w 0x145a326c5150899 0xebc2d445178c46 0x147422d464f8b32 0x47c00084830ca3)))) (q (q (q (w 0x1956292850e8ca7 0x12a422583470419 0x143c23a846b0a2a 0x112a1a3c4570a1a) (w 0xd2c1a0820d094e 0xd0622b83470846 0x153a1a3c12907a5 0xb34006434b8456)) (q (w 0x117422d800088d7 0x1176219845088b7 0x113223ac4350845 0x602253c20f094e) (w 0x149424b450d831a 0x151232bc4b50a1f 0x75412746598456 0x4c40d4465b88ae))) (q (q (w 0x11ce23984ba8cbb 0x92c259c4b30a41 0x11be23784ac8977 0x9a425dc4bb08a5) (w 0x75405b86470abe 0x181c22b80c10b1e 0x44c2a7465f814e 0xb8c18246618456)) (q (w 0xd02332c5990cc7 0xb8c2cc4341886a 0x1132333c6170c06 0xedc2b8466987c6) (w 0x181c171866b8b32 0x4a40b281b68cdb 0x19c60bd81b28cdf 0x1662339c0c30721)))))) (q (q (q (q (q (w 0xc9c1c846758c2e 0x115c32e4677818e 0x19e602e80fa8cbb 0x2041ac467b8722) (w 0x31c1c643598b8e 0x13fe28584fe8cfb 0x196c1fc84b7896e 0x142e2d9858f02da)) (q (w 0x6560c781950365 0x13ca33fc14f0365 0xf4c105846f88de 0x12dc126468188ae) (w 0x149427d44b787ee 0x1a1623982488d07 0x13ea1edc15307b5 0x3042c744fb8a1e))) (q (q (w 0x133628e84cc8a1f 0x1152343c2e30721 0xc941c846898812 0x13c628d84f08d17) (w 0x146e0a081510435 0xa822dec5bd07a1 0xfc182468d8672 0x1a46162835a8d1f)) (q (w 0x402349c2f30c01 0x176c1e746958186 0xdac22546978cd2 0x18ae315820c8d33) (w 0x11be1e8846f041d 0x115234dc4ff07ed 0x5b420481a5092a 0x146c10f449588ae)))) (q (q (q (w 0x18aa34ec05f0a37 0x18ae22b865b03aa 0xa6400086510981 0x19460e886528983) (w 0x87a34fc2010885 0x9bc12d46a183d6 0xe9c14f83a88d47 0xea6192835a874f)) (q (w 0xe34352c33d0851 0xb8c18143218642 0x1a46348835e8d4f 0x1aa61c882f30719) (w 0x1aae1da807301d9 0x86a356c1eb0861 0x10d42f041df83be 0x1ac626e852a8d5f))) (q (q (w 0x1ace16982d70981 0x2a435584790499 0xe441fd825c8d57 0x10241f946b5818a) (w 0x574164800e8d6f 0x2d413f80ec8d73 0xc5618a84c08d77 0x1af613f80a901d9)) (q (w 0xd7a35fc00f009d 0x19fc0db46c1856e 0x116429884d88cff 0x1aea361c3510a63) (w 0x14ac22c46bb8ba2 0x148c292852a8d8b 0x14ae227852388b2 0x1142263c4c70531))))) (q (q (q (q (w 0xa0c2bc46c78a42 0x1b26046835a8af3 0x13ca2e7c5cf09bd 0x1162279c4590c3e) (w 0x16c1ad452f8a5e 0x136627284d88c3f 0x1b0e03d82830d85 0x116412784730a65)) (q (w 0x12be25f84ae849f 0x1b2e22c820d0a66 0x92a366c0750456 0x12bc10846cf84d2) (w 0x1b4e15d83568da3 0x10a421881fd0885 0x1b560a0821883fb 0x3b236bc3c303f9))) (q (q (w 0xf8c1e646d980f6 0x1b7611a82188db7 0x17ae1eb85eb07bd 0x12d625a85250d89) (w 0x2d41c24525849a 0xa6626282988dbf 0x137a262c2e10715 0x1ec10644df89ca)) (q (w 0x1b8602d80fa89cb 0x92a371c2e507f9 0x187c21644b5896a 0x15962bc85648dcb) (w 0x15e622c86b10705 0xd5a358c27104b1 0x4a41e746e7856e 0x1bae01680ee8dd3)))) (q (q (q (w 0x189a19ec33d0d3d 0x20418f46ed8c36 0x1b6614186d8863f 0x2355c27f0d55) (w 0x119c000446588ca 0x117e22f800088cf 0x2230c4610001 0x120c08f400188c6)) (q (w 0x120e242811e88c7 0x47a242c487023d 0x124c0c5411f8912 0x116629984588317) (w 0x139a23bc4bf08ed 0x147426444878a3a 0x117e28f845e8913 0x1182241c51f0905))) (q (q (w 0x140c00044618a26 0x121628184848003 0xa62232c4e308c9 0x12f4233429989c6) (w 0x124e30b86ec88cf 0x192225ec3b50db1 0x41435544bf84fa 0x138e1da86c28993)) (q (w 0x177a273c0af0d9d 0x63c0bf42c18582 0x184281c25d04b2 0x129623284a48a27) (w 0x1a9228ec0ab0979 0xcdc2184335866a 0xb4418243378856 0xaac15284c08a3f))))))) (q (q (q (q (q (q (w 0x974137817e854b 0x14ce23384d48557 0x93230bc3130859 0x22410d46498966) (w 0xc4c1c646a583da 0xd7a355c34f014e 0x11c407646c38652 0x188c27746cf8b9a)) (q (w 0x114c26d838289df 0xe0a26dc269015e 0x107622984e7083a 0x101436cc1930829) (w 0x17fa377c3fd0ddb 0x14a435b45ff839e 0x14a621a83bb0b92 0x177a26dc39909b5))) (q (q (w 0xaba378c411081e 0x1bba265c4670996 0xc4c1ad46ef85c6 0xe64057841c8de7) (w 0x2ac1cc8382883b 0x1bde042835a8deb 0xe0a37cc409089d 0xff237dc0a70626)) (q (w 0xa8c1ae46fd8786 0x12ee0ea84ba8dff 0x10aa37cc4350df1 0xb1c1ec47018866) (w 0xbcc371470387be 0xe3a371c3c30dfa 0x17c10d470580c2 0x1c2603c86b28e0f)))) (q (q (q (w 0x144a385c2a90699 0x5e412d451380c6 0x1b4379470d84de 0x1c3e0f582188de7) (w 0xa82380c3b90e01 0x1b621d1c3a30742 0x1b661fe840505f2 0xff4202841302f9)) (q (w 0x1c46382838a8827 0x96a389c0bd0719 0x107a38ac25700be 0x28a20fc52d0a22) (w 0xc6438547178012 0x5e412b45318a62 0xbd41c5470b83d6 0x7ac36a471985f2))) (q (q (w 0x1c7616f83028e37 0x1c4220ec2690839 0xccc2eb471f8db2 0x1c8e16e85e88e43) (w 0xb620c9c19302f9 0x35a16cc47d099a 0xb8c38f44cd8036 0xadc02e835c8e3f)) (q (w 0xce439047258dce 0x1c9e15983028e43 0x1c1617187050bad 0x114a394c08d0d81) (w 0xb2c2f5472b886a 0xf9409683ce8bd7 0x1cb603d80f087cb 0xc1a0ecc1f303b1))))) (q (q (q (q (w 0xbcc346472f8046 0x1cc61f083dc85e7 0xd6a364c3290d91 0xa7c1ba47338652) (w 0xb4418443758536 0x1cd60f7825c8613 0x1c4a0ebc4a303ad 0x17437344a38656)) (q (w 0x18402c86c08e6f 0x17ae2f583d68e73 0xd3239dc319069d 0x7bc12c473d8632) (w 0x1d0604480fa8e7f 0xf3a3a1c1cf0431 0xec07f47458772 0x7e17b801e8e8f))) (q (q (w 0x6d217bc17b04b9 0xfa437847498392 0x2c4233474b87ce 0x96c0fd825c8e9b) (w 0x1d4605f825a8e9f 0x1d4e19d83330851 0x1d4a38ec71d0541 0x50c0db47558786)) (q (w 0x14340db467f8cfe 0xfc183450d836a 0x1d660f282568eaf 0x10141ff82f505c9) (w 0x1d6e13a812685cb 0x176c1e8475d84ee 0x14c06f45db889a 0xb3c35f40dd81ba)))) (q (q (q (w 0x1bb23afc04f02c2 0x6c2376c6fd0786 0xacc15046fd8272 0xee421985dc8ec3) (w 0x12ea2eec431085a 0x9a42ee85b3086a 0x171c16e87110726 0x16bc02f80a708ae)) (q (w 0x19ac1af82a30e72 0xc9c02c835b06c2 0x163c05e855f0c4e 0x3aa25dc607018e) (w 0x92c25c84710bb2 0x1922075c66b08ae 0x10cc200845302ca 0x10c42168401878a))) (q (q (w 0x9a407581d50b66 0xb7438c87110726 0x1ce402f80a708ae 0x15c4313866b064e) (w 0x31c2c780bd0abe 0x4a40db40eb8c0e 0x75434081650af6 0x16cc31e862b0a16)) (q (w 0x10b411582d10602 0x1c8419d87110b62 0x41407582a10672 0x163c25d854f00e2) (w 0x31c05385710abe 0x16bc1ad80bd00be 0xd7c15882a30e72 0x19ac303832700b2)))))) (q (q (q (q (q (w 0x1a22075c5830c4e 0x12e613484bf0966 0xa8425dc3390719 0x176609481a6897f) (w 0xf3a2eec08d0c4d 0x13b41a3462b89e2 0x17621a3c521043e 0xc0c33545d9893e)) (q (w 0xf8409484a68c93 0x10b2340c3d707be 0x8ac34083c900b6 0x115c1b8833b0a9e) (w 0x160c1b0806d0d4e 0x181c15b86e70bba 0x1a0633586270d82 0x8ac22581290c39))) (q (q (w 0x10cc15082cb07ba 0x115c345842d05ba 0x17742c1836100da 0x2042a7805b0e72) (w 0x181c15b86e70d02 0x187633586270d82 0xf5c16587230541 0x1a9c340861d0792)) (q (w 0x19ac31382b70dce 0x1454334461d8c0e 0x16bc29485b28cd3 0xd8435385b10c3a) (w 0x181c335864905a2 0x10c21abc62706ae 0xd7c1e2835700b6 0x181c33586270d4e)))) (q (q (q (w 0x9a420043578c3a 0x17c2c78431085a 0xe4c1d1855f018e 0x1aa438c838b014e) (w 0xac430e845705ba 0x181c313866b06ae 0x14a602c835a8803 0x181c33687210d16)) (q (w 0xd5c15884010542 0xcda324c6270cd6 0xf1430fc7530c3e 0x187420082a10c92) (w 0x189c33583570562 0x17c25d835a8803 0x19fc2bd44bb80b6 0x16c42c780a90a16))) (q (q (w 0x160c2b885af0c7a 0xa3412c450b84ba 0x2a432d4649836a 0x4c42bd86490b1e) (w 0x11cc27883d30252 0x5941fc850109fa 0x160c16883010a16 0x157c02c85dd0722)) (q (w 0xa8c19c83a106b6 0x18f42d885710b66 0x12ec30e85af0802 0x189c303866b06ae) (w 0xf4c276866889fb 0x86c10f82210252 0x164075835b06c2 0x181c25d84fd071a))))) (q (q (q (q (w 0x16bc200863d0546 0x12ee31383570c3a 0x19b439085290721 0x19ac31386070976) (w 0xb7436c85d68977 0x9a41a3868889db 0x31c02f80eb0b1e 0xe4c1d1855f00b2)) (q (w 0x16c415183910716 0xa8416e84ed0c7a 0x189c1ab82b10976 0x10043358607078e) (w 0x181c193861d0b5e 0xc3c30d40eb8c4e 0x66c01c83478a76 0x193c193867286af))) (q (q (w 0x3ac0cd8493007e 0xb1434984be8717 0x30c045835b06be 0x193c0cd8493064e) (w 0xe2e1c580eb007e 0x19d4200c08b0d29 0x124e075838b0c9e 0x12ee29d830f0b31)) (q (w 0x143c08044ed822a 0x143c07e44fd81d6 0x22c075450b81d6 0xe2c27e86030a53) (w 0x175e02d825889fb 0x13f40628101051e 0xe2c075858f0a16 0x50c090818089fb)))) (q (q (q (w 0x124a285c50d0cfe 0x80a2eec38b060e 0x157c093826908ba 0x43c14582910386) (w 0x10241fb81650366 0x12b425484ff0c46 0xc842d981d50422 0x177415983d50542)) (q (w 0x1434094850b0272 0xb4433382dd0b62 0x16c045806d08ae 0x3f4044858300a2) (w 0x124c27e823f00b2 0x3ac347838b01d6 0xe2c07586950926 0xa2e14f837680a3))) (q (q (w 0xd6c04c830505d2 0x142c02f80610436 0x124c18382b70562 0x14430184fd047e) (w 0xe2c07580ff0202 0x19fc148821a8133 0x180c249873900be 0x6cc07f810100a2)) (q (w 0x197a14fc38b01d6 0x86c2c1845d886a 0xfec21885b30c26 0xa7c02f8061060a) (w 0x124c02880990202 0x114204cc0eb0716 0x22c04c429f881a 0x14607580510c06)))))))) (q (q (q (q (q (q (q (w 0x266327840101d5 0x3ac1c5c08b0c5d 0xaea206c6750c9e 0xaee1af835b058a) (w 0xc3c29d4493864e 0x12b619284308953 0x96a25fc6a9097d 0x4f410e44fd851e)) (q (w 0x177619d84428a17 0x3ac045873901f5 0x4fa303c6030c9e 0x18761eb83df02aa) (w 0x3ac047869d01f5 0x189e303860300a2 0xd7c0d382a30b79 0x8c01d80610b76))) (q (q (w 0x115c04585fd01f6 0x15ec09886030c9e 0x189c2c185bf00a2 0x16f607586070b5e) (w 0x181e0d286570491 0xff2313c61d0b5d 0x19ea0c9c4050326 0x16f417180eb0186)) (q (w 0x30c07e43fd881a 0xfda317c0eb0b7a 0x16ec20481a509f6 0x140c168858f02da) (w 0x1442bd84570722 0xec01183fd0b62 0x30c07d805d00b6 0x3ac2de840d0c5e)))) (q (q (q (w 0x103604580fa87fb 0x16ea27dc2b70c39 0xff407585bd822a 0x13bc229462f80a2) (w 0x10b41dc843307a6 0x11742d944ef8862 0xa8c1cc826909de 0xff407580f506be)) (q (w 0x1442bd81310b52 0x146c2d7855f0b06 0xff407580f500a2 0x143c05b805f00c2) (w 0x3d607580c30e72 0x40222ec1d50845 0x3d607580f50a52 0x108a277c08b0201))) (q (q (w 0x127c0d145298caa 0x19260ea820a8c7b 0xc1a32bc0510af5 0xadc1ee465b86aa) (w 0xb2c163835c8cbf 0x19a614a821c858f 0x109204cc0f50131 0x1a0c32a83f90c96)) (q (w 0x3d61dd865d092e 0xff407580f90925 0xe3a249c64f0132 0xbe4201464b8db2) (w 0x1052201c2e1071e 0xd8437f465d8332 0x19b621a84488cd7 0xd7c1ad82b5097d))))) (q (q (q (q (w 0x12fe22b8606856b 0x193c07b83270569 0x3ac04c80f90926 0xb1c1f5449387fa) (w 0x181e19483c887d7 0x1132327c1bf0cad 0xf8c11583d10cd6 0xff407c81130a9e)) (q (w 0x69c24c84f10b86 0x124c01d853b0c9e 0x115c32b813101d6 0x64a24cc0990046) (w 0x18c1e3835f0602 0x160c28d81e903da 0x3e402885af0932 0x264075849307fa))) (q (q (w 0xccc163871c8ce7 0xadc360872507ba 0xff407580f90ce6 0xf7a163c0990926) (w 0xcce15b86c10c0e 0x16bc24c86690b05 0xff407c82c70666 0xb1e07580990926)) (q (w 0x26401d864f0a75 0x962199c49301d6 0x10940ea858f051e 0x144102861d0772) (w 0x18c18982b701ee 0x124c36083290b66 0x19541fe80eb01f2 0x4a419981a7092e)))) (q (q (q (w 0x8c22b8657058e 0xa5410d43338132 0x18c19985830933 0x124c1fe80f90d82) (w 0x16c2199c0eb0132 0x4a41e983bb0326 0x16cc1e381e90b5e 0xd7c18082a303da)) (q (w 0xccc0a2851b00c6 0x3ac07c82c700a2 0xcce04c849307fa 0x13dc24f864f034d) (w 0x115c32b853b0666 0xb1c094803b0046 0x26607580990926 0xb1e061805d0201))) (q (q (w 0xcce1c880630931 0x26433a86670609 0x43c134855e8927 0x19d227bc3fd01d6) (w 0xe3a303c099060a 0x8c07b84950726 0x180c1fe80eb0c0e 0x13dc31786570132)) (q (w 0x9340678688892b 0x11dc2398521012a 0xb441fb850109f2 0x115c0b68409092a) (w 0x1d427b86570206 0xdac1fe80eb0cc2 0xd0204ac0990b42 0x4c434b40cf83aa)))))) (q (q (q (q (q (w 0xee41e185af0b7e 0xff407586610cae 0xd0420986ee8683 0x16c433380cf0b66) (w 0x153c330836b012a 0x3ac08781130abe 0x180c33a83fd00a2 0x160c11f80990b42)) (q (w 0x3dc07c8332812b 0x3ac04c860307fa 0x33e2d886670c0e 0x25432b809902da) (w 0xff407c84988667 0x22408040f981d6 0x138412680a701f2 0x12fc0d281cf092e))) (q (q (w 0x13dc317865708ae 0x3e619980eb012a 0x3e607c80230c0d 0x68c12481290e85) (w 0x14041a0c49f08e6 0x115c14a840907ee 0x13dc317865707fa 0x16c41688333012a)) (q (w 0x19d430180f905c6 0x16c10c40958132 0x1142199c21d01f3 0x18c10d44138a2e) (w 0x3141c6805d08ef 0x180c04a858f01d6 0x85c08044958132 0x69c0b2802304ba)))) (q (q (q (w 0x33a12ec1290346 0x125c31183930d12 0x31424a833304ba 0x26404a858f0c06) (w 0x115c07586570c5e 0x97c0f48258819f 0x163c07580c5019e 0x33e04c8603012a)) (q (w 0x33c0f4828704b1 0x163c07580c507fa 0x33e04c8603012a 0x16c41e480f50c4d) (w 0x16cc1c882e30602 0x73c0f7806302ca 0x195c028825904b6 0x180c04a858f018a))) (q (q (w 0x19d401180cf0b06 0xff4147809901d6 0x3d606282aa819f 0x14407a825109f9) (w 0x314067849307fa 0x180c07580950b1e 0x33c08085d70132 0x3ac04a858f018a)) (q (w 0x16ba028c0990c06 0x17421640958262 0x74413182488133 0x102422840cf84f6) (w 0xffc17a840481d7 0xa14140856681eb 0x97601b85d284a3 0xd3a04ac0950b05))))) (q (q (q (q (w 0x197412d428780f6 0x1162155c0f507fe 0x12ac2b342f58d0a 0xff6061848a8603) (w 0x1016141827f0af9 0x163a128c2510ac9 0x115e2c1827b0c4a 0x1c52180c4050601)) (q (w 0x944180812702ea 0x8ec144829508ae 0x183a128c2370472 0x402180c42b066e) (w 0x115e03e84058182 0x3fc0a0c03f0281 0x125603183908927 0x1d0224bc7030571))) (q (q (w 0xf6224cc21f00be 0x5440d844ab8786 0x65412d44bf82ae 0x1afc022419582ea) (w 0x146c0c8818d0e72 0x87c07b81af02fa 0xd7c1ad82c500be 0x544309808f00c2)) (q (w 0x23c128805f043e 0x3dc14881b281ef 0x143a07bc08f01fe 0x3dc0c8c57b04fa) (w 0x506360814081ef 0x50415d813d0321 0x17c10f80f702a2 0x3ea07bc08f00c2)))) (q (q (q (w 0x160c07b808f052a 0x13ac1df40f784f6 0x2dc206414188d2 0x3de07b858e8323) (w 0x10320d7c3290575 0x1aa4173440d8182 0xa5420642e78722 0x10d42cf40f781ee)) (q (w 0x13de21a85b88723 0x161227ec4350a81 0xa042bd45018776 0xc5228dc5830a2f) (w 0x160a169c2d705a6 0x9622a0c5710506 0x5ec17245658dc2 0x15f6219861685cb))) (q (q (w 0xb9a2cfc0c101f9 0xd5c2cf45b98cf2 0xb0228dc5410a36 0x6240a581f505e2) (w 0x62620c8451089e 0xb060908181097d 0xe12227c3e30831 0x5b41fa44bf85aa)) (q (w 0xb2c16285c48b3f 0x128625084628597 0x175e21583370885 0x17961dd85e50a5d) (w 0x1522301c2510141 0x9ec2c1460786d6 0x185e1b5854e8c27 0x168224cc0890931))))))) (q (q (q (q (q (q (w 0x1841ad46278c2e 0x193e07b86268c5f 0x189c047847706b5 0x9fc2b883610c9e) (w 0x15430144778c26 0x160c041821b0226 0x9ec23b825106c2 0x6d2041c27f0ae2)) (q (w 0xc120aac15b02aa 0x191a128c29b05d2 0x3213dc393071a 0xbc23342e98592) (w 0xec436f4477898e 0xa1e1da82868c07 0x1bd2327c3ad0e75 0xedc37546578762))) (q (q (w 0x18161d886048cbb 0x14c21dac3b50e59 0x30c2dc4531875e 0xd0613e83408b73) (w 0x1cf2302c27f0c09 0xa0c1da43ad875a 0x199e1dd83ce876b 0x8d4334c233024d)) (q (w 0x19d615483d08ce7 0xf0233cc08903bd 0x2dc3a0467b89d6 0x94612882bc8d03) (w 0xfb215ec0f70e0d 0xf22342c3d90e06 0x1a14339817703da 0x184c10e821f046a)))) (q (q (q (w 0x10241fa46938362 0x112c27cc51509f2 0x15d4041842d0866 0x1a140bb83b90792) (w 0x88411a8233024e 0x16c10c808900ba 0x9fc0d881650d26 0x19cc199444b8c26)) (q (w 0x1a4e0d883c502ee 0x87c34ac05d0861 0x184c225869303da 0xf8c27c844c843f) (w 0x9fc2b986390aea 0xd1a226c2210106 0x5dc226803904fa 0x6c40b281b50896))) (q (q (w 0xccc3098673043e 0x12c4118421f8c26 0x9fc2b843478906 0x113633c81268897) (w 0x13e604487070e81 0x176c2cc82a90b41 0x884094808307c6 0x4f409b849301ee)) (q (w 0x184c10f84f9042a 0x87c09e85af0896 0xeb42d442158c26 0x18a415e80c30b42) (w 0x1a9404484d90b66 0x176c1e8822109ea 0xc3c2cc87570546 0x20c2df85af0a76))))) (q (q (q (q (w 0x184c10f813d0252 0x9fc2b88215022a 0x85601d85fc8107 0x20c10fc27d0af5) (w 0xaf60be83fe8107 0x5f6316818d02f9 0x22407f82910899 0xc3c0e181c70c36)) (q (w 0x20c309827d0a76 0x87c04181c9043e 0x1caa041c27f0ae2 0x3d420a421f84d2) (w 0xf8c2db40f587fe 0x70c0e3812684fb 0xa4624b83de84ff 0xc3e2d4864f0b41))) (q (q (w 0x10d42d343ad8b66 0x9bc136812687a3 0x4940bf8640882b 0x113611785de8897) (w 0xf12249c1eb0601 0x7ac38785d70276 0x1c6c0a7870e892f 0x7760ee812689eb)) (q (w 0x11222bbc4350aed 0x125412c45a787c6 0x5ec38a4495818e 0x72c0e681dc8bb7) (w 0x184e13787148bfb 0xd6c1af82c50d19 0x18e618584c68c37 0x190607a819707fd)))) (q (q (q (w 0x86a33cc1bf0a69 0x4ec0ee468d811a 0x1caa349c21b043a 0x15f422946978a46) (w 0x137c29084538706 0x1442bec5cd0a4e 0x1afe02886968d3b 0x111a36cc1c70df9)) (q (w 0x1b7e378874b06ce 0x8ac1b58075094d 0x8360ea820c894f 0x1b862e684d305fd) (w 0x5941fb82d10d1d 0x1bae289842c8dcf 0x15fa377c235024d 0x157237ac59b0262))) (q (q (w 0x5b425b455d8152 0x2d42ae44b78106 0x11be098846e8abb 0x192237fc06d06b5) (w 0x2d42ab46498106 0x42429d4707815e 0x69423d86048213 0x116223dc02b0106)) (q (w 0x186c1c6463d8c7a 0x130230dc3250d52 0x20c29744c185e2 0x1c6e03d820e8e33) (w 0x1bba25ac0830969 0x1bbe14482330e16 0x86a38ec33b0c1d 0x262391c1ed0132)))))) (q (q (q (q (q (w 0x7dc08f409980b6 0xdc2cc472d8292 0x110619d84408e77 0x117239ec4d90759) (w 0xa142b8445d8632 0x1d4e204859e8e87 0x1d5e12b82130361 0x1a123b1c1eb0859)) (q (w 0xac07747658252 0x5b423d4767816a 0x1da6028852688f7 0xffc07a81990e29) (w 0x1742fb476b82f6 0xefa356c4930d5a 0x78c12c476d89d2 0x554342476f8176))) (q (q (w 0x894234415587b2 0x3e428547718452 0x2dc24540f9827a 0x122e195867c816f) (w 0xf3a285c0230a3d 0xe407e44f389e6 0x1dce12f82968a3f 0x1c523bac4ff07e9)) (q (w 0x43c2b24777851e 0x116a05cc2710172 0x1dd438c47798162 0xfc41c2477b8812) (w 0x137422943f188aa 0x8c0da44538c46 0x1df603b845a88ab 0x1dfe02886270bc1)))) (q (q (q (w 0x1972132c26508c5 0xb8c0c945d18ba2 0x1e0e10082968f03 0x1e16114812b0415) (w 0x1e1e0d480e90421 0x1c062cf870108a1 0x4ac3c4c77908c5 0x33c3c38267025e)) (q (w 0x12bc24f824f0492 0x1e2e041845908e6 0x5ac097812b0ca1 0x5b417a478d82ce) (w 0x121c1de42f58106 0x10dc210478f88c6 0x10de274811f077a 0x1e46019802f08c9))) (q (q (w 0x922148c3c30521 0x764124479382da 0xeec21241d98106 0x1e5e01b86048f2b) (w 0xfda3ccc1370665 0x1b410e450b8a16 0x158a3cdc0f10252 0x12940ed4563886a)) (q (w 0x1e7600b82d8894b 0x3c20e2c1c50365 0x1e86039879f806e 0x872310c1310c41) (w 0x174c22c806d0bb2 0x1e8e0e784b48bb3 0x1e723d2c13b0665 0x75425a479d85da))))) (q (q (q (q (w 0x19d609886748f4f 0xcfe19c833f013d 0x16723d4c1e504b1 0xc64212459d8812) (w 0x1b410747ab83aa 0x1de407947ad8252 0x1ec609886668f5f 0x15a209fc13f0d09)) (q (w 0x19722b4c589006e 0x44c2af85710152 0x157a32ec1030232 0x1e6c0d34107820e) (w 0x1ece10986848f37 0x46c3dac1cb052d 0x1b3c26b86aa8f6f 0xf0c35646ab8a5a))) (q (q (w 0x1eee3d283c68f73 0x1b5c30682170959 0x85e19283c30d0a 0x1eda306c1ed0d19) (w 0x17ac1ae47b784ee 0x1b0415b84270f7b 0x1ae4166835c884f 0xf54361400f801e)) (q (w 0x1ef2166c08d0d42 0x17242b046a1856e 0x17ac39b45618ac6 0x46c14b4563856e) (w 0x23434945eb84e2 0x1936293864c8d73 0xdc2b480b50b2d 0x1b0e3a180f101da)))) (q (q (q (w 0xd6c1af82c506ed 0x1ef61f1864c8e6f 0x1ca23d9c7b30601 0xf142494729864a) (w 0xee43b2470b8e16 0x1d960b6877b0c7a 0x148434181cf0e01 0x1c0629386c505ea)) (q (w 0x49a0efc07f03bd 0x13da3dfc6d503c2 0x10d407544f78812 0x16d62db85b50f83) (w 0x9622dbc4090a55 0x170434947c38176 0x1c522fec7b70bfa 0x17f414b469382f2))) (q (q (w 0x8dc32245fd84e2 0x9c408c82968f8b 0x1ed613787b48f8f 0x1eca3e4c4350bcd) (w 0x9cc3b747b38786 0x2de08680b684e7 0x932086c0830495 0x20c124424b8106)) (q (w 0x93604184e68493 0x1702273c0830c11 0x7bc375460980b6 0x1d9e14287668dd7) (w 0x18821d9c3b30f41 0x20c12746218502 0x11be140846e849f 0x149212ec3b704b9))))))))) (q (q (q (q (q (q (q (q (w 0x20c32e45258106 0x1076041841c8cbb 0x1b8224bc123092d 0xedc2e846e1875e) (w 0x17461428786876f 0x1c6a3b7c3c30851 0x20c106471b8506 0x1e161408784841b)) (q (w 0x12fa272c28309c9 0x20c3c943af875e 0xec61d88766897f 0x9721d9c2850765) (w 0x3043a0425d850a 0x1e1e20485b08ecf 0xe6c223874b08a1 0x1a5c11685c30c46))) (q (q (w 0x9a4357852d0d8a 0x190a3c9c4350106 0x1e4c2c78089052a 0x153c2d086170b66) (w 0x226087855f0226 0x2243d0c2950d49 0x16ec015879a8113 0x4743cdc19b0a76)) (q (w 0x132a3e5c103046e 0x3c41a88033005e 0x111c03983b307ce 0x145430b854f0bce) (w 0x135c22c847f0a4e 0x11fc3e583b38a5a 0x40c29784590c2a 0x16842b885b3086a)))) (q (q (q (w 0x1ac230bc0890e86 0xcf412c47cd817e 0x163c18981eb0ec6 0x18fc054834f0d56) (w 0x173436784d9014e 0x46c29d46ab8abe 0x1cc2e986ab0056 0x1d0c08186270a9e)) (q (w 0x185c04485710b42 0x7ac054858e8d57 0x1b4238821b01de 0x157c01585d30b9a) (w 0x8dc08e81190a76 0x1d0c08185710d56 0x10c2044c6170112 0x11c43cd461783da))) (q (q (w 0x15c429785cd0c2a 0x1cc35e46ab8e86 0x136c340855e8ec7 0x143c06185a90632) (w 0x10742d444db8e82 0x16cc21a84da8e83 0x173226dc0890b42 0x189c2a780730e7a)) (q (w 0x136c3a185a10ae2 0x16cc32386968e7b 0x1f3e3e2873c8f37 0x3cc1b3800708ed) (w 0x86c03683ad06a6 0xe0c0e782ef072a 0x2d418c8423070e 0x15c42d4858f086a))))) (q (q (q (q (w 0x137423885a10b66 0x1b142e684d70a22 0x1f3c26d87430a5a 0x157a1d6c73d046e) (w 0x42408285bf0bfa 0x1dfc1d984470442 0x14542d086270a9e 0x9c43a843b38a4e)) (q (w 0x10d43e283b28847 0x1d0c04485b30ae2 0x41435e43b389b6 0x14ac178839e88ef) (w 0xf9c1a783170dbe 0x111c039822d045e 0x189c2a7877f0f26 0x14b426b85270a2a))) (q (q (w 0xc5e2d984350b1e 0xac0d381290665 0xe7e0cd853b0b76 0x7340efc1df024d) (w 0x111e11b82970396 0xaf609087bb0579 0x12d40e7807f0435 0xaf43ae855f0152)) (q (w 0x114420384090b62 0x8dc1cf844704be 0x15c42c78435062e 0x148430a85a10b66) (w 0x2240cd85270a5e 0xeb41bc84db0e86 0x7b436e407f8766 0x8d414b814f057b)))) (q (q (q (w 0x177a18bc07f0112 0xc461f483e70622 0x1d4c308843d0281 0x1ee40bf43ad8812) (w 0x636149818d09ea 0x1b14142850f0ae1 0x16c420483f50d06 0xa5c24986ef0772)) (q (w 0x17e412c8165031a 0x6360cd823f03d6 0x10243b2844f0b5d 0xece38c85090106) (w 0x7841e186950435 0x111e14981270f7e 0x5f4249c1ed0da9 0xecc2d88447032e))) (q (q (w 0x163c0cd81b90526 0xeb42d8417d80fe 0x19342df83e30f66 0x8dc33486270306) (w 0x14840be82970442 0x1c64293850909fe 0x2240c6858f0106 0x22618b807f0836)) (q (w 0x5f631385bf0c99 0x9bc1368497024d 0x20c380418d8512 0x16c4204818d0b1e) (w 0xee4279418d84be 0x1d0c09485af0b7e 0x1a9438787b90d5a 0xf3c09482bc832f)))))) (q (q (q (q (q (w 0xee41e185af0b7e 0x178c1a0816501ea 0x118a15ec1210e32 0x8b4156819f0f5e) (w 0x16bc0be835103b2 0x189c2a787a500e6 0x14b426b841b040a 0x173423886c509c2)) (q (w 0x15c40dd81470106 0x97c15e86a50bde 0x163c04184590b42 0x224144818d032e) (w 0x66407a407380fe 0x67e1e1862d028f 0x66c1a081650926 0x163c041845904be))) (q (q (w 0xffc0ce8744855b 0x5f40c7819903b2 0x66c3df85af0b7e 0x138412f841b040a) (w 0x6f42c780830d8a 0x13242b841d98376 0x7640cf86a502ca 0x178c2d0825f0a9e)) (q (w 0xab42f7858f0e32 0x65c039875d0abe 0x22403f8289031a 0x16941b5855280e7) (w 0x113c28385c880ff 0x63620985c88113 0x2220cbc3050975 0x1a12044c409086a)))) (q (q (q (w 0x1f242d7419f827a 0x40eb41d98b66 0x1934357827c8003 0x168c1b5855083af) (w 0x16441b5808884fb 0x164c2a4858b0b2a 0xab6204844e8113 0x179a15ec2690b69)) (q (w 0x158415e844f09ee 0xab413e42bd8106 0x145429082bd00fe 0x22404185270a0a) (w 0x9bc0bd80f48113 0x181c21a818c84fb 0x162c2ca85910812 0x1d8c2bb418d8b26))) (q (q (w 0x70424184b10462 0x52c1e884fd03ee 0x14540eb85e70ac2 0x20c2e684710a4e) (w 0xeec1a486da8383 0x150c2a285550d7a 0xf44075423186d6 0x14840e0807f0462)) (q (w 0x11c429684f10a4e 0x14842da80830b9a 0x2240c680830a4e 0x15c203fc25f082a) (w 0x1762044c53b020e 0x1f042d840eb8056 0x3dc3a141078b66 0x636082855e81ef))))) (q (q (q (q (w 0x16cc21a85bf0ba9 0xf1422585d68383 0x6fc29e423183d6 0x16cc3a0855e855b) (w 0xdb43788188857b 0x8be117822d06de 0x16ec29d80eb0ae1 0x3ae081811b021e)) (q (w 0x11a218bc5630d41 0x131c308810704d6 0xdb41ce85050a42 0x60c2db852706de) (w 0x49c20484350d5e 0x16c42af85b30a9e 0x9a429181068307 0x1e92083c55f0b1e))) (q (q (w 0xb442f6426b846a 0x12e425b83930c8e 0x16c413480a90812 0xd062af858f0ae2) (w 0xd2613480a90219 0xd7c1ea871d085d 0xca424c86c903da 0x119421b439d811e)) (q (w 0x5ac0b3824707d2 0x139c0d280ef0892 0x145432a822100de 0x17642e9849f08fe) (w 0x10d422c85270d8a 0x11ec39485a880df 0x139a1d6c5b10976 0x42403743b3893e)))) (q (q (q (w 0x163c2a785b30b76 0xe7427c406f8af6 0x87e1cc821e873b 0x8621e8c3250c2d) (w 0x8d43cc4413826e 0x97c0b28248885f 0x6060c081b0886f 0x87415181290c6d)) (q (w 0x21e043823706ba 0x15ea223c1290a19 0x8bc2a7446980e6 0x188c284811d045f) (w 0x764362852f0d56 0x16cc0e085bf086a 0x11ee14a81030e86 0x11a4241c1e90d19))) (q (q (w 0x3dc0e04493852a 0x21c11740f78442 0x188c2788509010f 0x1b14296852f06c2) (w 0x13e43a181c103b2 0x16cc2df843501ee 0x124c2bd822f8b5e 0x224355449788d2)) (q (w 0x12643da86b88933 0x153c08486aa8933 0x15c424c87c50bfa 0x2ec10982588933) (w 0x1a4c1e4818307b2 0xa24224812707c2 0x8841198237046a 0x1d0c29685c30932))))))) (q (q (q (q (q (q (w 0x124c2d98435081a 0x60e2bd849708d2 0x8c4377808d0bed 0x175a109c4690306) (w 0x84c3dc844b059a 0x60e0c181eb08d2 0xaf4083878109d9 0x3dc11780eb08f6)) (q (w 0x173426f8073078e 0x1b14311845908e6 0x60c2bd858f0106 0x69c011860a81d7) (w 0x87415e81290186 0x20c047810f0b7a 0xd22047c57b0b1e 0x153c2af84770bfe))) (q (q (w 0x15c435587cb0236 0x18540818295011e 0x173426f84710e32 0x1b14311845908e6) (w 0x23e2bd858f0106 0x163c340838b0579 0x1124110868c81ef 0x73c0e9839b0e96)) (q (w 0x9a41a4869708a2 0x116423984350abe 0x14b42e186c50c46 0x41e2c780830b66) (w 0x8c01b86330b31 0x23410e8129034e 0x49c13a82970372 0x1c6430a839f0f6e)))) (q (q (q (w 0x74e135858f0106 0x15ec29d802b00dd 0x13a037c58f0106 0x3e00d808d001e) (w 0xa4c11b812700de 0x15c408381d30466 0xf2c135808f01ee 0x137c239862301d6)) (q (w 0x1cc2e684590d8a 0x60c2bd858f0106 0x23e15186da80df 0x8843de83610d91) (w 0x20c03985af0c1a 0x1bc0c1857b0b1e 0xd2423c879681d7 0x86c35081cf0b32))) (q (q (w 0xf442d480f7811a 0x163c1a0855f0786 0x1e842b882950206 0x15ec039806f01d6) (w 0xeb42c741078306 0x11c41d841d38a76 0x69c10b849d0b52 0x23410e81290276)) (q (w 0x14ec2dd802b03a6 0x1e842b881070236 0x20c0398103052a 0x1bc0c1857b0b1e) (w 0x41407b410781d6 0x17bc1e8854f0b52 0x163c1a0855f0786 0x1bc083839d0ae2))))) (q (q (q (q (w 0x60c2bd807301d6 0x16ec08481d281ef 0x49c3db84ba820b 0x86c09d842703c2) (w 0x1bc07b808d043a 0x3de2bd807301d6 0x153c1a0800f0209 0x8dc11a86690f66)) (q (w 0xe742b880f70526 0x1cc03780eb020e 0x190a007c1830af6 0x1be14782950c12) (w 0x7a420940738ece 0x1fe102860900fe 0x9f40bd8641052d 0x1914044807e81d7))) (q (q (w 0xf1c03780eb00e6 0x4dc20a4073801e 0x1cc0e482970666 0x1ce321800f00de) (w 0x77410c81ab04ad 0x9c414b81c3038e 0x1be007806f00e6 0xa243ab8175024d)) (q (w 0x1ce1198293046a 0x1702037c00f00de 0x17dc3878137082a 0x1c2c339407f83d6) (w 0x1ba03fc07f0512 0x1cc007807f0906 0x1cc07c406f801e 0x77a037c00f00de)))) (q (q (q (w 0x10242d883ff02ee 0x189c1b18189080e 0x16cc0ec81c1086a 0x14142df842f078e) (w 0x163c04185270a42 0x189c2f340738b42 0x1cc39185ef0866 0x163c2d78083001e)) (q (w 0xd84043407380de 0x16cc0ec81c1086a 0x149c29085050b7e 0x16bc041852d09e2) (w 0x1cc306806f0b1e 0x1cc07c800e80e7 0x1fe1f1866c80e7 0x234216833b0e6d))) (q (q (w 0x5f419486c903da 0x1cc11b82210382 0x21e037858f0106 0x5940bb877b0b61) (w 0x4f40cf81b10772 0x8d42c78127010e 0x1bc03982330526 0x944183400f801e)) (q (w 0x1ce088862480df 0x21e03281170139 0x272046c11701ad 0x1bfa075c0a108d6) (w 0x19040d940f786c2 0x41618c879481f3 0x41e02f80610861 0x4462ba83af0ad5)))))) (q (q (q (q (q (w 0x162208bc3350749 0x4de2b5855b0692 0x1cca09dc31308e9 0x8ac2a9413d8116) (w 0x14405a838282fb 0x153c08485708307 0xebc1228688833f 0x13fc26f852107ee)) (q (w 0x20c38c85cd0a4e 0x15f20e0c0510812 0x74e02880830f46 0x76614d829d0749) (w 0x144098849b0351 0xf0c17c811683bb 0x2d40e941178dc6 0x70616a81c083bf))) (q (q (w 0x74e13480af03a5 0x15ac0c183130dc9 0x16742958433027a 0x14404186c509ba) (w 0x4f40e085b0827b 0x18da09ec5a90726 0xca436941c18266 0x4f609e811703b2)) (q (w 0xeba0efc1df0ae1 0x3ec36280a709ba 0x43c0288377010a 0x7862d885990106) (w 0x7842b885cf0c05 0xb5419c80830726 0x16a402885990b62 0x78609e81d9074e)))) (q (q (q (w 0x21415d86fb01f5 0xb4085408580a2 0x12043be86bb01e6 0xee41f2848508c6) (w 0x99c16b831303fa 0x2d4301818304c6 0x13c4042857103be 0x173429684dd08e2)) (q (w 0x16642d785830d8a 0x3c04880830b52 0x3241bb811900a2 0xe9c0ec81e1022e) (w 0x21609e83390726 0x2462d487970ae1 0x42e0328081013d 0x45e2ad86570ad5))) (q (q (w 0x140a09ec07104b9 0x2ec39f418383de 0x2142c7827103bf 0x8ec3e34085874e) (w 0x7a6028857883c3 0x932007c051001d 0x3b20f5c21f0966 0x14407840ed80a2)) (q (w 0x7b6028834c81e3 0x3ca077c05101dd 0x1441c240f380a2 0x85e02883828427) (w 0xd4210cc0510701 0x1441a9421b80a2 0x87e028834e843b 0xbfa117c051070d))))) (q (q (q (q (w 0x1442e9423180a2 0x8d602886ae8467 0x1b2a11bc0510d79 0x144366424d80a2) (w 0x98e02885e084a3 0x14b2135c05108b1 0x144362427d80a2 0xa5602885cc8527)) (q (w 0x93a15dc0510a5d 0x144367424f80a2 0xb36028841c857b 0x107a17cc0510bc9) (w 0x1442f342ff80a2 0xcd6028852a8667 0x1dea19cc0510969 0x1441f8433b80a2))) (q (q (w 0xbd602882f48683 0x1e2a1a6c05108a5 0x14431e434f80a2 0xd4e028862086a3) (w 0x1e9a1bbc0510a49 0x1440eb438180a2 0xe0e02887bc83af 0x1e6a1c2c0510b6d)) (q (w 0x144326438780a2 0xe7602886c28737 0x1e7a1cfc0510d75 0x137c14a405180a2) (w 0xe9e26c821a874b 0x1a22016c02d01e1 0x2a407743ad8726 0xf4619386c08763)))) (q (q (q (w 0x3cc1f2c4710529 0x101e311829287e3 0x3ea209c16d049d 0xb14353441d8226) (w 0xeb612f83ac883f 0x1a62213c17b0cfd 0xc640f4442f886a 0x114e18c822e8897)) (q (w 0x85a22cc02b01dd 0xc6410e44698632 0x74e1cc81d288d7 0x7121a6c3990699) (w 0x136410e41c582ee 0x11e6294829288ef 0xdc079447b8632 0x120e34d82ba8903))) (q (q (w 0x184a242c27104b5 0x13fc15d417582ea 0x10243b486c68927 0x50e0a181b0892f) (w 0xc1418382dd0ec1 0x126615986a685bb 0x95a241c2d50905 0xc3431c417f82fe)) (q (w 0xe9e1d382948937 0x10d419a449d8552 0xc1c16282f28963 0x136414a42c5860a) (w 0xfe624983f88967 0x9aa249c38d0b51 0x10d421044b58da2 0x13260ea824e898f)))))))) (q (q (q (q (q (q (q (w 0x86c10e832d0635 0xa0e141857089b7 0xb9e063851305cd 0x5ec0d9814f0be5) (w 0x13d601b823089e7 0x16ba27bc62b04f9 0xaa423544f98c76 0x101e203868888d7)) (q (w 0x181227ec2b70b41 0xa0c1f8450787ca 0x1d410d43f181c2 0x146c14786088437) (w 0x81601f8405040a 0xfc261805901fd 0x20c102858e880b 0x160c28b85990ae2))) (q (q (w 0x3c2a04205801e 0x81610280e10a13 0xa5a287c1150e8d 0x145e08e81cd0476) (w 0x17d2028c28500a1 0x20c1d842858502 0xe76070839c8763 0x7721cfc083073d)) (q (w 0x5ec15541dd8502 0x149625e85a08a47 0x157a14fc267053d 0x74c2af4527815e) (w 0x13da294c58f0b52 0x13e62d785b309f2 0x16020c6c18d0a9d 0x932295c54d00e2)))) (q (q (q (w 0x15c42a7822b00e2 0x97c08c80da8a5b 0x165c05a85888a5f 0x14b42c145418ad6) (w 0x5de0bb81428a87 0x152619481ef0861 0x160c2a780710579 0x16c43c384828aa7)) (q (w 0x15ca241c5a90b32 0x20404345558b4e 0x42e2e3810a810f 0x14ea2b0c73b0ae1) (w 0x7b2016c109005a 0x8b422641098552 0xe6a0f6c36d06de 0x7540f5422d86c2))) (q (q (w 0xaa403d846e83d7 0xdbe1d283ae86db 0x163405587070ab1 0x5241e743a58aba) (w 0xf0c083414d829a 0xc741b8835a889b 0xc7618e861e86e3 0xa82237c5010b0d)) (q (w 0x8c220fc721083e 0x12440b9450189a6 0x15661f280ee82e7 0x1ea217bc1ef05ed) (w 0x9b43ac455d84da 0xce43c683768ac7 0x1d5416582a08ad7 0xc8c1d187128597))))) (q (q (q (q (w 0x155621a85548647 0x1a1a0c9c2df0325 0x1cca16fc05d00b2 0xc840fe40998132) (w 0x1a122bac1070656 0xfb22bbc3d902be 0x191a0b0c2cf02c2 0xc1a167c3930e22)) (q (w 0x51c1ff430789fa 0xa143c8876c828f 0xefa1ffc16d09ce 0x47c243879103ba) (w 0xffc0dd81bd08c6 0x1b0208fc16d0ea6 0xad21ffc3290116 0xad619280c30116))) (q (q (w 0x13a421c83bd05fd 0xb5c16a84650d66 0x3e42b183c68873 0x3e60bd867104fe) (w 0x81213fc0830b1d 0x9fc28d81150952 0x153a13fc509001e 0x1662243c583094e)) (q (w 0x1de21b7c5b106de 0x20c07880ed004e 0xec08a80fc894f 0x113c1f481408077) (w 0x8ac10741418832 0x86e1b5821a89fb 0x53e0ad814f07b9 0x136a07fc7ad01fd)))) (q (q (q (w 0xeb412d436b89aa 0xfd41688165071e 0x1caa12dc4090d6e 0x125a066c0cd0196) (w 0x5a41fa438f886a 0x9a419c43ad8816 0xe041be84788817 0xdf621a81d50d7e)) (q (w 0x47a284c16d069d 0x127c27f81d503a2 0x47e13582bb0a12 0x121a256c4ad0b65) (w 0x121e04a85af07c6 0x16ca184c2a30611 0xc241e944318862 0xf4e39a85b28613))) (q (q (w 0x1cfa0d7c1af0b65 0x41c21583370d3e 0x29c358433783de 0xfb40af80a489ff) (w 0xdc2ac40a582c2 0xe5c20783348ab3 0x1b5c21f876e866b 0x7540d084b4887f)) (q (w 0x16ca140c2810992 0xc942d944b58c5a 0x7960f285b2864b 0x16ca0f3c1e70b65) (w 0x10a42d9442b8856 0x10b621685b28853 0x16ca1e1c3c30b65 0x106c1e441ef83de)))))) (q (q (q (q (q (w 0xcae19585b28793 0x16ca194c3290b65 0x106c1e345798d16 0xc8619085b2878f) (w 0x16ca0fec1fd0b65 0x17142d9457d8dae 0x128e25185b28b03 0x16ca2c5c6ed0b65)) (q (w 0xc042d9458d8e7e 0x16462eb85b28603 0x16ca2c9c69d0b65 0x186c2d943a98752) (w 0x168e37585b28b2b 0x75a245c48b0b65 0x106c1c341d78836 0x41e08385b2870f))) (q (q (w 0x16ca042c0850b65 0x17b42d941df83be 0x74e0e985b28b4b 0xe420c1c1830b65) (w 0x18c42d943918836 0x12ae25585b28b6b 0x16ca220c41b0881 0x106c27c434d869a)) (q (w 0x13e629485b28837 0x16ca294c5490b65 0x158c2d945498aba 0xad615a85b28abb) (w 0x16ca226c44d0b65 0xffc2d942cb8596 0x26604c85b287ff 0x16ca17bc2f70b65)))) (q (q (q (w 0xdc42d9431d863a 0x158e2ba85b286e3 0x16ca148c2910b65 0x10fc2d94337866e) (w 0x32416684f8887f 0x188c26e84e10b1e 0x3262d4827f0526 0x18a2166c27f070d)) (q (w 0x147c25d43878116 0xe1e060838709da 0xe6413483410495 0xeec3ba40af815e) (w 0xf8c333424b8576 0x13760ea824c8683 0x3ca209c1d50825 0xa6c14544e1806a))) (q (q (w 0xa6e259864e8517 0xd4a259c1cf0859 0x149c2d4451f8056 0xa0614083f08a4f) (w 0x15d61de872d0841 0x12b4083805b0b29 0x12b621984b2820f 0xa9e16182a70799)) (q (w 0xb0e12c805501b5 0x120a064c0c90abd 0x10bc2a743cd84fe 0x120e1158234885f) (w 0x10d411a820708f1 0x151c2a683190536 0x11de23b829488f3 0x147a259c4090495))))) (q (q (q (q (w 0x1cbc11941bf837e 0x85a28fc2fd040a 0x14fa10bc647074a 0x163a1d2c537023e) (w 0x120c2c1453783aa 0xc0223cc27f08f2 0x984132448383f2 0x75405682f508b6)) (q (w 0x2b6095812f0826 0x12a2130c07509f9 0x1432132c5990072 0x20c13e846d01fe) (w 0xd5c00785830b1e 0x130c13240ff8182 0x3f607f80fd01fe 0x163c05784010b51))) (q (q (w 0x6da07fc03f070e 0x1d410781290dce 0x148434180ff0b42 0xa4c26f846d08e6) (w 0xa5413e826b0ed2 0x157c00785830f0e 0x3f4089854f021e 0x16c417e8205007e)) (q (w 0xfc27680fc807f 0x3c3308582807f 0xbac16740fd807e 0x101c20285b9016e) (w 0x3fe07e85b104be 0xa5c0e484050975 0x153c07e822101fe 0xfc00785830456)))) (q (q (q (w 0x20c28d858e807f 0xfe00780fd007e 0x10d42d386850b5d 0x67c11940838792) (w 0x6c40db81c90046 0x113c0aa85ae81fb 0x10aa07fc1b9035a 0x3f40b283f50772)) (q (w 0x83c09487870106 0xa4c2e1846d0d06 0x7e42a7807104fa 0x160c141823903fe) (w 0x3c2d8803f0ae2 0x10cc21440838442 0xc042d780630b4e 0x5941fa83b90aee))) (q (q (w 0x5560e182210362 0x5941fa83b90b21 0xf54194835e835b 0x1b40d681430b22) (w 0x82c10785a1039e 0x15c40aa81290e36 0x170c3c381c30442 0xa4c341827d08da)) (q (w 0xfc1418083024e 0x50e2d8800f0b06 0x5d409486490b1d 0x10d42d385af0d0a) (w 0x170c23681430792 0xa0c041812704fa 0x8840078583007e 0xfc427f818c8107))))))) (q (q (q (q (q (q (w 0x11540a1c2830466 0x1c41418543039e 0x3c2c185710a9e 0x54411d8157007e) (w 0x20e04182c10106 0x3fc21587830b21 0x3f40b2833b0772 0x1c40e7820f0252)) (q (w 0x15c42a785430456 0x1da4282827d08da 0x3fe00785830506 0x9040dc81410675) (w 0x80414f8497052e 0x141421585910866 0x5063b48521087a 0x19441ae83e90459))) (q (q (w 0x1ec03b82070b42 0xf5401183f100da 0x14ea0aac1b10366 0x6e40e484190622) (w 0x91c24b843b02aa 0x640b2824102d2 0xee41e286b707ea 0x1a0c28285710282)) (q (w 0x1da4290843d0526 0x163c3c385830506 0x16c401f800f0106 0xe4c02c80da8033) (w 0x80c0758433070a 0x70c146812700ce 0x160c14181c70392 0x1bf41e24059801e)))) (q (q (q (w 0x9242c8812702ca 0xa5c12f827504ee 0x641a4855f00b2 0xa0c13584730ae2) (w 0x163c3c380ff0b06 0x16c401f800f0106 0xe4c05a84928033 0x101c19c806300be)) (q (w 0x1660e7858f04be 0x71c0e181e7024d 0x15c400c8059052e 0xfc14185b10106) (w 0x1a1200cc00f0b06 0x5940d583f50772 0x113c09385af0aba 0x1660dc81c70386))) (q (q (w 0x191c1dc80c704b5 0x9b413884070b22 0x7bc02c829704be 0x148428287870032) (w 0x20c14986830ed2 0x3c2c1803f0506 0x11141d340198b62 0x4a42d0871b00f6)) (q (w 0xf5c34283170546 0x10642d783e10976 0x6e40e381c9089e 0xf241c7825f052e) (w 0x1da423685050032 0x16c4041878704fa 0x15c400785830506 0x12cc19b4019807e))))) (q (q (q (q (w 0xf142d7877702ca 0xfc00785830506 0x149202cc5b10032 0x16a41e6837f0d42) (w 0x182419b84950962 0xfd41fb83b905a2 0xa5414984710d06 0xa3c3bb878702ca)) (q (w 0x15c400785830506 0x16c400c8103007e 0x754296405980b2 0xaf4054855f0232) (w 0x6408185a100f6 0x163c00785830506 0x20e01f857100b2 0x135404185fb09b5))) (q (q (w 0xb401385990e9a 0x46408d854f0a76 0x136405480230abe 0xaf41cf823308e2) (w 0xa0c2d0807b052a 0x40c2b8800f0b06 0xfc00c80590b1e 0xee43c383f2805b)) (q (w 0x16c42bc810705a2 0x118c1dd83ac8107 0x8441138223026a 0x123404181d5041a) (w 0x14ec253802708be 0x157c08c811b0a9e 0x8dc05380b10b52 0x160c15e839f0466)))) (q (q (q (w 0x11c42c78103001e 0x1a0c13e846d052a 0x102a013c5b10526 0x16a2041c58f03aa) (w 0xf140418107015e 0x2a41d880230c66 0x1c42a781190abe 0x137c2398521004e)) (q (w 0xa54135876908e2 0x16c4081800f0b06 0x160c141819b0b1e 0x6402c8571001e) (w 0x14ea041c02d007e 0x1c42a7811d0cba 0x160c14a802708e2 0x20c2cc858f001e))) (q (q (w 0xa0c0cd8059005a 0xfc2b8800f0b06 0x2a42a940198032 0x3c08d811d0abe) (w 0x14cc18d40278206 0xaa424e8477065a 0x8cc15e8011006a 0xfe24c83a2805b)) (q (w 0x36a02cc33d0859 0x2be1d18083817a 0x3ba07fc3c30f01 0x49a0a0c0310166) (w 0x5ec27981950e9e 0x55e0c885a082ab 0x16820b4c12102ed 0x5d615182b709c6)))))) (q (q (q (q (q (w 0xf0c194831d0af9 0x8bc00884c082ef 0xd8c35986e10432 0x65613f831906ce) (w 0xf920d5c27f09ed 0xb8433b41ad84fe 0xbe4104821c836f 0x9fc14941ff84fe)) (q (w 0x87612f8248840b 0x88e0d88437052d 0x1da203ec07d0839 0x9fc225422784fe) (w 0x9fc0988260845b 0x90613f8262846f 0x6920d3c27f034d 0x9fc0d141a584fe))) (q (q (w 0x6a613f81a88347 0x3c2076c27f01d9 0x9fc07740f184fe 0x3ce13f80f281df) (w 0x82a107c27f041d 0x9fc108420b84fe 0x8ce13f82328423 0x93211ac27f0469)) (q (w 0x9fc128424d84fe 0x96e13f826a84a3 0xa52131c27f04f9 0x9fc15d426584fe) (w 0x9f613f82bc84d7 0xbfa141c27f0a61 0x9fc199428d84fe 0xa5613f86be8527)))) (q (q (q (w 0xeda14fc27f0b25 0x9fc1a842b784fe 0x75e13f81d68577 0xe1215ec27f0705) (w 0x9fc1cd42c184fe 0x7a613f81e8859f 0x1272175c27f0961 0x9fc1fc42f984fe)) (q (w 0xc4613f841a85ff 0x141a18bc27f0a85 0x9fc2a9431b84fe 0xcce13f836e863b) (w 0x10e219cc27f08b1 0x9fc08f433b84fe 0xcf613f837c823f 0x156219ac27f0669))) (q (q (w 0x9fc243435184fe 0xdbe13f838e86af 0x11da1bec27f0965 0x9fc26e437f84fe) (w 0xa6e13f829a8707 0x13821c2c27f0901 0x9fc125438f84fe 0xe6e13f83a48497)) (q (w 0x3f2130c27f04c1 0x9fc01340fd84fe 0xb613f802c804f 0x11ea0a0c27f0281) (w 0x12bc107427f84fe 0x31c2ca43a584b6 0x904256824c874f 0x6360c685708483))))) (q (q (q (q (w 0x6920aac0c102a9 0xe6c29a4245848a 0xb1616280848737 0x18da04dc09b0c5d) (w 0x9aa1d6c2bd0cd6 0x4321d8c6670bc6 0xc02086c249002a 0x133409343018786)) (q (w 0x96a1dbc1e700be 0x29c26443bb895e 0xf5e0e7843087ab 0xf86154850104c9) (w 0xa2e392828b083d 0x8421f2c1030321 0x8f43db43e9895e 0xe2c064423d801e))) (q (q (w 0xf961f28103081a 0xfce0b3816b0ca5 0xfd614a83990abd 0xe0a0f5c1eb0abd) (w 0x169a049c2350126 0xd8428a80990866 0x5dc2d782bd044e 0xfe613885da8133)) (q (w 0x153c11583830131 0x1c400c83f90b1e 0x3c2c1818d0ae2 0x83a1fcc3e50a9e) (w 0xc042578401812a 0x8ac2c7809304b6 0x15c403887c30b06 0x153c1fc857b07ca)))) (q (q (q (w 0x7e413a800f0b06 0x163a049c23d024e 0x16c40bf8407823e 0x9d414b81f90126) (w 0x160c081823d024e 0x15c41fc857b001e 0xf0c200409387ca 0xa5c3db875a83f3)) (q (w 0x73c0bf858e847b 0x15ec0078317023e 0x48414485b10ae2 0x16c408f857084eb) (w 0x160c13a85eb0b1e 0xfe42bd83e5001e 0x7e42c842758126 0x8ac0e781d5095e))) (q (q (w 0x1c4007831704b6 0xfa412d41f98ae2 0x7e42bd43e9812a 0x160c2a783e507f2) (w 0x17ac2c78123001e 0xe920fcc2750126 0xe0c25583a5812a 0x197c2b04401801e)) (q (w 0x73c1078143012a 0x163c12d8317095e 0x8840af81510802 0x1c4049827503f2) (w 0x153c00785830ae2 0x24e1fc857b07ca 0x72c0e68273024d 0x15ec00783a48287)))))))))) (q (q (w 0x57e08f85b082a3 0x153c007822b0b05 0x5dc0af858e83f3 0x163c0fc838302a2) (w 0x24c2b880710286 0xf942a7800f0b06 0xf940c683f90af6 0xfc2049c3e5033e)) (q (w 0x21a0a1c2810ad2 0x54604980090476 0x6c046809b009d 0x8e40408065024e) (w 0x5440818093052e 0x46c1510eba 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2140065535520910950406),(7,183),(12,1917103),(15,111611974123661),(19,88520417304607),(22,282281462117727569246406565910),(29,113810125045905),(31,8671010167668145250461),(40,10551893420373096783894),(44,995410979054829682),(55,8634112174271495790734),(57,102815008759953),(62,10671571097),(63,206715904385080),(65,8117553784115428565140),(66,995415378846400626),(67,7932928700348474990728),(68,86871888756769),(70,968370687445180449),(71,196825936879714),(72,86446239594474299149639712),(73,14429650977),(74,126456051392551),(76,129207045603384),(82,8597155625830064529556),(86,34760565182894980355907613),(87,8080574727575089422484),(91,10671595673),(92,12550660253),(100,14631256220),(102,1711431082534215707),(103,1414162722278776874),(110,990895282853224588),(117,55616786528941771532173456),(118,1288047087694594070),(119,1288047087694594062),(120,1288047087694561294),(121,1288046537603203086),(122,129207784276138),(123,118211593576471),(124,1058472368820052110),(126,52896777248809497403842582),(127,71032915284523648158122098),(130,111829881547431942942285874),(131,124259512541298),(132,12618036865563303231567),(133,7933018773990558343304),(134,1414163272303001611),(136,856725236946700783730016108570),(139,104579684166878301086433358),(143,481917599413035039),(155,94908277736063161128828978),(157,203423812050994),(158,2914833287466285522969),(159,1040455770951762088),(160,10551947481160811274251),(161,4178636939803671142434021946114070),(163,129207784415402),(166,1612345298024603689),(167,127006882013353),(168,968366839154483233),(170,1058448728514617486),(171,87971601817686),(175,1053874752089088031),(176,1908873),(180,8671005642625155195053),(185,14905446625006609326090),(186,8523328116583991533599),(187,129208120172658),(190,1053925882802413623),(191,8633923006042299809964),(192,8633913992795529773222),(193,1053945128820097138),(196,940945655312424625848357388345),(197,124523344187269095199424524),(200,118208238706845),(201,8670987641972487307438),(202,856689267160505360434999115782),(203,13557170318),(207,86871620321313),(209,1360113478899417126),(210,1360113478899417102),(211,1360113478899384334),(212,1360112928808026126),(213,57181517660198),(214,287),(215,1035946125620854898),(219,1058466323385393339),(223,463901001343295505),(224,1612345296145539079),(226,1058442131310518414),(233,62678270173213),(235,126451555434552),(236,14832845001),(238,463901001343385614),(239,103366643654770),(240,842269898684211353),(242,102816485367922),(243,12148170866),(244,50583642456090),(245,702624769895784503),(246,400862152103395353),(247,12550824050),(254,124259042738290),(255,6936868843000473018281953585455155),(258,416),(261,1396146674501828646),(262,11437499272096421175318),(263,1396146674501730326),(264,1396146124410372118),(265,1558296054712582170),(266,113810192195729),(267,856720400505552597449307734047),(268,1558296054712647754),(269,1540278906014588953),(270,1414234190802993194),(271,1540279456911474710),(273,777481961752963220729441509426),(275,413),(278,517964540790104090),(279,1558295504352788506),(280,1504245711217672206),(281,17594266599438),(282,7718240312),(283,11437445244293988343833),(286,6789194545029247639697),(288,7748145969697802084374),(290,91276150149420264703877134),(292,1414163272303001642),(293,517973337956999210),(294,30790016974870),(295,32438948806682),(296,47832447205401),(301,432),(302,355810211233259542),(304,1396163716931960857),(305,420),(306,428),(309,424),(317,115459191160925),(318,17594266632214),(319,522480784801194034),(320,34758794277445106609111062),(321,4243215057748501389391),(322,11142297321521979711530),(323,12617969311018801094687),(325,8671010166568365187224),(326,63779392733266),(328,8671010163818981802098),(329,7785472088),(330,7718273084),(332,222656742391880),(333,517963990832963606),(335,6567554351181762887706),(338,3210111814629971255306),(339,1612345298024849481),(341,1058470169796755610),(342,1035907085977919535),(346,1040451924875534450),(347,355801964828901393),(349,26391433527334),(350,6912933944),(352,7785504860),(353,8117414171977224265882),(354,8154442784609829765234),(355,120410684514446),(357,1058472920589369458),(358,119857237352508),(359,6980042808),(361,27506272503543844001349638),(364,32039633624114613744893962),(366,1040451924674601102),(367,129207314800791),(370,8670987648019868377263),(371,1053962723153895598),(372,109412682432649),(373,7718404188),(377,121510599155912),(378,481918149437308975),(379,1058448728514576498),(380,463919145969901590),(383,58830449360938),(384,1058472918441672818),(387,127007485706326),(388,108206498447123605403295782),(391,12618554848791562485782),(392,1053968764360261670),(394,27506272503542194532073478),(395,100066162573362),(397,409860003831472142),(398,819738697212878874),(399,14430150809),(400,1017933926604423282),(401,120410819068061),(402,120410953375858),(404,14430134386),(405,14698569842),(409,1053955568677117978),(410,7785373773),(411,15168135282),(412,10551749296938616569873),(413,284757040001714396291079405574),(414,517963988953686071),(415,8154420235271450837128),(416,1612351895698726950),(419,2103172047373022330904),(420,1414162721943052317),(421,10201014327),(422,126037084249175721389563930),(423,2176963526168177623071),(424,355810211233259546),(425,463901001410535438),(427,1035927980054601775),(428,968389382297403545),(437,123323051687098434535866390),(438,257522661221303457866307723295),(439,7718395964),(440,968391028141899890),(442,14564376781),(443,32989308600346),(446,63229100089386),(447,47834259308566),(448,517946946456313882),(450,10551893420373029634070),(451,118210050777247),(453,120410952958111),(455,10551893411576601034759),(456,113257550340174),(461,70729023347899136326623248),(462,708167596529302768272017711126),(463,409860003831472150),(465,121510733349021),(467,986406528444711026),(468,986407080079573106),(470,13208837113166208368678),(471,12765628834750780792858),(472,517972787999858726),(473,15975362285431414972430),(474,10551929453568162258958),(475,465519560400557409046023512178),(477,311),(481,129208120270962),(483,15436898419),(484,15705333875),(486,128657491869738),(488,1040451924875927702),(489,102815746965618),(490,698121168120897578),(491,124258907734067),(493,8560329705973257412745),(496,463918595677175822),(500,8486321959278500765718),(501,128108541436054),(504,247715023680618510),(505,2176950013719759618054),(506,85769625231420),(510,120407261962393),(511,1040449725315407986),(513,8670987648569556943002),(514,113811198836895),(515,837728358254370847),(517,32438948700186),(518,118210050654367),(521,4243233054552609906714),(522,12685107368),(529,120409073991837),(531,8671005645374336917646),(533,134155586650226),(534,134154512908402),(535,1693437030493249592),(536,124258908258418),(543,1058472920119418994),(544,16443449459),(547,1053944579131293735),(550,129208119681138),(553,12765664862997775466522),(555,102815008759950),(558,111829918476942290041921591),(559,26373865478),(560,26642300934),(561,213308745809960),(562,27179171846),(563,27447607302),(564,12765664863547799822362),(565,103367400792108542871592982),(566,3449143),(567,8634112154473641828406),(568,3514655),(569,3547451),(570,203417369329714),(572,8043600154840147886167),(574,213310893555784),(575,3547423),(577,124257230561394),(578,102815746990234),(580,3187015),(581,120960977428594),(586,120410080772283),(589,27381104719),(591,3547439),(592,168778524885032),(593,120960977182834),(594,4206118886174890213382),(599,3547447),(602,1062978720179241074),(603,32644945066126123295170586),(604,3948017595378309505050),(605,1687696),(606,10551929453568162258970),(607,11585037196439035723823),(610,1058466873409683661),(611,203417369460786),(612,517946396431958042),(613,3763487111394866839558),(617,3514703),(619,3449175),(620,3514711),(621,103375628089504463476801558),(623,3514715),(626,11437373169657520209951),(627,11142315338119512449038),(630,13825745055),(631,118208171557006),(632,3449191),(634,12322780866295170981919),(636,119859250954354),(637,8523413693780991590574),(641,1053945129088696474),(644,3947868974391784497183),(645,13356375013869389955087),(647,113810125013137),(648,3449203),(649,128657021952174),(651,103365435662481),(652,102260688543771),(654,86441553801710807428620317),(655,932353976664580118),(657,1058470169796796570),(659,119857236893723),(660,124259243876466),(661,8043600154838469697559),(663,8117274542246364086333),(667,102262299353139),(672,8043708259925788049435),(676,102816485163122),(682,13872987458213014601758),(686,102816485294194),(688,113260301246479),(689,15168397426),(690,846779545021571226),(693,2213875031462885253146),(698,67133519155187911042231414372339908647),(700,986406529451376754),(702,1058472920253874290),(704,1058473471284658290),(709,1058472919716937842),(710,103366643630194),(714,986406526230118514),(718,128656685768782),(719,13355929156955920621615),(721,1099006964489633906),(722,990912328974811250),(723,206715971493944),(725,8486484158686758821927),(730,1058472920119394418),(732,1053962723153674399),(733,11678122033),(735,1884265),(739,119311441690777),(741,8486484160886587252763),(744,6288294709540321106910483858055195),(749,129205234262191),(750,16443449524),(753,3481959),(756,127008023109834),(760,129206509478030),(761,1058448728514674830),(768,120960977617055),(775,16443408569),(778,3481903),(780,113810124955694),(782,1040455772025569454),(785,3416445),(786,102815075917977),(787,14362542169),(793,127008023109774),(794,118211393167502),(795,196819494158374),(799,119857236664347),(800,129207784317098),(803,14631010397),(804,11437499272096421175334),(805,1058470171944501402),(808,17833685210871661313736710),(809,234211372563513350),(811,1558295504352436253),(812,711652307833905182),(813,977399330801049742),(816,88521356812343),(817,129207314800782),(818,129207314268238),(823,96216797241383),(826,108202698242195238399959087),(828,711647909250457630),(829,224308023345251),(830,120960977617083),(831,1035927981598785678),(833,3416427),(834,127008760987814),(835,1058466323049865370),(836,208914390679612),(839,113813010899103),(840,118211594494102),(849,102815948423322),(852,120410617782426),(856,102816283861146),(858,71032767710572707816292511),(859,199018786078794),(864,1040449725517127830),(876,127005338452137),(879,113643307179340436815118376),(884,1612380482799722594),(889,118761684885527),(890,8486430115490425069607),(891,972895731106177177),(892,208914927673436),(897,127008761258150),(898,129207382008015),(900,225331384385924658206475542551),(902,129205167038618),(906,12617998506),(907,65288783422205408773849233),(911,129207784661199),(914,127008090284239),(915,127007486197961),(919,13893156879),(920,127006881923177),(924,127008023109787),(925,113252852031503),(930,1612413468148555814),(932,96218408689806),(934,1842004685268148230),(942,12684951709),(943,8596975459854200217740),(949,129207784399023),(952,224853953536044),(953,101166882226237),(956,1751932692720738310),(958,1751930493697449994),(960,8670987648569691291822),(962,1396146124410445865),(963,1917037),(964,17833574498879822037737478),(967,3911169165217732329512),(968,222654258995215),(971,86441553765684210439553055),(974,3911088088881111302171),(981,111829881506892948957519927),(984,108203104088588605979025455),(986,842274296999182481),(998,120409074057373)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2573322,get4 s2573322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2573322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17c10184410589 0x13405780dd01ae 0x21c050800b0096 0x80a025c0670102) (w 0x8e4025404d8882 0x5440818093024e 0x5443ae808d0396 0xc9c32b85a88097)) (q (w 0xd8426f835b0626 0x15ea043c23504ca 0x642d881ef080e 0x21c1948099085a) (w 0x160c18f80810886 0x72c14b8221001e 0x24c0818517024e 0x8d407b820c810f))) (q (q (w 0xc9410b85a8811b 0x21c025855e8133 0x1b410740878ae2 0x7f204dc131075a) (w 0x28a057c31f0652 0x6dc16640a38102 0xdbc2d880a30b8e 0x40c004825f04f2)) (q (w 0x21c09380930476 0x2a41c040a38096 0x28c137855f0b1e 0x97c025800f0b06) (w 0x5a2051c571010e 0x72400c827902ee 0x1d142d740dd801e 0x12d405780f78b7e)))) (q (q (q (w 0x15ac13185b109e2 0x160c0c78199023e 0x163c054825f001e 0x3742bd85710abe) (w 0x24c02580870146 0x2be043804b04f2 0xe4c32382d10b49 0x16c43c384b9096e)) (q (w 0x2041d340dd8abe 0x27402a829e82a3 0x16a4323863f0102 0x24c11d800902a2) (w 0x2bc13781270206 0x15c4043825f0096 0xc942d440098146 0x8141c0834d085a))) (q (q (w 0x15c42af858f0152 0x15612f800f0b06 0x3da043c3130131 0x59404380f5087e) (w 0x15ac1bb84df09e2 0x49406e826504c6 0x7ec02a40878b1e 0x15ec0e482970402)) (q (w 0x3c2c18103010e 0x2a404980090472 0x157c2b8858f04d2 0x2a413483810096) (w 0x160c2af85710b1e 0x1082025c04b001e 0x158202ac7850f1e 0x5940d280230c66))))) (q (q (q (q (w 0xee409f408784ae 0x48c04381cf0842 0x144412d849f0af6 0x594320408784c6) (w 0x16fc04a82850622 0x127c04383c70b5e 0x15ec0dc843504b6 0x5dc04a82ba810f)) (q (w 0x7942ae817f02ca 0x6e40e4857b010e 0x8e4025826d052e 0x160c0818009024a) (w 0x3aa004c093001e 0x19c11c81230102 0x2404481030126 0x22408180828097))) (q (q (w 0x604382804280cf 0x2740e38153036a 0x24a021c10301d6 0x9c402140838102) (w 0x19c13b80830512 0x10e00480890126 0x163c2d480b506ed 0x6c412f81650ae2)) (q (w 0x71c0a981e1052e 0x24c08180eb013a 0x19e04180090112 0x18400e85c706b5) (w 0xa2406d80df024e 0x40c04180670476 0x12c00480890126 0x56414b40438086)))) (q (q (q (w 0xd62043c23b013a 0x49c00e810b05d2 0x37c0418061010e 0x224049810301b6) (w 0x65a00ec04b0012 0xe042c7401f803e 0x29c030805f085a 0x2842ee801f01b2)) (q (w 0x160c3ae80410476 0x9c412f8043001e 0x22400e82770106 0x40c049804b0012) (w 0x7e05e8088803b 0x20c04f82c906b9 0x24c08183a306e6 0x10e00e80090112))) (q (q (w 0xbcc25d80410609 0x3411d80a100ce 0x24049810303b2 0x1060418043003a) (w 0xd5402f81d70859 0xd8411085e90606 0xcfc1b9860f05e6 0x27c2e382fb01ae)) (q (w 0x2741448089003a 0x24c00480830082 0x8d4042404b8206 0xd8411080430096) (w 0x10404e801d013e 0x19404981030106 0x2600480890126 0x16c42c783b304b5)))))) (q (q (q (q (q (w 0xe2c05b80c8803b 0x40c0498009081a 0x10604081ae8013 0x10e1ae865b06bd) (w 0x12e13e86f303d1 0x17e23084cf05b5 0x19e23e8489055d 0x842041c0350e99)) (q (w 0x8cc2578023088e 0x754108408584b6 0x52c0a481a2810f 0x119c33d82a68127) (w 0xa6c2d4409985a6 0x3c0e18168813b 0x2be28c85a88147 0x117c01880b107e1))) (q (q (w 0x8441148135091a 0x96c25781d5041a 0x21e03d80868193 0xf0406bc46709d5) (w 0x36e233849a81b3 0x168206ec11f0b59 0xfc206fc07b02ee 0x15ea075c1750e5e)) (q (w 0xd8c03340f786a2 0xa6c07982bf000e 0x96c23f838506fe 0x99426f822f05de) (w 0x1242033c22d0632 0xc82085c17108ca 0x15ea08fc3c3089a 0x4a41ef413f8a12)))) (q (q (q (w 0x1dc0784149810e 0x5462ca85a08297 0x20e119808304f9 0x20e041807708cd) (w 0x16a20a9c03d05b9 0x4ec1c641598666 0xbac22883930486 0x54209dc0a7086a)) (q (w 0xa820a8c06d00f6 0x17c415041698c6a 0x5c02f417f86e2 0x5fa00bc23105da) (w 0x1a1a02fc0430562 0x1e40ca417f8656 0x136414182a908d6 0xc520c0c26509be))) (q (q (w 0xc417c818d86ce 0x8bc1f080e7006a 0x1c22073c0090b42 0xdec084837f06ce) (w 0x13641cb839501ce 0x1684154826509be 0xbc407341098012 0x18da073c3af05aa)) (q (w 0xd0c0798315000a 0x2620c7c34506ce 0x39c17c82d700f2 0x98c278826509be) (w 0xb5c0c780090b42 0x11c400485a10616 0x84c0f4826309e2 0xdaa03cc26509be))))) (q (q (q (q (w 0x3cc1c7803108ce 0x136a018c4d908e2 0x5c26a84d109ae 0xaa407180e50e9a) (w 0x52a00bc0090b42 0xe7c2d44035806a 0x38e057827c8133 0x244073c0190af5)) (q (w 0x99423880df01c2 0x2462c780e30b32 0x244079c00f0b05 0x150400280c88123) (w 0x8cc13e839d0422 0x11b4132847101c2 0x620a5c1d504c6 0x1e5c2bd817107de))) (q (q (w 0xe040c3826508e2 0xc6c0098461091e 0x166405a84c900ee 0x2441e5814b0b52) (w 0x24600785830b1e 0x131400c813f0b61 0xd6c34883a30b8e 0x11d41a483130abe)) (q (w 0x1b403d85a103aa 0x144064413f8b1e 0x14442398035027e 0x98c12d831708e2) (w 0x3c2c781d504ca 0x14604883cb01c2 0xd6c2e380bd0d51 0x75409b84750626)))) (q (q (q (w 0x11cc13185110b12 0x5ac06b40bd84b6 0x14241a78421077a 0x98c28881d50722) (w 0x168405e854a8193 0x384036807b00e2 0x4d205ec0510122 0x1422f848d0192)) (q (w 0x93410880110452 0x11b405e823304fa 0x1442c481d504c6 0x6407b40058796) (w 0x2442ca80a701be 0x1b403d85a1000a 0xf0c2b140518b32 0x24604880bd8032))) (q (q (w 0x14048825d0af5 0x167a002c59900a2 0x3ca028c58f0f0e 0x2bc0774005800a) (w 0x18cc011826508e2 0xf44002807b0b42 0x14036807b0b42 0x147a064c0e30123)) (q (w 0x14dc04240d782ea 0x1411980230cc6 0x14ba042c0910192 0xc5c2af83a100d2) (w 0x75405482dd05ea 0x384007858f0b62 0x9f401180a70cc6 0x24406480050466))))))) (q (q (q (q (q (q (w 0x1a607980850af6 0xbfa042c3290d81 0x13ac2d883bf02da 0xc143a6866305a2) (w 0xed425e80230066 0xf2c05e857b035a 0x168403480f3000a 0xd2c12040918b1e)) (q (w 0x1c941b080f30102 0x1a419286c100da 0xb3a048c091000a 0x262064c1290e62) (w 0x3cc2d0807b0122 0x1b404240918b1e 0xd84079806901ae 0x1600280910e4a))) (q (q (w 0x32034c32706b5 0xa242c083b70566 0x2840b0815d0602 0x360328119013e) (w 0x10c2042c3750595 0x292048c05d00b6 0xd84313827900ca 0x4840ad8175052e)) (q (w 0xf6434283df0246 0x160c00481030e06 0x884032c00f000a 0x1ec043820d0252) (w 0x1684131846d0792 0x3c00285830012 0xc642d440998b1e 0x27e03d82a306fe)))) (q (q (q (w 0x7dc34383f307a9 0x1084097812b0626 0x11b42888087084a 0x1ec0ea8263049a) (w 0x160c00485a10b1e 0x1400787810772 0x52204cc0990af6 0x242d0826308da)) (q (w 0x29600780050b06 0x2941dc87ab0b51 0x242d082630a22 0x163c00780050b06) (w 0x16840078583013e 0x26404fc0050012 0x7c01e87488133 0xf2421283130d0e))) (q (q (w 0x21c09480650772 0x93423685110442 0x1ec07081d504c6 0x242d0800f0b06) (w 0x7e2c78099000a 0x27a032c3b9098d 0xfcc0d2401f803e 0xa5a04cc25b093e)) (q (w 0x27e0dc819d043a 0x2641de81f70841 0x1d34275809f09ce 0x884043812f0256) (w 0x11b4288849f08e6 0x98c12d824d01ca 0xf2c07081d50286 0x3c2c1807b0206))))) (q (q (q (q (w 0x7c00280090b42 0x194342401f8b1e 0x21c0948223038e 0x11b428884730442) (w 0x754131825b049a 0x3c2c1807b0206 0x142c780090b42 0x15d200fc01f0af6)) (q (w 0x1d340b3846509d6 0xe0425f810d0492 0x11cc131851103aa 0x912032c12f04b6) (w 0x27c032828101ca 0x96c239849f0206 0x75403d824d0442 0x1684131846d010e))) (q (q (w 0x19600785830012 0xa5c28b8239024d 0x2c02780d50036 0x3942dd801c8017) (w 0x1adc0be401b8af6 0xee400586270482 0x1c9c168838903fa 0x741d183a10372)) (q (w 0x1ec08180e50946 0x242d082050d06 0x15ec00780050b06 0xc8a005c01f01fe) (w 0xfc401182dd053a 0x242d0807b0016 0x2e00780050b06 0x2c0a983a10945)))) (q (q (q (w 0x5b42d8400b803e 0x2f41bb857b01fe 0x7c2af80a904d2 0x6c01583f08133) (w 0x3842bd80ff0736 0x2f400485a100f6 0x142c180990016 0x372005c01f001e)) (q (w 0xefc028401b816a 0x1a0c1e5879109d2 0xae03d83f1040a 0xaa028c22109c9) (w 0x242d085b10036 0xe5c0c6401b8b06 0x3ac2d48213045e 0x137c0c9858b05a2))) (q (q (w 0xbc01983c304ca 0x2bc2bd807b07e2 0x3c2c1857b0036 0x7c00280090b42) (w 0x6e00c800b8016 0x79c14b82010855 0x71409c81270906 0xf0c01e81c9036a)) (q (w 0x67c00680888057 0xf0c04880850056 0x40c070800b0036 0x2e00f80050012) (w 0x3c2c1815f0af5 0x84412381a8801b 0xb8415087030252 0x1ec05380e50c96)))))) (q (q (q (q (q (w 0x96c24f826308da 0xfc200dc0090b42 0x38400d802b8ac2 0x16841e1857b00f6) (w 0x1408f85830012 0x3c00f800d0016 0x384057802a8037 0x1684007858300f6)) (q (w 0x15ec00580050012 0x4a4111401b8036 0x11b412682110442 0xf612d847304c6) (w 0x6a044c2210ee5 0x284313401b8032 0xc4c02e8057050e 0x83c0e782210b6a))) (q (q (w 0x98c26c846d0422 0x214148812904ca 0x160c03d81030036 0x1400485a1001e) (w 0x162c7800b003e 0x160c0328131010d 0x2e00780090b42 0x6e0de81bb0ca1)) (q (w 0x21a006c0190019 0x98c23684c90cde 0x7e03d83f10046 0x18da02bc0050b5d) (w 0x1dc0998233000e 0x1922003c26309e2 0x1de42318221025a 0xd412f8267052e)))) (q (q (q (w 0x33c12481c90236 0xb8c0b284bb0b32 0x157c053864b01ea 0x3c2c181d50152) (w 0x99423880a3078e 0x96c239826308da 0x2041fd80fc806b 0x41c2ca857900da)) (q (w 0x8c332406581c2 0x168403d83b5005a 0xf041e7812900ca 0x16fc003874d09d6) (w 0x98c23884f1006a 0x3c2c180af04ca 0x29c00683ef000a 0x42a003c057016a))) (q (q (w 0xe042648013030e 0x23c1af40138006 0x4c08383250772 0x13c403685a101de) (w 0x98c13e807b08e2 0x3c2c185af04ca 0x340cd83ef000a 0x4c2c1402d800e)) (q (w 0x99413e847101de 0x66c00683ef001e 0xf043744013800e 0x20c29d84eb0e92) (w 0x98c2788141056e 0x99423880ef0046 0x93a01ac00f0b06 0xa8c0b286370412))))) (q (q (q (q (w 0xd42cc80430cfe 0x16a42df807b0b42 0x3bc01185830b5e 0x9f423884f100da) (w 0xb4009826504c6 0x341f78005001e 0x1bd41084007800e 0x51c14b401384ba)) (q (w 0x88408e83530372 0x14e4074852b02ca 0x6fc10885d10c92 0x3c05a85cb0b56) (w 0x127c131846d0af6 0x75400283c704b6 0x91c00d8284805b 0x198c009859b006b))) (q (q (w 0x8cc12e80230066 0x11b405380b102a2 0x4e12d849f04c6 0x6f410582250f11) (w 0x7741a9824702ce 0x98c23680e900ee 0x3c00285ab0b96 0xcc01a4043816a)) (q (w 0x16ac02182330422 0x3c05a80b10b96 0x96c24f826308da 0x1c5c11e4035800a) (w 0xd4c20181b90b8e 0x1744074855f02ca 0x3405380a9005a 0x14ec013825b093e)))) (q (q (q (w 0x8841e385af037e 0x1c42a7806d0c92 0x21c2d081d507d2 0x11b4007857b012a) (w 0x118a013c00504c6 0x7d40b3877d0f0a 0x3bc1c084c9005e 0x75432483e9004e)) (q (w 0x98c236826508e2 0x14003857b012a 0x4c01a4027801e 0x1682009c005001e) (w 0x1664036802300be 0x9f407784bd063a 0x11c4013801306a2 0x15ec006800f04ca))) (q (q (w 0x1e0078583000e 0x12ea009c2a90061 0x15ec01e81c90e3e 0x40c1e381d50016) (w 0x11b42c185a100f6 0x9e007800904c6 0x168400b82a90381 0x5fc2cc40178012)) (q (w 0xde41f780a7002e 0x99403d8012802f 0x5c1f880230cca 0xde42c185a100f6) (w 0x2413184f10b5e 0x140068027001e 0x2bc00f4013800e 0x160c2d0800b0af6)))))))) (q (q (q (q (q (q (q (w 0x24131846d0026 0x83a005c00f000e 0x59409483770112 0x98c23681b3036a) (w 0x724024853a802f 0x3c2c18103002e 0x53432840178046 0x83c15d80d902ce)) (q (w 0x254019802f0036 0x13c400b857b07d2 0x98c00583f108da 0xfbc00985af015e) (w 0x168403d8005001a 0x3c00385830012 0x1e0f984a4800b 0x83a002c0050b1d))) (q (q (w 0x4c40198211000e 0x6f425040078022 0x7741a981db030a 0x11940b9400b81ca) (w 0x7741a98015030a 0x3c2006c07701d2 0x11fc25780ed000e 0x460028570800f)) (q (w 0xb7c07d4013842a 0x142c27340158186 0x10142bd85bb02da 0x163c00a87870b62) (w 0x96c24f80050ae2 0x4e00982050d06 0x10d40f5845d02ad 0x5e2c780050ae2)))) (q (q (q (w 0xb3c15187310b5d 0x8ac10d8129057a 0x1684313854f04c2 0x74c2af8191016e) (w 0x15c42c785a9002e 0x136425785110026 0x14132825b04c6 0x1682009c00f0b06)) (q (w 0x6242a786df0dee 0xd8411282290456 0xa4c2248313065a 0x7542df843508ea) (w 0x1484288858f0b5e 0x89c13185050a2a 0xe43a440178022 0xff42a7401b8976))) (q (q (w 0xe2c2d08251003f 0x142b8858f03aa 0x13ac3b8808c804f 0x99c18985a1077a) (w 0xcf423a827f0842 0x12bc0ea83cb086a 0x16a4131851104b6 0x9c00b83ef0b1e)) (q (w 0xf343c3813a802f 0x642bd816d0826 0x98c29085110b1e 0x5c2d88013044e) (w 0xaa410d801e802f 0x16642d7838b0b42 0x9e0c884f8803f 0x18dc2bd81290035))))) (q (q (q (q (w 0x9c2d082a90cea 0x16bc2cc85bf003e 0x99413184d909e2 0x6e00880170026) (w 0x3ec02d805d0b69 0x4400b801b089a 0x5b42dc83cc802f 0x15c42c780190af6)) (q (w 0x5c2d88013000a 0x1e02009c00f0b06 0x16ba00bc2e30d1e 0x8d200dc3610e4a) (w 0xf1c14586610c4e 0x102a00bc113002e 0x157c0ea80170a4e 0x4c008810f0b1e))) (q (q (w 0x5b405682ba802f 0x157c00c857b0b76 0x4408a810f0b1e 0x5e00980170b62) (w 0x5c00984ed0021 0x16a404583a88023 0xaf41b0862703a6 0x157c089858f0b5e)) (q (w 0x142b88661021e 0xc4c03a821e802f 0xad42be85a10c4e 0x74c26c85a9023e) (w 0x153c2c7801704ca 0x15c4087855f0226 0x460088013000a 0x4ac0e8818b0ca5)))) (q (q (q (w 0xbd40238029004a 0x5b4113801d0576 0x157c3c382690b1e 0x43c2bd85bb0a76) (w 0x15c42c78019022a 0x4c00280110b62 0x4600d8626800b 0x15ea009c19b0289)) (q (w 0x66c022401782f6 0x6e0cd85128033 0x13ea00ec19b0c39 0xb942bd401f8336) (w 0x9e2f9857a804b 0x140a014c19b0b45 0x66c0c1402d8336 0xd62ed857a8063))) (q (q (w 0xb9a01cc5230af5 0x5542bd403d8336 0x11617b857a8087 0x15ea023c76b0af5) (w 0xe1c2bd404981f2 0x17e213857a80af 0x15ea032c19b0b75 0x242d040758db2)) (q (w 0x1600280f28103 0x6aa041c2a30191 0xfc38240858262 0x984041821a807f) (w 0x136412d84af0456 0x8fc002408384ca 0x141e38046810f 0x1406380448113)))))) (q (q (q (q (q (w 0x1e1c12540898112 0x108c002408d8b5e 0x22604480e6811f 0x12046c08d0b61) (w 0x9b4002409183c6 0x27e0bc80048133 0x1200bc0170009 0x31c00240a383de)) (q (w 0x2a605f8004814b 0x12056c0c50009 0x30400240af84aa 0x2d613880048163) (w 0x1205bc0bb0009 0x94c00240bb84b2 0x2fe3128004817b 0x12060c6b50009))) (q (q (w 0x1c34002401b8036 0x31633e80048187 0x12063c3d30009 0x159400240c98556) (w 0x35622b8004819f 0x1206cc58d0009 0x9400240dd8d46 0x9e0138004804b)) (q (w 0x1206fc40d0009 0x125400240e1882a 0xa6014800481c7 0x12072c48b0009) (w 0x1cc00240eb8f6a 0x3b60ef800480e7 0x1205cc0b90009 0xc4002402d805a)))) (q (q (q (w 0x3c638a80048063 0x1201ac0350009 0x121400240398072 0x3de358800481e7) (w 0x1201ec03d0009 0x10c00240f98a52 0x3f62a480048087 0x1207fc55d0009)) (q (w 0x21c0004045808a 0x11e02380048003 0x12024c0490009 0xcdc00241078f9a) (w 0x43616180048217 0x1202bc0570009 0x21c006400580be 0x1e0438006801b))) (q (q (w 0x3b2005c0870015 0xdf42c2405f816a 0xf1c02380e6810f 0x5e00b80e6808f) (w 0x39a023c047018e 0x11fc0778023000a 0x11c2b880a704b6 0x8c024806e800b)) (q (w 0x24040807b07e2 0x160c02380a7000a 0x9a002c0890ae2 0x3bc1e780230252) (w 0x96c135847f0bc6 0x29c07380250772 0x1e2013c5bf0b5e 0x9c04081090302))))) (q (q (q (q (w 0x16bc2d480050b32 0x22402380a70ae2 0x961e38024800b 0xe2002c00f0009) (w 0x141e380e7015a 0x9430c8042804f 0x9430c806e804b 0xe60028057004e)) (q (w 0xaa4082831903fd 0x16bc2d485b10b32 0x98c26b85110b06 0x9c01285a10072) (w 0x112012c00500ae 0x39c01280050162 0x21c2c34005801e 0x9e06e8126804b))) (q (q (w 0x11c4077800304f9 0x1ec1bf400384ca 0x16842d485830632 0x39419580588073) (w 0xd403a80e08087 0xfb2002c017000a 0x140734017829e 0xd631f8158800b)) (q (w 0x15bc2ab83990221 0x2d412f82cc808b 0xc5a023c3c70e3e 0x73c04f81270a2e) (w 0xaea023c0470176 0x594023809500ca 0x11e0b28005011a 0x16bc2c1856103b9)))) (q (q (q (w 0x11e0238165000a 0x12602383c70191 0x15e1b783f50b59 0x15c14a83930189) (w 0x3cc078825f0036 0x6e0028049008e 0x3ba023c1a10421 0x9942388233001a)) (q (w 0xcbc1788298801b 0x106417584e907ce 0x10840dd8411077a 0x141421a847500aa) (w 0x98c288846d044e 0x26404880ba8093 0x7b41a3401b8036 0xcb40c4840f0822))) (q (q (w 0x11d42d382930126 0xaea02ac43507c6 0x18540d240578262 0x1ac050405984d6) (w 0x5a411c811d0b8e 0x166c29e85510be2 0x1ae110807e80cb 0x184029804d06b5)) (q (w 0x26409280f5015e 0x1c42d0806500d6 0x89c28a83c7097a 0x9f4036833906a2) (w 0x99423880ef0046 0x136002801b014e 0x3d40b2800100a9 0x3bc017804d0b0a))))))) (q (q (q (q (q (q (w 0x6c05383c70006 0x99423881f1024a 0x89c29085150a0a 0x98c288826b0c2a) (w 0x153a000c571000a 0x58c030835b012e 0x1ac14b83eb0026 0x27c09380570372)) (q (w 0x89c28a80f102ca 0xc05e81468007 0x1c42d085af078e 0x9f40368001097a) (w 0x6c053826508e2 0x3c2001c583000a 0x19642aa4013828e 0x15c09386790a2e))) (q (q (w 0x15cc0b280bd013e 0x159c00982270a2a 0xf1c00280010006 0xd042d840018036) (w 0x16bc098826b0bc6 0xc22001c0050002 0x13c401286b70342 0x11bc102868304c6)) (q (w 0x15fc01185870b0a 0xc2b3835101de 0x4053825b08fe 0xc1a000c0050036) (w 0xe12d847f097a 0x8ca009c01f0009 0x122012c5a100f6 0xd8411a8225040e)))) (q (q (q (w 0x8cc03680690093 0x9400283ef0796 0xcec2d440258002 0x99426984f5061a) (w 0x45c0e780f6809b 0xc4c026859708ea 0x137c1ae835b0546 0x124131851104ca)) (q (w 0x8cc03b806d07de 0x96c23f80ef014e 0x94119807b0b42 0x15c400080050796) (w 0x9439d8004804b 0xf400240258ae2 0x5bc1ca80da8093 0x16c41e685a90df2))) (q (q (w 0x1dc11385210092 0x432024c0050466 0x34412f855b0232 0x152c17584510726) (w 0x29c024859d0722 0x11c411980ef00e2 0x1584113852104ca 0x962b88005004a)) (q (w 0xee418984350519 0x1ec2d080130d82 0x35a009c23300da 0x132a024c72506c2) (w 0x168404e8039057e 0xc07486630092 0xbc01182fd0796 0x1401280130066))))) (q (q (q (q (w 0x11c1fb40338002 0xc1401682d1039e 0x96c2578023000a 0x29c20482050d06) (w 0x8c00180e90b62 0x401280130066 0x600785830ae2 0x4a438183fb01c5)) (q (w 0x73c08682110746 0x2a4083808f016a 0xe12001c5830206 0xc2af8599019a) (w 0x994238858300f6 0x89c290825b095e 0xe00280010102 0x2cc1b183350549))) (q (q (w 0x16a4187843500ce 0x160c03d80390b32 0x24040826509b2 0xf2c00080030027) (w 0xe002803d000a 0x400183cb0025 0x1cec1f84003800a 0x4040858300f6)) (q (w 0xc00d80a7000a 0x34c37c4003801e 0x8c33185b106de 0x89c29080cd07e2) (w 0x3c2c1807b0abe 0x4e00180010102 0xacc01f83c90039 0x2a405a810d0746)))) (q (q (q (w 0x408180050026 0x16ba009c003001e 0x3c2d880950682 0xf1c38f826309e2) (w 0x4e00180050026 0x191c2af80ab0459 0xf7200ec0810b52 0x8840948297002e)) (q (w 0x73c0ec824d0422 0x160c08180f7021a 0x96c25780b5001e 0x3c2c1807b016e) (w 0x3c01c82a30102 0x40098009003a 0x16fc04a83b0802f 0xcc41cb82d90b5e))) (q (q (w 0xa6c2348453057e 0x99426f80390b52 0x1ec1f8802f0012 0x29c040800f0b06) (w 0x4c00b800f0036 0xc17e8001000a 0x16c08040018ae2 0x13ba001c0050032)) (q (w 0x4e00080050032 0x5e039801901a9 0x6e2d0862708f1 0x76002805b0059) (w 0x37a012c79d0431 0x4009802d822a 0x1d7c1ed804e8027 0xeac0e6829d0572)))))) (q (q (q (q (q (w 0x180406081270042 0x17402d80990d52 0x30c08a80fb019e 0x8600280170172) (w 0xb1c12f827b0529 0x8400180190176 0x5c009801b0172 0xe0028001001e)) (q (w 0x1684002800f06ad 0x1400b80130006 0xf400d40038002 0x140018013002e) (w 0x4058800f0002 0xa3c03180ba8007 0x77415640138d82 0x3240b280590b06))) (q (q (w 0x143c0118013078e 0x1404580df0202 0x4e0008003001e 0x69c15684170f61) (w 0x96c24f8583012a 0x404011826309e2 0x16c400f803b0116 0x400280130792)) (q (w 0x2009c003001e 0x38a009c0130162 0x561718015051e 0x11a41b483650049) (w 0x137c2d4854f0632 0x168417e826508f2 0x5403e864707de 0x2e4001800f0026)))) (q (q (q (w 0x198421740038002 0x3ec00785a10b06 0xc1138515003a 0x2c4000807d0026) (w 0x1c12d40018002 0x4e038854e8007 0x42a00ac3bb046d 0x166a00bc0010786)) (q (w 0x412d825d000e 0x4f42a74019800a 0x3c2c18599000a 0x1c406b401b8ae2) (w 0x153c00d83cb0022 0x4600785830ae2 0x96c2d78013000d 0x1e0088001000a))) (q (q (w 0xe00080030009 0x11b4278809b0ad9 0x15cc13180150456 0x4400280070a8a) (w 0x5da003c00f0b06 0xb425d40118002 0x153c115809a8027 0x11b427880110b5e)) (q (w 0x16ba008c00504c6 0x5c00ac54f002a 0x4600280110b42 0x6e1e2800101f1) (w 0x1c1ff8013000d 0x1e008801b0002 0x1684008c0830a9d 0x168400a80070c4e))))) (q (q (q (q (w 0x3c2c18005000e 0x1400b8356800f 0x4e003800f0102 0x20400486270021) (w 0x1e00780070b06 0x400383c50215 0x1ec00c40078026 0x1ec00140098b42)) (q (w 0x102001c5830b5e 0x10c06c40118002 0x4e05280010146 0x2400b8011000d) (w 0x3c00b85710b06 0x1ec055802a8013 0x2a008c0810b52 0xfa41f8836d03e6))) (q (q (w 0x1ec01b85af0b7e 0x160c0408001000a 0x242cc8571001e 0x191c01a4009802e) (w 0x2e00980090ae2 0x59405380ff004d 0x145c2cc83cd06a2 0x4002800b016a)) (q (w 0x4c0048571000e 0x32c00880448017 0x16c432386890abe 0x188c13284df0b06) (w 0x14007800b040a 0x3aa004c0130012 0x2ec09381cf00a2 0x145c08e800101fa)))) (q (q (q (w 0xe142cc4011800e 0x20403d8011014e 0x12bc13284710b06 0x14007800b04b6) (w 0x12ec2b88009016a 0x2e08980be8013 0xc2004c009000e 0x5c00080050e72)) (q (w 0x15c428e85a88023 0x11c42d0855f0b06 0x24007801104ca 0x2dc01840118026) (w 0x400280170022 0x8c2f885c68023 0x16a431f800d0096 0xfbc2b885830b5e))) (q (q (w 0x191c0078011000a 0x2600380090026 0x4400483c501f1 0x402f40098002) (w 0x15c2004c009001b 0x242d0800f0006 0x10cc01440038022 0x1400b85b10582)) (q (w 0xee41eb40098002 0x7a404283e90626 0x16a42df863f00f6 0x20400085710b5e) (w 0x14323800f0b06 0x4c00186470012 0x3800b001a 0x0))))))))) (w 0x0 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  intro h40 h48 h55 h59 h61 h67 h69 h73 h95 h96 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u56 := (R (R (R Z4137 u48 48) u112 112) u120 120)
  have u60 := (R (R (R Z4139 u48 48) u112 112) u124 124)
  have u62 := (R (R (R Z4140 u48 48) u112 112) u126 126)
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R u82 Z1332 82),(R (R Z2750 u119 119) u125 125),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨(R u73 Z542 73),(R u63 Z1571 63),Z3472,(R u73 Z542 73)⟩,⟨(R (R Z776 u95 95) u111 111),Z1997,Z3809,(R (R Z776 u95 95) u111 111)⟩,⟨(R (R Z1074 u69 69) u81 81),(R Z2297 u61 61),Z4040,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1394,(R (R Z2934 u59 59) u61 61),(R (R Z298 u66 66) u69 69)⟩,⟨Z614,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3553,Z614⟩,⟨(R u82 Z906 82),Z2096,Z3873,(R u82 Z906 82)⟩,⟨Z1141,Z2362,(R (R Z4115 u48 48) u112 112),Z1141⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1452,(R (R (R Z3012 u114 114) u124 124) u126 126),(R (R Z347 u67 67) u69 69)⟩,⟨(R u73 Z656 73),(R u40 (R u34 Z1810 34) 40),Z3632,(R u73 Z656 73)⟩,⟨(R (R Z966 u67 67) u81 81),Z2171,Z3915,(R (R Z966 u67 67) u81 81)⟩,⟨(R u56 Z1198 56),(R (R (R Z2513 u17 17) u33 33) u50 50),(R u56 Z1198 56),(R u56 Z1198 56)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z1506,Z3321,(R u73 (R u65 Z450 65) 73)⟩,⟨Z724,Z1886,Z3745,Z724⟩,⟨(R u82 Z1012 82),Z2223,Z3955,(R u82 Z1012 82)⟩,⟨Z1265,Z2647,Z1265,Z1265⟩⟩⟩,⟨⟨⟨Z184,Z1355,(R u62 (R u56 Z2755 56) 62),Z184⟩,⟨(R u73 Z550 73),(R u128 (R u96 Z1645 96) 128),Z3495,(R u73 Z550 73)⟩,⟨Z782,(R (R Z2010 u111 111) u119 119),Z3829,Z782⟩,⟨(R u18 Z1087 18),Z2307,Z4053,(R u18 Z1087 18)⟩⟩,⟨⟨Z306,(R u60 Z1403 60),(R (R Z2959 u123 123) u125 125),Z306⟩,⟨Z621,Z1763,Z3574,Z621⟩,⟨Z917,(R u73 Z2106 73),Z3881,Z917⟩,⟨(R Z1155 u55 55),(R (R Z2379 u112 112) u126 126),(R (R Z4124 u48 48) u112 112),(R Z1155 u55 55)⟩⟩,⟨⟨(R u40 Z362 40),(R Z1469 u61 61),(R (R u60 (R Z3093 u59 59) 60) u64 64),(R u40 Z362 40)⟩,⟨Z671,(R u98 Z1829 98),Z3642,Z671⟩,⟨(R u18 Z972 18),Z2179,Z3924,(R u18 Z972 18)⟩,⟨(R u96 Z1216 96),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u96 Z1216 96),(R u96 Z1216 96)⟩⟩,⟨⟨Z498,(R u62 Z1510 62),Z3328,Z498⟩,⟨Z735,(R (R Z1903 u69 69) u97 97),Z3773,Z735⟩,⟨Z1032,Z2232,Z3965,Z1032⟩,⟨(R u73 Z1273 73),(R u60 (R u56 Z2665 56) 60),(R u73 Z1273 73),(R u73 Z1273 73)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z1367 u59 59),(R u62 (R u56 Z2768 56) 62),(R u1 Z205 1)⟩,⟨Z565,(R u96 Z1649 96),Z3524,Z565⟩,⟨Z808,(R u56 (R u40 Z2027 40) 56),Z3837,Z808⟩,⟨(R u82 Z1108 82),(R (R Z2328 u111 111) u125 125),Z4059,(R u82 Z1108 82)⟩⟩,⟨⟨Z315,(R Z1415 u32 32),(R (R Z2964 u123 123) u125 125),Z315⟩,⟨Z632,Z1777,Z3582,Z632⟩,⟨Z935,(R u34 Z2128 34),Z3885,Z935⟩,⟨(R (R Z1177 u95 95) u119 119),(R u63 Z2398 63),(R (R Z4136 u48 48) u112 112),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z1478,(R (R u62 (R Z3199 u61 61) 62) u64 64),(R u73 (R u65 Z434 65) 73)⟩,⟨Z681,Z1852,Z3683,Z681⟩,⟨(R u82 Z998 82),(R Z2195 u59 59),Z3934,(R u82 Z998 82)⟩,⟨Z1236,(R (R Z2619 u55 55) u59 59),Z1236,Z1236⟩⟩,⟨⟨Z518,(R u96 Z1529 96),Z3337,Z518⟩,⟨Z749,(R u40 (R u34 Z1916 34) 40),Z3787,Z749⟩,⟨(R Z1046 u17 17),Z2253,(R (R Z3972 u48 48) u112 112),(R Z1046 u17 17)⟩,⟨Z1288,Z2710,Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z1389 u95 95) u123 123),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R u1 Z213 1)⟩,⟨Z610,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3539,Z610⟩,⟨(R u96 Z815 96),Z2076,Z3860,(R u96 Z815 96)⟩,⟨(R u82 Z1120 82),(R u62 Z2339 62),(R (R Z4105 u48 48) u112 112),(R u82 Z1120 82)⟩⟩,⟨⟨Z334,(R u96 Z1432 96),(R u62 Z2971 62),Z334⟩,⟨Z647,(R (R Z1794 u67 67) u97 97),Z3595,Z647⟩,⟨Z950,(R u98 Z2154 98),Z3908,Z950⟩,⟨Z1182,Z2488,Z4159,Z1182⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R (R Z1496 u95 95) u125 125),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),(R u73 (R u65 Z443 65) 73)⟩,⟨Z719,(R Z1875 u33 33),Z3722,Z719⟩,⟨(R u82 Z1008 82),(R Z2218 u111 111),Z3945,(R u82 Z1008 82)⟩,⟨(R (R Z1259 u9 9) u17 17),(R (R Z2642 u119 119) u123 123),(R (R Z1259 u9 9) u17 17),(R (R Z1259 u9 9) u17 17)⟩⟩,⟨⟨Z530,(R Z1551 u126 126),Z3462,Z530⟩,⟨Z755,(R u98 Z1948 98),Z3801,Z755⟩,⟨Z1058,Z2276,Z4017,Z1058⟩,⟨(R u82 Z1316 82),(R (R Z2726 u55 55) u61 61),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1337,(R Z2751 u125 125),(R u1 Z99 1)⟩,⟨Z544,(R u63 Z1572 63),Z3488,Z544⟩,⟨Z777,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3823,Z777⟩,⟨Z1076,(R Z2299 u61 61),(R (R Z4041 u48 48) u112 112),Z1076⟩⟩,⟨⟨Z300,Z1397,(R (R Z2935 u59 59) u61 61),Z300⟩,⟨Z616,Z1746,Z3559,Z616⟩,⟨(R u82 Z907 82),(R u73 Z2097 73),Z3874,(R u82 Z907 82)⟩,⟨(R Z1151 u55 55),Z2364,Z4118,(R Z1151 u55 55)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z1453,(R (R (R Z3017 u114 114) u124 124) u126 126),(R (R Z348 u67 67) u69 69)⟩,⟨(R u73 Z657 73),(R u40 (R u34 Z1811 34) 40),Z3635,(R u73 Z657 73)⟩,⟨(R (R Z967 u67 67) u81 81),Z2172,Z3918,(R (R Z967 u67 67) u81 81)⟩,⟨(R u96 Z1210 96),Z2525,(R u96 Z1210 96),(R u96 Z1210 96)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u62 Z1507 62),Z3323,(R u73 (R u65 Z452 65) 73)⟩,⟨Z725,Z1892,Z3756,Z725⟩,⟨Z1021,(R u60 Z2226 60),Z3958,Z1021⟩,⟨(R u73 Z1267 73),(R u60 (R u56 Z2652 56) 60),(R u73 Z1267 73),(R u73 Z1267 73)⟩⟩⟩,⟨⟨⟨Z185,(R Z1363 u59 59),(R u56 Z2757 56),Z185⟩,⟨(R u73 Z551 73),(R u96 Z1646 96),Z3496,(R u73 Z551 73)⟩,⟨(R (R Z803 u32 32) u48 48),(R u56 (R u40 Z2014 40) 56),Z3830,(R (R Z803 u32 32) u48 48)⟩,⟨Z1100,(R (R Z2323 u111 111) u125 125),Z4054,Z1100⟩⟩,⟨⟨Z308,(R u60 Z1404 60),(R (R Z2960 u123 123) u125 125),Z308⟩,⟨Z622,Z1764,Z3575,Z622⟩,⟨Z922,(R u73 Z2109 73),Z3882,Z922⟩,⟨Z1156,(R (R Z2381 u112 112) u126 126),Z4127,Z1156⟩⟩,⟨⟨Z385,(R Z1470 u61 61),(R (R u60 (R Z3094 u59 59) 60) u64 64),Z385⟩,⟨Z674,(R u98 Z1839 98),Z3651,Z674⟩,⟨(R u18 Z981 18),Z2183,Z3928,(R u18 Z981 18)⟩,⟨(R u96 Z1222 96),Z2594,(R u96 Z1222 96),(R u96 Z1222 96)⟩⟩,⟨⟨Z501,(R u62 Z1519 62),Z3331,Z501⟩,⟨Z745,(R (R Z1904 u69 69) u97 97),Z3774,Z745⟩,⟨Z1037,(R u60 Z2233 60),Z3969,Z1037⟩,⟨Z1274,(R (R (R Z2694 u114 114) u120 120) u124 124),Z1274,Z1274⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1369,Z2789,(R u1 Z206 1)⟩,⟨Z572,(R u128 (R u96 Z1650 96) 128),Z3527,Z572⟩,⟨(R u96 Z809 96),Z2064,Z3854,(R u96 Z809 96)⟩,⟨(R u82 Z1109 82),Z2329,Z4060,(R u82 Z1109 82)⟩⟩,⟨⟨Z317,(R u96 Z1421 96),Z2965,Z317⟩,⟨Z633,Z1778,Z3589,Z633⟩,⟨Z937,(R u98 Z2145 98),Z3886,Z937⟩,⟨(R (R Z1179 u95 95) u119 119),(R u63 Z2399 63),(R (R Z4138 u48 48) u112 112),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z1481,(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u73 (R u65 Z437 65) 73)⟩,⟨Z687,Z1854,Z3686,Z687⟩,⟨(R u82 Z999 82),(R Z2196 u59 59),Z3935,(R u82 Z999 82)⟩,⟨Z1242,(R (R Z2620 u55 55) u59 59),Z1242,Z1242⟩⟩,⟨⟨Z519,Z1532,Z3339,Z519⟩,⟨Z750,(R u98 Z1936 98),Z3789,Z750⟩,⟨(R Z1048 u17 17),Z2258,Z3975,(R Z1048 u17 17)⟩,⟨(R u18 Z1290 18),(R (R Z2721 u55 55) u61 61),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨Z287,(R (R Z1390 u95 95) u123 123),Z2912,Z287⟩,⟨Z611,(R u98 Z1735 98),Z3540,Z611⟩,⟨(R u96 Z817 96),(R (R Z2089 u9 9) u33 33),Z3861,(R u96 Z817 96)⟩,⟨Z1129,(R u62 Z2348 62),Z4108,Z1129⟩⟩,⟨⟨Z335,(R u96 Z1437 96),(R u62 (R u60 Z2977 60) 62),Z335⟩,⟨(R u73 Z650 73),(R (R Z1795 u67 67) u97 97),Z3596,(R u73 Z650 73)⟩,⟨Z952,(R u98 Z2157 98),(R (R Z3909 u48 48) u112 112),Z952⟩,⟨(R u56 Z1186 56),Z2499,(R u56 Z1186 56),(R u56 Z1186 56)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R (R Z1497 u95 95) u125 125),Z3317,(R u73 (R u65 Z446 65) 73)⟩,⟨Z720,(R Z1877 u33 33),Z3733,Z720⟩,⟨(R u82 Z1009 82),(R (R Z2219 u111 111) u123 123),Z3949,(R u82 Z1009 82)⟩,⟨(R (R Z1260 u9 9) u17 17),(R Z2643 u119 119),(R (R Z1260 u9 9) u17 17),(R (R Z1260 u9 9) u17 17)⟩⟩,⟨⟨Z531,(R u63 Z1566 63),Z3464,Z531⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1949 98),Z3803,(R (R Z773 u95 95) u111 111)⟩,⟨Z1064,Z2281,(R (R Z4025 u48 48) u112 112),Z1064⟩,⟨(R u82 Z1319 82),Z2745,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1341,(R (R Z2752 u119 119) u125 125),(R u1 Z100 1)⟩,⟨Z545,(R u63 Z1573 63),Z3489,Z545⟩,⟨Z778,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3826,Z778⟩,⟨(R u18 Z1077 18),(R Z2300 u61 61),Z4044,(R u18 Z1077 18)⟩⟩,⟨⟨Z303,(R u60 Z1398 60),(R (R Z2938 u59 59) u61 61),Z303⟩,⟨Z617,Z1751,Z3560,Z617⟩,⟨(R u82 Z910 82),Z2102,Z3875,(R u82 Z910 82)⟩,⟨(R Z1153 u55 55),(R (R Z2376 u112 112) u126 126),Z4119,(R Z1153 u55 55)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1455,(R u60 Z3091 60),(R (R Z349 u67 67) u69 69)⟩,⟨Z660,(R u98 Z1827 98),Z3639,Z660⟩,⟨(R (R Z969 u67 67) u81 81),Z2174,Z3919,(R (R Z969 u67 67) u81 81)⟩,⟨Z1211,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1211,Z1211⟩⟩,⟨⟨(R u73 Z486 73),Z1508,Z3325,(R u73 Z486 73)⟩,⟨Z726,(R (R Z1900 u69 69) u97 97),Z3763,Z726⟩,⟨Z1023,Z2227,Z3963,Z1023⟩,⟨Z1268,(R u60 Z2656 60),Z1268,Z1268⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z1364 u59 59),(R u62 Z2762 62),(R (R Z190 u66 66) u67 67)⟩,⟨(R u73 Z554 73),(R u128 (R u96 Z1647 96) 128),Z3500,(R u73 Z554 73)⟩,⟨Z804,(R u56 (R u40 Z2017 40) 56),Z3833,Z804⟩,⟨(R u82 Z1103 82),(R (R Z2325 u111 111) u125 125),Z4055,(R u82 Z1103 82)⟩⟩,⟨⟨Z309,(R u60 Z1410 60),(R (R Z2961 u123 123) u125 125),Z309⟩,⟨Z626,Z1766,Z3577,Z626⟩,⟨Z926,(R u34 Z2119 34),Z3883,Z926⟩,⟨Z1158,(R u63 Z2394 63),Z4128,Z1158⟩⟩,⟨⟨Z391,(R Z1471 u61 61),(R (R u60 (R Z3096 u59 59) 60) u64 64),Z391⟩,⟨Z675,(R u98 Z1840 98),Z3661,Z675⟩,⟨(R u18 Z985 18),(R Z2191 u59 59),Z3930,(R u18 Z985 18)⟩,⟨(R u96 Z1225 96),(R (R Z2615 u55 55) u59 59),(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩,⟨⟨Z512,(R u96 Z1527 96),Z3333,Z512⟩,⟨Z747,(R u40 (R u34 Z1906 34) 40),Z3784,Z747⟩,⟨Z1038,(R u60 Z2239 60),Z3970,Z1038⟩,⟨(R u73 Z1277 73),(R (R (R Z2699 u114 114) u120 120) u124 124),(R u73 Z1277 73),(R u73 Z1277 73)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1375,(R (R (R Z2805 u114 114) u120 120) u126 126),(R u1 Z211 1)⟩,⟨Z588,(R u128 (R u96 Z1651 96) 128),Z3536,Z588⟩,⟨(R u96 Z811 96),Z2065,Z3858,(R u96 Z811 96)⟩,⟨(R u82 Z1113 82),(R u62 Z2335 62),Z4062,(R u82 Z1113 82)⟩⟩,⟨⟨Z318,(R u96 Z1425 96),(R u62 (R u60 Z2966 60) 62),Z318⟩,⟨Z634,Z1780,Z3591,Z634⟩,⟨(R Z940 u17 17),(R u98 Z2148 98),Z3897,(R Z940 u17 17)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u63 Z2401 63),Z4153,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z1490,(R (R u62 (R Z3201 u61 61) 62) u64 64),(R u73 (R u65 Z440 65) 73)⟩,⟨Z717,Z1866,Z3706,Z717⟩,⟨(R u82 Z1000 82),Z2198,Z3937,(R u82 Z1000 82)⟩,⟨Z1248,Z2636,Z1248,Z1248⟩⟩,⟨⟨Z522,(R u96 Z1538 96),Z3341,Z522⟩,⟨Z751,(R u98 Z1937 98),Z3791,Z751⟩,⟨Z1051,(R (R Z2270 u112 112) u124 124),Z3976,Z1051⟩,⟨(R u18 Z1299 18),(R (R Z2722 u55 55) u61 61),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨Z293,(R (R Z1392 u95 95) u123 123),Z2922,Z293⟩,⟨Z612,(R u98 Z1736 98),Z3542,Z612⟩,⟨(R u96 Z820 96),Z2093,Z3866,(R u96 Z820 96)⟩,⟨Z1130,(R u62 Z2349 62),Z4109,Z1130⟩⟩,⟨⟨Z336,(R Z1444 u124 124),(R u62 (R u60 Z2978 60) 62),Z336⟩,⟨(R u73 Z651 73),(R (R Z1796 u67 67) u97 97),Z3613,(R u73 Z651 73)⟩,⟨Z961,(R u98 Z2160 98),Z3912,Z961⟩,⟨(R u56 Z1189 56),(R (R (R Z2511 u17 17) u33 33) u50 50),(R u56 Z1189 56),(R u56 Z1189 56)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R (R Z1499 u95 95) u125 125),Z3318,(R u73 (R u65 Z447 65) 73)⟩,⟨Z721,Z1880,Z3735,Z721⟩,⟨(R u82 Z1010 82),(R (R Z2221 u111 111) u123 123),Z3951,(R u82 Z1010 82)⟩,⟨Z1262,(R (R Z2645 u119 119) u123 123),Z1262,Z1262⟩⟩,⟨⟨(R u73 Z539 73),(R u63 Z1568 63),Z3465,(R u73 Z539 73)⟩,⟨(R (R Z774 u95 95) u111 111),Z1958,Z3805,(R (R Z774 u95 95) u111 111)⟩,⟨(R (R Z1070 u69 69) u81 81),Z2283,Z4034,(R (R Z1070 u69 69) u81 81)⟩,⟨(R u82 Z1323 82),(R (R Z2747 u119 119) u125 125),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z1344,Z2753,(R u1 Z101 1)⟩,⟨Z548,(R u96 Z1644 96),Z3493,Z548⟩,⟨Z779,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3828,Z779⟩,⟨(R u18 Z1081 18),(R Z2302 u61 61),Z4045,(R u18 Z1081 18)⟩⟩,⟨⟨Z305,Z1402,Z2958,Z305⟩,⟨Z618,Z1754,Z3572,Z618⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u73 Z2103 73),Z3880,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1154 u55 55),(R (R Z2378 u112 112) u126 126),Z4121,(R Z1154 u55 55)⟩⟩,⟨⟨(R u40 Z357 40),Z1464,(R (R u60 (R Z3092 u59 59) 60) u64 64),(R u40 Z357 40)⟩,⟨(R u73 Z663 73),(R u98 Z1828 98),Z3641,(R u73 Z663 73)⟩,⟨Z970,Z2177,Z3923,Z970⟩,⟨(R u96 Z1213 96),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u96 Z1213 96),(R u96 Z1213 96)⟩⟩,⟨⟨Z497,(R u62 Z1509 62),Z3327,Z497⟩,⟨Z729,(R (R Z1901 u69 69) u97 97),Z3765,Z729⟩,⟨Z1025,(R u60 Z2231 60),Z3964,Z1025⟩,⟨(R u73 Z1271 73),(R u60 (R u56 Z2664 56) 60),(R u73 Z1271 73),(R u73 Z1271 73)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z1366 u59 59),(R u62 (R u56 Z2767 56) 62),(R (R Z191 u66 66) u67 67)⟩,⟨Z557,(R u128 (R u96 Z1648 96) 128),Z3521,Z557⟩,⟨(R u96 Z806 96),(R u56 (R u40 Z2021 40) 56),Z3835,(R u96 Z806 96)⟩,⟨(R u82 Z1107 82),(R (R Z2326 u111 111) u125 125),(R (R Z4056 u48 48) u112 112),(R u82 Z1107 82)⟩⟩,⟨⟨Z314,(R u60 Z1414 60),(R Z2962 u123 123),Z314⟩,⟨Z628,(R Z1769 u33 33),Z3579,Z628⟩,⟨Z934,(R u34 Z2122 34),Z3884,Z934⟩,⟨Z1167,(R u63 Z2396 63),(R (R Z4135 u48 48) u112 112),Z1167⟩⟩,⟨⟨(R Z405 u104 104),(R Z1473 u61 61),(R (R u62 (R Z3198 u61 61) 62) u64 64),(R Z405 u104 104)⟩,⟨Z678,(R u98 Z1841 98),Z3665,Z678⟩,⟨(R u82 Z997 82),(R Z2193 u59 59),(R (R Z3931 u48 48) u112 112),(R u82 Z997 82)⟩,⟨Z1235,(R (R Z2616 u55 55) u59 59),Z1235,Z1235⟩⟩,⟨⟨Z517,(R u96 Z1528 96),Z3335,Z517⟩,⟨Z748,(R u34 Z1910 34),Z3786,Z748⟩,⟨Z1039,(R u60 Z2243 60),Z3971,Z1039⟩,⟨(R u73 Z1280 73),Z2700,(R u73 Z1280 73),(R u73 Z1280 73)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1381,(R u56 (R u40 Z2878 40) 56),(R u1 Z212 1)⟩,⟨Z609,(R u96 (R Z1653 u95 95) 96),Z3538,Z609⟩,⟨Z814,Z2067,Z3859,Z814⟩,⟨(R u82 Z1115 82),(R u62 Z2337 62),Z4104,(R u82 Z1115 82)⟩⟩,⟨⟨Z320,(R u96 Z1426 96),(R u60 Z2969 60),Z320⟩,⟨(R u73 Z645 73),Z1789,Z3594,(R u73 Z645 73)⟩,⟨Z948,(R u98 Z2151 98),Z3902,Z948⟩,⟨(R (R Z1181 u95 95) u119 119),(R u63 Z2402 63),Z4155,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R (R Z1495 u95 95) u125 125),(R u63 Z3246 63),(R u73 (R u65 Z441 65) 73)⟩,⟨Z718,Z1867,Z3719,Z718⟩,⟨(R u82 Z1007 82),(R (R Z2217 u111 111) u123 123),Z3940,(R u82 Z1007 82)⟩,⟨(R (R Z1256 u9 9) u17 17),(R (R Z2641 u119 119) u123 123),(R (R Z1256 u9 9) u17 17),(R (R Z1256 u9 9) u17 17)⟩⟩,⟨⟨Z529,(R u96 Z1540 96),Z3439,Z529⟩,⟨Z752,(R u98 Z1938 98),Z3792,Z752⟩,⟨Z1053,(R (R Z2275 u112 112) u124 124),Z3978,Z1053⟩,⟨(R u18 Z1303 18),(R (R Z2724 u55 55) u61 61),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z1393 u95 95) u123 123),(R (R Z2933 u59 59) u61 61),(R (R Z296 u66 66) u69 69)⟩,⟨Z613,(R u98 Z1739 98),Z3543,Z613⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u73 Z2094 73),Z3868,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1132,(R Z2351 u48 48),Z4111,Z1132⟩⟩,⟨⟨Z346,Z1447,Z3001,Z346⟩,⟨Z654,(R u34 Z1801 34),Z3620,Z654⟩,⟨(R (R Z964 u67 67) u81 81),(R u98 Z2161 98),Z3913,(R (R Z964 u67 67) u81 81)⟩,⟨(R u56 Z1192 56),(R (R (R Z2512 u17 17) u33 33) u50 50),(R u56 Z1192 56),(R u56 Z1192 56)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z1500,Z3319,(R u73 (R u65 Z449 65) 73)⟩,⟨Z723,Z1881,Z3739,Z723⟩,⟨(R u82 Z1011 82),(R (R Z2222 u111 111) u123 123),(R (R Z3952 u48 48) u112 112),(R u82 Z1011 82)⟩,⟨(R u73 Z1264 73),(R (R Z2646 u119 119) u123 123),(R u73 Z1264 73),(R u73 Z1264 73)⟩⟩,⟨⟨(R u73 Z541 73),(R u63 Z1569 63),Z3467,(R u73 Z541 73)⟩,⟨(R (R Z775 u95 95) u111 111),(R Z1984 u55 55),Z3806,(R (R Z775 u95 95) u111 111)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2285,Z4038,(R (R Z1072 u69 69) u81 81)⟩,⟨(R u82 Z1329 82),(R (R Z2748 u119 119) u125 125),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
