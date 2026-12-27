import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 117660227125306) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 819747502366670982) (lf 1695889) (lf 68727329366077)) (node (lf 81605370651179753903570950) (lf 7852171315) (lf 66526426882121) (lf 3391803)) (node (lf 118209782210711) (lf 1414162721943142426) (lf 827491) (lf 3539313)) (node (lf 18144022421519) (lf 127007083520135) (lf 24696946792) (lf 86871887822876))) (node (node (node (lf 11208351879) (lf 117661569302606) (lf 11208351879) (lf 11208351879)) (lf 3959775243) (lf 118211795902611) (lf 3285391)) (node (lf 5570256915) (lf 31339772796967) (lf 121510733439131) (lf 3162439)) (node (lf 101715631349909) (lf 68723570860085) (lf 127558852591782) (lf 3187075)) (node (lf 18144022470673) (lf 1646729) (lf 134156727894226) (lf 10940039198))) (node (node (node (lf 5033287691) (lf 126458467762266) (lf 5033287691) (lf 5033287691)) (lf 15906218125) (lf 6241853525) (lf 3408159)) (node (lf 117108257235091) (lf 828762948696850582) (lf 14832853197) (lf 3490135)) (node (lf 32437673615371) (lf 1532063) (lf 136355079848104) (lf 85771570872336)) (node (lf 10805813393) (lf 120410416439435) (lf 139104933028083) (lf 12483584058))) (node (node (node (lf 95118293049483) (lf 138554169589866) (lf 95118293049483) (lf 95118293049483)) (lf 63225878437907) (lf 52232641470535) (lf 3408175)) (node (lf 30238650327047) (lf 136901614297257) (lf 6376087631) (lf 3408231)) (node (lf 120409073868939) (lf 1745101) (lf 1941613) (lf 85772107743256)) (node (lf 1417385) (lf 15906480269) (lf 66528306077785) (lf 16644333688)))) (node (node (node (node (lf 1204363) (lf 128655343566906) (lf 1204363) (lf 1204363)) (lf 3825541159) (lf 1728595) (lf 1711436585126035516)) (node (lf 113810124972175) (lf 12416622771) (lf 66526426767385) (lf 3375425)) (node (lf 7896026205551489900690) (lf 103916399648939) (lf 1892455) (lf 3473779)) (node (lf 10551960966121102983182) (lf 127008023044231) (lf 3014760) (lf 102265050841116))) (node (node (node (lf 13356032135) (lf 128656685744206) (lf 13356032135) (lf 13356032135)) (lf 129205167038635) (lf 133605361377491) (lf 3416479)) (node (lf 12013707411) (lf 1396146674501828630) (lf 120960977617050) (lf 3244363)) (node (lf 828750302635278472) (lf 8389107757) (lf 7047274569) (lf 3416479)) (node (lf 2214846481) (lf 58829979623499) (lf 1099011914909499570) (lf 113260301500446))) (node (node (node (lf 9597722763) (lf 138553095848026) (lf 9597722763) (lf 9597722763)) (lf 20267221006) (lf 16443416787) (lf 3522847)) (node (lf 954862087519248530) (lf 3825655849) (lf 121510733455517) (lf 3391835)) (node (lf 50031738707979) (lf 21475328056) (lf 58830516477995) (lf 100065222246416)) (node (lf 319523) (lf 981897982156300426) (lf 139104664576181) (lf 14362001443))) (node (node (lf 1140973575) (lf 133602945179827) (lf 12617996333166656897046) (lf 3522863)) (node (lf 87421443301523) (lf 833265998702641304) (lf 6375989279) (lf 3211625)) (node (lf 1286173) (lf 56630151028807) (lf 68726792478765) (lf 100065759117336)) (node (lf 1368103) (lf 52232104501263) (lf 1693419988130267224) (lf 12214362166)))) (node (node (node (node (lf 1543626759) (lf 13825065027) (lf 1543626759) (lf 1543626759)) (lf 12416524455) (lf 63228026216531) (lf 139104597278908)) (node (lf 927820697673220230) (lf 12685090997) (lf 52232909905947) (lf 3506497)) (node (lf 48932092846103) (lf 12550758555) (lf 1612345848116297766) (lf 3342709)) (node (lf 10805829787) (lf 1646665) (lf 1666395641519816786) (lf 119857237147676))) (node (node (node (lf 40133852274697) (lf 119861129461846) (lf 40133852274697) (lf 40133852274697)) (lf 1417261) (lf 981902380739747986) (lf 3547567)) (node (lf 14161207443) (lf 101717107957927) (lf 68725718605909) (lf 3457359)) (node (lf 32437673631771) (lf 139100906021037) (lf 8121032777) (lf 3359103)) (node (lf 2214797329) (lf 99739700883462732043010058) (lf 66528306159701) (lf 126454441230366))) (node (node (node (lf 11476787339) (lf 16643981413) (lf 11476787339) (lf 11476787339)) (lf 11879645328) (lf 16443416725) (lf 3260709)) (node (lf 30238650343447) (lf 66524279136281) (lf 16980353237) (lf 3178845)) (node (lf 120407060603027) (lf 581699) (lf 1630361895557480490) (lf 117657408552976)) (node (lf 1368227) (lf 7315497035) (lf 136905641074869) (lf 1335397))) (node (node (lf 5301739535) (lf 133603213598867) (lf 118211661586583) (lf 3391797)) (node (lf 100615985504407) (lf 1116994424494424216) (lf 63229100089443) (lf 3457387)) (node (lf 103914386186389) (lf 56630687883271) (lf 7315497005) (lf 117657945423896)) (node (lf 3691307015) (lf 12322848423038629232654) (lf 136905641238713) (lf 12214640694)))) (node (node (node (node (lf 9597689991) (lf 15704342595) (lf 9597689991) (lf 9597689991)) (lf 1400875) (lf 102157552558725185994768402) (lf 3187075)) (node (lf 1812127763) (lf 16443220149) (lf 12765570287955625000986) (lf 3195205)) (node (lf 84628054252200188107210760) (lf 4094124085) (lf 127008828350631) (lf 3424633)) (node (lf 10671579279) (lf 7047028745) (lf 134706483716307) (lf 133051376877596))) (node (node (node (lf 900812294115631238) (lf 133055269191766) (lf 900812294115631238) (lf 900812294115631238)) (lf 12684992683) (lf 1744981) (lf 3424537)) (node (lf 15944596496403) (lf 12282388647) (lf 68725718491165) (lf 3342675)) (node (lf 50029725442059) (lf 851282596235411612) (lf 136904835915977) (lf 3473791)) (node (lf 10805829785) (lf 129206509478091) (lf 64329148440629) (lf 138549069316126))) (node (node (node (lf 13624500363) (lf 136354877866086) (lf 13624500363) (lf 13624500363)) (lf 63225878454323) (lf 48934106587159) (lf 3162411)) (node (lf 47832447000599) (lf 8120639529) (lf 16980353181) (lf 3162467)) (node (lf 120407194820755) (lf 630857) (lf 129758144512202) (lf 128652524994576)) (node (lf 10773348927599370633250) (lf 15906480331) (lf 1117027414004367540) (lf 15704809578))) (node (node (lf 2080497671) (lf 8929061901273685835922) (lf 14430027926) (lf 3473719)) (node (lf 118209782161559) (lf 33539064422427) (lf 133606435250403) (lf 3408241)) (node (lf 8117414155484147122316) (lf 118211393167559) (lf 139104127393965) (lf 128653061865496)) (node (lf 88859811120682653817520134) (lf 1695949) (lf 16712007864) (lf 136351656640566))))) (node (node (node (node (node (lf 1138823) (lf 119859250413626) (lf 1138823) (lf 1138823)) (lf 1035927981128999074) (lf 1679505) (lf 1711436585663037532)) (node (lf 87420906365067) (lf 4094107701) (lf 48934106505241) (lf 3440955)) (node (lf 118209782145159) (lf 12685107379) (lf 860261) (lf 3359091)) (node (lf 17044242358287) (lf 127008023109831) (lf 24696946792) (lf 10469269532))) (node (node (node (lf 13355835527) (lf 119860592590926) (lf 13355835527) (lf 13355835527)) (lf 7181131819) (lf 133605361361107) (lf 3293443)) (node (lf 5570453523) (lf 31339772796951) (lf 121510733373595) (lf 3211591)) (node (lf 720660063086346376) (lf 68723570860061) (lf 127008761233574) (lf 3219847)) (node (lf 2214846493) (lf 15638012041) (lf 134156727894194) (lf 100066161770526))) (node (node (node (lf 2885902347) (lf 128657491050586) (lf 2885902347) (lf 2885902347)) (lf 8707709976289488486540) (lf 7852466261) (lf 3440927)) (node (lf 117108525703317) (lf 1515577) (lf 16980353243) (lf 3539287)) (node (lf 50029859659787) (lf 1499295) (lf 1925227) (lf 86871082516496)) (node (lf 10805780625) (lf 129206509461643) (lf 136905641320661) (lf 1335363))) (node (node (node (lf 918820095555379338) (lf 136355683172466) (lf 918820095555379338) (lf 918820095555379338)) (lf 92484965266054652776169490) (lf 52232641470487) (lf 3440943)) (node (lf 47830836371463) (lf 136901614297241) (lf 6376087583) (lf 3424615)) (node (lf 6862900449933387776138) (lf 14228750536) (lf 8389501035) (lf 86871619387416)) (node (lf 1482921) (lf 1695823) (lf 66528306077753) (lf 16912449571)))) (node (node (node (node (lf 1335435) (lf 133053390143546) (lf 1335435) (lf 1335435)) (lf 7046766631) (lf 50033618231379) (lf 139104664527069)) (node (lf 113810124955787) (lf 12685058227) (lf 12691900403601361141784) (lf 3408193)) (node (lf 7896026205551489900678) (lf 103916399648923) (lf 57731273482279) (lf 3539315)) (node (lf 10551960966121102950414) (lf 963883583378350214) (lf 1990771) (lf 10469531676))) (node (node (node (lf 7305658333200028598407) (lf 133054732320846) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129204227498123) (lf 120410953375891) (lf 3449251)) (node (lf 14161191059) (lf 1396146674501730326) (lf 120960977551514) (lf 3293515)) (node (lf 828750302635262088) (lf 8389107741) (lf 7047274537) (lf 3441021)) (node (lf 18143888220177) (lf 58829979639883) (lf 133605831098546) (lf 117658348077086))) (node (node (node (lf 11476770955) (lf 15435874405) (lf 11476770955) (lf 11476770955)) (lf 20267188238) (lf 14295916693) (lf 3293473)) (node (lf 1237015) (lf 3825655833) (lf 139103053766861) (lf 3473755)) (node (lf 85232590957988797898440714) (lf 175925887434784) (lf 1630362445917470794) (lf 102264245534736)) (node (lf 352291) (lf 1053955576194228362) (lf 134706483601589) (lf 14362632278))) (node (node (lf 43431850270727) (lf 133603213615283) (lf 12617969311018801217558) (lf 3162419)) (node (lf 100615582834835) (lf 1116994424628740264) (lf 1810593) (lf 3342697)) (node (lf 33537319477275) (lf 56630687948871) (lf 59930564993069) (lf 102264782405656)) (node (lf 3691323431) (lf 1504253957890457670) (lf 1693419988130267192) (lf 113261912113206)))) (node (node (node (node (lf 2617368583) (lf 14362001475) (lf 2617368583) (lf 2617368583)) (lf 15637749927) (lf 50033618214931) (lf 139104060407996)) (node (lf 1187857) (lf 12416622741) (lf 52232909840411) (lf 3522881)) (node (lf 48929945329673) (lf 102816351084699) (lf 1612345848116068390) (lf 3252619)) (node (lf 10805829783) (lf 5973286983) (lf 1666395641519816754) (lf 10469810204))) (node (node (node (lf 84122371432583) (lf 14362124374) (lf 84122371432583) (lf 84122371432583)) (lf 4094009387) (lf 1089988771796639890) (lf 3383707)) (node (lf 12013756563) (lf 12416639143) (lf 68725718605901) (lf 3490127)) (node (lf 50029859676187) (lf 139100906021021) (lf 8121032745) (lf 3383707)) (node (lf 10625473221738958618640) (lf 99740291179273090748661770) (lf 66528306159669) (lf 128653464518686))) (node (node (node (lf 13624270987) (lf 16912449637) (lf 13624270987) (lf 13624270987)) (lf 1466419) (lf 1098999269653364884) (lf 3309861)) (node (lf 47830836387863) (lf 3825639449) (lf 14832803997) (lf 3244381)) (node (lf 102814874558603) (lf 614467) (lf 130307900334283) (lf 119856431841296)) (node (lf 1400995) (lf 7315628109) (lf 139104664330421) (lf 15435874339))) (node (node (lf 2080497675) (lf 6863008549520194945170) (lf 14430126278) (lf 3359031)) (node (lf 118208171548823) (lf 1531963) (lf 106993846205060452603936802) (lf 3539307)) (node (lf 121506572230805) (lf 98530627489893313900199942) (lf 139104127639757) (lf 119856968712216)) (node (lf 6912663591) (lf 13893198023) (lf 16712106216) (lf 126456051843126)))) (node (node (node (node (lf 11208302727) (lf 16241279043) (lf 11208302727) (lf 11208302727)) (lf 3959791659) (lf 102158438020455122562727954) (lf 3195139)) (node (lf 3422740499) (lf 16443154581) (lf 12765570287955624935450) (lf 3227973)) (node (lf 84628054252200188107194376) (lf 4094124077) (lf 127558852821190) (lf 3449251)) (node (lf 10671546511) (lf 1646791) (lf 134706483716275) (lf 136349911810076))) (node (node (node (lf 1138699) (lf 136353804124246) (lf 1138699) (lf 1138699)) (lf 11611234445) (lf 5973385299) (lf 3244315)) (node (lf 29139004497941) (lf 12282388631) (lf 12839352759550854397980) (lf 3359063)) (node (lf 50031738724379) (lf 1135011022429913244) (lf 136904835915945) (lf 3506559)) (node (lf 10805829777) (lf 129207314784459) (lf 68727597867093) (lf 12214255651))) (node (node (node (lf 7453250302387237781643) (lf 138553901154406) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 32439284424723) (lf 52232775721031) (lf 3195179)) (node (lf 30238650327059) (lf 8120639513) (lf 139103053717661) (lf 3309923)) (node (lf 120407194820747) (lf 11953940565911115726914) (lf 129758144512170) (lf 133050571571216)) (node (lf 1384611) (lf 1810637) (lf 1135041812513849524) (lf 16241279011))) (node (node (lf 43432789794823) (lf 1482805) (lf 118211594469526) (lf 3522871)) (node (lf 118208171532435) (lf 1414163272303001642) (lf 128658297348258) (lf 3441009)) (node (lf 1302559) (lf 127007486189767) (lf 138554371817676) (lf 133051108442136)) (node (lf 127005875314855) (lf 13893214353) (lf 136905574121656) (lf 138550679928886))))) (node (node (node (node (node (lf 1204359) (lf 12483076154) (lf 1204359) (lf 1204359)) (lf 1035920284480454790) (lf 1646737) (lf 1711436585663037500)) (node (lf 113809185431691) (lf 7852204085) (lf 66526426882073) (lf 3522875)) (node (lf 6715326495144419672198) (lf 12685107371) (lf 893029) (lf 3391859)) (node (lf 52228882915343) (lf 118211393151111) (lf 24696946792) (lf 10940022812))) (node (node (node (lf 11208417415) (lf 13825253454) (lf 11208417415) (lf 11208417415)) (lf 7181000715) (lf 120410819158163) (lf 3326211)) (node (lf 10134659219) (lf 31339772698647) (lf 120960977617098) (lf 3293511)) (node (lf 828750302635278484) (lf 4094074909) (lf 1908841) (lf 3375485)) (node (lf 18144022437905) (lf 1663051) (lf 134156727763122) (lf 102265185058846))) (node (node (node (lf 5033385995) (lf 133055537627226) (lf 5033385995) (lf 5033385995)) (lf 2886000655) (lf 7852499029) (lf 3473695)) (node (lf 954848893111279762) (lf 3825655861) (lf 14832853149) (lf 3211609)) (node (lf 50031738740763) (lf 12483739806) (lf 59930565173291) (lf 9663963152)) (node (lf 725166411895472272) (lf 129207314768011) (lf 136905641320629) (lf 13825064995))) (node (node (node (lf 1171471) (lf 138554706460786) (lf 1171471) (lf 1171471)) (lf 92487031301390908245950482) (lf 47834326425623) (lf 3457327)) (node (lf 47832447049751) (lf 136901614280857) (lf 6376054863) (lf 3457383)) (node (lf 8043618171440365453450) (lf 1630279) (lf 7315742797) (lf 10200834072)) (node (lf 1482925) (lf 43435743043599) (lf 66528305946681) (lf 16912769148)))) (node (node (node (node (lf 1335443) (lf 136351925076026) (lf 1335443) (lf 1335443)) (lf 7046897705) (lf 63227757764691) (lf 139104597410012)) (node (lf 113810124955783) (lf 12148170901) (lf 1794139) (lf 3440961)) (node (lf 7896026205551422750854) (lf 12550824107) (lf 57731273252903) (lf 3277173)) (node (lf 10551960965571011592206) (lf 1035941177416278150) (lf 64329148424243) (lf 113260167282716))) (node (node (node (lf 13745036271623) (lf 136353267253326) (lf 13745036271623) (lf 13745036271623)) (lf 129205167022219) (lf 133605092909203) (lf 3482023)) (node (lf 10403111059) (lf 1396146124410372118) (lf 120410617757850) (lf 3342667)) (node (lf 1269787) (lf 139100906021045) (lf 66527500754985) (lf 3473789)) (node (lf 2214830105) (lf 50033081278475) (lf 2007157) (lf 119857371365406))) (node (node (node (lf 13624254603) (lf 15704342629) (lf 13624254603) (lf 13624254603)) (lf 166029074677774) (lf 16443482325) (lf 3178789)) (node (lf 30238247673875) (lf 8120639543) (lf 121510733389981) (lf 3490139)) (node (lf 87421711769739) (lf 21475328032) (lf 1630362445917470762) (lf 9664225296)) (node (lf 417827) (lf 1053962173263995018) (lf 139104933028053) (lf 14630469667))) (node (node (lf 2080514063) (lf 133603213631667) (lf 12617996333166656798742) (lf 3277107)) (node (lf 118207768879251) (lf 1116994424628740248) (lf 1802400) (lf 3359083)) (node (lf 85837127663781805736230924) (lf 47834057990151) (lf 8389501005) (lf 10201096216)) (node (lf 6912548903) (lf 1504253957890457614) (lf 1693419988130136120) (lf 117659958689846)))) (node (node (node (node (lf 4764852231) (lf 14630469699) (lf 4764852231) (lf 4764852231)) (lf 15637881001) (lf 63227757748243) (lf 3129438)) (node (lf 1224996691971768328) (lf 16443187381) (lf 50033349713947) (lf 3547567)) (node (lf 84626873552489231146975240) (lf 846779546229620890) (lf 1612345298024710182) (lf 3375481)) (node (lf 87421577519247) (lf 7047028807) (lf 1666395641519685682) (lf 126454307012636))) (node (node (node (lf 92919001325703) (lf 126458199326806) (lf 92919001325703) (lf 92919001325703)) (lf 7315234859) (lf 1089990970819895442) (lf 3211535)) (node (lf 14161240211) (lf 12416639127) (lf 68725718605853) (lf 3539279)) (node (lf 50029725442067) (lf 139100905971869) (lf 7047028777) (lf 3408255)) (node (lf 88521357631633) (lf 99740291233316286277107722) (lf 68727329415253) (lf 133051511095326))) (node (node (node (lf 11476885643) (lf 128658296356966) (lf 11476885643) (lf 11476885643)) (lf 32439284441139) (lf 1761367) (lf 3326245)) (node (lf 30238247673863) (lf 8120639541) (lf 16980353229) (lf 3318163)) (node (lf 120407060603019) (lf 680003) (lf 130307900334251) (lf 9664503824)) (node (lf 1466531) (lf 1679563) (lf 1135043461982863572) (lf 15436374118))) (node (node (lf 43432789794827) (lf 8929043885775664726162) (lf 118211594469526) (lf 3408183)) (node (lf 100615582834823) (lf 33539064487979) (lf 106994141352965631956762658) (lf 3285391)) (node (lf 6936696433977169445004) (lf 98531217785703672605851654) (lf 139104127639725) (lf 10201374744)) (node (lf 6912532487) (lf 13893165199) (lf 136905574121656) (lf 128655075131446)))) (node (node (node (node (lf 13355786375) (lf 16643981379) (lf 13355786375) (lf 13355786375)) (lf 7181017131) (lf 120410953392339) (lf 3227907)) (node (lf 5570224147) (lf 9002857885867424759956) (lf 12765570287405265141786) (lf 3293509)) (node (lf 101715094462613) (lf 4094124061) (lf 127558852821158) (lf 3473785)) (node (lf 720663361889681550) (lf 15638012103) (lf 134706483585203) (lf 138548935098396))) (node (node (node (lf 1812062219) (lf 138552827412566) (lf 1812062219) (lf 1812062219)) (lf 15906218155) (lf 6241820755) (lf 3391773)) (node (lf 46731190542357) (lf 100617327796375) (lf 12839492372788570325020) (lf 3424599)) (node (lf 32437673615379) (lf 1135011022429847708) (lf 128108608430249) (lf 3539327)) (node (lf 88521223381137) (lf 120410282221707) (lf 68727597867061) (lf 12215148598))) (node (node (node (lf 42333143965709) (lf 133056611369066) (lf 42333143965709) (lf 42333143965709)) (lf 63225878470707) (lf 52232775720983) (lf 3309867)) (node (lf 47830836371475) (lf 94300641405253634983526424) (lf 9298154428528259072156) (lf 3342691)) (node (lf 120409073901723) (lf 1679561) (lf 129758144315562) (lf 136349106503696)) (node (lf 1417379) (lf 1941709) (lf 1135043461982617780) (lf 16241680498))) (node (node (lf 5301723143) (lf 3825639475) (lf 66526426882133) (lf 3309881)) (node (lf 118209782145171) (lf 1414163272303001626) (lf 133056343859362) (lf 3457393)) (node (lf 18144022454295) (lf 127008023060679) (lf 130307833036972) (lf 136349643374616)) (node (lf 127004935774343) (lf 1695945) (lf 2072701) (lf 12482797626))))) (node (node (node (node (node (lf 1335431) (lf 126456320278586) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 113263389507728) (lf 1711436585662906428)) (node (lf 113809185431687) (lf 93091568025198314593337364) (lf 66526426865689) (lf 3350935)) (node (lf 7895918115861830975622) (lf 12685107355) (lf 958565) (lf 3424627)) (node (lf 10551960966121102983190) (lf 127007486173319) (lf 3014764) (lf 100066027552796))) (node (node (node (lf 13355901063) (lf 126457662455886) (lf 13355901063) (lf 13355901063)) (lf 90068884532266470469812234) (lf 133604958691475) (lf 3350935)) (node (lf 10403094675) (lf 1396146674501828646) (lf 990912328639266970) (lf 3342663)) (node (lf 828746454143238280) (lf 8389107765) (lf 8121032807) (lf 3391869)) (node (lf 2214846489) (lf 50033081294923) (lf 1099011914909499570) (lf 10603749406))) (node (node (node (lf 5033517067) (lf 136354072559706) (lf 5033517067) (lf 5033517067)) (lf 20267221030) (lf 14832804051) (lf 3490079)) (node (lf 954862087250813074) (lf 66524279136309) (lf 139103053766869) (lf 3359067)) (node (lf 50031738707987) (lf 4094107681) (lf 59930564976683) (lf 10939924496)) (node (lf 1335331) (lf 1053962173398221003) (lf 139104664576213) (lf 13825761358))) (node (node (node (lf 17043571204107) (lf 138555109113976) (lf 17043571204107) (lf 17043571204107)) (lf 92487031319405306755432466) (lf 12617996333166656897094) (lf 3506479)) (node (lf 47832446984199) (lf 136901614182553) (lf 6376054815) (lf 3539303)) (node (lf 8043618172539877081226) (lf 47834058006599) (lf 7315742765) (lf 10939990040)) (node (lf 98967590600866) (lf 52232104534031) (lf 66527500640313) (lf 102266795671606)))) (node (node (node (node (lf 89070240874630) (lf 138550948364346) (lf 89070240874630) (lf 89070240874630)) (lf 7046766601) (lf 63228026200147) (lf 139104597409980)) (node (lf 711647915559436422) (lf 16443154611) (lf 52233044189267) (lf 3473729)) (node (lf 1253401) (lf 12550824091) (lf 1612345848116297798) (lf 3309941)) (node (lf 88521357615255) (lf 1035945575462789254) (lf 63228563054643) (lf 117658213859356))) (node (node (node (lf 22541666230281) (lf 138552290541646) (lf 22541666230281) (lf 22541666230281)) (lf 837764100167843978) (lf 133605361344659) (lf 3514795)) (node (lf 12013723795) (lf 12416639155) (lf 1810525) (lf 3359055)) (node (lf 17044376608787) (lf 103916399599773) (lf 57731273269289) (lf 3539325)) (node (lf 2214830097) (lf 58829979607051) (lf 68727597867123) (lf 10604027934))) (node (node (node (lf 10403045515) (lf 16241279077) (lf 10403045515) (lf 10403045515)) (lf 11879678096) (lf 14832803989) (lf 3195173)) (node (lf 47830433718291) (lf 66524279136297) (lf 139103053766813) (lf 3539291)) (node (lf 120407194837147) (lf 21475295264) (lf 1630362445917274154) (lf 113259361976336)) (node (lf 811043) (lf 6241755211) (lf 139104933028021) (lf 14631067738))) (node (node (lf 43432789811215) (lf 133602945163411) (lf 12617996332616565440534) (lf 3309875)) (node (lf 87421443301511) (lf 1116994424628641944) (lf 1859683) (lf 3391851)) (node (lf 103914654638235) (lf 56630151012359) (lf 8389500973) (lf 113259898847256)) (node (lf 56628540153895) (lf 1504253957890424846) (lf 1693419987324829752) (lf 119858981978166)))) (node (node (node (node (lf 2617434119) (lf 15435874371) (lf 2617434119) (lf 2617434119)) (lf 8560118009301034123400) (lf 63228026183699) (lf 3162371)) (node (lf 1204243) (lf 12685058197) (lf 12765570287955625001034) (lf 3178821)) (node (lf 84628054252200188107210772) (lf 1548349) (lf 128108608643271) (lf 3408249)) (node (lf 10671579287) (lf 7047159881) (lf 1666395090623021106) (lf 128653330300956))) (node (node (node (lf 110512261243017) (lf 128657222615126) (lf 110512261243017) (lf 110512261243017)) (lf 7315365933) (lf 1089990970954113170) (lf 3457297)) (node (lf 14161436819) (lf 101717107859607) (lf 68725718556701) (lf 3162451)) (node (lf 32437539397643) (lf 139100905906333) (lf 108807751456828358694338600) (lf 3441023)) (node (lf 10805829789) (lf 120410416455883) (lf 68727329415221) (lf 136350046027806))) (node (node (node (lf 13624369291) (lf 133056342933606) (lf 13624369291) (lf 13624369291)) (lf 63225610018867) (lf 52232775721043) (lf 3162407)) (node (lf 47830433718279) (lf 3825541145) (lf 14832738461) (lf 3514795)) (node (lf 120409073885339) (lf 811075) (lf 130307900137643) (lf 126453501706256)) (node (lf 1859747) (lf 14832738507) (lf 1135043461982863540) (lf 15704342563))) (node (node (lf 5301723147) (lf 8929061900174174208146) (lf 14430126230) (lf 3424567)) (node (lf 118207768879239) (lf 33539064487963) (lf 106994141370980030466244642) (lf 3375473)) (node (lf 8117288054694580748428) (lf 98531217821732469624815622) (lf 130307900154029) (lf 126454038577176)) (node (lf 56628540137479) (lf 113813011087502) (lf 16712106168) (lf 133053121708086)))) (node (node (node (node (lf 10134610055) (lf 16912449603) (lf 10134610055) (lf 10134610055)) (lf 58827831877675) (lf 133605092925651) (lf 3260675)) (node (lf 3422773267) (lf 1499191) (lf 121510733439179) (lf 3342661)) (node (lf 101715631349911) (lf 8389107771) (lf 1044962122311188646) (lf 3539321)) (node (lf 1318945) (lf 1908937) (lf 133605898215603) (lf 10603487262))) (node (node (node (lf 2885804043) (lf 14630559834) (lf 2885804043) (lf 2885804043)) (lf 15906349229) (lf 7852433491) (lf 3359007)) (node (lf 86321931657363) (lf 12282290327) (lf 14832853205) (lf 3473751)) (node (lf 50029859659795) (lf 1532087) (lf 128108541313192) (lf 83572547584016)) (node (lf 10805813401) (lf 129207314800843) (lf 112434676557187076642734132) (lf 12482723875))) (node (node (node (lf 86321394720907) (lf 136355146301546) (lf 86321394720907) (lf 86321394720907)) (lf 63225610002451) (lf 48934106488855) (lf 3359023)) (node (lf 47832446984211) (lf 136901614297269) (lf 6376087639) (lf 3359079)) (node (lf 120409073868947) (lf 1745097) (lf 129207784521898) (lf 138548129792016)) (node (lf 1482915) (lf 15906611405) (lf 2039929) (lf 16643981347))) (node (node (lf 5301854223) (lf 4094074931) (lf 48934106603545) (lf 3359035)) (node (lf 118208171532423) (lf 1414163272302936090) (lf 133056612294818) (lf 3482023)) (node (lf 18144022454287) (lf 118210990497927) (lf 138554371571884) (lf 138548666662936)) (node (lf 127005875298439) (lf 13893181585) (lf 68727329366109) (lf 113262180548666))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x143a434c42908e5 0x1442435c35106ae 0xfda436c1c9039e 0xd94239486f8736) (w 0x21ce036824890e3 0x18fa43ac7330dbd 0x21e634488778e66 0x1c6c331487b830e)) (q (w 0x21fe399868890fb 0x61a440c8790699 0x1440474883828a 0x1a4e3188692910b) (w 0x191c1a7862f0d21 0x221e38d87188d23 0x1c6c37d48898d1a 0x13e428d47198e32))) (q (q (w 0x2236399865e9117 0x201a447c5270bd1 0x1852448c841028a 0x225631788938e76) (w 0x22660c588978c8e 0x226e31987310c29 0x1ccc38a489d8e2a 0x143c43a8714913f)) (q (w 0x19fa450c527111e 0x1b54329467f8e66 0x228e1ad81d90d3a 0x1b92452c89d0bd9) (w 0x22a628a88a78c5a 0x197a455c89d111d 0x227c339465f90fe 0x22b61df84a4913f)))) (q (q (q (w 0x1bda457c2130a81 0x162439888b18e66 0x22d629388b38c2a 0x22de1fd83ff06c5) (w 0x624324c6310c91 0x22e630a873d028a 0x156245dc1f3048d 0x223437b48bd8b32)) (q (w 0x1854318873c917f 0x199437f86449183 0x231607b84789187 0x1622463c1450311) (w 0x88c12448c98a4e 0x1622466c7a51197 0x9c400748cf8bce 0x1c8433548d183aa))) (q (q (w 0x19ae0ec82650c9a 0xd22469c2cd054d 0x91c32f88d5863e 0x2366299858291af) (w 0x1b7a46dc39b08f1 0x23762c086df9162 0x183a46fc28904e5 0x1a22470c239047a)) (q (w 0x1c4c34d48e38cfe 0x12ee25d835b0da6 0x1a6e1a688790315 0x48a369c7cb001d) (w 0x18cc39248e581e6 0x23a637f86b091cf 0x199c359c6d70d65 0x23b6315867691d7))))) (q (q (q (q (w 0x1a2a31fc8e70c7d 0xd34477c7270e52 0x23ce26f87ac91e3 0x1a0247ac7330d8d) (w 0x1f3c00748f78e52 0x23e647a87248f9f 0x23ee42484df1079 0x3a3f2c7e5001d)) (q (w 0xff41b147c18f82 0x23fe26a84d111fb 0x130447e490189da 0x1cde39b86149207) (w 0xd8a460c8c10cf5 0x12aa482c4d509a2 0x208a483c4cb076e 0x139441849099202))) (q (q (w 0x18b4332490b89c2 0x243e347824b121b 0xd8a488c88d0e49 0x139c41e491387f2) (w 0x139c41049158f72 0x13943d549178f52 0x1fba48bc91709d2 0x19ca48cc7ed09be)) (q (w 0x22242f6491b8e66 0x247e48d8688923b 0x1c8c34c49218556 0x1af2362c35b0d8a) (w 0x248e32186bd8e36 0x1c5435dc7330d75 0x190e4768642924b 0x1ce23dec7bd001d)))) (q (q (q (w 0x199630a86650dfe 0x18c433449278496 0x20ea494c24b0cd3 0xd8a495c7ed059a) (w 0x1ca4393492d8996 0x24c63178646925f 0x191c125862f0ccd 0x99c310866c8c5f)) (q (w 0x1f2c0f346218ca2 0x199e34b835a8c8f 0x189e0ec86270ca9 0x17da32ac3c10955) (w 0xd043f347cb8b82 0x24d621584769267 0x156a49bc5c10b45 0x243c1a6493989f2))) (q (q (w 0x24f639986ae9277 0x17ca49fc7290d91 0x23a432249418b82 0x21f643e86769287) (w 0x20c2479c8f30f55 0x23ce47984e709c6 0x1e724a2c3c10949 0x1cc24a3c31f063a)) (q (w 0x1cc630a834d10fe 0xc743ca49498656 0xc74405494b900e 0xcac430494d8f32) (w 0x138c423494f8f2e 0x149c28949518f6e 0x1edc274882c92a7 0x1edc273883a92ab)))))) (q (q (q (q (q (w 0x2566348818a92af 0x29c22781730191 0x1f1e3e3800e889f 0x1ed44adc4f10f65) (w 0x92c461818a92bb 0x2586210847692bf 0x1cea102c1d10409 0x18b437e473b8dae)) (q (w 0x15c2ae84fe92c7 0x8e411f855c92cb 0x25a61ee857e92cf 0xbfa4b5c7330dd9) (w 0xbb24b6c3230446 0xd3a176c2ef03c6 0x1c6c38342ef921e 0x1bb2341c6830e0f))) (q (q (w 0x1c0a376c5831162 0x84410147338e66 0x25be477834a8407 0x7cc42049718c0e) (w 0x7cc17749738fde 0x25d64b5872485df 0x19d24bbc7330ded 0x1c0a4bcc7050e52)) (q (w 0x17ba473c60711ce 0x24bc38b497b8e2a 0xbf238bc5eb0c06 0x185a4bec34b11c6) (w 0x4326897f8e42 0x874112898183b2 0x261629285ea9307 0x1eda2d8c5b10bd9)))) (q (q (q (w 0x1ca438249878b5e 0x17b422e82a89313 0x18cc31487150cea 0x17b2314c7030e0a) (w 0x118c22b82a9113e 0x1b82314c6290b2a 0x217a33ac7050e52 0x261c3dc46e1859a)) (q (w 0x261e195834c8e0b 0x262e124865f0699 0x185e30c86170001 0x1be21c7c39b071d) (w 0x16b43024619925e 0x263e2d78594931b 0x1df21c7c38f07ed 0xbfa4c8c2cb059a))) (q (q (w 0xc7c1a5899391c6 0x265e111880c932b 0x181a318c6310d09 0x7cc28a46858b5e) (w 0x13f60eb84fc9333 0x157a4cdc62d0cf1 0xfda4cec05500ae 0x25e42ca499f877e)) (q (w 0x144029855e9343 0x9742d786289347 0x2696166834e8c53 0x1aba4bdc52712f5) (w 0x22c62c486af9162 0x18324d3c62d0d1d 0xc744be49a98b5a 0x269e4d386fc92fb))))) (q (q (q (q (w 0xc5c30849ab869e 0x25f24d7c5ad135b 0x9742cb49b184ba 0x24b6263892c9367) (w 0x247c15449b5894a 0x15844d449b78696 0x57c25449b98b22 0x1bc637f86f09377)) (q (w 0xbf24cdc99b0dc9 0x1ca437749bd84ba 0x26fe22484328ddf 0xce24e0c5610c25) (w 0x18c417d49c3829e 0x22fe45f8248938b 0x184a28fc1e90a3d 0x1c8435b49c7889a))) (q (q (w 0xd6c20c86970d6f 0x272e2d7882e9393 0x273647d81590fc9 0x13b4481c4bf1205) (w 0x27461df84ac939f 0x17ba4e9c5cd0c21 0x158c30449d5890a 0x27661bc847893af)) (q (w 0x12b24edc3f308f1 0x158c2c349dd8852 0x1b8e38d86e293bf 0x12aa4f0c38307ed) (w 0x13041b149e38982 0x279e26084a493cb 0x160a4f4c3d70951 0x151612385110a8a)))) (q (q (q (w 0xd8a23dc38508f5 0x11e41ea89eb8736 0xaac43e824693db 0x18cc381859090fb) (w 0x111c1b1470389e2 0x17e414a85da93df 0x12fc4f249f18be6 0x27ce494871e93cb)) (q (w 0x93a4fac4850bd9 0x13b2127c25103c2 0x239c2ca42518322 0x11ca473c25d0646) (w 0x26e42a549f787e6 0x27e60c984ec9373 0x17ca4fdc91b0ded 0x27fe29289fd8b5a))) (q (q (w 0x280616185250bf1 0x1bdc33186e50a89 0x19e4319862b0c5a 0x149c15586730cee) (w 0x14fa2a2c1f305a2 0x18ae2f985f7042a 0x144a316c44713f1 0x244a339c5890dbe)) (q (w 0x2444304467787fa 0x1b7e11185630492 0x15642af823d12d1 0x244648682488dcb) (w 0x244e3e784df0da5 0x18223b3c767001d 0x161a319c6330e4a 0x25fc34b4a038dee))))))) (q (q (q (q (q (q (w 0xb434bc35b0002 0x46405e80b90062 0x26024bfc1ab022e 0x211a502c25504b6) (w 0x13b2503c82d09c2 0x3a504c477088e 0x13843f541db83b6 0x13843b94a0b8fde)) (q (w 0x13bc2d14a0d8ede 0x28461ed84ec941f 0x242c41184df1041 0x284e26184ec9217) (w 0x285641484e5106d 0x285e3a884e50e9d 0x286640084df1005 0x286e418813b0f1d))) (q (q (w 0x287641a84df1081 0x287e3b884df0ee5 0x1822510c1f30eed 0x11da511c563096a) (w 0xeec2554a258852 0x11342d04a278996 0x28ae21184a91453 0x17da516c4c30c21)) (q (w 0xd3a517c5f3042a 0x1d2248fc2a9123e 0x18840ec4a3180da 0x27a64f484ac8c43) (w 0x28ce27380d3030d 0x190251ac26d0b55 0x16bc4524a378e52 0x28ee49f87349473)))) (q (q (q (w 0x1a5a51ec615092e 0x148251fc3a7075a 0x1682520c39f0736 0x8fc3064a4389f2) (w 0xf2a522c4c3145a 0x291e25484a500ae 0xd2a524c32b0695 0x704203491d923a)) (q (w 0x292e1b0835f09da 0x18ce24b86330d8d 0x1b22526c5630a95 0x102c34b46c9946e) (w 0x1ce430a440b8826 0x126a51bc6ff0e73 0x1b32527c3ab0266 0x4c40c34895912a))) (q (q (w 0x17c4159851c94a3 0x294e39a86148be3 0xecc31286870d59 0x15cc2ac43b38002) (w 0x169252bc3b914ab 0x23041544a5984a6 0xfc451b86b09183 0x296e44b81868d63)) (q (w 0x1cee30a873b0d81 0x294a52ec8971105 0x29863938a5f8e52 0x1ca439a4a638c06) (w 0x1a7c1ad47278e4e 0x1cd647786088d3f 0x49246ec8dd0a1d 0x28dc37e40c18182))))) (q (q (q (q (w 0x1b0251bc5810dfb 0x1c9c30446c18dae 0x8b446847278c2a 0xc04318873c94cb) (w 0x1a4c5244a678c2a 0x19ee34a867a94d3 0x1a56239802708ed 0xfda535c2e30bed)) (q (w 0x11ee23d8385003e 0xab2536c32305f9 0xe342394a6f8cf6 0xb842fc4a718d2a) (w 0x29d61ee836294e7 0x143a53bc0e5030d 0xabc2fb4a798a4e 0x147410885f894f7))) (q (q (w 0xabc2d14a7d8a76 0x14ec0fd851c855f 0x1474014838a94ff 0x148a541c51b1503) (w 0x1a02457c51b115e 0x297e17f868194be 0x279a542c5c10c19 0x16b430349e78776)) (q (w 0x2a260a2849a950f 0x168234ec69d06b5 0xa3c2ee4a8b89de 0x1b32546c5a10b56) (w 0x58425646cd8dae 0x1b1e43f86c68daf 0xf22340c68105f9 0x21fe2ad855900b2)))) (q (q (q (w 0x171c547c4d10c19 0x185451d84989523 0x22b2549c13b1477 0xe0c2394a95897e) (w 0x2a660378188952f 0x13ea54dc2cb069d 0x75413b44fb83ae 0x8060e8820084ef)) (q (w 0x9d227fc1d709fd 0x74c117427583aa 0x9e60ea8278845f 0x237a139c1d504e5) (w 0x74410148df83aa 0xdde1a883768407 0xec21dac3530769 0x72c11343b186a6))) (q (q (w 0x14de2818536844f 0x99a2dfc5070b7d 0x7341324267839a 0x98e0e6826284cb) (w 0x106220dc3550835 0x7240fc441986aa 0xdd61a8837483f3 0x13d21b9c35106e5)) (q (w 0x73c27944f5839e 0x13de0e784f689e7 0x2452441c4e31105 0x73433549cd939a) (w 0x292e2698a4a8cd7 0x25921d9c3530765 0x72c4c1496583ae 0x28fe1a98a3e9307)))))) (q (q (q (q (q (w 0x2205c3550815 0x189400046238c46 0x186e30d80008c4b 0x230ec61d0001) (w 0x19340ec40018c3e 0x193632781d88c3f 0x762327c65103b1 0x19c414341d98ca6)) (q (w 0xd6e34c835a850f 0x18f230ac73d0c29 0x1ca4143463d8e52 0x18e638d8638850f) (w 0x1b6231bc6ff0c6d 0x1c8435046518e42 0x195e39086568ca7 0x196a32cc7210cb1))) (q (q (w 0x1c8c30d465b8e46 0x1936391864c8c37 0x18721adc72306b5 0x1bd4000461d8e26) (w 0x193e37a864e8003 0x1a92325c6d50c95 0x1b5435546718daa 0x188e36a86228d33)) (q (w 0x189234ec6d50d39 0x74400746258d0e 0x77e0ef800e83a3 0x3a0ebc1d7001d) (w 0x74c00741c7838e 0x7560ea800e83a7 0x3a0eec1dd001d 0x1f4400746878f86)))) (q (q (q (w 0x1a963d0800e8d43 0x3a355c7d5001d 0x1e1400746d58fba 0x1bd63f0800e8db3) (w 0x3a37fc7d9001d 0x1c0f3400f8e8e 0x2e00581e6800f 0x13d2006c00d03cd)) (q (w 0xd5c27941e786ae 0x13d61ab84f689e7 0x13ca0f3c50103cd 0x140427a44f38a02) (w 0x13de2738a7689eb 0x1a72389c05512c9 0xfc238dc48108fa 0x23a424e846f0306))) (q (q (w 0x1cdc39c893f0d7a 0x7fc139472194a6 0x7541c484308e47 0x4ec5364729816e) (w 0x1d1e4b185828e7b 0x1e16005800703a9 0x168a3d0c31d0695 0x1a223e1c431016e)) (q (w 0x1bf42c347d19136 0x1f564d385868dfb 0x12aa3ecc6230cdd 0x19ec15447dd877a) (w 0x25962238a288fc3 0x28a62d184490b55 0x15f2536c9430311 0x2a3c53bc611047e))))) (q (q (q (q (w 0x38c06e8624953b 0xca43134a9f8316 0x182447c849a9543 0x2a8e19184b50276) (w 0xd3231fc63f0c11 0x2a5a552c31f134e 0x12d45274aa7883e 0x2a2e2048a8a9553)) (q (w 0xd3a555c9630b0d 0x22545274aad8fa2 0x2ac631286dc955f 0xd32559c7d50699) (w 0x22242f74ab58d12 0x189435c4ab7869e 0x2aee20485a49573 0x2af629281e90a41))) (q (q (w 0x29b60378a6d07d9 0x1c9a507c253141d 0x158c37e47278ac6 0x2afe20484a88dfb) (w 0x181a560c3d50949 0xdbc1f74ac3925e 0x105c51f406b80d6 0x105e530860686df)) (q (w 0x21fa562c6930695 0xeac3194ac78ac2 0x1f441a546338ac6 0x2b2e43c834a9593) (w 0x181a566c4490c21 0x12d41958acf91e2 0x8f42bf4ad18b5e 0x156456ac55f15a7)))) (q (q (q (w 0x2b660d8834e95af 0x2b6e1b68367147d 0x12aa56ecab109e5 0x225c54c4adf877e) (w 0x15bc2b688a29533 0x2b8e497860495c3 0x173453bca770c19 0xe9409684aa95cb)) (q (w 0x2ba62e6860c95cf 0x2bae20483a50949 0x11da576c3bf15ad 0x16b42fb4aef8812) (w 0x1cc2579c2c315e3 0x269c2c44af5863e 0x288a57cc34f15ef 0xd32511c32b11e2))) (q (q (w 0x12d424c4af795ee 0xa642ec4afb8266 0x2bfe1d58a3c95fb 0x2bf63068afd0c25) (w 0x2c061b2840908e5 0x125a581c0f308ed 0x14cc2c44b058812 0x2c262b18602960f)) (q (w 0x11e423980b10869 0x146a586c37d1617 0x3cc23c4b0f86fa 0x2c4e1c488c49623) (w 0x156258ac4f91519 0x107c2d04b1789f2 0x3e423c4b198b8e 0x2c762e485a29637)))))))) (q (q (q (q (q (q (q (w 0x76258fc3cf07d5 0xf641e54b2185b2 0x2c8e15182628797 0x164c2c880a30831) (w 0x2c9636d84f28147 0xfbc1f580410769 0x2c9e1be8472876b 0x2772594c5af1611)) (q (w 0xf142554b2b82aa 0x157a597c161165b 0xf14598c4ab00aa 0x148c1ce851c9667) (w 0x2cde1838612966b 0x13e458b83d710fd 0x2cee1c484789673 0x11ca59ec37f06c5))) (q (q (w 0x94c1544b3f8736 0x12ac05a84329683 0x13041dd89e71687 0xb6446a4b4586c2) (w 0x2d260cf834c968f 0x10c2582c3a51609 0x13b25a5c3c90012 0xdac2334b4d895e)) (q (w 0x2b8416c8348969f 0x182430385bd0b76 0x1564114857e96a3 0x15b42c04b538abe) (w 0xd7c1cd8b0a96ab 0x2c361af8b0c96af 0x16525acc0cb15dd 0xe942554b5b8812)))) (q (q (q (w 0xf741b08afc96bb 0x2d861ee8afc96bf 0x4a409580a50191 0x26be4d7834a814b) (w 0x13241b14b63914a 0xf7c56944c9899a 0x17d2266c5590abe 0x3fc59d4ad38b5a)) (q (w 0x2d9e07f847896cb 0x8025b4c37f08f1 0xe944dc4b6b8052 0x26e625484ab0812) (w 0x2dae28e8b6b0a35 0x17da5b6c37d08f1 0xacc5b54b6f8586 0xace28e8a7d0bf2))) (q (q (w 0x11ba5b8c2c30be9 0x8ba5b9c41501ba 0x15642af857700aa 0x2dde29c851a96eb) (w 0x2cea587c539161d 0x11344f84b798206 0x2df64f78a7096f7 0x184a5a1cb430949)) (q (w 0xd8a4b3c57512ce 0xc7c1a54b7f8ae6 0x5460a884a89703 0x291a5c1c31f0699) (w 0x94c1604b858892 0x173c16f85f4970f 0x29561dd8a548beb 0x2e262e7832d0c21))))) (q (q (q (q (w 0x289e5138573166d 0x2e2e1af839f13e1 0x2e3639b87070b21 0x184a5c7c06f12b1) (w 0x16225c8c575066e 0x78c2ed4aa5954a 0x156a2edc62b0a7e 0x1bdc2c44b9389de)) (q (w 0xdbe207836e972b 0x1cee39d8411169d 0x16aa5a7ca7d16d5 0x8fc3084b97885e) (w 0x2e6e1ed83629733 0x2e762e2826b0b49 0x2c3a3e1c7c30b41 0x13e41594b9f89f2))) (q (q (w 0x13341b08b428567 0xe0c28d4ba195da 0xede1db8b429747 0x8ba5d2c3b906c5) (w 0x17442fb4ba7847a 0xd7c2e6862a8ba3 0x2eae14883389753 0x2eb622684491159)) (q (w 0xeda572cae506c5 0x2ba41b14baf86c2 0xefc5d04ae9925a 0x2ec626484aa9743) (w 0x2ece1b1857315f9 0x2ed61af83791615 0x14425dbc41d152d 0x62a296c52d03de)))) (q (q (q (w 0x109c1b14bb981ca 0x2ef628b85f29777 0x11da5dfc5250a41 0x16825e0c42d01fa) (w 0x2f1620f8bc38b86 0x12b25e3c5c30c55 0x11da5e4c42f02be 0x3944414bcb885a)) (q (w 0x2f3e1458272979b 0x17ba5e8c3d713dd 0xc2c2544bd3913a 0x171c21186110b52) (w 0x98e33682628617 0x12a22d4c2530b45 0x9744db466d884a 0x546217815097ab))) (q (q (w 0x7fc5ebc3870a41 0x11e40588a9697b3 0xdec5bb4bdb8706 0x2f7618e82fe96ef) (w 0x11a25efc3610af9 0x10442334be18822 0x2f962d7891c97c7 0xeda4bdc89b12f5)) (q (w 0xde423943b78982 0x2eca5f4c42917cf 0x173c2fb4bb3920a 0x2fb62e785fa97d7) (w 0x2b825f7c44d06c5 0x12625f8c5bd0b76 0x14942c44bf38276 0x22ba5fbc96317eb)))))) (q (q (q (q (q (w 0x7942bf4bf989f2 0x2c40e84bfb8bba 0xe1423c4bfd804a 0x187c32c822697ff) (w 0x300e16d87f89803 0x2352602c4f90abd 0xcac3fd4c078fa2 0x302e19186089813)) (q (w 0x3036298853315c1 0x3032607c1af0f0d 0x15b43044c118b7a 0x269c4ef4c138972) (w 0x30561d587ee934f 0x305e16a83270695 0x264e18f89931705 0x306609f81430c45))) (q (q (w 0x306e26b84d306c5 0x1ef226dc4db13a5 0x1e1a4e9c00d0016 0x302626b84d51812) (w 0x18424e9c00713a5 0x1041d94c1d8516 0x12ac05a84a4983f 0x2ade2938ab69843)) (q (w 0x2b5658b84f915a9 0x308e3de88d1172d 0x309613585c50b45 0x25b2545ca8b1499) (w 0x138c0c4496d8276 0x32c3f04c278266 0x30ae19187809853 0x148a616c92d0951)))) (q (q (q (w 0x26244dc4c2f83d2 0x2dec2f949b98dde 0x30c612e859296f7 0x16022edc5db13e1) (w 0x19d42c8497792ee 0x30ce06588da8ceb 0xaaa61ac5610b0d 0xb0c4bcc59112f2)) (q (w 0x30de2f985f90b5a 0x30e62398bfd08f1 0x266e155899b0a29 0x22fa61dc6690491) (w 0x26da45fc9df0446 0x16bc47349b78596 0x30f618e89b691cf 0xd3a48fc2cb123d))) (q (q (w 0x2bc0ea4c3f9242 0x12ac2238b9a9883 0xa3c1394b9b895a 0xd2a621c5ab0b42) (w 0xc7416589219242 0x311e21485aa988b 0x10a42d0828f0b55 0x312e11989809893)) (q (w 0x10a462482730b55 0x313e4d38b82989b 0x30fa490c9911241 0x84c1004c518596) (w 0x11e2629c51b0a46 0x2ac427a4c558706 0x884008809b04ba 0xaac15385150446))))) (q (q (q (q (w 0x246c43a82470496 0x7cc1a78689111a 0x31160d68c449563 0x315e18e81af0699) (w 0x11da62cc0bf0249 0x6c45584c5b816a 0xe7c2fc4ab18596 0x157c5d3855898bb)) (q (w 0x1dc407d8766974f 0x31861c1852298bf 0xfdc631c39b1735 0x319e1be836298cb) (w 0x314a634c1e91481 0xefc2af4c6b8706 0x31be204859698db 0x31c60fa81ed1301))) (q (q (w 0x1652639c4f10b21 0x196430f4c758d06 0x31e64c4859498ef 0xa9a63dc669048d) (w 0x197c1234c7d84ba 0xd5c280898098ff 0x320e18f87c09903 0xa9a642c39d08f1)) (q (w 0x13ca643c6891236 0xba2644c59703e6 0x322e2fb8a2f0522 0x323611e824100b5) (w 0x12aa647cc850bf1 0x1b5c219c433088e 0x324e05d811a9923 0x32561b184231859)))) (q (q (q (w 0xbea64bc1e9048d 0x3142190c2550642 0x6e450f8c9981b2 0x326264dc8f3033e) (w 0x134c33b4c998362 0x1f3a64fc4ed193b 0x19da650c0e901de 0x32840928ca38186)) (q (w 0x4960538124994b 0x1940ce834102ca 0xd34344888d0496 0x32943c881af0656) (w 0x1dcc48088491942 0x137c48588f31932 0x10043a941659936 0x59626f890b02ca))) (q (q (w 0x329450f81b11535 0x242c4798c570f22 0x277c2e388fa9937 0x13e421388430b4a) (w 0x3296129825d108a 0x3640ce81250ee5 0x302092c4df0196 0xaa416587731942)) (q (w 0xe1c4898ca5024a 0x1494290851d07ea 0x1a3c48d89630b12 0xd0450c8c9b0d12) (w 0x23cc20086770ea6 0x7cc50e81e909be 0x3032060c90b02ca 0x181c2f6832708fa))))))) (q (q (q (q (q (q (w 0x2112092c53117e2 0x11ac204858d0b4a 0x16b4292852106ca 0x137c24285ed0bde) (w 0x2fd42fc43f584a6 0x247c26f83f5108e 0x221c34486bb01b2 0xd3c34789630d1a)) (q (w 0x23cc0dc8a1f0596 0x7cc50e80c1033e 0x1fba060c16503d2 0x23cc06081658686) (w 0x16bc42440c189be 0x14cc09243f5908a 0x13b425786090b12 0x1a3c497888712c6))) (q (q (w 0xc7c1a4868b0d1a 0x242c42389011092 0x137c40a87cd107e 0xd0450c80c10586) (w 0x2fdc347412591e6 0x113446a85f308d7 0x240442484ed0cee 0x23cc1a08a19024a)) (q (w 0x30416184df1216 0x244e12e8c3c824b 0x28642e180d9108a 0xd0c1a085f31232) (w 0x137c0db8791033e 0x149447981b9143e 0xd3c34789630b12 0x19dc06082c3033e)))) (q (q (q (w 0x59248cc1251216 0xd0c176416581b2 0x4940dc891917e3 0x187a060c8f30182) (w 0x2e42c386170ae2 0x46408b802d0176 0x6e45f8402d92fe 0x324c0ec412591e6)) (q (w 0x2c29b82310732 0x188c16f82e10dd6 0x33c06b87ef0c4a 0x1f3441f802d01b2) (w 0xb0c01d84df102a 0x17404a40cf8bbe 0x35c1ccc6250d3e 0x46c08c80bd0172))) (q (q (w 0x20fc067820f0a6a 0xec26f88150f9a 0x1a41cc40bd8586 0x82c08a824b0172) (w 0xc940b640b9841e 0xf4c2b881130c9a 0xd6c02e8587012a 0x117405c85370dd2)) (q (w 0x177c05e847f0906 0x1f3441f8509024a 0x1e44060803b102a 0x22340dc8a1f036e) (w 0x18e4345863d0d12 0x1a3c31b89630d1a 0x1d4c0cf82c3069e 0x17647984df0376))))) (q (q (q (q (w 0x25600183c3071d 0x2e60cf87d5069d 0x2f6231845712fd 0x33e2e08a8f0f85) (w 0x33c42289fd18e5 0x15942b188fb017a 0x210c27d80b90ac2 0x28742938847012a)) (q (w 0x20543e6883f00ba 0x1e44060808b0076 0x1ccc0dc8a1f036e 0xd3c34686390d12) (w 0x137c3a9819f0586 0x162448588f30376 0xb0c1a7868f12c6 0x1a3c4b18bf5033e))) (q (q (w 0x1760cf82c3069e 0x67c05cc46b069d 0x1a4c4c38848817b 0x16242fb87010b9a) (w 0xb6c423819f0cee 0x1e444858525017a 0x137c0dc8a1f036e 0x17e205ec05d11e6)) (q (w 0xb202ec0bd00ba 0x258c4ea853302ca 0x1a3434788870c72 0x211c24282db069e) (w 0x1e443a98a1f00ba 0x67c0db81bb0372 0x137c40a87cd107e 0xb647980c10076)))) (q (q (q (w 0x242a02ec693069d 0x304442340bd8802 0x24bc2f986090c0e 0x315c552868b0a4a) (w 0xd0450c8323035e 0x20543e6883f11e6 0x212427684af089a 0x10e405e87531202)) (q (w 0xb426f890b0cee 0x67464e89f8817b 0xb405e8791029a 0x242c47980c10116) (w 0x121455b402d89be 0xcc430740bd85b6 0x237c14487850aea 0x168405b85f7145e))) (q (q (w 0x157a060c5c10b46 0x1d0a067c55b07b2 0x1d3a06bc07100fe 0x44e06b87a900da) (w 0x93208ac36b07dd 0x1fc44c411b8cca 0x5960728468824b 0x1e320b6c3bb13c5)) (q (w 0x83e3ff87a90262 0xd6e15387470cf1 0x1fec3c384b51479 0x7a4479835b0fde) (w 0xf0c0ea83870a46 0xe661d2852504a6 0xf24001838b18a5 0xd0418781790732)))))) (q (q (q (q (q (w 0x2f144b284230896 0x1024060862b06c6 0x15842af80cf0586 0x8a42ad8241047e) (w 0x17dc144878511be 0x168405b85f3145e 0xe662f9839f0b46 0xc7c1ecc9c50c29)) (q (w 0x11ae223843488c7 0x2c352447f8942 0x1abc1f64535800e 0x14d600685348a6f) (w 0x6bc25a896f13ad 0x2cd41c545718656 0x18f627c85228c6f 0x10c2326c4f90a39))) (q (q (w 0x271c2ec4665888e 0x1ba65cc860c8d5f 0x175a375c5750ab5 0x1b740f345d78d5e) (w 0x10841b146af8c4e 0x237e4e5882a8843 0x1d6a47dc5af10b9 0x137248cc75f0b5e)) (q (w 0x183a4bfc4ed1422 0x13c43f949c58b82 0xeb41d3840a938f 0x102e1ef857c874f) (w 0x13724eac5ad1575 0x13b44fec35d06be 0x28762b187b29433 0x102e307840b0c21)))) (q (q (q (w 0x28f623b86950209 0xd8a547cc870691 0x14d2201c403080a 0x5542554ab7847a) (w 0x258c2c44abb878a 0x1cb6303872d1733 0x21e04280870d49 0x146a5f8c5270b05)) (q (w 0x166c27e4bf78736 0x9f404d8b228b37 0x304648286129647 0x28ba62bc05702c5) (w 0x173c3064c878b9a 0x326e1d5849a9927 0x143a20bc5ad082d 0x158c51b46758cea))) (q (q (w 0xe6453d85a29943 0xabc1cc45538aa6 0x132c30642af89f2 0x92401e82fe994b) (w 0x329e111888d0cfe 0x18aa654c2230a99 0x13b2655c5a309f2 0x1e945528cad833e)) (q (w 0x1cb2657c525067e 0x1ee418f8caf095e 0x149465585ad0b82 0x2e9a396c33f0f4a) (w 0x14d40fd82730012 0x16842d585c514ca 0x29f429a4cab89f2 0x32c627c85c5195f))))) (q (q (q (q (w 0xf0c659c3dd162d 0x9a453f8534996b 0xf0c65a8ad50182 0x32c42d180b70d4a) (w 0x2eea658c38709f2 0x8ac58b86a50772 0xdec1c38cb1047a 0xd8c21386a49777)) (q (w 0x2eec2af80cf0786 0x2eee1bd838709f2 0x32ac29a853b0a39 0x33c1dc8b170aee) (w 0x16842e185c506c6 0xdec1c384f91776 0x2eee1dc8cb28aef 0x32c63c0831702f1))) (q (q (w 0x299c47b813b05f6 0x15402587a514a6 0xf0c2af821914ca 0x109c3d688f30d4a) (w 0x94c4b284230896 0x1e02025c4f91452 0x2a8c120823f02f2 0x2a8e3dc85610afe)) (q (w 0x8bc0f0854116d5 0x2cc3d28aa31272 0xf0c35288d104de 0x1eb44798ad5074a) (w 0x168445684510b8e 0xd8c4b28a290096 0xe1c1bd85771776 0xe2a025c4f90706)))) (q (q (q (w 0x164117457788ee 0x2dac1ce85769777 0x9bc0578bbb03c2 0x12c27c8005016e) (w 0x32d60f0822e9967 0x16465bc3d50791 0x5e46154cb98096 0x299c47b812d05f6)) (q (w 0x14d411d823914a6 0x11442e387b9196a 0x259421185a10b96 0x245c65c83bb06c6) (w 0x32cc35283890702 0x86402584f90f4a 0xd8a11dc25300b2 0x172e27c83bb1456))) (q (q (w 0xd8439486131519 0xe042e58b390792 0x8ec18488d10626 0x1642ab804b09f2) (w 0xe2c00284308477 0xe2421686a48613 0xd8c1dd83088627 0x21fc21786a48b97)) (q (w 0xc4c2e5835d0702 0x16411d85ab1452 0x8ee02584f90aae 0x2d2c21783c50d49) (w 0x23ae475824a8e53 0x15de00280af0aed 0x15fc54181e10a81 0x171c2bb86a50712))))))))) (q (q (q (q (q (q (q (q (w 0x12c1e284230b42 0xe6c1b18a290ab6 0x15de27c823b019e 0x180c30284b51961) (w 0x16b4228889b0e4a 0x107c58c85a10f72 0xc02680570716 0x15dc3d683c909c2)) (q (w 0x15841cd836312ca 0x13e411d855b019e 0x2b52026c04b0f52 0x8ee27c83611632) (w 0x12c001838b14ea 0x2a322bbc04d162e 0x13e4189823b16fe 0x2a3211dc04d162e))) (q (q (w 0x13e41b183090ae6 0x2d2e1b08ad48613 0x121423387470d7d 0x102422581270ec6) (w 0x171c2a085a1042a 0x7401383091696 0x1eac541838b0a4a 0x1eb427085770476)) (q (w 0x12c3d4836509f2 0x13458b85610f6e 0x16842e3857e803b 0x8f453a83610846) (w 0x13e4026855f162e 0x2e9a00ec39b003a 0x8f4657404d867e 0xe043948b170abe)))) (q (q (q (w 0x170c02584f906ba 0x2ada11dc01d0b8a 0x2a0c0678b170a76 0xc4c11d83630b96) (w 0x17142e1804b09f2 0xa4655423b803a 0x8f429a853b0a3a 0xc2600e84f9162e)) (q (w 0x2dac014826f0d49 0xf5418443138a3a 0x17142e18363019e 0xc4a184c4f9003a) (w 0x14e465784f903c2 0x171411d85ab0612 0xe6211dc01d09f2 0x13e4184c5a304d2))) (q (q (w 0x2dc53d82728627 0xe2e27c85a10b46 0xc4c1c5826d0731 0x7427c823b0b46) (w 0x15d447089388477 0x168c1348a7f0a6a 0xc4e27c85c10182 0x8ac2ad85530abd)) (q (w 0xe2e27c801d0476 0x14e459a82b10bf1 0x33c1c585c306c6 0x9a453f85350456) (w 0xac627c801d0476 0x33c1b18539169d 0x170c2e2827314ca 0x8ec004800309f2))))) (q (q (q (q (w 0xac41cc82b1003a 0x1ca2158c01d09f2 0x157c067836306fa 0x16ac11d80030096) (w 0x12e27c82b11452 0x1714025822b195d 0x7411d82b10b46 0xd7456a401d89f2)) (q (w 0x1714025c5c90a82 0x314c29a82690b46 0x84c00180590456 0x7444584f90a46) (w 0xac6612822e8477 0xe2e2d1826b045d 0x155c29a82b10096 0x13e42918213047a))) (q (q (w 0x12e11d801d1116 0x1c7a117c33f045d 0x149416685eb18f6 0x16b410c81e91116) (w 0xe2c11787a30f6e 0x148c11d81e50562 0x314a117c4f9003a 0x177400285390e5a)) (q (w 0x8bc224859d0862 0xac627c801d1116 0x2dc1c5c7230d49 0xeec61c82b08aa7) (w 0x28a42ee853906c6 0x2c5c11d85530b46 0x14d42fe82290096 0x13e42918213045e)))) (q (q (q (w 0x314a025c01d1116 0x148c1c5800504de 0xe2e1cf85408563 0x16ac02587b90b82) (w 0x14d411482b10b46 0x148c109823b045e 0x12e00e888b09f2 0x49c3b182d106b5)) (q (w 0x148c0f48c53004a 0x9a4144828d0f46 0xe8c2e485a304a6 0x15d43db85410a6a) (w 0x148c10985250626 0x156c2b0801d1116 0xe2a117c4f90096 0x7444585230426))) (q (q (w 0x170c1cc423b89f2 0x74445853906c6 0x9a627c804b019e 0x1e9415880571545) (w 0xb43d6826904da 0x16843d584230896 0x170c4b28a29178a 0x79411d853906c6)) (q (w 0x156c00e888b0afe 0x12c2af83a5019e 0xd8a00ec22f09f2 0xafc23c404b8a72) (w 0xc401788a2845f 0xcec0f2833c805f 0x13c445487388063 0x2034242876a8477)))))) (q (q (q (q (q (w 0x1fe4242876884d3 0x13b41cf8bee851b 0x2dc13b42b19422 0x101a189c28f0b3a) (w 0x27c419dc35f06c2 0x11cc1ce8a70867b 0xe8e1d0803886b7 0x1ed229ac0f90f55)) (q (w 0xe742fc4553803a 0xd0c3d2457788e6 0x27042c345cb867e 0x1c7e2b986128d7f) (w 0x1faa391c4c509d9 0x174c1b1472980fe 0x7944b483dd0c22 0x17dc22684ec8ba7))) (q (q (w 0x3a407787bc8e5b 0xb622a802c9153 0x21a23fc0b508fd 0x3c445440878112) (w 0x22a62718a888113 0x5923c2c00d0f09 0x137c5f0416589ce 0x293e2708a4e91c3)) (q (w 0x2aa2532c4e315f5 0x138c4634a7b89c2 0x2a262738b72918f 0x3202551c4e71771) (w 0x138439d4aa9839e 0x244e0d689128e77 0x29b255bc1ad1879 0x14145704a6d89d2)))) (q (q (q (w 0x2bee2818c0c95c3 0x31c2185c4c70615 0x139c54f44c78392 0x1c862748720953f) (w 0x42608480050215 0x2bfa085c4df17c5 0x132c51344df89c2 0x28a42ee85a2944f)) (q (w 0xc002816295ff 0x2d3e19589709697 0x13e45404b73901e 0x13c42884a819116) (w 0x2f861df8c649773 0x2f8e2b385651145 0x13d25f7c36b0a25 0x2cd42a04c0d8dba))) (q (q (w 0x149c4334c258a3a 0x2eec2ac4c2b90b6 0x33c2bf4bbb8ab6 0x149c4314c3d8ab6) (w 0x149c42f4c7190ae 0xce43084c8190aa 0x18de31b85229957 0x32be41c85af1079)) (q (w 0x181a658c44908ed 0x1d8a659ca6511f2 0x10442c845358a6a 0x2c00681d6996b) (w 0x340e84cb9800e 0x32f629285fa9977 0x176a146c28d0fd9 0x149c2f54cbf889a))))) (q (q (q (q (w 0x330e21485a09983 0x12aa662c4290d29 0xcac4eb4cc782ae 0x1b5e1e286d69993) (w 0x18664eb861913bd 0x1a92665c96313bd 0x175c3074ccd809e 0x175c5ef85d88baf)) (q (w 0x17342fb4bdf8816 0x333600f8ccc999f 0x18da668c3a50959 0x29843424cd383f6) (w 0x12644ea860699ab 0x224c44d86cd0e4a 0x335e1b587a893ab 0x1ed466cc01d0f65))) (q (q (w 0x2bec24085e899b7 0x9741544cdd95c2 0x15402c89dc99bf 0x338e1a1876899c3) (w 0x240c2238a97143d 0x16b46394a1f8cee 0x6bc1958af699cb 0x1d843be852715ef)) (q (w 0x134c39f877f0c56 0x19dc2008905089a 0x287e50f877707fa 0x1dac20488e70ef9) (w 0xd04239833d0ed2 0x100c434877b0686 0x1d8c257839b073e 0xd8c262876109d2)))) (q (q (q (w 0x13943b884c1097e 0x2834261877f0ede 0x23bc34248e7943e 0x3fc62f4a1f869a) (w 0x243c1a44c5f88aa 0x2c0068766921f 0x31d41804ce7800e 0x12ac252812d0812)) (q (w 0x1be03788b88603 0x197e124865f0691 0x22e6006800703a5 0x31d641381f30fd5) (w 0x33a60a281310f21 0x1dc2675c25d1011 0x1fd2676c0e501a2 0x1e02677c7e70446))) (q (q (w 0x1ea2678c13b028a 0x2002679c4e109c6 0x33d63b587a501a6 0x33b43b480d30fd9) (w 0x7cc068877699db 0x92446188c699ef 0x33e6005800e9187 0x309a67dc3a50a9d)) (q (w 0x1b4461462f8c5e 0x31ee63d86149187 0x33f63fc81f310b1 0x21a267fc39d10d1) (w 0xf041ad4d018736 0x169428b80af03aa 0x11344b28cc510d2 0x28944ee8cff06c6))))))) (q (q (q (q (q (q (w 0x33fe21484a913d2 0x312a681c0e50555 0x34161258247007e 0xd224d5c9ab17e1) (w 0x16b45074d0798fe 0x1b8c2f588d30a22 0x2c72507c88711da 0x8a43754d0984d6)) (q (w 0xb2c0d3834a8453 0x342e12d82ac8dd7 0xf842bf4d0d8132 0xa1614281d887c3) (w 0x257a687c5070412 0x68c4ac4d1180fe 0x345603689589a27 0xac62fb82b10bf1))) (q (q (w 0x7cc42a4d178372 0x346612588cb0fea 0x235268dc8d510c1 0x158c65447358e6a) (w 0x1ddc0d387b09a3b 0x34861668aac9a3f 0x32ce19584b51965 0x11da136c26d0b49)) (q (w 0x1b40c44d23815e 0x230a693c1451a4b 0x1b43d548c38446 0x2a861938aa09a53) (w 0x245a444c8890691 0x89a695c8f31742 0x34b6123824b007e 0x1abe2d785bd0d5d)))) (q (q (q (w 0x91c124801303f1 0xb3c163862683f3 0x160c2f18604858f 0x2b7e0ab8ade9a5f) (w 0x34c62f586010b05 0x7e630f865703f1 0x30c232bc4090b21 0x2722618c839195e)) (q (w 0x153221ec48f087a 0xefc610448f8de2 0x2b8e571868a9393 0x25ac17f8ae70aa1) (w 0x50430b4ae78cfe 0x34d617285f69a67 0x34de2b1848f0e71 0x157269cc39b1115))) (q (q (w 0x10642cb4d3b8772 0x245c1df88f29a7b 0x350626984029a7f 0x1d443c78d4389da) (w 0x27fe4ff86049a8b 0x10043a881a9189d 0x6a40d18d449a8f 0xd841db4d45833e)) (q (w 0x286e50d8680876f 0x191a6a4c0e10c2d 0x24aa19ac335066e 0x26126a5c2c30f96) (w 0x1b2452749858b5a 0x5142558830949f 0x6fc2764d4d825a 0x35462e08a2e9a9f))))) (q (q (q (q (w 0x13ca21fc43f0b7d 0x16b45ad45bf8dba 0x354e26188f296b7 0x149c2b089a90bd5) (w 0x17043084d5597e2 0x356612e86809aaf 0x24e41cc85611319 0x96c6868680931b)) (q (w 0x2602686c6150cf6 0xb14110821b00fa 0x301c123824b0592 0x7cc68686150cd2) (w 0xa84123407d863e 0x118c30a8669180e 0x1b6c27a852c9ab7 0x4430b86230c3e))) (q (q (w 0x91c15582210436 0x96c446891b10ea 0x243c344825d04aa 0x7cc18f88d5151e) (w 0x1b7411086249abb 0x13cc17d81f10132 0x97463e8cdf137a 0x1f2440988391862)) (q (w 0x30940f18afe9863 0x91c17d81e904a6 0x160c2928b6a9abf 0x24e461e856103c2) (w 0x30c427c8d5f0432 0x246c33f873312c6 0x1a243478835111a 0x204c2a188d51aba)))) (q (q (q (w 0xc7c3f687c91066 0x24ac41d8801107a 0x20f40f988d69863 0x32a26aec8370446) (w 0x187c36d856903ce 0x97412d86170c46 0x25ac65382fb0642 0x1a240f881eb0cfe)) (q (w 0x88c18f88d511ae 0x30c441b8d5d0ad3 0x1f2441988131256 0x30c6400883d0fda) (w 0x14bc1f4c3e906e5 0x1a9c27a85110a2a 0x188c312861f0db6 0x21d415580110c2e))) (q (q (w 0x97412a825b1236 0x243c34482210436 0x301c46a88d7151e 0x1d42603c1f3063e) (w 0x764200862300d2 0x88410d88210496 0x34346ad807d0cd2 0x1f2441988130c2a)) (q (w 0x181a034c1f3063e 0x91c330892f15e2 0x113465e8af680fb 0x327c33b87510f1e) (w 0x31741b146618802 0x1a4330890b097e 0x1dc40dc8a1109da 0xb0c16482c50596)))))) (q (q (q (q (q (w 0x1f244198813180e 0x191a034c543107a 0x147411885c50a76 0x188c27c81d90732) (w 0x7ac12e825b1072 0xbfc01e81e903e2 0x197c46b82fb0642 0x1fb43e488331026)) (q (w 0x2354344867f063e 0x198627c898c8643 0x76427985b70b25 0x26431286230dba) (w 0x31f466f81f103d6 0x198441c89bd04ba 0xc8410c82210436 0x246c33f8733125e))) (q (q (w 0x204c46a86890d16 0xc7c3f687c91066 0x1dc2190c8350a86 0x16de16182cb1a2e) (w 0x20f43f680690642 0x13b4257807c80d3 0xb0c16587710372 0x15a203ec31f11ae)) (q (w 0x88c03e81f30b6e 0xd146188069106e 0x1fb43e488331026 0xa9a034c801107a) (w 0x34ca03ec2cf03d6 0x15a630f8321827a 0x28122dbc0db1a91 0x86c11081f103d6)))) (q (q (q (w 0xf6611183d88cc3 0x235e06582c30551 0x28143128c0d0a59 0x88c123452d84b6) (w 0x165a4c6c4f9106e 0x13cc21fc593087e 0x189c3288af18e22 0x13e40604c078c3e)) (q (w 0x168c4c2851c981b 0x27ec469498589f2 0x92a469c1f317e2 0x14942c149fb8022) (w 0x24e428e85611863 0x16cc2c94cbd89f2 0x343636d81d909e6 0x188a68bc0111409))) (q (q (w 0x91a699c07900e6 0x2dc1394d498436 0x2bc636e8af0816f 0xaaa6adc2370b0d) (w 0x246c43a852d13f6 0x1a24110821b111a 0x20cc40983491a0e 0x341a296c1f30f92)) (q (w 0x7cc29689fb8446 0x14b60f98a8f04ba 0x223444386f71aa9 0x7cc17a82470cc6) (w 0x14b418e878f09b2 0x184c2b088d28cc7 0xc743c784d90cc6 0x345a296c52d062e))))) (q (q (q (q (w 0x221c2f582ab0a66 0x88410d85ad1236 0x341c2d186890d1a 0x204c27c8349121e) (w 0x20e412987c91066 0x27ec41b466384ba 0x24ac29688350cc6 0x20043f680691076)) (q (w 0x222644489848cc7 0x15ac24983e70761 0x1ab40f38ca90aa2 0x281431186250db6) (w 0x25ac653889b05fe 0xd2432f86890cfe 0x20dc1f3c25b04ba 0x7c40f586611112))) (q (q (w 0x97441c866303d2 0x1f24419881304a6 0x20ec495852d106a 0x124e40087ed00d2) (w 0x188c6868cbd1071 0x26410c82210436 0x258c15482fd05f6 0x1a3c48d867f0e66)) (q (w 0x204c41b83490d12 0x14b441a87c91066 0x2a3c0f581f103d2 0x19fc34483488ad7) (w 0x124c2b5822305f6 0x1fb4034883b1256 0x14f469c44939002 0x2e442b9864706c6)))) (q (q (q (w 0x20ec495852d106a 0x18442e485c70c26 0xc5c18e878f09b2 0x1fb412e88390926) (w 0xd3a29ec0691002 0x2234344856b995a 0x1a4c2b545c9848e 0x19440f38ca90de6)) (q (w 0x20dc2e481eb0c3e 0xbd430985610a7a 0x14b43e4883304ba 0xc5c3f6883b1256) (w 0x1e3c26c83190636 0x1a44008493063a 0x14f655586788a5b 0x184a2b5c1b709d9))) (q (q (w 0x33b43d545c989b2 0x13b40db81bf0cbf 0x17242b0853d0552 0x1e3c29687ed09b2) (w 0x24ac2498317063a 0x1e3a249c0691002 0xc5c18e8d5709b2 0x17261cf89048a5b)) (q (w 0x17040dc85f309da 0x19e660688368cc7 0x7c40f5883507ce 0x20cc4098d0703e6) (w 0xfa21f3c7ed0f92 0x144428a852f0d4e 0x35441a8a050c4a 0x198448782ab131a)))))))) (q (q (q (q (q (q (q (w 0x13bc1f382210436 0x204c129825b126e 0x22343f687c91066 0x1a2444d88751236) (w 0x19e441a425b8692 0x2a3c17d81f30446 0x1a2433f87ed04b6 0x352c33187710692)) (q (w 0xd1403488010a5a 0x124420c425b8926 0x13cc2c985970b72 0x189460386db0d72) (w 0x88c110821b0c46 0x337c4de82fb0132 0x246c33f87331136 0x1a240f981f103d6))) (q (q (w 0xf9e12e8349151e 0x1e3c1f4c4d90ad5 0x24142764419863a 0x20cc40983e68923) (w 0x1fb42ef85fd0f92 0x242c50d43e78832 0x240427684d90986 0xf9c16587710372)) (q (w 0x96c41c825d0832 0x1a43f68801068a 0x1eac1a180698926 0x268c02a8c6484b7) (w 0x1eaa249c55f07cf 0xb84323452f8686 0x88c17d42df85be 0xa54148860e85c3)))) (q (q (q (w 0x1e3c098852e8b73 0x102a323c0691002 0x2bd4400440b8b9e 0x149c5524661907a) (w 0x2e9a331c83d106a 0x198c27c8c0507ce 0xd0c69f891711e6 0x198441d80691002)) (q (w 0x264c0c2852e87cf 0xf9c41b82231316 0x200441e831f00d2 0xd0c47943e78cc2) (w 0x198e1f988ae8a5f 0x23cc568856b0f1d 0x20ec50f84af1062 0x195c2524679863e))) (q (q (w 0xd0c6958d3f09de 0x1a2425787330cf2 0xc7c0348b83143e 0x20e43308801107a) (w 0x195e41d83e7195e 0x20dc2b18ae31705 0x20ec1f38caf0cae 0xf9e400883d063e)) (q (w 0x195e3a884011041 0x5140c48d2700fe 0x353469287508cf3 0x20041df89030802) (w 0x234e0db8c9e9113 0x200432384c51a99 0x15844ff85828c8f 0x86449789630aba))))) (q (q (q (q (w 0x2e0c4c9868b0d1e 0x34fc4798647063e 0x20f433083430f56 0xf9e03483e71002) (w 0x7043a8806d1195 0x4c43c784c509da 0x88c446867f05fe 0x20dc6a3883c921f)) (q (w 0x19841a189170f56 0xf9e034880107ce 0x1dc4330c4d91a9d 0xd3c18e82db0f1e) (w 0x20ec1f387d1069a 0x353c3b847d19002 0xd3c18e82db0f1e 0x1b432b492b869a))) (q (q (w 0xd0c3d588c700fe 0x20c443b80691002 0x291416f87ca8caf 0xe9432349858b82) (w 0x208403f83ed0312 0x1a41a187ab1112 0x2226296890e8c8f 0x17342b08cfb1685)) (q (w 0x243e2618a2d0c26 0x1e3c41a8a7f0669 0xbfc573813109e2 0x20e427f890f062e) (w 0x191c41b82231112 0x195c26183430f56 0x21dc33f893d12d6 0x1a43e883e71002)))) (q (q (q (w 0x1eac44b8678866b 0xf9c418834d0832 0x106619a86891002 0x1afa323c3351569) (w 0x1bdc3238657862e 0xcd41f384190986 0xcd42978068866b 0x15642cc8afc8833)) (q (w 0x183469f8bad115a 0x61417f4647922e 0x191c41b82231196 0xd0c30983170f56) (w 0xd34344888d0cfe 0x10642618613062e 0xcd41f380691002 0x20043ea892a830b))) (q (q (w 0x130c0c285611076 0x245a0c2c3e70832 0x173433b46478686 0x19da33cc4c30c1a) (w 0x26fc2fb47d19752 0xefc45682df1842 0x19e42618575130a 0x14b44448ab485bf)) (q (w 0x13fc5bb8ae48a5b 0xb7c41b852d076e 0xd0c3d589170fa2 0xcd40c284190986) (w 0x616034880107ce 0x96a16fc1c309d9 0x1e720c2c1851a8a 0x92212dc7990b5e)))))) (q (q (q (q (q (w 0xb343c3433580e2 0x99e3ec826687cf 0x52a20cc3650a41 0x11ba0a5c61d0c76) (w 0x99a296c35106aa 0x1a6a133c1cd013e 0xcac3c6463b80da 0x1a6e1b589988cf3)) (q (w 0x52a3ecc2c50c3d 0x2b0a444c07500f6 0x167c1cc48978b5a 0x1b14245490f8b3a) (w 0x1b1603c8c188917 0x1da2394c7290f45 0x1062495c9911806 0x3643b1441983d2))) (q (q (w 0x62a4c2c45519da 0x2c45c498d80fe 0x27ee2e78d349173 0x156250dc5731a75) (w 0xeca50fcb7f174a 0x7cc4934a45879e 0x29fe3518374924f 0x1d22547c0711315)) (q (w 0x2b22555c75d059a 0x155c1e54ab5859a 0x1144064405980b2 0x2ad43db40a7814e) (w 0x23ac08a43cb8f46 0x83c52d48eb83e6 0x94c340420f824a 0x208c09d878c956b)))) (q (q (q (w 0x2b4617c82489587 0x2b8e41880e50fdd 0x309a5bfc13f0d2d 0xe4c1ba4b919262) (w 0x1c0068cf8974b 0x1e6c19588669807 0xc0028166981b 0x329e0a287e682cf)) (q (w 0x125a4cbc99710bd 0x3ac35246c78d8e 0x126c1b7849881d7 0x2fbe0f98bee86df) (w 0x20a265ec36b0a29 0xf9c3cd4cf98ac6 0x1fac166882c87cf 0x1c00686d899f7))) (q (q (w 0x133c309400d8016 0x97420885969a0f 0x1f3440a88a29a2f 0x52431148a3907e) (w 0xebc24e4d25828e 0x7cc5dc43af8286 0xeac0998a6c9a57 0x201c660880c94db)) (q (w 0x1d6445f875e9a73 0x231c3dc4d3b8e96 0x1fc3d24d47901e 0x22fc3dc4d4b8ffe) (w 0xf140ed4d4d8f4a 0x3576069877c9aab 0x20bc6afc07f184d 0x1c43a94d618f3a))))) (q (q (q (q (w 0x18226b1c24b1046 0x2e9a6b2c82f19f2 0x1e1449b4d67877e 0x35ae4d180949ad3) (w 0x21226a3cd471091 0x5e26b6c80f028a 0x5143a5406180c2 0x62c0c3806d0ea6)) (q (w 0x35be0aa84a682f3 0x35c6407822310c1 0x2c2a6b9c38b1745 0x35d61c18a970892) (w 0x32ea6bbc22d0abd 0x2e1265dc00b000e 0x184430985d90af2 0x2e1614782768af3))) (q (q (w 0x23ea658ccb10bb1 0x158c53148fb8ac6 0x35ee0e9855e9af3 0x35f63ae80711059) (w 0x29a120c24107c1 0x65466640a78536 0xf860798c5e832b 0x261262fc1c91a1d)) (q (w 0x139408a4985853e 0xebe27183ae822b 0x2a72666c4e91a21 0x73c3574a9d89a2) (w 0x10f61aa843c8d5f 0x18ea687c1bd1a85 0x6a468a463b8352 0x6860d08a6c9a23)))) (q (q (q (w 0x492502c1cd1409 0x1384358412589d2 0x29b62748a988d63 0x326a0cac0ad0329) (w 0x171c54e4a9989c2 0x1abe28386ae953b 0x349a39ac31f0e69 0x13841b74c9b89c6)) (q (w 0x1be270806e86df 0x1ec268ac23d1171 0x121439f4cd799ae 0x9a44004d278eba) (w 0x360609d879c9aff 0x360e5e98a391855 0x21026c2c4af05bd 0x361e23688e106d6))) (q (q (w 0x30f2296c52d1025 0x1c644474d89847e 0x4131471997e2 0x2f4c6c18c708003) (w 0xe8e1d1812a84c7 0x29c2353c6a706e5 0x2b842c04d838852 0x31841098d729b17)) (q (w 0x10a42524ba39746 0x44c6a687b29ae7 0x363646d84069a9b 0xd8a504ca090805) (w 0x23343d94b27964e 0x1c662b08718919b 0x363e6788ce90f59 0x30f26c8c0bb050d))))))) (q (q (q (q (q (q (w 0x3f449a4d9383a6 0x2ec60aa8bb09b2b 0xd32075c0f101d5 0x296c29a4c7f98fe) (w 0x107c2d245358196 0xe3646d838c9b2f 0xe3a5cbc26f172d 0x73c2cb4d99877e)) (q (w 0x1a245b14d9b839a 0xa3c60e4b639136 0x36761df8d7a983b 0x367e02b804f071d) (w 0x368605980b50b55 0x6126d1cb790a5d 0x36965bc84e7067e 0x136c6d3caa51229))) (q (q (w 0x67c27f8b4506c6 0x264a6d4c4c509da 0x355c3d989150446 0x67c0b78da9003a) (w 0x1e945a584c509da 0x149429c8343025a 0x7fc1c385210a46 0x2de46d1833f1b4a)) (q (w 0x1eca00ecb790c8e 0x136c5d68915189e 0x67c33b83fd0c56 0x19da26dc4c509da) (w 0x5bc27649938846 0x1e945a584c509b6 0x32ae3748caa89b7 0xd0c26d84e70309)))) (q (q (q (w 0x1d1a26dc647003a 0x1a2c347892f13fe 0x27fe1958563069a 0x1eca6d1c7d1122d) (w 0x20da6d2c78113fe 0x3694273878f13fe 0x136e19f84da9b4b 0xd8c2ed83dd1821)) (q (w 0xcfc1a18b4a9b53 0xdfc2768da902de 0x331423c84a1083a 0x7426d810308ee) (w 0xcfc1a18166803b 0x139c41b401d803a 0x28ac33b41678f66 0x13ac25544db922e))) (q (q (w 0x136c4ae8d1c9b57 0x24545c1868912d6 0x273c0cf87b11b46 0x34fc0b384fb122e) (w 0x139c4e785cb1b56 0xd0c48b801d030a 0x36ae1df8b9a89b7 0x347668e85630dd9)) (q (w 0x1ee46a9890715c9 0x172c6d581671a3a 0x149429c84ef09ce 0xe1c2908523030a) (w 0x245c00e84db03fe 0x278a26dc33f0686 0x10741bf836307aa 0x136c081847708f2))))) (q (q (q (q (w 0x136e297801d803a 0x33cc3d684e91045 0xe144f1c343120f 0x7426d810308f2) (w 0x136e5738688803b 0x67c0df80bd0ec5 0x16b438c4ae789ce 0x2d2238cc6110c26)) (q (w 0x26e4276831d0d16 0x2d2a4dccb4b0f02 0x2d2651589cf15ce 0x1ee44dc8ae7139d) (w 0x2d243da895d1a3a 0x1ec42938677097e 0x59c4ab891709f6 0x2a743dc49b989ce))) (q (q (w 0x14941fc86771a3a 0x148c29084ef09fe 0x744dc81ff070e 0x61427385cb122e) (w 0x369a4dcc34302ce 0xe1c2908a2d0a4a 0x13f40cf816f03fe 0x2eb45a5842309da)) (q (w 0x240c33b8b9b115a 0x26e41df8d6707fa 0xc0c284e70b96 0x19d24dcc343122e) (w 0x1c6222bc45708b6 0xd3453c831708b6 0x1c0437b869310ea 0x26e222dc19f1192)))) (q (q (q (w 0x1c666628675867e 0x19d44dcc10317fd 0xdfc201840695cf 0x2d7c5238479083a) (w 0x40c00e84c315ce 0x2cf200ec7190cea 0x1c6634a8479083a 0x2cf63d884e9104d)) (q (w 0x20a43ff8c4f105d 0x67c2018d4d09d2 0x1dba5a4c3611422 0x2d2438c4cf3834e) (w 0x19d4081801d15ce 0x1dba00ec343067e 0x1c62573c76309d2 0x2dd25a4c42913ce))) (q (q (w 0x13f438c816d0776 0x19d4081801d1692 0x7633a8b79067e 0x138c3d846758a5e) (w 0x138c3dc4b499082 0x2ffc4834b759092 0x7633a8103003a 0x19d642084e1104d)) (q (w 0x1d4a00ec3430039 0x13841fa4d4d89c2 0x251c36f43f591be 0xb864a382e08dbf) (w 0x25125b9cb730f11 0x1b7c48a4da79326 0x12bc26184c500ca 0x1a941e08da7071e)))))) (q (q (q (q (q (w 0xcfc0c284e70b96 0x13ec5cb801d02ce 0x27421c7c6470686 0x139c0eb8195085e) (w 0x7419f81851ace 0x367c48184aa832b 0xefc00e8d99032a 0x240c6104195871e)) (q (w 0x7419f8d6703ae 0x172a36fc38f077e 0xb0427382c30e6a 0x24540f08205030a) (w 0x12bc26185610afe 0x12b4255855d0b3e 0x367c19f8d6b00a2 0xfe40ca86df0116))) (q (q (w 0xe3c00e8d99077e 0xaec2d541958c8e 0x81621484770852 0xe3e35284e90f8d) (w 0x191e3dc84e9105d 0x1b7e5b9894712e1 0x15742d2857717f5 0x12fc1b182bb056a)) (q (w 0xf1467084a50986 0x279c5e0847703ae 0x654214820509f6 0x138c3e74195803a) (w 0x171c6cb42058d4a 0x1cd620f86768aef 0x1f3e3b984e30ec5 0x1bdc38a8d310691)))) (q (q (q (w 0x274637388750d26 0x2fee29382db15f1 0x67c33b85c312a2 0x1cd415d84ed0b4a) (w 0x3e43e789071692 0x35ae0ca852f0202 0x19da6cbc9650ced 0x1cd415d85a5089a)) (q (w 0x14bc08089071ad6 0x138c4014101832a 0x35ae20f84768577 0x14bc0808d998cee) (w 0x4060ca89e3032a 0x65636984e70d49 0x14be41a84e70f61 0x228438a84610e05))) (q (q (w 0x25743828457111e 0x255c27385270f6a 0x354c22d89ce88af 0x255c2938d1d122a) (w 0x136a22dc8f3122e 0x369418f8b83098a 0x273c6d1819f122a 0x172c4ae822308b6)) (q (w 0x245c19f818509ce 0x59c29788f30202 0x2e846a98c2088b7 0x740ca845b077e) (w 0x245c479810109fa 0x25144df8a7688b7 0x23cc48b83b71aa6 0x58464843b78012))))) (q (q (q (q (w 0x115c0b344618012 0x10ce21984ac88af 0x23cc00483c11b3e 0x245c00e845b0202) (w 0x1d9c0d38bfa88b7 0x7437a86ab01f2 0x24040df833889b7 0x32c419f82f10c22)) (q (w 0x116c08084db0582 0x7540ef81d10d4a 0xe3c26181db03ba 0x741c787d1003a) (w 0x11da178c45b1b2a 0xfe4210c9d90842 0x81422d890701fa 0xbc600e82f109b7))) (q (q (w 0x1ccc53c8b0118e5 0x1b4e278872510ea 0x1b4c302833f1905 0x1bfc3f285630b5e) (w 0x27dc2524703803a 0x228633b841d106b 0x1b644e7819f13fd 0x1c0c37a88a1098a)) (q (w 0x1aac37f838f0fca 0x116c080801d0daa 0xbc622d8d9505e2 0x1b5642184e30f65) (w 0xbc6178801d09b5 0x746ca8d9d071d 0xbc422d810109fa 0x10841dc804c89b7)))) (q (q (q (w 0x136c483820501fa 0x40427e801d05e2 0x107433b404d88b6 0x130c178c945040b) (w 0x79411f85788773 0x291c20e8afd0afa 0x130c5af84db8986 0x55419b80608af3)) (q (w 0x29cc0e280c70016 0x712030c0090bea 0x2b941de84ab02aa 0x13b42018061073e) (w 0x130c07c85791752 0x40422d804d0772 0x31e5b084da80c3 0xee4030838d08f1))) (q (q (w 0x186026845b003a 0xbc602682f108b5 0xbc219bc6d31651 0xef425242f19206) (w 0xee6274882a871b 0x25ac526895d09e2 0x136e2b185810dee 0x15e63d984e91051)) (q (w 0x31ca1dcc3b90f69 0x1294399857d8812 0x136c2c083a50dee 0x15e42b185270b5e) (w 0x107453844db8772 0x136c4aa8b8b0bb6 0x116c26dc647167a 0x17d6178810100c2)))))))))) (q (q (q (q (q (w 0x17da19bc5af066d 0x1d1c15a870919ca 0x2cf42bc81010772 0x14941ad8c850812) (w 0x13041b1856316f6 0x12bc19b8955097e 0x15e408083b90bea 0x116c59e80610c8e)) (q (w 0x130c598406185e2 0x1841e2810109fa 0x13f459842f1809a 0x1340308101078a) (w 0x1b4e16d86de8beb 0xf1417884cd0be9 0x13408084fd00c2 0x11dc18b8acc80c3))) (q (q (w 0x1f3c34980f9069a 0x19dc4648bfb0e02 0x241c5a48901033e 0x2414030895108b6) (w 0x116c0308907176a 0x138c3c042f18202 0x1f3c19581bf0f22 0x1c043498bfb069a)) (q (w 0x149c276819f0b02 0x6c448c45f58ac6 0x149c16d8bfb0bd6 0x1c0e22581228dbf) (w 0x2dd45a485f512a1 0x17d603086d505e2 0x1c2642284e30f69 0x17d45ba84af066d)))) (q (q (q (w 0x2d2422d895105e2 0x18436a81010e12 0x149415a85f885e3 0x11dc239836511ba) (w 0x2dd42ed85630892 0x13c4178862b0fa2 0x241c5da8b490daa 0x404030870908b6)) (q (w 0x11dc1898610856b 0xd3407c82c1062e 0xb0c34987cf03d2 0x26ac3808bfb0ce6) (w 0x25440cf88c90a4e 0x15fc4828ba91202 0x32342b0822d06ca 0x157c1fb83f90cee))) (q (q (w 0xf0c4d1899d0ab2 0x2d244838bb5056a 0x13f422d804d00c2 0x313c3d2404d8202) (w 0x152a030c18509ce 0x25dc63941018dda 0x564336422d8ac6 0xbc60ad8654856b)) (q (w 0x20b205ec0bd0edd 0x20b222dc83b09ca 0x2f62728827017a 0x1322facb8b080d) (w 0xaec2e5404d8686 0x56c3ee42bb867e 0x1bb6195891c8cdb 0xef61de81610955))))) (q (q (w 0x1d1e3ff84e11005 0x1f3e42484e1105d 0x2f6c61c81d718c1 0x10ac4dd47dd8706) (w 0x1e921dec3bd071e 0x291a4aec7ff09d2 0x35343a7438d871a 0x1e34270879092ef)) (q (w 0x26ae11785209347 0x26ee52383c50949 0xf1425580550ab9 0x277c2c385790ac2) (w 0x3654347838f12c6 0x245c00e819f1706 0x13b419f895d120e 0x13b3)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,98967590600839),(5,98967590600843),(6,810742502202245148),(7,657604719695413264),(14,12282028127),(22,14630510679),(23,16617053857904990317674203731435069449),(24,138551150198940),(37,1121524415823773900),(38,15436537951),(44,130305953980587),(46,29058596896),(48,64684394249815548582682656),(52,117660227911766),(53,12322888963681947885575),(55,3357663238223441420305),(62,1396182408629731369),(67,932325396946477086),(68,716156463526002742),(74,8671005660219421343883),(81,916177787583101432530488442964),(82,64079857652130375701569672),(83,134700644655253),(91,950361788171845811),(92,15636824096),(94,74961887246206007723614240),(96,9335174031210683580598),(99,5132063721132004319698894655750350),(103,129207784546474),(107,86871082917903),(117,6752197464743073595422),(128,486447590608224330),(132,963870386419859607),(133,12618090910408166268998),(137,113260302041103),(138,1504258906229694478),(141,51679865389070),(146,43432857034774),(165,1825580289944514897476308764278790),(168,1094495670428213395),(178,12617969311018801094687),(179,1053959971152937055),(182,129207314784410),(188,708167595791243879977809338390),(194,14362820694),(202,7895918112562423578719),(208,3948013102772724670481),(227,80273610948643),(232,91819019944070),(233,94018043199622),(234,98416089710726),(235,124804368777350),(236,14905419600110310195234),(237,92918531571846),(238,95117554827398),(239,99515601338502),(243,194621209362531),(252,6125540270295956658545212006924322),(256,100066833784966),(257,126456253825191),(258,120410953375951),(263,510087517066062494028345368598),(275,10994736881380184383498),(276,1139539913509134509),(278,37783212025555050325401682),(279,118210789040295),(285,4243233078744483151910),(288,16913375373),(295,1450128),(296,14765252763),(301,9298248970029465772060),(305,623996742129907791674471022648),(306,11289920813158069854226),(307,282270278373146871828672757766),(308,9150422813659485626426),(310,1099011913835569335),(313,837769598330101906),(314,1089971177462849682),(315,1089973376486105234),(316,1089973376620322962),(322,122105824769582096451960866),(323,126034796609696959604080660),(326,9150548930945954291766),(343,9187577560622870356153),(344,16711614624),(345,1121529913650512103),(346,990912328840241299),(349,119859049127994),(355,123617129618052973334986786),(367,14765203601),(368,11585690271164783878194),(374,136351858475160),(375,463901551635988494),(376,990912328437588107),(384,544759813427198308464242081834),(388,9187577560622870315189),(389,9335147000265996673211),(393,134704335896755),(400,117570471193471488694116358),(410,166031557738513),(411,64984375035303529540280412),(413,14295875728),(414,9298280542513307173008),(429,1049465171444646094),(439,57491443542417847953778846112267059206),(441,12027664488512367419398),(442,12027736546106405347334),(443,12027736550504451858438),(453,16644907176),(454,8634067138824709456011),(455,7600770207383070752863),(460,9187577560622870315190),(465,55616786528941771397922950),(467,2028466291749516073564784185065478),(471,12765628834200420605963),(472,12175256455500821782538),(473,262466865186225991416331452422),(474,827043686533885362014251483206),(475,76473487368716941876355167),(476,1089984370125455455),(478,4462672395527938276014226127503455),(485,74960116142570261306408990),(492,481936841202163762),(496,968361341193633816),(499,1116992773615460380),(500,16979845277),(506,76171255841751290015031391),(513,1736849),(517,9335174026259726770348),(523,1103450634491494460),(524,127558851551271),(525,12470512453668838203410),(528,968387733029568659),(537,8929210537655118545042),(542,247616723276773655335487995922),(543,921139219441970303187357696050),(551,121508115734677),(555,5111781311528352622219807018442839),(557,1117010369157464159),(560,8929210537655118815371),(561,563001634427650090),(565,1089992620489990290),(573,968389382498762887),(575,133055739748507),(581,297135835857880420980431011864),(583,1914089222441812010),(584,16980181152),(585,8670987648569691422859),(605,247616118703174372530829410332),(611,255045873673483131460744527882),(612,121510733349021),(614,1135036313882042570),(621,41875590789774393438452126425900367967),(623,481935743771099215),(633,194620672491619),(634,194621209395299),(635,10551929453568162258970),(637,15705358563),(638,16242229475),(639,16242262243),(655,1044962122311188519),(662,1540348726613663766),(663,1035945572643422303),(666,453133812519664054371885465624),(667,1661879944848424974),(670,2547820),(674,4464594007626380156950),(681,1058472916629209118),(692,16616688732437931716369072554770653190),(693,14765252765),(696,4612167953619053944849),(699,1139544310817661106),(700,1053955573106425951),(702,13651540937845836177511),(717,134705611301043),(724,134156727894067),(728,13872496542212319518776),(731,117570471175457090184601610),(732,139104060121269),(735,224307486441571),(740,16980451549),(741,12281397278),(744,136903493353653),(745,1067474071389175989),(747,9335169527061367193780),(749,9298280542513173004488),(760,9187582057624823603383),(762,9298280542511562326160),(778,3539038),(779,14351864145614343323654),(780,68726658138172),(781,14499438098204019736582),(782,14647012050793696149510),(783,14315123789751604543522),(784,2312442300355490579888528234397714),(785,14942159955973048975366),(786,15089733908562725388294),(787,15089887040847405711394),(788,309521584070567438007828676663),(789,136905574105288),(790,117112149631127),(791,3357478575795245129742),(792,3547451),(793,309517352055422027111600873532),(795,8523413693231168536710),(796,3449113),(797,423371352402214929),(798,1094503917571063974),(799,1292601819780579388),(801,2547999),(803,1135020366399242335),(804,3547423),(805,3318049),(806,1094503917638443174),(807,14794739135668052885538),(808,3187043),(809,3187015),(810,990912328437547147),(811,202327119855677),(812,3186987),(813,3219755),(815,7896026205551489368087),(816,16979828889),(817,9150625516332567322824),(818,995415378779332754),(819,14315123807345938333762),(820,3547439),(821,282280554095039643588122443794),(822,990912328303370379),(824,3318087),(825,57181517430822),(826,1035947774887903327),(827,1736911),(828,927827293534535741),(829,3547447),(831,3383611),(832,423371354281492506),(833,3039547),(834,14020088512500852293692),(835,80273610948675),(840,19260702752),(841,3547457),(842,14430126215),(843,2028448957264014187361744988487686),(844,3318091),(845,13208332681419566997559),(846,14942313105852063088706),(847,15052993570294320398402),(848,80273610948709),(850,711649014735487006),(851,15052930516600733884422),(853,1035908187906162790),(855,37783396502000237560561704),(856,409871001766641678),(857,3514703),(859,3187027),(861,3383639),(862,3449175),(863,202327119855804),(864,3514711),(866,122407096840658888262115343),(867,11843233084270147420234),(868,2842911),(870,3514715),(873,5111627780967554304285267760250905),(874,1053962170176192607),(875,1058466323049701515),(876,702641815480746012),(879,113648325292738574818271257),(880,1117021357562339383),(881,3449191),(882,138554237534410),(884,139104597278893),(885,1441184869798633497),(886,37783396497488938466017309),(887,3416427),(888,3481963),(890,1116972981198831736),(894,8389484638),(895,1053922586415644778),(897,7859263322892843270280),(898,9298275992726473170974),(899,3449203),(900,1089990967195222111),(905,1090000867430719627),(907,37783396497499936804012088),(908,986406529585561735),(909,122408203798455938494070850),(911,1139539913106628796),(912,27506272499040244306853919),(913,14698152093),(915,563008783602384956),(916,927841589400092687),(918,136903493353632),(920,6308724768),(921,3383667),(922,133605092909263),(923,3440734),(924,3473502),(925,4243215057748501389391),(926,11585118278274758623261),(931,981897980947456058),(947,684627416971264024),(962,98968060395688),(976,1441184320109936669),(990,819735405792378934),(992,837749804301860922),(993,9003105606939157643476),(995,927821796849270862),(997,139104933011640),(999,1135026966690234463),(1000,139104932905167),(1002,2629740),(1004,117269494108169190139822114),(1006,1040449725315235974),(1008,1950089428668399638),(1010,1134987379708313724),(1050,990912328974876879),(1076,133605361377478),(1077,196819561537603),(1078,196819561537571),(1079,113813011112078),(1080,14430126151),(1081,166029074620433),(1082,3383655),(1083,3383583),(1084,2629919),(1085,11843233051280771596310),(1086,252231818521395222),(1087,8707921672962785788108),(1088,19260735520),(1089,10551947470165694996502),(1090,770202407363797126),(1091,3449209),(1092,14955417426364607916704153666395979791),(1093,1094503917638443206),(1094,3383599),(1095,1693419988130259032),(1096,8486484160886587252763),(1097,3506270),(1098,2842718),(1099,1878135743177261116),(1100,423355959239426062),(1101,3383390),(1102,3088478),(1103,3088695),(1104,120960977658063),(1105,539769061058762446553242501160),(1106,544999332895195192),(1107,3481959),(1108,12765561280205473407007),(1109,544999333499224152),(1110,1058466873409683663),(1111,1117019716349132998),(1112,2744424),(1113,852062),(1114,8121016414),(1115,14228775057),(1116,98967590625448),(1117,166033168457770),(1118,9039999100585275711690),(1119,68726657867790),(1120,423369154989801494),(1121,3948013091777675517969),(1122,118210788794503),(1123,10551947470165694996494),(1124,24697053287),(1125,166033436925966),(1126,11142887365098558701582),(1127,202318260412473),(1128,1094477525801844870),(1129,13892837533),(1130,175930249535544),(1131,1396217599444312114),(1132,202318260568105),(1133,14430052502),(1134,486445941273673798),(1135,9298248997517256466510),(1136,12618090910408166268950),(1137,2629947),(1138,7932820615056929751176),(1139,121506236194840),(1140,3481935),(1141,3800452665383198318606),(1142,3449143),(1143,3121473),(1144,25568968736),(1145,119861130018911),(1146,3383643),(1147,3416379),(1148,3121499),(1149,8929278042715825545325),(1150,14228775116),(1151,16980353231),(1152,16980238496),(1153,14832853199),(1154,16980353224),(1155,119860593147999),(1156,1139530563230318670),(1157,119861130412127),(1158,3481903),(1159,9187573052623585460403),(1160,28521611278),(1161,4243016879569727856662),(1162,1135024764445753439),(1163,117661569892447),(1164,9298248963432396005392),(1165,3383607),(1166,4464634531777025081376),(1167,247725469443760150),(1168,74959008896551633297866774),(1169,2810143),(1170,3088727),(1171,56631157514254),(1172,29058449422),(1173,136351656902713),(1174,139103053766856),(1175,3416445),(1176,3514655),(1177,100066228912182),(1178,120410952876179),(1179,1139547611231699122),(1180,1094504467595583658),(1181,32987899232270),(1182,3383631),(1183,3416411),(1184,139104933011688),(1185,2744607),(1186,990912328639307915),(1187,138548934582331),(1188,68725785231389),(1189,1035930179346415677),(1190,1089973374874959933),(1191,1135035759427665981),(1192,1117012564959494239),(1193,1612355193964904486),(1194,1117005967889727583),(1195,1117010365936238687),(1196,3468240105030795051022),(1197,8633787858466026315806),(1198,927843788423684154),(1199,3468159040237502382094),(1200,118211795402899),(1201,3481969),(1202,133605831188693),(1203,1139539913106604205),(1204,16913375404),(1205,3383659),(1206,11585118287072999202845),(1207,209460992081952),(1208,4612208486565724749856),(1209,1035947773277192231),(1210,3121515),(1211,981897978128883728),(1212,287236849347453308771902996502),(1213,544992186069614648),(1214,2176968029766798254106),(1215,1135026967093182620),(1216,2028404384168011861222355525255174),(1217,264949393987766173110248816646),(1218,711652309847171095),(1219,175930249314333),(1220,3416435),(1221,32988167667726),(1222,10551960991959693385750),(1223,13651153631026661179442),(1224,136349642858551),(1225,133605361344719),(1226,4611951761594547175450),(1227,1117021362931564587),(1228,1612345298024710199),(1229,31133455732197912253612054),(1230,129207784136843),(1231,1058466322848465038),(1232,1400683263504826418),(1233,981897978934190108),(1234,175929981067296),(1235,21542969451),(1236,139104060407925),(1237,1044962121572991159),(1238,139104597278781),(1239,11807055738833969020960),(1240,34758794281953104350126106),(1241,13651108582383788974135),(1242,1139531116342493384),(1243,2213857014314589954070),(1244,118211393020039),(1245,8117553796213143863435),(1246,11585073225236054728730),(1247,1103514963975757970),(1248,139102986403949),(1249,66195662330929307807113371),(1250,1139547611231781052),(1251,8486321992267675230262),(1252,1058466873409659027),(1253,9298086821201158496334),(1254,76170222540319003232927839),(1255,14698537120),(1256,1616860993823768632),(1257,819754099772031030),(1258,601692660903777071975251804186),(1259,1711436585058926652),(1260,8117495234571359199327),(1261,118211393183894),(1262,1094495120404332698),(1263,24697086059),(1264,1040449725315760270),(1266,14832853192),(1267,129207314825421),(1268,120410617782426),(1269,14228750535),(1270,118211728728214),(1271,121510196510920),(1272,1135044011537268948),(1273,25300353038),(1274,13872496542762007986201),(1276,14765252759),(1277,139104932503705),(1278,1135028616763613340),(1280,16710967353),(1281,3375212),(1282,2028404386284037923462673126735878),(1283,1117012568180719711),(1284,118208238633105),(1285,981897980679020598),(1286,981897978665754648),(1287,1042418959786412277014991396902),(1288,1679520),(1289,16980336800),(1290,1053959974374162527),(1291,963883579619401744),(1292,1135026966354985116),(1293,1139539912234213546),(1294,1053929182612791326),(1295,9335110971468507898056),(1296,1035911480870232088),(1297,563008783400566813),(1298,133605361377430),(1299,1139539913039519931),(1300,133605831123122),(1301,1094498968963555482),(1302,139104597270716),(1303,16712106153),(1304,819734300642762767),(1305,10551929440923711389721),(1306,1094498968359362743),(1307,7248609374),(1308,4612231017210527285304),(1309,423388948615282714),(1310,7933045807683017572498),(1311,2028466290842674116885172300431366),(1312,15503794342),(1313,1099011915513651410),(1314,262471398731836522570574807046),(1315,8634067138824709456076),(1316,1441220603993653277),(1317,14295875741),(1318,1630371791766306890),(1319,86744375574962615928217629),(1320,86441664356061815668711446),(1321,3407966),(1322,1139539913509396685),(1323,1139539913509298381),(1324,134156727762995),(1325,423355959239458838),(1326,3468397745861227175958),(1327,423371354281426970),(1328,3121246),(1329,563013732344250460),(1330,12765709898993713274909),(1331,423370803921633306),(1332,1950127361886519325),(1333,136905573720217),(1334,355801964828901393),(1335,1950088878576943126),(1336,1035946125889749192),(1338,15906537672),(1339,1139544861848600780),(1340,1612355193965133894),(1341,104576695564619044209549341),(1342,136904701657257),(1343,14462706763836066160646),(1344,73450914556265487358607560),(1345,8560329705974331457736),(1346,1139547611231781084),(1347,1711502556964552764),(1348,12618090908207934595091),(1349,109416789780675346681192522),(1350,9298276039463033012434),(1351,355817358729936913),(1352,139104530301141),(1353,3468402267056396263453),(1354,1058466323251216591),(1355,127008023134415),(1356,12765628834750780792858),(1357,175925551693849),(1358,1139544312092729548),(1359,8296213655892576140887563882840074),(1360,15089999657227509891106),(1361,10551929453568162258958),(1362,68726456541216),(1363,1094501717474189519),(1364,29922832695026112912244742),(1365,1116992772810154000),(1366,6308692000),(1367,32342234076958386618097693),(1368,255036806729867552986304290833),(1369,7248248864),(1370,806196014372839450),(1371,2176963526166969524246),(1372,12507189738243388162054),(1373,1058466873409249419),(1374,127006881423399),(1375,120960977158227),(1376,120960977617101),(1377,8043708243427744768027),(1378,238048294404128),(1379,8670987648019868516461),(1380,51681073496096),(1381,157783945576480),(1383,563013731270230048),(1384,1360120626530181134),(1385,136904768422005),(1386,9298253517067185127626),(1387,1135036313881903306),(1388,175925618745361),(1389,2028466291749552967052931537059858),(1390,262474119589653374185372729350),(1391,8670960626971927077021),(1392,309517956149306867213540851746),(1393,8043744286519219970071),(1394,9335174026261874442440),(1395,927828394858242072),(1396,9335174027361318961352),(1397,120960976576587),(1398,9298217483321558556876),(1399,14429634643),(1400,8276139231400080858977336694308914),(1401,16711065657),(1402,68725785452576),(1403,68726456295441),(1404,6979780640),(1405,309521583849251543470790049826),(1406,9335169527061367455956),(1407,9298276039463032750258),(1409,118211594150041),(1410,12766097270135124099163),(1411,24697053225),(1412,1711436585663029340),(1413,1089990971021230278),(1414,1089998118048161993),(1415,1121523315976626377),(1416,118210788843673),(1417,127008022667399),(1418,76171477315286115515269330),(1419,1094504467595583690),(1420,1139544311555875029),(1421,118210789040281),(1422,1139544311555596466),(1423,12322848430735546228806),(1424,122105972343534686665277474),(1425,1378133375638200343),(1426,222108463186019),(1427,1040449725651370188),(1428,14020088512500852416604),(1429,8966104026352293486731),(1430,1058466873409224843),(1431,1058466873409495179),(1433,1058470172011749515),(1434,127008761258150),(1435,1139540462862295195),(1436,73450951463264434129682638),(1437,127008022642823),(1438,1035941174596911199),(1439,14430126281),(1440,1396214294534086678),(1441,8929215044004330766538),(1442,1090000317138518221),(1443,1441220608355950633),(1444,1035947771666677855),(1445,837756402579759239),(1446,1310813),(1447,4612208486565456117789),(1448,63144820480378256014618095235520495650),(1449,9298217483320551882939),(1450,202318528970829),(1451,133055538454729),(1452,14429085719),(1453,1666466566462398514),(1454,120960977158219),(1457,76472675203004965367250976),(1458,127008022716551),(1459,118210788843655),(1460,118210990096519),(1461,1044962122311057576),(1462,127008023060630),(1463,16712106041),(1464,136905574121529),(1465,623978000606350357941365178400),(1466,1135026963469008991),(1467,1121523315976560841),(1468,127008022913159),(1469,1135044011537268957),(1470,8486497687635368706248),(1471,136128068440738034159215693611858126782470),(1472,1441220604195176480),(1473,175930249535520),(1474,1103514962096447634),(1475,828762947891413043),(1476,1139547609687875765),(1477,138555177189577),(1478,522480785271013458),(1479,28412671598726605114097681),(1480,15827716260403152658446),(1481,129758144053347),(1482,3375208),(1483,1094498968963309715),(1484,3481704),(1485,120410080870554),(1486,1121529911972421813),(1487,9187573052624927908041),(1488,76171255918323485374070991),(1489,1117019716349255887),(1490,12027736552154121953286),(1491,1058470170803519626),(1492,139104932905173),(1493,851282596570955932),(1494,1103511116020621519),(1495,8929215044004330725581),(1496,986399382491603083),(1497,9335169527061300281544),(1498,1089990971021189321),(1499,1040451924875976911),(1500,13208386729564038815782),(1501,1062978719843827884),(1502,1121530463137849543),(1503,127006881923177),(1504,133605092679827),(1505,1121529913046376658),(1506,1121529913046393045),(1507,1121529913314812104),(1508,1094495119531794579),(1509,133605092409491),(1510,86441553801713007995387935),(1511,851282596369686674),(1512,121510196502728),(1513,544992735825428536),(1514,34758831188952601950683158),(1515,1044962121035858055),(1516,1044962121035997319),(1517,127008023109779),(1518,1414162721406165018),(1519,76473708765685620539818156),(1520,1058466322848104590),(1521,2211047596192684015254651919466530),(1522,37783396492985339107278880),(1523,118211594543305),(1524,1094495120404373705),(1525,139104932528309),(1526,1139547610493157557),(1527,13208337187767973437495),(1528,202318260568167),(1529,104575551798932480008347677),(1530,3014889),(1531,127558852821193),(1532,9150679564477508681926),(1533,66527365955609),(1534,116009685147786),(1535,118211392749703),(1536,2150183023526277184971203076702218),(1537,810742502202146832),(1538,1094503917571096746),(1539,4125806661722910743014263376384913609589063714),(1540,995408229805039670),(1541,14020088505352482938909),(1542,1135043456009175101),(1543,819740897712545809),(1544,139104060244156),(1545,1711436583045398557),(1546,8043600130098720235574),(1547,1441220608355901472),(1548,122407096840658888262115334),(1549,14832697501),(1550,139102986346675),(1551,262466865186225991416331493382),(1552,120960977551507),(1553,601707171482019217629267410998),(1554,1117019716348870822),(1555,10551947455322220896270),(1556,1950141655537868850),(1557,1135043460975263849),(1558,1139531116342476954),(1559,127008761233447),(1560,24697970796),(1561,14430052375),(1562,3014893),(1563,616564261504849560192244039702),(1564,118210788909194),(1565,29058482190),(1566,1135036313881641130),(1567,252231818252910614),(1568,98416425255046),(1569,8966135548799832473746),(1570,2176963519569899757590),(1571,1094498968963571890),(1572,1094498968963571893),(1573,16616688737389691836617105506075492358),(1574,73450582456316567458594962),(1575,68726657867808),(1576,247718872373993494),(1577,1040455772025569414),(1578,127008023109782),(1579,7490215850328657715346),(1580,6789122481387425939603),(1581,118207903088787),(1582,16711753912),(1583,1819518574713471015),(1584,1040455773166624934),(1585,120410080862362),(1586,986402131404865678),(1587,1040449725651321031),(1588,15503794215),(1589,8523413693780991590534),(1590,1058470171944542378),(1591,1666447868322136114),(1592,1117025763930816617),(1593,13651113095330943262802),(1594,1035941176207327271),(1595,11031603344631304355874),(1596,1878064824006098994),(1597,6308577318),(1598,11437499272096421175334),(1599,32988167716896),(1600,1117021365884239977),(1602,128107534688406),(1603,139104932765865),(1604,916182623249445861704679702567),(1605,1121530460318908568),(1607,1121514518205628566),(1609,1139547610761887925),(1610,9335146996416699236506),(1611,20268245034),(1612,391843406701338641),(1613,10551947470165694996497),(1614,14832754845),(1615,13892845725),(1616,68726658236510),(1617,113809990819989),(1618,1139544861982810317),(1619,6863008500583537827867),(1620,1630362445917470779),(1621,9335151500564874297500),(1622,1802273),(1623,9298249001915302977622),(1625,4612208486017445126173),(1626,13651113095330339184727),(1627,119860593516682),(1628,124806650757288),(1629,98967590600871),(1630,13208332681419566997542),(1631,76171514217785310412775624),(1632,1693419988130259000),(1633,1099011914909573335),(1634,133605361377415),(1635,990912328102273181),(1636,1711436585058926621),(1637,28522291307),(1638,355805263430934550),(1639,139104932765880),(1640,120410617364555),(1641,69823804974949733793865862),(1642,4612231017210527318076),(1643,8486430102296889712670),(1644,1094501713648107550),(1645,1040418382992457758),(1646,511805451490984385436834557390216818393122),(1647,11437499272096421175318),(1648,1094495120404078731),(1649,87421375397912),(1651,810742502202212376),(1652,981870484633411611),(1653,8633913959255793655859),(1654,963870386016215063),(1655,1053944579600334891),(1656,711654509138894875),(1657,927825091356794911),(1658,7896044219949998620695),(1659,8486186851288941322263),(1660,1053955570891857998),(1661,1117005969499996217),(1662,1117019163639873575),(1663,1094502817254269082),(1664,133605361377481),(1665,11437373169657520111647),(1666,50180385245267462592221979176201240582),(1667,1139540462795194525),(1668,1139544311555645621),(1669,11437247068317056942099),(1670,549957784193497929607120731413282958934050),(1671,10537345169),(1672,423369153378959377),(1673,3468240104480905019406),(1674,130304208887976),(1675,111829881506892948957519927),(1676,11142887389289425362958),(1677,11807051242930184871992),(1679,1035914785915191329),(1680,66526762164256),(1681,118211594313875),(1682,122407096840672632358789126),(1683,9150269686874108518416),(1684,963857187447382031),(1685,13208386729564038815799),(1686,11143175551487534530598),(1687,114861530230044502950117433),(1688,113652604410429873506983992),(1689,14942159955973921456143),(1690,136905573703833),(1691,563008783870836778),(1692,113648177664765879021682744),(1693,9298212957726663901198),(1694,7505328435577908255056601729613842),(1695,1058463573800632415),(1696,14832345233),(1697,10738704529),(1698,117653515804703),(1699,708177872841491411418101317646),(1700,166030215585830),(1701,927843788423381007),(1703,14765236377),(1704,139104933011625),(1706,8670956114573656211590),(1707,1139547611231649980),(1708,4243174508307478405146),(1709,24696561709),(1710,9150269673679834308631),(1711,10551947481160811274269),(1712,708177872398634426966338699295),(1713,11142815318498698018854),(1714,114857251076358489888112700),(1715,8670987648569691291786),(1716,76473745663672969002844328),(1717,133605092925590),(1718,9298140900131283918875),(1719,8117553796212875042955),(1720,1135035761441079339),(1721,1094495670428688586),(1722,9039994594235728453839),(1723,1058470170803527819),(1724,563013732277141596),(1725,8670987639219748421766),(1726,1117005966950203407),(1727,9150548933144977547322),(1728,9297861642867312123931),(1729,8966153568148090634440),(1730,10268844125),(1731,6937153602757642903437406078885910),(1732,9298226495469085237418),(1733,7464236250588806748361515545722914),(1734,968387183273754768),(1735,981871590654828571),(1736,1032477053826637493076628840473),(1737,76170997623344365080494214),(1738,120410953146515),(1739,133605831188687),(1740,133605092876438),(1741,203417369329699),(1743,8486466158036507517062),(1744,133605830647955),(1746,616564869620484950765593157664),(1748,9187568546275246276796)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x278e18b86f70d7d 0x44c465898b111a 0xe34111841d0806 0x27de48389170af2) (w 0x7141ee80f91b19 0x1540aa84030aba 0xf1425284ab083a 0x67c6ca838f13ee)) (q (w 0x257400e8907122e 0x13b44ec8647067e 0xdf41cf89aa93b3 0x130425f83631357) (w 0x13448b890713b2 0x27de27387a493b3 0x20024ffc1851706 0x2edc33b480193ee))) (q (q (w 0x149455249f7809a 0xaec15f819f0a42 0x27dc5ba847909da 0xaee4ec804d0706) (w 0x1c4a15fc19f139d 0x308425581d70ac2 0x258c69f8aed0b0e 0x27fc627868f02ce)) (q (w 0x245419f8801057e 0xfe400e82bb11e6 0x240c23542bb93b2 0x11ae0268bdb152e) (w 0x2764235890311e5 0x1c4e4fb89d888d7 0x27de2b083171565 0x35d40cf860d0c22)))) (q (q (q (w 0x276402687131202 0x3082389c46b0576 0xedc457819507e6 0x13400e84ff15ca) (w 0x23cc4ec83f907fa 0xede23582bb0e26 0x2eb451689f70c19 0x23cc33b82bf076e)) (q (w 0x276423582bb0e26 0xafe55386768577 0x13615d89d9009a 0x152c4b586f713bd) (w 0xe942b18b9709de 0x59c54e8195139a 0x2a544a284a9094a 0x23cc33b89030846))) (q (q (w 0x27641fc82bb009a 0x1faa00ec343003a 0x13600e87a309d2 0x181215dc5250a3d) (w 0xe2445743b792de 0x11ae48b835d077a 0x15e2274cac1148d 0x26f22a5c19f189e)) (q (w 0x16b418b85950d06 0x12ac6528613025a 0x2c3c1b183d507ba 0x4b44de459584ba) (w 0xf546d484ab062e 0xb0c66f471386ba 0xd8c46d8c5d0196 0x1c2c33d86310e26))))) (q (q (q (q (w 0x165459e84f10b2e 0x13b42a58647018e 0x15e402683b904ba 0x13a420e840909fe) (w 0xe7c28d454b922e 0x245c235836306fa 0xe24012852288d7 0x11ac2fa83bd1676)) (q (w 0x100c27f85fd09b6 0x257448b84e9083a 0x2cdc255446b8a96 0x2c3c1b183d507ba) (w 0xd409344db922e 0x71400380f705ce 0x12ac1998331014e 0xf541de8da90c56))) (q (q (w 0x245c276840306ba 0x17438540359712 0x17cc16185ad18e6 0xd41b1839f18ba) (w 0x31c0cf84db167a 0x2574235864709da 0x13fc2bc83b90a96 0x245c274841d0812)) (q (w 0x26ec056838e806b 0x1a5423b89e70952 0x8642ae40a7922e 0xc061ea83dd0602) (w 0xaa21dec2cd0099 0x30a446d446b8196 0xc044c783630e16 0x157226dc5af04ba)))) (q (q (q (w 0xf541ee816d0622 0x7cc4f985ea8a97 0x148459e81130a4e 0x1c641cf839b17fa) (w 0x2cbc1c7854b06c6 0x16bc1de84db12ba 0x102402683b912aa 0x29c20e84030856)) (q (w 0x2b9a2a5c917006a 0x6fc065825d123e 0xc440b18b3b12ba 0x176c2ae805503a6) (w 0x2e2c1ea83dd02da 0x1074201854b0bea 0x13b40cf80a70856 0xd402683b9122e))) (q (q (w 0x14f466f43118bfa 0xef42b088db0196 0x245c4aa8afd1766 0xc021dec3b9009a) (w 0x2682180c3dd1352 0x17cc1618cdf0b5a 0x236c1cf8c5d0196 0x9741de830106c6)) (q (w 0x1074204804d0772 0xd41888647014e 0x7cc6284301922e 0x14845738b3d077b) (w 0xe6c0658bfd01ee 0xe3c1b18719073e 0xc044ae8b2f144e 0x29c0cf842b083a)))))) (q (q (q (q (q (w 0xd4188864709da 0x17aa01ac04d122e 0x1bec3498887135e 0xb3431443018e02) (w 0x7427387a30623 0x1e8c27387ec871f 0x139c3da453d803a 0x139c1c787b48a97)) (q (w 0xe3e00e80691002 0x1da42cacbfb0fe5 0x402389c01d0bb7 0xd2080c56309e2) (w 0x81601a8205106a 0x245465785af0a95 0xff433184a48a97 0x652331c03509fe))) (q (q (w 0x6561c383f308c2 0xff43318425115e 0xd410284ff0cee 0x404575822c88c3) (w 0x245422b85271072 0x8140b389570a96 0x139c18887b48203 0x14bc23080691002)) (q (w 0x245429e801d0202 0x2be2080c20512ae 0x842908525059a 0x2cbc0ca81d7133e) (w 0x14f4276819f071e 0xd41028d3f1842 0x255c0808ba109fa 0x4061028915006a)))) (q (q (q (w 0x90c16185d1000d 0x18c629824f069e 0x8640308157060e 0x1bdc349896b0a9e) (w 0x146c29285810e02 0x12a425283a507e6 0xfe4200801d128a 0x158c276819f0cee)) (q (w 0xb0c05c406394fa 0x26fc05cc5f70be6 0x245433b8063084a 0x13fc08084ed033e) (w 0xfe42bd820502ce 0x67c0304063806a 0x55c6d2419582ce 0x67c48a84a9032a))) (q (q (w 0x55e102810109da 0x55c21289bf0c55 0xd433b83fd00c6 0x2e2031c101040a) (w 0x13b40cf8063175a 0x18e01a86770202 0x149c46482cd0601 0x29dc22486630a5e)) (q (w 0x255c33b853d07f2 0x8140318901033e 0x1a0c2cb4101806a 0x1ed4277825d137a) (w 0x20040b184e7133a 0x4b429e801d00d2 0x184418b816f060e 0x55e61084ab0812))))) (q (q (q (q (w 0x40469f88ad175a 0xd410286771202 0x55c456410180c6 0x13b457285cd1a7e) (w 0x81433b80630202 0xd601a83fd07f2 0x743d184e30fdd 0x200c27187a480c7)) (q (w 0x67c4d280628203 0x1c2c34984ed02af 0x2a5c27784090b22 0x254438488f31746) (w 0x18a0b7c035120e 0x2e6438e4195859a 0x2d2429382cd0bd6 0x1c244a885af02de))) (q (q (w 0x5be01a8b7500c6 0x17dc012811f0209 0x35d45ed8c6108f2 0x23cc483801d0706) (w 0xb0c0f9899a840b 0xd9446e85250bf2 0x112423b84730196 0x8145a4862b09e2)) (q (w 0x1c2436a84ff0ac6 0x19dc5c58b7500c6 0x2e2116c90711e6 0x241c0cf88f31aea) (w 0x11cc1f986e48173 0x2e427e862b0892 0x2e2c2768677045a 0xd448388f302de)))) (q (q (q (w 0x21d44388a7882df 0x16b422485eb0e2a 0xfe40ca867714ee 0x1c2436a84f102de) (w 0x23cc5d18b490a4e 0xd4483895109fe 0x8b410287d0845b 0x5bc48384ff1202)) (q (w 0x1f540ab4205806a 0x24046ba860d0ac2 0x2544483816f11e6 0xc042c04157806a) (w 0x6540cf85590ac2 0x2d2429384fd1202 0x5bc102895102ae 0x1c02102c035120e))) (q (q (w 0x158418b8581158a 0x11cc224860d0c22 0x149c10283f3033e 0x25440ca81571692) (w 0x5bc47989010cee 0x1f420abc035120e 0x5bc48081570172 0x13a201ac035120e)) (q (w 0xd405cc429106a 0x5be166853c82af 0x28a2102c05d0de5 0x29342778061061e) (w 0x12a425283a5040a 0x19dc0cf816f0846 0x245c4ab803509da 0x1860ab8167122a))))))) (q (q (q (q (q (q (w 0x19da0b3c9850cbd 0x245c0b7c3f9153a 0x18601a806102ae 0x1694144812105d1) (w 0x170c2fb8a2f08a6 0x245c27686770846 0xd400e80610172 0x10a445680a680c3)) (q (w 0x22b2053c061006a 0x18405389171326 0x6544a84061806a 0x19dc20f8a97178e) (w 0xd448383fd11e6 0x67c57c40a780c2 0x254429380a709da 0x107c54b8b49178e))) (q (q (w 0x23cc48383fd0cee 0x17aa01ac03500c2 0x19ec44382ab0576 0x2ca4065872f0e56) (w 0xd4257837d08f2 0x191c2d78579009a 0x29e27e84cc80c3 0x1861dc84ff00c1)) (q (w 0x13340f484ef12f1 0x13401a80610a42 0x191c2d784730812 0x13342bc40618772) (w 0x18459e84fd066e 0x32c4aa849f059a 0x12bc46d8b8b08e6 0x130c323804d0772)))) (q (q (q (w 0x13041b1839b073e 0xd44818035097e 0x1346808362809b 0x13601a84bf0982) (w 0x17cc16185ad169d 0x134481891680c3 0xcdc5a4404d806a 0x12bc36a84ff1746)) (q (w 0x24145ba870912a2 0xd44798907176a 0x1340ca4121809a 0x17ac44f8cde82af) (w 0x2d4c293810102ae 0x32c1f98b4909fa 0x111c23b8473152e 0x16bc09083f90cee))) (q (q (w 0xd45da890516ea 0x2544031890711e6 0x1f82080c04d0e12 0x1604129870102ae) (w 0x2d2427d85270b4e 0x32c5ba8a970ac6 0x3664480841f089a 0xd436a84eb0cee)) (q (w 0x4044a88063120e 0x1332090c04d11e6 0x55e4b28a8d17a2 0x1b9c33d81f30559) (w 0x2d241b2825314f2 0x13bc27c84730b4a 0x55c20f844d0196 0xff433b8d991202))))) (q (q (q (q (w 0x2544080812109d6 0x18c48388f3006a 0x32fc3154063809a 0x113454b862a8203) (w 0xff433b8121888e 0x134479890700c6 0x1360c88035806a 0x313c3f340638956)) (q (w 0x8163fd81958fea 0x2032116c071117d 0x90e431879b1362 0xa2600e85db0ff1) (w 0x26c440342bb833e 0x6dc0cf88570f2a 0xfd43764301806a 0xd0440743078f9e))) (q (q (w 0xc4601a89470656 0x1cfa19bc7d50695 0x6b4183438f835e 0x1d040d88760860f) (w 0x109627088428773 0x20a222bccf90ac6 0x23ec19b4425884a 0x11860cf832b123a)) (q (w 0x16c42c385b317c5 0x258c29985310bda 0x1a343478af9110e 0x207c429875f15b2) (w 0x118443288610fc6 0x138e01a81bb033e 0x158c27980a310b9 0x199c1db86510d6e)))) (q (q (q (w 0x139e28185e10a4e 0x14be2f588fb0b01 0x2b62273c81909cd 0x1d843cb853d934e) (w 0x12a22a5c79d0e82 0x67c19b4579831e 0xd42bc8476866f 0x169e27c85a88af3)) (q (w 0x2ec33a85dd050e 0x17ac57d852704f6 0x12dc2ff88150f9a 0x16a63e78a07096a) (w 0x20443e28afb15ed 0x16c650385bd0b76 0x162440a87cd15f5 0x16ec2de85b109c2))) (q (q (w 0x108c52345b1940e 0x16b42d345b386c2 0x121448e89b7017a 0x1e343b7832b01b2) (w 0xd40cf81b70372 0x20ba2d3c2cd09ca 0x6c43a045d189ca 0x77c57f45db835a)) (q (w 0x24ac524464783aa 0xd400e819f0372 0x21742b888448cbf 0x96e12d85af1232) (w 0x1e542b185270e2d 0x96c4b8832b0f2e 0xd407d8bca84b7 0x191e0eb86468cc7)))))) (q (q (q (q (q (w 0x1d021c7c38f0ec1 0x1a0e48c875f169e 0x1082323c6630c8d 0x364a210c03501f6) (w 0xd04034466383ba 0x1b961a080348dab 0xb4373c01d00d2 0x1bce02684a88ddb)) (q (w 0xd41be819308f1 0x1f1455887fe8e13 0xbbc1b280711022 0x282c1a0819308f2) (w 0x25dc0cf890b003a 0x2112177c0350376 0xbfa270c82b09c2 0xc741118a8f1586))) (q (q (w 0x1fe467e8c3e8e17 0x1a0c3ae4717803a 0x1c661bf84748d07 0x2cb2331c1d70cc5) (w 0x174441e472b82b6 0x1e3c272878c8ba3 0x20e4272882a8fab 0x200619583b68fc3)) (q (w 0x2032415c0d9123d 0x319c43448358682 0x21162d689709073 0x67c2fc85f30586) (w 0x46405d802e90e3 0x13943f5402f822e 0x1dc208bc01d0fda 0x2d9a08cc76f09ca)))) (q (q (q (w 0x1ffa43ac035070a 0x1a427280d91226 0x203a44fc117003a 0x22be3c488091992) (w 0xfd2415c19f1055 0x6b43698ab714b2 0x283406583410e8e 0x111c2268b0308ee)) (q (w 0x306c1b187cf1346 0x282c4858035120a 0x281c1ed84af003a 0x19d4634887c917f) (w 0x236c06585450446 0x7450582d11216 0x1b945888747141a 0x242c01a88bf0736))) (q (q (w 0x33222a2ca07084a 0x115c2c086f9125e 0x268c22685f30a4a 0x241460d83630f9e) (w 0x15141ed84af084a 0x180c4778ad88b03 0x170450687cf08ae 0x17cc58882c30b5a)) (q (w 0xe7c1cd8c5d12ee 0x15142c08b57080a 0x115e4858035095e 0x107c2a2c9f908ed) (w 0x1c2c1a087468b03 0x2002385c6890cfe 0x2d9401a4801835a 0x25dc3858ad890fb))))) (q (q (q (q (w 0x67c0db81bb1346 0xd400e8a0b05a2 0x109422b8a0709da 0x22fe0dc84ec8e17) (w 0x115c01a870b141a 0x237645f80348e17 0x1a2435c87331a79 0xd2c40a87cd0c4a)) (q (w 0x33406a813b026e 0x97448989b1063a 0x14f421246b9805a 0x13b416581bb12ee) (w 0x115c46e8a0d006a 0x355a477c01d1416 0x29f2479c5c11916 0x324c17488f309fe))) (q (q (w 0x14942fc840707ba 0xb2c0cf81bb15f2 0x23bc3e78a0b141a 0x115c38584ed11ba) (w 0x29c247dc01d006a 0x16b447d86750afa 0x1a2429287330be6 0x23cc2708ad915f2)) (q (w 0x25dc16588ef0f9e 0x13b4506819f0376 0x242c01a870b11ba 0x115c00e8a0b084a) (w 0x23cc29e87ce8afb 0x23745ab82c3141a 0x10144bb870b18ba 0x242c21284570afa)))) (q (q (q (w 0x13ec6cb4425803a 0x2fec42a4457857e 0x115e22b84248afb 0x30ac29e825b10bd) (w 0x24ac2ed868315f2 0x43c2128401003a 0x13fc5d18c1b04b7 0x109425783fd08ae)) (q (w 0x1c2e223867688af 0xd422b88e71606 0x10942758901084a 0x14f42be885e88af) (w 0x43c4958af91856 0x27e46cc457d803a 0x115c47dc03511df 0x12d43a04907884a))) (q (q (w 0x96c2be87530ebe 0x100401a819f036e 0x6c42be425b884a 0x115c12d84ec8afb) (w 0x109448384ff1746 0x1cfc4c8857084b7 0x1dfc3b987790ed2 0x740db81b90ec2)) (q (w 0x13b42128401006a 0x1ae212dc45704b6 0x4ec180457189e2 0x6dc4208795100e) (w 0x15c44064301806a 0x31c4293885f0f36 0xc0401a81b7033e 0x1fe22b8c19f15f2)))))))) (q (q (q (q (q (q (q (w 0x67c00e85710b2a 0x1d8409d89b08ae3 0x1dac3b987690ef6 0x2e8c21c86e50ae2) (w 0x24ac212816f09fe 0x7422b825b11ba 0x19dc01a81b7033e 0x1bb422b84ed084a)) (q (w 0x115e60d84ec84b7 0x7415f84ff18d5 0x1d822b8c42510ea 0xd3c1a682cb0656) (w 0x16564ef87010d26 0x112401a81210a89 0x19dc1fe85710c56 0x115a090c42504b6))) (q (q (w 0x15161fe8035036e 0x20dc41881af1445 0x15143c784010ea2 0x1516090802d084a) (w 0x151441e890515c9 0xfe41fe825b0242 0x13a2090c02d084a 0x484680842913ca)) (q (w 0x10964f284ec84b7 0x151642e8c4f1015 0x15b42b184b709cd 0x118419b86850a62) (w 0x67c090848d0a5e 0x6e40db854b0656 0x217a19bc0350376 0x8142a283370b2a)))) (q (q (q (w 0x24bc3448733033e 0x258c34688870d16 0x24ac2a5865f0d1e 0x6ec0dc81b7003a) (w 0x115401a8341006a 0x217429e877a840b 0x332c38e43378eb6 0x1df2230c5af0bda)) (q (w 0x24ac230875d0a7a 0x16bc42f4461803a 0xcdc3418b4f0a7a 0x239c49585db0a96) (w 0x2794201839b1622 0x7425784bf098a 0x13b412d8121006a 0x15f2102c25b040a))) (q (q (w 0x32c47389210a3e 0x1d7c0d783111622 0x1e741cf839b11b6 0x12fc26289e50806) (w 0x743fd8121006a 0x95c1928d908623 0x159c2b2869f0c4e 0x258c29985e10b0e)) (q (w 0x121c345868f15f2 0x1d7c2718ad90912 0x6e40dd879d0efe 0x218401a819f036e) (w 0x2194429881f0fc6 0xc9600e87fb059a 0xc9427f831109d9 0x81612d820510ce))))) (q (q (q (q (w 0x13a4214841d018d 0x31e09082050986 0x484102c9031141 0x34045c540c7818e) (w 0x101a12dc4c313ca 0x11dc0c784a707aa 0x96c27681bb040a 0xc7c5ea418f806a)) (q (w 0xf5403184ec8623 0x2e2c0c7841d06c6 0x31c090825b0172 0x96c4fc803480c7) (w 0x17e205cc121018e 0x774174887d0a7e 0x183414c833903c2 0xf74336815d1822))) (q (q (w 0x236c4f68ae50956 0x13a419d842b0172 0x13b40db81bb00c6 0x31c102825b11ba) (w 0x18e0908035003a 0x174405cc32b0c31 0x12bc03187d5142a 0x484063c4c50986)) (q (w 0xf6c09084bf11fa 0x81631487fe831f 0x4644c8853d142d 0x45c01a81b90376) (w 0x18c50a818f09da 0x16b44fa86d48533 0x258c2c385610c1a 0x2b64346868f110e)))) (q (q (q (w 0x6ec08c8991142e 0x45c01a801d0372 0x18c14c85d108b6 0xa660c784ed031e) (w 0xcdc23086291011 0x18c03482990802 0x1652192c2cd003a 0xcee39f8761035e)) (q (w 0x176c3a582231329 0x4b40a7833b0a7a 0xd420084230952 0x129e1fe83f906c6) (w 0x1bfc29281e917ad 0x6c415a8aa51932 0x20243bc86770afa 0x100416684a70eb2))) (q (q (w 0x48401a829905e2 0x740318069031e 0x1d2429e8768894f 0x7449584a70fea) (w 0x63c46e82990802 0x1df44c8853c894f 0x217c3ae88dd09c7 0x63c00e84a70ff2)) (q (w 0xcda253c2990802 0xc9449582690c52 0x18c03482990802 0x11843fa4325803a) (w 0x24ac1928337051a 0xa642008063003a 0x63c01a88bf094e 0x7427187f8851b)))))) (q (q (q (q (q (w 0x1004146875d10be 0x63c01a88bf0532 0xe1c55e8af8851b 0x1d7c2be81b11932) (w 0x19dc15a87e50802 0xa640c7812105e2 0x1a443382d1006a 0x7414687fb00c6)) (q (w 0xd445f828d0efe 0xa3601a8341031e 0x1dec3b5845d19bd 0x744fa85ed0ed2) (w 0xad412187f8856b 0x1a24346891b110e 0x574495834f00d2 0x67c0db81b9025a))) (q (q (w 0x16b422484ed185a 0xa3453b867702de 0x63c14c83f907fa 0x18c0908035003a) (w 0x63e19d877882bb 0x63c2ca8ceb1055 0x67c00e806300d2 0x15140ca8035036e)) (q (w 0x244a0c7c19f003a 0x203c432879d01b2 0x6dc0c787fb0efe 0x740318069006a) (w 0x100c25f85b2831f 0x2854090853d142e 0x65603181170596 0x1e34121c19f0e45)))) (q (q (q (w 0x6543f0889f17aa 0x1ffc06c82cb063e 0x48408b81190ba2 0x74031806909ca) (w 0x19dc21186f2832b 0x4844e7812109d6 0xa34200818e851b 0x273c090418f832a)) (q (w 0x6544818120851b 0xd41a0818f09da 0x227c47987e0831f 0xd400e81b70faa) (w 0x4840c784c302ba 0x130c27680630232 0x2b92031c121031e 0x130c0ae83f907fa))) (q (q (w 0x1b94031415d8242 0x13b2031c18f02ba 0xd403181b9018e 0x18c0dc828d0242) (w 0x290c5384063806a 0x286426e8447089a 0x242c1ed84eb00c6 0x6c45fd8674818f)) (q (w 0xe7c1cd89771116 0x18c0638c1b080a 0x268c6a089768243 0xfd44b881ad0362) (w 0x1f3c257831f0242 0x7450582d10e8e 0x222c05e4121940e 0xe7c1cd85db00d2))))) (q (q (q (q (w 0x744f284031a02 0x131425f88e700c6 0x93c64b8216817b 0x74c14e822b1172) (w 0x157413c80c50432 0x236c24f842b01fe 0x18c01a801d08e6 0x27941d0839b073e)) (q (w 0x31626284bf0806 0x5763ea889f0fc1 0x22344b18c350189 0x176c1a786890d1e) (w 0xbb449588e70806 0x17542628031003a 0x131405e815d097e 0x81205ec8e70242))) (q (q (w 0x116c3f084e505a2 0x7408b85d100d2 0x17cc0d88844818b 0xe7c165831f12ee) (w 0x12bc0638c1b080a 0x31e00e8a0b0f9e 0x111c23b80cb1225 0x2d5c60d83631346)) (q (w 0x282c3a380c709c2 0x31e1ed801d1216 0x6ac1cf806118b9 0x1f544f28403142e) (w 0x12fc262825b0ba2 0x12bc47380bd018e 0x16a42d886d280c3 0x1d1c18f80630b0e)))) (q (q (q (w 0x258c34688870d16 0x281c1688a490d1e 0x268c0d6801d1416 0xd40dd89770f9e) (w 0x13b448580350b02 0x263a05ec0350ad6 0x141425c8733087a 0x1b4c34480cd0912)) (q (w 0x292448983071002 0x1f3c01689a3035a 0x138412e83f505a2 0x15ac3a3801d1416) (w 0x283405e8a07006a 0x95414340bd80c2 0x13e453e40bb8176 0x2ec45185290cea))) (q (q (w 0x12dc2e282e9040e 0x17e42f984b50bfe 0x1494609856f10e2 0x268c0318af70b0e) (w 0xd40dd8977036e 0x1a3c4b1868b125e 0xb2c18f819f0696 0x2ee00e8a0b141a)) (q (w 0x189420486dd1911 0x4dc0e4881508ee 0x1cf406580cd01aa 0x9745ea89b118fa) (w 0x19fc39980bb09c2 0xd2c4d186891236 0x67c0db82cb063e 0x282c3a380bd09da))))))) (q (q (q (q (q (q (w 0x743e78a0d1216 0x1840318543006a 0xf1466286468177 0x18a05ec0631ae6) (w 0x13b422d81170b4e 0x4862b58034818f 0x2f403480c70ba1 0x2f600e80610176)) (q (w 0x1c24026816d06c5 0x215a026c41d00c6 0xd40dd86df09b6 0xc7c1a5868d110e) (w 0x13420e8409033e 0x165a063c0630af2 0x2bdc12e8c7d0a16 0x21643ae88630f36))) (q (q (w 0x102402682bb018e 0x31403080bb0af2 0xd40dd81b7017a 0xd2c34487331236) (w 0x74495819f063e 0x28c36f84f2818f 0xf4c33386510d6e 0x121c2448733110e)) (q (w 0x1a243468b73076e 0xcac52485af17ca 0x20143fe87891016 0x18c2a180c7101a) (w 0x31422a80bb091a 0x67c00e892b017a 0x28e01a81bb036e 0x1b742cb8bfb09e5)))) (q (q (q (w 0x12a431287330812 0x35409681370d12 0x2f544d8834b019a 0x203c432831d04ba) (w 0x1fec3f1881f0f3a 0x67c0db80a310ce 0x2ec0318543006a 0x7449580bd00c2)) (q (w 0x263a051c06109da 0x25f4399812d157e 0x6dc1a587610d12 0x24ac18f84ed033e) (w 0x1da412e877d006a 0x1dfc3b5877b003a 0x18405d80bd0146 0x10a42bc84ec8147))) (q (q (w 0x1a7c1cb802e817b 0x15bc4388627096e 0x161c60985250416 0x18e4345892f15ee) (w 0x292434789630d1a 0x1f540dd8a17035a 0x2f408b82cb0242 0x311412a84ed006a)) (q (w 0x209408b80d9156e 0xc8c27287c51022 0x46405e81210faa 0x174403484e50ffe) (w 0x2ec030801d017a 0x10746d4402f8146 0x6dc2bc804d0062 0xc601a84ed1716))))) (q (q (q (q (w 0xc427681b702b9 0xbc0188119006a 0xd0403080bb0146 0x247c389402f806a) (w 0x176c2d2871704a6 0x327c39a844d0196 0x13ac47386771b32 0x24ac01782bf0802)) (q (w 0xc601788fb003a 0xafc0188bc70ced 0x2a52018c02f07fa 0x1a401686770846) (w 0xbc031801d0062 0x156411589688063 0xfcc27e8ba70abe 0xd40c984790706))) (q (q (w 0x1a4018802f00c6 0x29a026c01d005a 0x111c3318a970786 0x19dc21084ed10ea) (w 0x134030c3f900c6 0xb40348031005e 0x7cc180404d803a 0x16c120855c8147)) (q (w 0x29e1c3899e80b7 0xbc46108663011a 0xefc57684fd13ca 0x18c01a8031009a) (w 0x1b9401783fd07f2 0x13b42238b02805f 0x107c50883628063 0x3cc0dc8b0311b6)))) (q (q (q (w 0x101a026c0351216 0x1345ab8a111412 0xbc0dc890b01e6 0x2374017408d806a) (w 0x2ec46d89e48177 0x2ee017803501e6 0x31fa05ec1af1275 0x285c0d780c58432)) (q (w 0x100c3ea8c7500b6 0xf1425f84c515aa 0x66c3e3816d09da 0x6e407780e9032e) (w 0x1ffc2e8831f00c6 0xbc00e806909ca 0x16e01a808d0176 0x67425f84030121))) (q (q (w 0xd43e3815909da 0xac1018128818f 0x128c1cd83a115aa 0x18c00e83db13ca) (w 0x664017808d0372 0xd40dc84ed006a 0x322015c05b005e 0x63e09181290526)) (q (w 0x67425f84c50032 0x6e4002802b09da 0x16c0468035005e 0x1f5405e8a168033) (w 0x1314032808318ea 0x5b4276819d15aa 0x64063815b078a 0xc7c03181b900b6)))))) (q (q (q (q (q (w 0x1a427287ff0ba2 0x23405d802f003a 0x33ec3144019806a 0x13b44f28b8b08b6) (w 0x13943ff80190fc2 0xbc0dc801d00d2 0x2ec2e88117006a 0x18200cc6e5011a)) (q (w 0xd0403480f31b32 0xd401781b9003a 0x273c016402b8032 0xbc0dc80190056) (w 0xf742ac4019806a 0x107c1b189ed0057 0x236c23b806309f2 0x16e1ab8adc805f))) (q (q (w 0x33406a81370392 0x9744d88c7d0b2e 0x1ccc01784e11226 0xd3c20486891236) (w 0xbbc3a384770cea 0x268c16583410326 0x150c01a819f036e 0x74505890b00c6)) (q (w 0x7cc33a4061941a 0xe6c4d1888b188a 0x18c48284d9073e 0x283400e8a0b0032) (w 0x20e01a83410e8e 0x20a046c06109d9 0x6404689051866 0x2d5c48240839216)))) (q (q (q (w 0x18404184ed011b 0x2372030c90b0032 0x242c030804d011a 0x34046c1404d8032) (w 0x65c0174061809a 0x34042148061185a 0xbe00c804d006a 0x7a463a8a411501)) (q (w 0x6b457c8c510a4a 0xb2c3ea84e501b2 0x45c08c812100d2 0xd400e8341005e) (w 0x6402684c300c6 0x12ac20e89ec805f 0x13b40c881930af2 0x18600c84c3006a))) (q (q (w 0x1a600c84c30241 0x130c01a88bf005d 0x462017c019009a 0xd41a0806102ba) (w 0xbe017804d00d2 0xbc030c1b91425 0xbe00c8035009a 0x13601788ff0031)) (q (w 0x1b54017803511de 0x1a60168035003a 0x24ac05183170189 0x2ea414486110abe) (w 0x11dc62a844909fa 0x19dc4fc819f13b6 0x13446e83411202 0x18c00c8035003a))))) (q (q (q (q (w 0xb43738069005e 0x130c12884aa803b 0x64017801d077e 0xe3a00cc03500c6) (w 0x6b43c4401d8bb6 0x6444d402d8ed6 0x20bc54c8848805f 0x3604424403590c2)) (q (w 0x18e1eb83c6809b 0x1264034c9d71085 0x64497893f006a 0x23600c83ca8107) (w 0x28e011801f08f1 0x2ee0d481a30e81 0x1eb43d484df0f65 0x640a28498817b))) (q (q (w 0x31e20484de818b 0x277a066c31f16a1 0x1fc49340d58a6e 0x643d987f510aa) (w 0x32c5778082822f 0x46600c8af48107 0x1e42090c0191129 0x1e5a09bc7ad0346)) (q (w 0x69c3b0415d8346 0x2a6417c89d68327 0x1bc436687250a9e 0x158c39c88931136) (w 0xc7c03441958032 0x22bc47c8a7a80d3 0x65e40788090f12 0x66653884091525)))) (q (q (q (w 0x66e00c8ab513a9 0x13e41ef896509b9 0x4ec0cd42039672 0x111c275897e840b) (w 0x21ea105c20314e2 0x85e00c86eb01a2 0x2cfa115c31f0335 0x7cc08d424f8812)) (q (w 0x225401a411b8032 0x94618f8d64806b 0x1e5c0cac3ab0329 0x1a4c49588d484ab) (w 0x101a12dc0190c2a 0x96c079847906fa 0x135c26983430806 0x944115813b04aa))) (q (q (w 0x642578a53125e 0x96c0ca87b284b7 0x12bc529892f04a2 0x6431941958032) (w 0x6540a2822a84b7 0xe445a84195895e 0x217c18f82799836 0xd4c1d587d7109a)) (q (w 0x4ec24b825104aa 0x8ac349893f125e 0x64257861514a6 0x13ec4b28a8d0812) (w 0x2984034413b832a 0x4ee00c84af0276 0x1e320cac3230409 0x654349892f04f2))))))))) (q (q (q (q (q (q (q (q (w 0x2094257861514a6 0x6418f87c51022 0x7dc5544205905a 0xd0c28785130f0e) (w 0x33c42b785bd06d2 0x2d442938149028e 0x1e540cd86090c0e 0x1e0c3c5831f168e)) (q (w 0x4ec10282030f26 0x185434984af032a 0x1cdc3718a53125e 0xe4457041478032) (w 0x52640b87d31836 0xda436e84f514f1 0x21b44358b510c4e 0x12bc5a381490a4e))) (q (q (w 0x16ec59c856f0a0a 0x182430385610b7a 0x1a4c2a1858b095e 0x1b8c529892f0c2a) (w 0x2b520a4c0190e6e 0x8ae00c8b15160a 0x4ec102831f0291 0x34941424147828e)) (q (w 0x16240358349041a 0x15bc42c84050eba 0x66c30486070456 0x306c18f84d309ae) (w 0x1f7c40e88510f36 0x24bc35986f7028e 0x226c0ca8693127e 0x12bc30a8a531126)))) (q (q (q (w 0x1ae00c813b040a 0x11e40f282bd15fd 0x13e41be857f166a 0x7bc15541479672) (w 0xda41da4149859e 0x2ce40ec88410d32 0xd642b0856f0b7a 0x2d1c5a886090c0e)) (q (w 0x224c349892f0d66 0x150c257861514a6 0x208c3e6883f102a 0x1ac4238019063e) (w 0x12c2f9406b8276 0x16b4025c4d309ae 0x94412a831f0c0e 0x12bc5298195125e))) (q (q (w 0x80a09dc01900d6 0x1ac09d8b9f1836 0x18ac18f8a868277 0x17ca0cdc4af13fa) (w 0x8162d681ef873e 0x64529892f0c0e 0x66c60d831f04a3 0x64529892f095e)) (q (w 0x146a09dc06b0276 0x66e29c837d0b32 0x135c0258c1b164e 0x17cc28b85a084ab) (w 0xa160cf8b8284f3 0x113413cc27908e5 0x1a4c1424287888e 0x80c4bf80690e5e))))) (q (q (q (q (w 0x1ac1438255095e 0x105c31540698276 0x1a418f84af13fa 0x306a034c01900d6) (w 0x1ac257806904a2 0x13401a4069863e 0x6403484af0406 0x24fc1158860806b)) (q (w 0x13600c8a5309be 0x1024026819b0095 0x134c26b8c1b164e 0x212441784af006a) (w 0x6643ce403580d2 0xd442484af13fa 0x22ca025c01900d2 0x2b62026c0191856))) (q (q (w 0xb0c30a877f0d26 0xe6c62e875f1622 0x306c02684d30806 0x6403480350096) (w 0x1d7c0d4806e806b 0x134c01a87b90806 0x1a4424882f0096 0x12e0d18192806b)) (q (w 0x2c42026c3ab1499 0x6a43a740698736 0xdfc462406b8f52 0x310c05785aa80df) (w 0x24ac1a7413b88ee 0x6430a86930327 0xd8c03483430333 0x66e01a84d509a2)))) (q (q (q (w 0xf2c1a582db0a69 0x29743c087b7063a 0x126420484770196 0x294c30a893f0d26) (w 0x12bc00c8cf108aa 0x66e01a84d90336 0x13643c8831d0e61 0x66e0cd8019006a)) (q (w 0xee2081c10316d1 0x1a444986cd17e6 0x11cc204835f0806 0x28ea128c0190736) (w 0x11cc204825119e2 0xd425789050736 0xd426c80190336 0x100c0d7875284a3))) (q (q (w 0x94426884d90f22 0x17ca0cdc0350336 0x66c128c5c10b92 0x2c9c27d4035806a) (w 0xd7c1ae85a10337 0x4ee0cd813a850b 0x2cd423c802518a5 0xa2627c819b86fa)) (q (w 0x132146c0190e61 0x10244b58a8d09de 0xcac457825b0e4a 0x1ffc404880f0f12) (w 0xa7600c8ac88533 0x646048d211819 0x1ee45278d60856b 0xaee417879d10c2)))))) (q (q (q (q (q (w 0x12c3b181ad0f01 0xafe33c882e8097 0xcac4308aaf0f71 0xad414642cf8032) (w 0xd414c84dd067e 0x20c52d4299895e 0x1e5a041c01914a6 0x20c099879d0e4e)) (q (w 0x3322041c019011a 0x68c3dc87b314c2 0x16b4545408d8032 0x294c6bc84df0dde) (w 0x1e343cb82b58756 0x23600c808d0f3a 0xa6614c819f12fd 0x1e2402689751991))) (q (q (w 0xbb63ff8809101e 0xb3c1f388c10f0d 0x641a08083057e 0x20c1a0808c8107) (w 0x32c12982ed04da 0x259423b85a509de 0x12bc14c8447089a 0xf6c5be4083806a)) (q (w 0x18541668a68811b 0xa662238a7084db 0x20e4fe820b0105 0x1fba105c1a30f39) (w 0x200c424833f04da 0x20c3c88847006a 0xd043d6426d8032 0xd4401826d0346)))) (q (q (q (w 0xad2041c0830f22 0x22345ca426d8032 0x29943d442b59ac6 0x29943d942cf8f1a) (w 0x125c16783ab0f2e 0x309c3d442cf8032 0x65c3d242ed8f1a 0x2e43c441978ffe)) (q (w 0x17ca177c809101e 0x258c30385ad17ea 0xd34345868f125e 0x1b1c1a742f18656) (w 0xbbe1a082ee85f3 0x33e415f863f05d9 0xc0644b868a85db 0x643cb83ab01a9))) (q (q (w 0xaec08982ed05e2 0xafc099821681ab 0x1e343b787a90fd6 0x10242d68278842f) (w 0x23d449782cf0c0e 0xcac4c386890d16 0x344165895884f3 0x1e043c3876100fe)) (q (w 0xaec10b801904f2 0x65c06a81c3067e 0x67c01a84af05de 0x23c466440d58106) (w 0x21243c888430656 0x67c25780d5032f 0x70e00c8a5281ab 0xbbc15d8121059d))))) (q (q (q (q (w 0x65c5388409033e 0xd4257819f01aa 0xa1c5e340d593fa 0x1e940d0874a832f) (w 0x6863ff88090f12 0x27f40cb80d512fd 0x7cc3a440d58106 0x22f431541978eae)) (q (w 0xa645e884dd07be 0x20c06a820314e2 0x348c51e408393fa 0x1ffc26f880881ab) (w 0xb0c0658d108407 0x180c46c86ae842f 0x258c3788725009a 0x125c19486cb11ea))) (q (q (w 0x642b183ab04b6 0x134c26b8b2684b7 0x203412d840904f3 0x12bc3ff8809101e) (w 0x1bf4414425b8a12 0xc52143c019105e 0x92409683170432 0x2434498818d0692)) (q (w 0x224c03f82cd0d12 0x1ecc3fa889b0e72 0xd0414384df10be 0x642cf8409095e) (w 0xdf423c80cb067e 0x306a13ccc1b04f2 0x96c19f82790336 0x9520cdc0350106)))) (q (q (q (w 0x20c0cd825589a6 0x96e00c86fc8337 0x66e0cd88431092 0x209a101c4af0405) (w 0x20bc4168cf917e2 0x9e426f811684f3 0x12bc19f889b0dee 0x2a3420482030682)) (q (w 0xd40cd84fb12ca 0x249c3f742038032 0xd043d6833f00fe 0x200c00c884104f3) (w 0x66c01a82031046 0x2024257826c8407 0x3212136c80f0ffe 0x17cc12982c308d6))) (q (q (w 0x16b447685a30bee 0x643f58a630e6e 0x13ec4178cf9067e 0x1b2c47483ec8533) (w 0x6405e849700fe 0xd0408b83ab049e 0xd41368c1b0532 0x12bc041819b0406)) (q (w 0x45e01a826d067e 0x200c411801904f1 0x66c08b8841006a 0x201c3008bf0822f) (w 0x1c541158b511a72 0x24fc49786890dee 0x1f9c1668a531136 0x20343fe88050f7e))))))) (q (q (q (q (q (q (w 0x134c2578019101e 0x66e60d839109ae 0x31da0a3c147022d 0xca4193822703da) (w 0x24345a882490496 0x1ce46a5892f0d12 0x201c1a18a531136 0x2f043e0803b028e)) (q (w 0x306c1c8819b0206 0x150c04184af09ae 0x1ff440287bf022e 0x6401a880f101a) (w 0x13e414481568207 0x348446487f2828f 0x66e00c889b0dee 0x1d5c101c1a90f61))) (q (q (w 0x640cd8403116a 0x93e03f824a8457 0x8ac41687b719fa 0xd0400c8739121a) (w 0x45c0a384d30206 0xb3450741478106 0x40c19f81468457 0x51e0d489588207)) (q (w 0x249c03884050e95 0x201c00c87e70ffe 0x20c60d8255006a 0x54c197831484ab) (w 0x21fc1e4857f047a 0x17cc2398599099a 0x306c26b839f0736 0x54e041811704aa)))) (q (q (q (w 0x306c0a9890f167d 0x54e04181170206 0x1d2c16180cb028d 0x642018c5d11b6) (w 0x352c3d28c1b09a6 0x40c0a980830686 0x40e0a9833f006a 0xad20a3c44d0c55)) (q (w 0x21040f98527080a 0x45c0418c1b0512 0x40c42381030fde 0x236c10b8752822f) (w 0x1eb400c840318ba 0x20c2698c1b0682 0x40c08b80351006 0x40c01a8803067e))) (q (q (w 0x200c25784de8107 0x134409d84091012 0x1bec2c4410389aa 0x7cc29381178456) (w 0x1f9c4068289100e 0x4ec2e081ee8277 0x20c3ff8103120a 0x5ac1a44103806a)) (q (w 0x2c9c2048d210932 0xea434b413b8032 0x126424b8139026a 0x16b422185a10812) (w 0x149c11585eb03ee 0x4ec27d882712f6 0x294c3498887127e 0x24141c886150e6e))))) (q (q (q (q (w 0x1e344148cfb0fd6 0x20443e28823105a 0x134426a84af104a 0x1cda09ac0190106) (w 0x344c3cb41398032 0x344c3c8413b8032 0xb3403f813b09be 0x11e40658341017a)) (q (w 0x217a05ec01906fa 0x102405e884709be 0x13542578905164e 0x20c081813509a2) (w 0x1e8c0d1898c817b 0x125c36786490682 0x2c9c23c84090196 0x1fd41d5890506fa))) (q (q (w 0x12bc05e87ef0f0e 0x20c26884d50206 0x2d0205ec019026a 0x11dc2d5867b0196) (w 0x12bc26f84090c2a 0x149c57c413b8032 0x1ecc42a81538346 0x13ec166813b0f2e)) (q (w 0x217c55787b68277 0x12bc09d80190f36 0x5ae00c8b8e8277 0x54a0f7c0191a41) (w 0x211c3d68841059a 0x40c1a0813b0f22 0x1fca09ac0bd026a 0x2f409a87f9116a)))) (q (q (q (w 0xa241b140bd8032 0x20c27c8b1909aa 0x149c63a8116826b 0x45e41687eb104e) (w 0xddc113865b0d45 0x92411a81f1075a 0x161c12583ed07de 0x4ee00c875700e2)) (q (w 0x92a0a9c5270455 0x4ec0f981531afa 0x1a3c446893d12c6 0x26441a786890d1a) (w 0xe4422a8069080a 0x1e546af87b08277 0x7dc0f9815283ef 0xd3c344868d10ee))) (q (q (w 0x1fc31741f7859a 0x7dc3cd87b719fa 0x54c346413b8276 0x210416681f3069e) (w 0xd4482813b108e 0x2f409a81170a86 0x24ac57c413b8106 0x2e64322415380d2)) (q (w 0x1e8c03f8c2703ef 0x1fcc482852702a6 0x4ec3f787f90f0e 0x20c05e8135022e) (w 0x1e040d78742817b 0x100c05d8341022f 0x40c05e808309a2 0x28ea05ec08309b2)))))) (q (q (q (q (q (w 0x32e46b441038032 0x20c12880bc826b 0x20240638284817b 0x102417c40c78ffe) (w 0x34e209dc019164e 0x31c2d6813b113a 0xeac016876b05b6 0x643ff8809101a)) (q (w 0x101403481a0818f 0x13542688905018e 0xd44018083095e 0x2f2034c08309b2) (w 0x148a034c069067e 0x31e1be84f9045e 0x68c09981f70311 0x149c1a187a51a96))) (q (q (w 0x20c48280c7100e 0x1a43c4880d1006 0x136400c8035017a 0x94405e833f0106) (w 0x2ec08b40358106 0x20e46f882c80d3 0x61a05dcb0d1835 0x640c540bd8032)) (q (w 0x45e00c8466818f 0x63209dc0190311 0x6424d41538032 0x62600c8496830f) (w 0x11ba0c5c01908d9 0x64234418d8032 0x7de00c849c8343 0xfba10bc01907d9)))) (q (q (q (w 0x641f5422b8032 0x94600c83f0847b 0x257a12ac0191131 0x644ac426d8032) (w 0xa1600c894884f3 0x2942144c0191471 0x6446042998032 0xaee00c88a4856b)) (q (w 0x185215fc019146d 0x6444942cf8032 0xbbe00c873885db 0x296a178c01914cd) (w 0x6458f42f98032 0xc9600c8462860f 0x8ea197c0191941 0x645c6423b8032))) (q (q (w 0xcee00c88aa866f 0x33521acc01914c5 0x6434043698032 0xdfe00c89d486ef) (w 0xf621c1c0191a6d 0x6463d438f8032 0xea600c8926872f 0x297a1dac01911d5)) (q (w 0x6431d43b78032 0xf1e00c8d588773 0x35e2131c01904c5 0x646c343cb8032) (w 0x5e600c817887af 0x83a1ecc01917a5 0x64296420f8032 0xf7e00c8aac87bb))))) (q (q (q (q (w 0x29721f3c0191169 0x644c643eb8032 0x6600c8b6287db 0x29ea1f7cb9105d9) (w 0x1b040c541218242 0x33b40b387a28317 0xfc6491818c82cf 0x31a1facd290ea1)) (q (w 0x130c5ab441780da 0x2ee26280ba8843 0x258221ec29505d1 0x2e0c43240fd81fa) (w 0x1fc115445b9016 0x1186642853e88bb 0x41a231c1310275 0x91a233c0030012))) (q (q (w 0x82462544698412 0x92404c8043002e 0x19a4063813b0496 0x7e200bc2830c92) (w 0x5c1a6446b88d2 0xd2200bc693069e 0x188c0ec82c50632 0x7ac0f8821b0442)) (q (w 0x1a4c334824b0492 0x11be32482ce88db 0x113e276844f0245 0x13b2243c64b03b1) (w 0x10143ad448989b2 0x13644828799035e 0x1a4c39280cc892f 0xb3c017880b10c6)))) (q (q (q (w 0x206c4278341067a 0x6a43da88650fb6 0x1c945a840cd8eb6 0xc7c167802f0d26) (w 0xff41cf80cc867b 0x306c24b8391095e 0x3363ad81af0f32 0xb342d685f710c5)) (q (w 0x1c9446a86070586 0x202c167802f0d26 0x1ed41a183410fee 0x343c3cc81a30656) (w 0x33424b8865095e 0x125e0178688819b 0x24bc0e144998692 0x67c06684ec8937))) (q (q (w 0x12760178a02819b 0x1e640d88d410eb5 0x13b4066877b035a 0x88c17840cd833e) (w 0x12e649f81f6894f 0x7da26bc4110205 0xa4430844db8822 0x7da26ec5cf0bee)) (q (w 0x192409d44e18d92 0x2bac0c644e38d6a 0xb942fd44e5847a 0x13a60f7875c89cf) (w 0x1364275c1c109d9 0x6ec20284908a37 0x246048819c8923 0x612064c0c90245)))))))) (q (q (q (q (q (q (w 0x138c10b451f8682 0x129461683a5025a 0x14b6036813a89c7 0x346440383a90fcd) (w 0x14d649686108a5f 0x95229bc4110319 0xf5443f453d80ca 0x69c628453f8ab2)) (q (w 0xbc37b454581a2 0x2fdc541454b8b12 0xf7c4b188ce8a9f 0x12d40ca456b85de) (w 0x12d64c481c2832b 0x28ca2b8c25d0569 0x1b040c64579834e 0x160624d86048afb))) (q (q (w 0x1e322cac6c105d9 0x119412845998346 0x70a2cfc6b302a6 0xebc5bf45a798f2) (w 0x24fc25984b103ee 0x70c26f836d06ce 0xcda1b3c3ab0e42 0x15421d7c5070a02)) (q (w 0xd9a2d4c1cb039e 0x104439083af06a2 0xeac0e186ef0b52 0xebe03f815286cf) (w 0x7dc0a983e50319 0x16a647482ee87cb 0x35140c283410f55 0x16f606582f88b63)))) (q (q (q (w 0xb3a2e4c8790179 0xd7c06445d1802e 0x175668787708193 0x10f62f9843d0bf1) (w 0x16022edc6f105dd 0x6e448045818ac6 0x18560f7883a8bc3 0xf7c3c782cb0ba9)) (q (w 0xa163f685b1050a 0x208445b8ccf0c29 0x1eac3f685b100fe 0x1744142883d0a3e) (w 0x16c440987c91066 0x1742142c51f0f56 0x147c3d5828507ea 0x16c440987c91066))) (q (q (w 0xb7c2028904850b 0xb0c2d883de8a3f 0x9fc3104285850a 0x102e0f2840a8ba3) (w 0x2b7a2eac56117e1 0xc3c25446158992 0x2d4218430f8b3a 0x4ea250c4470942)) (q (w 0xeac0fb459d88de 0x188624d86088c33 0xfc008821f1301 0x24c417c813b05fe) (w 0x87e0e188f705da 0x6bc314c31d0519 0xdac0c582ec8c5f 0x188618f86208317))))) (q (q (q (q (w 0x12a2319c5af06b1 0x1e8231cc4a518ae 0x176c2a8463b8346 0x176e166880c8aa3) (w 0xb3a31fc1a30f35 0x88c2a8464594de 0x192e12e82f08c8f 0x8e630982390ab5)) (q (w 0x253418f84d910c9 0x196e066828d1016 0xbc14689e310c9 0x196c40580cd0232) (w 0x197e23788c68cb7 0xb2418d85690275 0xa3432480e1058a 0x15a6167825507be))) (q (q (w 0x16dc17e83190c3d 0xc843ec45b78306 0x28142db82f9056a 0x1ec190c2cf0c62) (w 0x15a418d82c900ea 0xbc344834d069e 0x124e1df849280eb 0x9e22b4c3bf10dd)) (q (w 0x9422dbc2cb01a2 0xb945f6466d80fe 0x105e0d4841685cb 0x160a275cc1b09d5) (w 0x14da33ac7b9143a 0xcac1dc453786d6 0xee642d87950eae 0x19e62fb84490869)))) (q (q (q (w 0xfb61f689430cd9 0x4e2340c07f0f61 0x19dc3f54683910e 0x1a3617185f88d17) (w 0xfda347c0031b3d 0x349c1fa469987aa 0x33cc3d443f580da 0x132e2658bae8d5f)) (q (w 0x14d61af85cd0a69 0x1ade1af841d1859 0x1682075c0f501d5 0xd8454e46b98b82) (w 0xe364a2838c8d8f 0x16da364c9451375 0xd7c5e345b7834e 0x3261d080c88d97))) (q (q (w 0x350a1fac17b07e9 0x24b427141b5836a 0x5ae0d4816a89c7 0x32e2131c5df04c5) (w 0x1e8a198c331065a 0x21bc53a46cf859a 0x1ec466b89528da7 0x181a36ac7ab0f6e)) (q (w 0x16a408a449b8936 0x1dac16d880c8dbf 0x1b9e16882ba8dcb 0x1ea441181450ffd) (w 0x18660a286188dd7 0x10b621682710b55 0xeac376c17f042d 0x9f413346f39532)))))) (q (q (q (q (w 0x1bf636787b68df7 0x1eda2edc5db0fcd 0x2a12384c7b11982 0x2e0211fcd57047e) (w 0xcac4074713859a 0x45a38bc9470f12 0x34542af471d86d6 0xf045d8455f8ab2)) (q (w 0x1fcc07287b08e43 0x1cbe1e28b2a8e4f 0x16aa184c5c50611 0x12a462080ad03ae) (w 0x10a434a83c508ee 0xc242af45c59ae6 0x1d8c16d87b68613 0x1cce1e984ba8e63))) (q (q (w 0x2a5a39ac59511c1 0x12bc05c470b8e16 0x306c3c089050f72 0x29ac025473799b2) (w 0x1a24303834d0b5a 0xcac0e1802f125e 0x1ee460d84af0f02 0xcac1b44739920a)) (q (w 0x1edc3dc87810e7b 0x23dc4b685ca8e8f 0x1ee43c087ad0386 0x1ce43a387b519b2) (w 0x12bc4f289051836 0x12bc05c87b28b97 0x24143dc8c1b0f02 0x1ce620080688173)))) (w 0x1ed4257873d0f6d 0x1e0439b89050f72 0x7479836 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,98967590600839),(5,98967590600843),(6,810742502202245148),(7,657604719695413264),(11,130869909619354619324129294),(12,9335043359741414146080),(14,85772108693537),(21,129207784546506),(22,837755302798901281),(23,413),(24,968391028611735705),(26,1094496220117393614),(37,86871888822305),(38,13356005718149586182223),(44,130305953980587),(45,32040297801453765893636102),(46,29058596896),(48,139102919057561),(49,1053963823470985419),(52,86871888756769),(53,927828394321231905),(55,118210990121095),(58,247611886577249404252552691743),(62,1396182408629731369),(65,9298276038911934242894),(67,932325396946477086),(68,716156463526002742),(70,1035949424760176840),(72,510079659085119510680716787846),(74,8671005660219421343883),(81,14429577351),(82,64079857652130375701569672),(83,8671010166567827783815),(91,950361788171845811),(92,1053963822262632478),(93,1089998118249488541),(94,1288047087694594070),(96,9335174031210683580598),(98,12765561280206010277919),(99,1288047087694561294),(100,60755163984163364022698130),(102,16241279009),(103,129207784546474),(106,7933045807684426907800),(107,86871082917903),(117,824242854582894622),(126,118211795673235),(128,9298280542513173078216),(129,50583642456090),(132,963870386419859607),(133,12618090910408166268998),(137,113260302041103),(138,1504258906229694478),(139,1540279456911474758),(140,8389091360),(141,56628540162062),(144,4612167953620597465117),(146,43432857034774),(154,9335174031206992150696),(155,981871590655082529),(156,420),(157,1288047087694594062),(163,1121522765885251784),(164,11437526317883373985814),(165,1825580289944514897476308764278790),(168,1094495670428213395),(169,1288046537603203086),(171,76171477315286115179798728),(174,1053928081825472543),(178,12617969311018801094687),(179,963870386419859479),(181,355815158968401937),(182,129207314784410),(183,139104530284751),(188,86446239720610821031845910),(194,14362820694),(195,1558296054712582170),(196,1558296054712647754),(197,463919145969901590),(198,1540278906820018198),(199,64078972100324597892792456),(201,1441288232415461408),(202,1094443435035156509),(203,1035927979517337616),(204,136351656902688),(205,126456051998752),(208,1540279456911474710),(218,10671595665),(225,416),(227,80273610948643),(232,91819019944070),(233,94018043199622),(234,98416089710726),(235,124804368777350),(236,14905419600110310195234),(237,92918531571846),(238,95117554827398),(239,99515601338502),(243,194621209362531),(247,8120623136),(251,1558295504352788506),(252,6125540270295956658545212006924322),(256,100066833784966),(257,1035914782559182865),(258,16711753845),(261,1134992876326101023),(263,62266542610603327629811734),(267,183623744045070),(271,1193225992035504769351963476334033625973735442),(275,10994736881380184383498),(276,1139539913509134509),(277,183623744012302),(278,563008782595481617),(279,118210789040295),(284,9335115480016877224109),(285,517972787932479526),(286,183623744045126),(287,1139547611231649965),(288,16913375373),(289,14698127393),(295,166031557705759),(296,1504245711217672206),(298,17594266599438),(301,1024107),(305,9298249010711395762232),(306,11289920813158069854226),(307,282270278373146871828672757766),(308,9150422813659485626426),(310,171154380106678286),(313,837769598330101906),(314,1089971177462849682),(315,1089973376486105234),(316,252219173399347214),(322,14362787926),(323,138554170261582),(324,563016481593032760),(326,491552),(332,10551803340134145040406),(334,4026990624),(343,9187577560622870356153),(344,16711614624),(345,1121529913650512103),(346,30790016974870),(349,66528238829624),(351,884840),(355,123617129618052973334986786),(359,432),(367,14765203601),(368,11585690271164783878194),(370,1139547610493132953),(374,428),(375,424),(376,32438948806682),(380,17594266632214),(384,1445790178949693500),(387,1504253408134668358),(388,9187573052624592257192),(389,9335147000265996673211),(391,9039999091788108751027),(392,37783174879837282938126358),(393,134704335896755),(400,1115127104275570395223909618900013957127421958),(402,68723436568618),(407,8389484648),(408,1139535512979595432),(410,166031557738513),(411,63779392733266),(413,66528238952536),(414,309521583517151596751792594978),(428,68727262249052),(429,1049465171444646094),(435,37783175096029308653264927),(436,563016481593065532),(439,57491443542417847953778846112267059206),(441,12027664488512367419398),(442,12027736546106405347334),(443,32989308665882),(447,73448811145479500027363354),(449,68726658187306),(453,16644907176),(454,1053963273782313099),(455,58827899101234),(459,344102),(460,9187577560622870315190),(465,55616786528941771397922950),(467,2028466291749516073564784185065478),(468,6912663566),(471,1288072926217846806),(472,12175256455500821782538),(473,262466865186225991416331452422),(474,463918595677020174),(475,32989308600346),(476,76170812840636257952587798),(478,463901000336613398),(483,517946946456313882),(485,68727262240860),(491,846820508149126327687409426454),(492,66527433523256),(494,188030850195478),(495,458784),(496,968361341193633816),(498,57496048109911269118111202800784588822),(499,991335),(500,16979845277),(501,409860003831472150),(502,2914918868503589281814),(503,409845160357371918),(504,1292580927314640918),(506,74961296707196870690332687),(513,1736849),(517,1139547610627408053),(523,157232243326993),(524,127558851551271),(525,12470512453668838203410),(528,1139543761464516809),(530,14698479776),(534,1094498968694907027),(537,8929210537655118545042),(542,1121523862779265176),(543,921139219441970303187357696050),(551,6641548527698237898888),(555,13423083677),(557,11807051247333600542752),(558,183623744012319),(560,1049465171444301974),(561,10551803340134145040398),(563,963857191877664907),(564,166030081343529),(565,6125540270296067348021251699720226),(566,1072086299601865644138536517646),(567,287),(573,968389382498762887),(575,133055739748507),(579,10662668463157113323554),(580,16979853469),(581,297135835857880420980431011864),(583,1914089222441812010),(584,16979845265),(585,1058470171944542347),(587,321),(588,491576),(589,68727262117948),(590,108),(592,121510397894811),(595,58827831918618),(602,371),(604,1878051077896093722),(605,247616118703174372530829410332),(611,255045873673483131460744527882),(612,121510733349021),(613,9335142492817743012045),(614,1135036313882042570),(619,517964540790104090),(621,12765664862997775466522),(622,139104932823221),(623,481935743771099215),(624,1292583126337929242),(625,626463856315559594362614833166),(626,846851940294691658151743766550),(627,1121530463204581529),(628,1116971876116332560),(629,13423059089),(633,194620672491619),(634,194621209395299),(635,10551929453568162258970),(637,15705358563),(638,16242229475),(639,16242262243),(653,16979828881),(655,16979796113),(662,1288047087694594065),(663,11142887389289694806030),(666,1139547609620979900),(667,103367400792108542871592982),(670,78617229123606),(671,1062978719844090062),(674,30239120154649),(677,104),(679,1044962122311319758),(680,58830449360938),(681,1058472916629209118),(687,1058470170803470504),(692,1058466322848489614),(693,8120901664),(696,517946396499173398),(699,1139544310817661106),(700,1288077324264357913),(702,1932092074401251350),(704,68727262240828),(714,343),(716,927827290380050463),(717,134705611301043),(718,17594266632206),(719,8701861847966236941350088009269262),(723,63779392602162),(724,335),(728,14362001441),(729,8966171583096624423118),(731,30238650343438),(732,139104060121269),(734,83015275634714),(735,224307486441571),(738,1094503916833038551),(740,1445673074652561430),(741,8523391167534906720286),(744,2312442301262406305528384630046738),(745,1067474071389175989),(746,202326045302887),(747,9335169527061367193780),(749,1116994974383554617),(752,139102113751193),(760,9187582057624823603383),(762,9298280542511562326160),(778,8670956116774760177821),(779,14351864145614343323654),(780,104576031409769848825667615),(781,14499438098204019736582),(782,14647012050793696149510),(783,14315123789751604543522),(784,68726725247035),(785,14942159955973048975366),(786,15089733908562725388294),(787,15089887040847405711394),(788,3959685149),(789,136905574105288),(790,117112149631127),(791,3959660561),(792,3547451),(793,563016481593196636),(795,8523413693231168536710),(796,66499000698567076326113426),(797,1441184320109928477),(798,1094503917571063974),(799,1116978477548183583),(801,2547999),(802,30239925518358),(803,58830449360955),(804,3547423),(805,517946396431958042),(806,1094503917638443174),(807,14794739135668052885538),(808,3187043),(809,3187015),(810,990912328437547147),(811,202327119855677),(812,3186987),(813,16241868914),(815,409860003831472142),(816,16979828889),(817,1135036308512653446),(818,995415378779332754),(819,14315123807345938333762),(820,3547439),(821,282280554095039643588122443794),(822,1504245711217672223),(824,3318087),(825,57181517430822),(826,13577938674009791856670),(827,1736911),(828,9187568539678109270162),(829,3547447),(831,3383611),(832,1035914782559559695),(833,377),(834,14020088512500852293692),(835,80273610948675),(837,116560446996534),(838,136904768413849),(839,1035945575932190859),(840,19260702752),(841,3547457),(842,14430126215),(843,2028448957264014187361744988487686),(844,113813212414094),(845,13208332681419566997559),(846,14942313105852063088706),(847,15052993570294320398402),(848,80273610948709),(850,711649014735487006),(851,15052930516600733884422),(853,1035908187906162790),(855,927828394858102817),(856,409871001766641678),(857,3514703),(859,1139531116678127770),(860,1139547611231699154),(861,3383639),(862,3449175),(863,202327119855804),(864,3514711),(866,122407096840658888262115343),(867,139104530284757),(868,990912328639283339),(869,136905506996437),(870,3514715),(871,819742001720664094),(873,1067469673812541582),(874,886440030015614541323556929566),(875,1058466323049701515),(876,702641815480746012),(879,56630687948814),(880,1117021357562339383),(881,3449191),(882,1116994972370288697),(883,544999332492271641),(884,139104597278893),(885,8043708259925788049435),(886,12322780866292687822875),(887,3416427),(888,3481963),(889,856755456439438584738924994591),(890,1116972981198831736),(893,282270278373169389826809610246),(894,1116992773749678110),(895,1053922586415644778),(897,7859263322892843270280),(898,9298275992726473170974),(899,3449203),(900,113648177664750485858877470),(901,127008425828559),(905,11806479223651947700256),(907,138550948626493),(908,968389382095683719),(909,122408203798455938494070850),(910,12618036865563303231567),(911,1139539913106628796),(912,986402131270672523),(913,14698152093),(915,8486322015906839584791),(916,927841589400092687),(917,1058466873409265803),(918,136903493353632),(919,8966176086146227085451),(920,1116979579207491614),(921,269901155141203033518137425948),(922,517963990832963606),(923,8966158072846222606366),(924,113810057953313),(925,4243215057748501389391),(926,563016481593065501),(931,9150625513583318122526),(947,684627416971264024),(962,98968060395688),(990,819735405792378934),(992,837749804301860922),(993,9003105606939157643476),(997,139104933011640),(1000,139104932905167),(1006,1040449725315235974),(1050,136350113136698),(1052,8966158071747718054092),(1076,133605361377478),(1077,196819561537603),(1079,113813011112078),(1081,166029074620433),(1083,3383583),(1084,2629919),(1087,8707921672962785788108),(1088,19260735520),(1089,10551947470165694996502),(1090,770202407363797126),(1091,3449209),(1092,14955417426364607916704153666395979791),(1093,1094503917638443206),(1095,1693419988130259032),(1096,8486484160886587252763),(1107,3481959),(1108,12765561280205473407007),(1110,1058466873409683663),(1112,2744424),(1115,14228775057),(1117,166033168457770),(1119,14765252761),(1121,3948013091777675517969),(1124,24697053287),(1125,166033436925966),(1126,11142887365098558701582),(1128,1094477525801844870),(1129,13892837533),(1130,175930249535544),(1131,1396217599444312114),(1133,14430052502),(1136,12618090910408166268950),(1137,2629947),(1138,7932820615056929751176),(1140,3481935),(1142,3449143),(1152,16980238496),(1153,14832853199),(1154,16980353224),(1156,1139530563230318670),(1158,3481903),(1159,9187573052623585460403),(1160,28521611278),(1165,3383607),(1170,3088727),(1172,29058449422),(1173,136351656902713),(1174,139103053766856),(1175,3416445),(1176,3514655),(1177,100066228912182),(1178,120410952876179),(1179,1139547611231699122),(1180,1094504467595583658),(1181,32987899232270),(1183,3416411),(1184,139104933011688),(1189,1035930179346415677),(1190,1089973374874959933),(1191,1135035759427665981),(1193,1612355193964904486),(1197,8633787858466026315806),(1201,3481969),(1202,133605831188693),(1203,1139539913106604205),(1209,1035947773277192231),(1215,1135026967093182620),(1217,264949393987766173110248816646),(1219,175930249314333),(1220,3416435),(1221,32988167667726),(1223,13651153631026661179442),(1227,1117021362931564587),(1228,1612345298024710199),(1230,129207784136843),(1231,1058466322848465038),(1234,175929981067296),(1237,127008023060663),(1238,139104597278781),(1241,13651108582383788974135),(1242,1139531116342493384),(1244,118211393020039),(1246,11585073225236054728730),(1247,1103514963975757970),(1248,139102986403949),(1249,66195662330929307807113371),(1250,1139547611231781052),(1251,8486321992267675230262),(1252,1058466873409659027),(1253,9298086821201158496334),(1255,14698537120),(1256,1616860993823768632),(1257,819754099772031030),(1262,1094495120404332698),(1263,24697086059),(1264,1040449725315760270),(1266,14832853192),(1267,129207314825421),(1268,120410617782426),(1269,14228750535),(1270,118211728728214),(1271,121510196510920),(1272,1135044011537268948),(1276,14765252759),(1277,139104932503705),(1280,16710967353),(1281,3375212),(1282,2028404386284037923462673126735878),(1284,118208238633105),(1288,1679520),(1289,16980336800),(1292,1135026966354985116),(1293,1139539912234213546),(1294,1053929182612791326),(1295,9335110971468507898056),(1296,1035911480870232088),(1298,133605361377430),(1299,1139539913039519931),(1300,133605831123122),(1301,1094498968963555482),(1303,16712106153),(1304,819734300642762767),(1305,10551929440923711389721),(1306,1094498968359362743),(1311,2028466290842674116885172300431366),(1312,15503794342),(1313,1099011915513651410),(1314,262471398731836522570574807046),(1315,8634067138824709456076),(1317,14295875741),(1322,1139539913509396685),(1323,1139539913509298381),(1333,136905573720217),(1334,355801964828901393),(1336,1035946125889749192),(1338,15906537672),(1339,1139544861848600780),(1340,1612355193965133894),(1341,104576695564619044209549341),(1342,136904701657257),(1343,14462706763836066160646),(1344,73450914556265487358607560),(1348,12618090908207934595091),(1350,9298276039463033012434),(1352,139104530301141),(1354,1058466323251216591),(1355,127008023134415),(1357,175925551693849),(1359,8296213655892576140887563882840074),(1360,15089999657227509891106),(1361,10551929453568162258958),(1364,29922832695026112912244742),(1365,1116992772810154000),(1369,7248248864),(1372,12507189738243388162054),(1373,1058466873409249419),(1379,8670987648019868516461),(1381,157783945576480),(1383,563013731270230048),(1384,1360120626530181134),(1385,136904768422005),(1386,9298253517067185127626),(1387,1135036313881903306),(1389,2028466291749552967052931537059858),(1392,309517956149306867213540851746),(1393,8043744286519219970071),(1394,9335174026261874442440),(1396,9335174027361318961352),(1398,9298217483321558556876),(1400,8276139231400080858977336694308914),(1401,16711065657),(1405,309521583849251543470790049826),(1407,9298276039463032750258),(1409,118211594150041),(1411,24697053225),(1412,1711436585663029340),(1413,1089990971021230278),(1414,1089998118048161993),(1415,1121523315976626377),(1417,127008022667399),(1418,76171477315286115515269330),(1419,1094504467595583690),(1421,118210789040281),(1422,1139544311555596466),(1424,122105972343534686665277474),(1425,1378133375638200343),(1426,222108463186019),(1427,1040449725651370188),(1433,1058470172011749515),(1434,127008761258150),(1437,127008022642823),(1439,14430126281),(1441,8929215044004330766538),(1442,1090000317138518221),(1443,1441220608355950633),(1445,837756402579759239),(1446,1310813),(1447,4612208486565456117789),(1448,63144820480378256014618095235520495650),(1450,202318528970829),(1451,133055538454729),(1452,14429085719),(1453,1666466566462398514),(1454,120960977158219),(1458,127008022716551),(1460,118210990096519),(1461,1044962122311057576),(1462,127008023060630),(1463,16712106041),(1464,136905574121529),(1467,1121523315976560841),(1468,127008022913159),(1469,1135044011537268957),(1473,175930249535520),(1474,1103514962096447634),(1475,828762947891413043),(1477,138555177189577),(1481,129758144053347),(1483,1094498968963309715),(1485,120410080870554),(1486,1121529911972421813),(1490,12027736552154121953286),(1491,1058470170803519626),(1492,139104932905173),(1493,851282596570955932),(1494,1103511116020621519),(1497,9335169527061300281544),(1498,1089990971021189321),(1500,13208386729564038815782),(1501,1062978719843827884),(1502,1121530463137849543),(1503,127006881923177),(1505,1121529913046376658),(1506,1121529913046393045),(1508,1094495119531794579),(1509,133605092409491),(1510,86441553801713007995387935),(1511,851282596369686674),(1516,1044962121035997319),(1518,1414162721406165018),(1519,76473708765685620539818156),(1520,1058466322848104590),(1523,118211594543305),(1524,1094495120404373705),(1525,139104932528309),(1527,13208337187767973437495),(1528,202318260568167),(1530,3014889),(1532,9150679564477508681926),(1534,116009685147786),(1535,118211392749703),(1536,2150183023526277184971203076702218),(1537,810742502202146832),(1538,1094503917571096746),(1539,4125806661722910743014263376384913609589063714),(1541,14020088505352482938909),(1543,819740897712545809),(1544,139104060244156),(1546,8043600130098720235574),(1547,1441220608355901472),(1548,122407096840658888262115334),(1549,14832697501),(1550,139102986346675),(1551,262466865186225991416331493382),(1552,120960977551507),(1553,601707171482019217629267410998),(1554,1117019716348870822),(1557,1135043460975263849),(1559,127008761233447),(1560,24697970796),(1562,3014893),(1563,616564261504849560192244039702),(1564,118210788909194),(1565,29058482190),(1566,1135036313881641130),(1568,98416425255046),(1569,8966135548799832473746),(1571,1094498968963571890),(1572,1094498968963571893),(1574,73450582456316567458594962),(1577,1040455772025569414),(1578,127008023109782),(1580,6789122481387425939603),(1581,118207903088787),(1582,16711753912),(1583,1819518574713471015),(1585,120410080862362),(1586,986402131404865678),(1590,1058470171944542378),(1591,1666447868322136114),(1594,1035941176207327271),(1595,11031603344631304355874),(1598,11437499272096421175334),(1600,1117021365884239977),(1603,139104932765865),(1607,1121514518205628566),(1610,9335146996416699236506),(1613,10551947470165694996497),(1614,14832754845),(1615,13892845725),(1617,113809990819989),(1619,6863008500583537827867),(1620,1630362445917470779),(1621,9335151500564874297500),(1622,1802273),(1625,4612208486017445126173),(1626,13651113095330339184727),(1627,119860593516682),(1628,124806650757288),(1629,98967590600871),(1630,13208332681419566997542),(1632,1693419988130259000),(1633,1099011914909573335),(1634,133605361377415),(1635,990912328102273181),(1636,1711436585058926621),(1638,355805263430934550),(1639,139104932765880),(1640,120410617364555),(1641,69823804974949733793865862),(1644,1094501713648107550),(1645,1040418382992457758),(1646,511805451490984385436834557390216818393122),(1647,11437499272096421175318),(1648,1094495120404078731),(1649,87421375397912),(1651,810742502202212376),(1652,981870484633411611),(1654,963870386016215063),(1655,1053944579600334891),(1656,711654509138894875),(1658,7896044219949998620695),(1659,8486186851288941322263),(1661,1117005969499996217),(1662,1117019163639873575),(1663,1094502817254269082),(1664,133605361377481),(1665,11437373169657520111647),(1666,50180385245267462592221979176201240582),(1667,1139540462795194525),(1668,1139544311555645621),(1669,11437247068317056942099),(1670,549957784193497929607120731413282958934050),(1671,10537345169),(1675,111829881506892948957519927),(1677,11807051242930184871992),(1679,1035914785915191329),(1682,122407096840672632358789126),(1685,13208386729564038815799),(1686,11143175551487534530598),(1687,114861530230044502950117433),(1688,113652604410429873506983992),(1689,14942159955973921456143),(1690,136905573703833),(1692,113648177664765879021682744),(1693,9298212957726663901198),(1697,10738704529),(1699,708177872841491411418101317646),(1700,166030215585830),(1703,14765236377),(1704,139104933011625),(1706,8670956114573656211590),(1707,1139547611231649980),(1709,24696561709),(1710,9150269673679834308631),(1715,8670987648569691291786),(1717,133605092925590),(1718,9298140900131283918875),(1719,8117553796212875042955),(1720,1135035761441079339),(1721,1094495670428688586),(1723,1058470170803527819),(1725,8670987639219748421766),(1726,1117005966950203407),(1727,9150548933144977547322),(1730,10268844125),(1732,9298226495469085237418),(1733,7464236250588806748361515545722914),(1735,981871590654828571),(1738,120410953146515),(1740,133605092876438),(1741,203417369329699),(1744,133605830647955)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e04482832b0f71 0xa841a447519836 0x13bc10c8597048e 0x6241d284cd0aba) (w 0x262433486890f46 0x27943d681c3127e 0x18242b087b5059e 0x2e401787250ea2)) (q (w 0x24143dc85cb0e6e 0x235c23b4771895e 0x10442c682850bee 0x181c2d687710812) (w 0x1c9433d87470ea2 0x1eb4257802f059e 0x1cdc3da87a313ca 0x172e48287b90b96))) (q (q (w 0x1e043dc84af0e79 0x1ed448287b71836 0x12bc2d6849a8e6f 0x1ee460d87810656) (w 0x16b4315449b920a 0xbc392832b0c0e 0x1e0448287b9095e 0x1cde39b85cb1836)) (q (w 0x13bc3d181f30a21 0x55c3d2833f0a4e 0x1eb431581950f6e 0x1ec460d878113ca) (w 0x1ee417788a70b96 0x2e439b849b120a 0x149c45881148173 0xe9427784cc82af)))) (q (q (q (w 0x23a4453823d0a1e 0x1d5c1da874e8937 0x1c41da450f8e92 0x1fd44d2885e8b97) (w 0x1d1e45382ee8e7b 0x4a609482930245 0x200c0998cf10f11 0x14e4482429399d2)) (q (w 0x1dc618e878c8ea3 0xeda2cfc9310b3d 0x13cc19b47a18446 0x1f260d487488f8f) (w 0x1fba3e6c1a90ea5 0xcec3ca47cf994e 0x167c25c47d58f36 0x1fc1d581c305da))) (q (q (w 0x1edc24287628973 0x1df428f875c8b3f 0x187a3ecc1ad035e 0x1f8616282c91a92) (w 0x1de11080770235 0x144208dc0df1a15 0x8e23f2c20d0412 0xa4409a42398aea)) (q (w 0x4d66ab87cb1aa2 0x2cd23f6c4f91b41 0x200627c837d1872 0xe5c34482a111a9) (w 0xc7c111802f071e 0x202427888069017 0x20ae4e387f49053 0x118a418c2231175))))) (q (q (q (q (w 0x2792231c2cf0c92 0x11bc0a94837880a 0x4d611f81349077 0xb1c1ec845f0555) (w 0x229c28884f50dba 0x8fe167867b05de 0x1d5c20281470805 0xc042f942c7835e)) (q (w 0x12bc163839f130e 0x1e54261885b0656 0x1e8a163c9e5098a 0x34c45a843018f92) (w 0x1a2437b87150e4a 0x19321ecc527005e 0x134125875903d2 0x79c33b806b0226))) (q (q (w 0x14942998aa10dba 0x243437883491a62 0xbbc34486f70e2a 0xe441ec8757005e) (w 0x1d74555875f1836 0x6a43aa874d0e8a 0x1f3426984d9095e 0x1362c58069098a)) (q (w 0x10441ecc14503ed 0x1bc6036801688bf 0x1d1640d87b50eb6 0x1d6e42d832b0f29) (w 0x20fc4278cb51065 0x1eb23dac5070a02 0x1c1438447c98f9a 0x1df40d387b68e13)))) (q (q (q (w 0x20ce6b882f09037 0xd8a41ec6f1059d 0x114662e85f708a2 0xbe43d24127824e) (w 0xc7c419483f99ea 0x4b438b814f107e 0x211636081a09067 0x2f6442bc5250a95)) (q (w 0x6c34c812690bb 0x3d416080210052 0x2f0c33b401b85c6 0x6c2cd8313170a) (w 0x217400282e30bee 0x49e0e08d428037 0xbe4498829302f2 0x35b4519431385da))) (q (q (w 0x1f442cdc77f0f72 0x217417689310232 0x1e92431c01b030a 0x6c4318cf50626) (w 0x67c64f804a8627 0xd0c00d831310c7 0x1b43af401b9372 0x19a408c82490f72)) (q (w 0x20cc167883f05ea 0x12a41a681bf025a 0x11240cf8bad0c72 0xd8c3e884ed0c56) (w 0x21741fc834313ca 0x144dc833f0036 0x6e24b83fd0802 0xc4e034819f1411)))))) (q (q (q (q (q (w 0x10921fcc04b01f2 0x1bb40c34425880a 0x149c1b5849a830f 0xeac3cb8a430f2a) (w 0xbbc49f88e9030e 0x12c28f863f0386 0x61e257878100d2 0x290c292832f0f2d)) (q (w 0x111c0c3862b0be6 0x10144bf878d089a 0x82c0cf840105be 0x1e04034804b0a3e) (w 0x1c5c14e4187826e 0xaec2208602865f 0xd24550869f0b76 0x14c401787250d12))) (q (q (w 0xaee01786f70b06 0xb5416c85e71b15 0x2bec13f8d0c8937 0x16bc2f58cc10a66) (w 0x15b434e849b0ade 0xda431986f70e0e 0x1e0c3c9802f0272 0x14ce2d783cb0f16)) (q (w 0x1e443c789e7164d 0xcdc204840f081a 0x189c21c86dd09e6 0x18cc141856f15f6) (w 0x1e2c3c1879306d2 0x8342d783cb0f2e 0x16bc19d85ed0bd2 0x1e6c2d787d50d06)))) (q (q (q (w 0x14c62988588881f 0x187c32888c909e5 0x9fc3c18793160e 0x14cc21d85a7066e) (w 0x1bdc38a856f0a62 0x103c01783690c66 0xf2e3cd85af0796 0x7bc3c4833f0f0d)) (q (w 0xf2c5a6819f0232 0x36242ad43cb8f36 0x314c2388c42881f 0x16ee59f8a708a67) (w 0x1f1a2f3cbbd08e5 0x188c51f86db0b6a 0x217a1d5c3ad0756 0x6a41ef45e984b6))) (q (q (w 0x18ce2498d668c07 0x196a341c4cf198d 0xf7a32dc7f7067e 0x6c41ef42d785ae) (w 0x196e165865a8ddb 0x1dec32d80cd07bd 0xcac68787988cb7 0x1dee32d851f10ca)) (q (w 0x116a3c5c3411299 0x13b43c584d90682 0xa343bd87450372 0x1a24167884f0fb6) (w 0x33632d80cd005e 0x4fc17c809d03ed 0x184a22dc2ed0d9a 0x3741f2405980b2))))) (q (q (q (q (w 0xbdc15a43e58826 0x62209c2f9053a 0x54a242c2db090a 0x16bc2c0465b828a) (w 0x1dee1d48ce28e8b 0x1cfa271c41d09c5 0xfa424887610c5e 0xd043b581190efe)) (q (w 0x4d43a889408f17 0xd425f88388f1f 0x34044f2470b8e16 0xf9c365877c8f33) (w 0x1ddc3cc80350cee 0x17e4495470b8e16 0x152c15a85250586 0x284438580cd04ba))) (q (q (w 0x67c0ce80cb13f2 0x1da41a0876b0f16 0x12440ca877e8e17 0xf1c066862f0e7e) (w 0x5343b98761063a 0x1da4385812d02b6 0x1c2e1a183410ed6 0x149412584190455)) (q (w 0x152c48688e90833 0xea43bb878b85de 0x22c3b783430ed2 0x1d9a045c70b00ca) (w 0xb3c5b2846d012e 0x1db43b283a90eee 0xd043b58ce30eea 0x1d82385c0650116)))) (q (q (q (w 0x1c2c0ce81b70c5e 0xd0404583e10ed6 0x6ec385819c8f8f 0x22c1f087c70e7e) (w 0xf840dd8a088e17 0x1c43bd47c78116 0x2d941c287770ede 0x11e423b80b50ece)) (q (w 0x1cfc385808b07c2 0x1bc439f408b8f8e 0xa3418e8761024e 0x1d8c3ba876d0eca) (w 0x12a05ac2cf0116 0xf860cf83858912 0x46205ac08b016a 0x12c146470b8352))) (q (q (w 0x1c2c39f81270ef7 0x1d8c05a877f063e 0x2f205ac76b0116 0x1314065804b1102) (w 0x1f1e0458763144a 0x40c1bf840901a9 0x22c3e38773067e 0xdfe3bf84af016a)) (q (w 0x1f1e04580bb0ef5 0x11cc5bd839d0201 0xda4081877d0812 0x1dfc25787730f8e) (w 0x323a080c37f019a 0xa743be80cb0586 0x22c3b1836905f2 0x13144f2804b019a))))))) (q (q (q (q (q (q (w 0x12bc045837f0202 0x13143bd41018efe 0x27c43be437f8116 0x134c585839d06d2) (w 0x1dcc09987611836 0x22c3b180cd06fe 0xdfe080877f095e 0x306c1cec3fd0069)) (q (w 0xfb43b7477b898a 0xd941bc80cb074a 0x21a451289e513ba 0x1d8402581330ee6) (w 0x1dec096808b0ec6 0x1d82080c10106fe 0x1dfc080832b0ef6 0x76460c836e86f3))) (q (q (w 0x1fc12581ed03ea 0xbb416786cd0cd2 0x2ec5da87770ede 0x1dcc1c88379019a) (w 0xc9c3b084c51836 0x1dfc080832b0652 0x1d8c3ba876d0eca 0xdba05dc4af0116)) (q (w 0xbb417c80110d9a 0x3345da876f07de 0xf8425787750eca 0x1dcc09989050722) (w 0x1d8404587630986 0x130c1ce80bb09b2 0x1dca05dc0bb120a 0x1d8403f83ef09c6)))) (q (q (q (w 0x146c20184050ede 0x22c1f087630802 0x127419989c08203 0x22c08084ed038a) (w 0x20f205ac0b50176 0x4063ba876d0eca 0x49c0f6c9870ec1 0xb3c34981010e7e)) (q (w 0x2d43bf808b0ec6 0x22e05d84ed033e 0x101a05ac7990069 0x2ee1ed85f50842) (w 0x332080c32306ed 0x30406641f58c7a 0xdbe2b086208183 0x3221bccc470199))) (q (q (w 0x344045437f81de 0x130c254439d82ce 0xfbe2d580cc87b7 0x108620484ef0b1e) (w 0x196a271c707180d 0x19ec167458f80fe 0x17d65e580cc8b57 0xb7a310c6fd07bd)) (q (w 0x18f62008425006a 0x1a40d18425030d 0x100a0c3c5b1033e 0x33642d6862b06be) (w 0xbc3928cc90c0e 0x147c3dc832b1b0a 0x196e034804b0f02 0x196c0c3c63d030d))))) (q (q (q (q (w 0x18f60258069033e 0x67c03481870095 0x1c942988b50830f 0xcac01786890dee) (w 0x1edc28f87b91b0a 0x1e043d787a70f3e 0x18f40258069030e 0x196e05c82de830f)) (q (w 0x14c601786f70a61 0xb5416c8ae11a5d 0x1fc2ce47618692 0x1dee0d487568eeb) (w 0x1df63dc88d50f49 0x1cfe3a181a70e7d 0x1cfc0d881a90ec5 0x1c2e38588028e7f))) (q (q (w 0x10443e3c5af066d 0x12cc2b683588fab 0x50c1d681f686b3 0xf9609f83e4875b) (w 0x85a259ca79100d 0x13246b747db95b6 0x91432244c98782 0x31d2322c64b04ba)) (q (w 0x3323fbc19700e2 0x10a406648339272 0x9de2c582768853 0x332135c26b0199) (w 0x168406645a38b46 0x16962d280cc8b43 0x176227cc4f90199 0x234406645d98b16)))) (q (q (q (w 0x13fe2c584fe907f 0x10d213ac58b04e9 0x170406644358b16 0x171e2e380cc8b83) (w 0x33220fc41f0199 0x109c06644238846 0x10de2c58436884f 0x332217c42f0199)) (q (w 0x9c406645c38b86 0x9be13780cc84e3 0x26fa427c9dd0199 0x162c27e485d8b16) (w 0x219651a80cc89fb 0x332436ca2b0199 0x2a440664871951a 0x1b1e36380cc90eb))) (q (q (w 0x33243dcb150199 0x2594066487d9116 0x222e51480cc9103 0x332446cbc50199) (w 0x162c5864893962e 0x21a643480cc912b 0x33244bc58b1685 0x162c5c542b38566)) (q (w 0x226e2c58b569133 0x3323e1c7c30199 0x162c5da489d9792 0x22862c58b44913f) (w 0x332451c58b1765 0x2fa406648a597f2 0xc2e18580cc9157 0x3320a8c1510199)))))) (q (q (q (q (q (w 0x312406648af989a 0xe661cc80cc9163 0x332459cad50199 0x308c06648b5992a) (w 0x22f62c58b7a9173 0x33223fc58b08fd 0x24dc06642af855e 0x231657f80cc9183)) (q (w 0x332463ca810199 0x330c06648cf998a 0x235e4e280cc91a3 0x175a46ccb1d0199) (w 0x162c5ef45d78b16 0x237e5ce80cc91bb 0x332473cc430199 0x33fc06648eb99c2))) (q (q (w 0x23c651280cc91df 0x332479cd090199 0x1f2c06648f59aae 0x23de60280cc8f97) (w 0x332131c58b04c5 0x1b2c06648f99486 0x23ee5cb80cc8d97 0x3322bbc5770199)) (q (w 0xd406648fd9b32 0x16ce2d980cc806b 0x33247fcd730199 0x65406648399072) (w 0x241e48780cc832b 0x332041c58b0105 0x250406646b98d72 0x193632680cc9217)))) (q (q (q (w 0x332187c30f0199 0x162c33c416f82de 0x132e2c584ca8cf3 0x10ca487cbc30199) (w 0x171406644338b16 0x244e6a880cc8b8b 0x33239bc58b0e6d 0x10b4066472f8e5e)) (q (w 0xc2618480cc885b 0x332400c8010199 0x162c3da47ed8fda 0x14ce29980cc8f6b) (w 0x33209ac1350199 0x13406649159ad6 0x1e663cc80cc809b 0x3323c7c78f0199))) (q (q (w 0x162c05d40b5816a 0x162e31e80cc8177 0xb7a066c1870199 0xc7414e4187906e) (w 0x20de2d785ea8c7b 0x123a48bc2cb0539 0x201a247c2ef09e2 0x2ee248cc8090476)) (q (w 0x34ac3f3491d8a4e 0x10fa48fc809100e 0x974253470d8e1a 0x248e03d81529243) (w 0x16bc34287330c09 0x1cce0db87228d0b 0x249e2a58bbf0fe5 0x10a41ea85c5148d))))) (q (q (q (q (w 0x2ac0c7493791fe 0xe6c1d088e508ea 0x3cc1f4890509a2 0x1da40d687868157) (w 0xc0423ac51b0a3e 0x11d43a48c0f07d2 0xcac161849888eb 0x23963c384750ff6)) (q (w 0x1cb43fc83690329 0xcac1a087e712fe 0x1fbc16f84af0ff6 0x1e8c0d68769030e) (w 0x1d240cf84750346 0x1cb64728787035e 0xbaa472c19f0255 0x343c39642eb8522))) (q (q (w 0x24e445f83009273 0x1a2446a8932927b 0xe8409582c3005e 0x1fec0cf83011836) (w 0x24f449c872d08ea 0xa1436f89268257 0x224011802108f2 0x1ef449c874900e2)) (q (w 0x1fac396812b017e 0x6740b988be8043 0x4ac0cf80890042 0x158450140218e5a) (w 0x14c2ae8023805e 0xda443d405180a2 0x284422884af0ff2 0x1440ce811d09da)))) (q (q (q (w 0xa1421886df0fe6 0x1c409580bf0186 0x1fd40a68723063e 0x1f9c0cf872d045a) (w 0x1d2423a87fb0682 0x236c60d40519272 0x67c02880f309da 0xc043f580210e5a)) (q (w 0x328c09540219272 0x1d22010c0210e5a 0x226422b40518362 0x24bc1028b088113) (w 0x13b437c84af1836 0x69c3b440bf93be 0x6d4028411d8042 0x1da4396811d0f46))) (q (q (w 0x10242d040218042 0x47609682f880a3 0x4ae0658c5502cd 0x1fc41a0833d0fcd) (w 0x12bc3fc87e90f76 0x306c1f487fb0722 0x1fd20a6c1b709da 0xfa43fd8893017e)) (q (w 0x1b7a05fc14d036e 0x15ec05f417380e2 0x5cc3f98a111166 0x1a2c64e8035050a) (w 0x1ccc1f484ed09a6 0x2fe0db81270e92 0x1fcc05f887d00c5 0x1a2c01a828502e6)))))))) (q (q (q (q (q (q (q (w 0x134c64e839f0736 0x1d2439984ed1836 0x222031c1b7024e 0x6dc0a6806307d2) (w 0x1eec3f8883c80c7 0x1d243d180210fd2 0x164a031c12700c6 0x1f643cd40898542)) (q (w 0x53626a8362817f 0xea20b9c4110b4d 0x1d1c28841b180da 0x340c63e87a4836b) (w 0x8b607282f8840b 0x1f2a180c31d078d 0x4cc3ba44518586 0x191441d44d38346))) (q (q (w 0x15ee1a180208a23 0x136402584910039 0x300c0d7800c8d17 0x8e011860e801b) (w 0x113c04846df8672 0x176436f409181d2 0xdc052834105ce 0x1a2c0cf800d029a)) (q (w 0xbac011400d89a2 0xa5c011403783c6 0x8e0f180370746 0x78c14a829b0745) (w 0xdc0788022806f 0x5341d0812901de 0x67c345800d09a2 0x4a4077803709ce)))) (q (q (q (w 0x5341cf819f0742 0x36345800d09a2 0x8e0f2809103b9 0x201a01bc00506fd) (w 0xaac1ee87b5098e 0x1c1c12b825d04be 0x4e415a867b0d82 0x80429082cf05da)) (q (w 0x32406580f108ea 0xdc01180090076 0xe8405282c30682 0x24041cf80ab0736) (w 0x7940f08231029a 0x1344345819f001a 0x23c2006c0690986 0x8e4578379015e))) (q (q (w 0x21c42fc82c3169d 0x18c26187870ff6 0x23bc43684a9095e 0x23442d684290042) (w 0xc3c468403789f6 0xda048c02306f2 0x233c41c87bd0dae 0xde4138842913d2)) (q (w 0x233c45c40378046 0xda052c02302c2 0xde04880a51102 0x233c3de80ad11e1) (w 0x10a447f84a900ae 0x15c45589e480af 0x302c26187fa8123 0xa642b08641125e))))) (q (q (q (q (w 0x1f9c3d187870aba 0x1b5c0ad872f11d6 0x8425180ad0f7a 0x32c4678057095e) (w 0x1e8a052c42911e2 0xf140eb80fb07da 0x84052884f074a 0x21a41b288cf006e)) (q (w 0x2443f588f10196 0x13ec1be89e48123 0x24402b8869006e 0x15e0988774806f) (w 0x1f9c01080630f0e 0x103422283368123 0x2ae18d8c06814b 0xbb2056c2cd0695))) (q (q (w 0x56c3e040af8afa 0x158c24740c982b2 0x3be11a822681d3 0x194078c91105dd) (w 0x14342b085828253 0x1ecc0c6824b0aba 0x88c37b86bd121a 0x4a4017813905de)) (q (w 0x21c352888500a6 0x10240658065003e 0x21e3d587b10162 0x1a94075801b0b3d) (w 0x91c286867481d7 0x1ecc0df82231202 0x634075809508ce 0x1af448687810342)))) (q (q (q (w 0x4e4177862f0dee 0x2c420480cb005e 0x1e9404387ab0f62 0x21e200833f0e86) (w 0x14940d089250bdd 0x6c5ec87b70e62 0x32c233810701d6 0x21c3d580b10812)) (q (w 0x15ac01c88e481d7 0x112c3db81fb056e 0x19dc200868d0a42 0xd942a5852507fa) (w 0x4e435e81a1031a 0x1eac04380eb01ea 0x1cc201cc0cb0812 0x1cfc1ef82c30bee))) (q (q (w 0x3e433b84490802 0x69c12a40398072 0xfdc03280850ece 0x3e44dc80b10196) (w 0xe40658254810f 0x5dc03440eb80ca 0x13c02480eb033e 0x111c2258039010e)) (q (w 0x21c4dc808f0cee 0x1b412a40498072 0x12602483f6810f 0x1d2c0bc814509c1) (w 0x3c1e0833f0ea6 0x1cfc2048087074a 0xe44dc80f90092 0x12620080cb0162)))))) (q (q (q (q (q (w 0xfd2043c29305f1 0x4e435e81a10802 0x6c19f818504aa 0x2c420480cb020e) (w 0x3a075c0490072 0x1a8441e81078802 0x3ac07a8687038e 0xd8a075c0390162)) (q (w 0x1a6427f8a410846 0x4a600f8523133e 0x12c0a6c1270e7d 0x56407a810682b3) (w 0xe405880eb0352 0x67c391873881d7 0x3d43328cac81eb 0x41e237817881eb))) (q (q (w 0x6f402f811d02ed 0x14f41fb405f820e 0xcfc02f8086820f 0x32c33284310896) (w 0x124075846701ea 0x41a02fc0b10072 0x2c401c80f50196 0x3ac02f83c10092)) (q (w 0xd9420480ae8073 0x11c4065833f030a 0x2aac1ef40398072 0x17e200804980da) (w 0xbb4498819f018e 0xe4065890309da 0x1edc1f387b0810f 0x94094808701d7)))) (q (q (q (w 0xe4058810d004e 0x112408f85f6810f 0x21c481867709da 0x122a043c0390212) (w 0x6241e985270a52 0x1b342c385890342 0xbc17686f70d82 0x1ebc3d387b10f5a)) (q (w 0x26943cd40f58812 0x2f406381331462 0x18ac276819f037e 0x9c01281f50196) (w 0x15aa083c6490d26 0x13b40838847033e 0x9c01281f50c56 0xbb436081a1059e))) (q (q (w 0x940fa80f50812 0xfdc1d28361079a 0x434013801f0006 0x10c41af84390892) (w 0x21c0588665086e 0xe41428109021e 0x314a00fc4010196 0x6c4007402789f2)) (q (w 0x3e35287bd0d56 0x18aa043c2cd0825 0x35c443940f58b82 0x2c43ee800e820f) (w 0x3e00f84010072 0x64a084c8570a41 0xbc34484010e7e 0x3c07b81090c56))))) (q (q (q (q (w 0x2ff41fe86770892 0x3e00f84710072 0x67c310805f04a9 0x32c33b844709da) (w 0x47c276405f8072 0x107420f84470cf2 0x41400f805f0cee 0x2c401c800f0006)) (q (w 0x3c3168676801f 0x7e24f8664801f 0x35dc1398bcf0ba5 0x13e444981d31116) (w 0xd201cc35f11ee 0x1fdc61d405f886a 0x106a058c397059e 0x2bc21d80a11572))) (q (q (w 0xf403d836b0316 0xa6203dc25505f2 0x68c072863b10f2 0x4263ed822a820b) (w 0xf72086c2a507bd 0x191a087c81301ca 0x4763fe835706a6 0x47e54b800f18a9)) (q (w 0xd5c4d941299026 0x16a4336417786aa 0xd541a983d882f3 0x5de25a81768317) (w 0x5e61a9835102f1 0x6c61aa83570f8d 0x7ee1aa8351015d 0x1ff2100c5a904a1)))) (q (q (q (w 0x1d1c28a417782ee 0x205c1ab835103e6 0xd5c1a8899884a3 0x1d3428f876c84e7) (w 0x1d3214ac1a9034e 0x1e9c2c581a91a86 0x47c40b4297833e 0x1b8c408810f04e6)) (q (w 0x1e9c09c81790d7a 0x8cc60041798682 0xa6e0fe81f48533 0xd4417788e90479) (w 0x5e40bb42b786a6 0xb9e27c863282ef 0x2044128c11f04a1 0x12bc45f42eb856e))) (q (q (w 0x13e431988150312 0x229c3668273102e 0x3643b682ef05da 0x2064175881307ba) (w 0xd4c08e81770b2a 0xadc408817906aa 0x1654128810e82ef 0xadc40881770f4e)) (q (w 0x207c18f8376821f 0x7fc59a83630b8e 0x1ff4129812d0d0e 0x21941f784a90d92) (w 0x13e447d88f913ce 0x2e9a0bbc10f0fd2 0x2cd419f83630776 0x13e447d868703fe))))))) (q (q (q (q (q (q (w 0x2ccc0bcc10f0fd2 0x5de27c81770846 0xf143fe836f1125 0x12fc40f8179067e) (w 0x1fa40bb84af0986 0xcfc08e4177821e 0x5dc40c810f0fd2 0xd443a38a78823b)) (q (w 0x23d20bbc81706ae 0xa3440f83170986 0xd0c3fe82970232 0x4740bb881d067e) (w 0x1e9a08ec10f0fd2 0x1ff40c581778686 0x43c3f4811d102a 0x1fa417686cd067e))) (q (q (w 0x29ac3b6411d821e 0xf7c2f28111103a 0xcdc36085ad022e 0xd5c1a881fb05da) (w 0x43c3f4811d06aa 0x44615b88110252 0x43c3f4829502ed 0x207442b85f2821f)) (q (w 0x16b4087881f0362 0x4741aa8357066e 0x17cc40e410f8222 0x1b8c435852514f2) (w 0xd4419b81390b5a 0x205c08e835506ae 0x170c1c5410f821e 0x157c06783c90cee)))) (q (q (q (w 0xfbc473828f061a 0xc43e82130b42 0x7d40ff84f9000a 0x222c48388a48223) (w 0x229208bc4f906be 0x44408b84311002 0x7d40ff8003000a 0x45e1ea83628223)) (q (w 0xe6429c83090b86 0x21f410984f90222 0x9c088c1f503fe 0xe2c213890e804f) (w 0x84c0e883c90cee 0x13e415c83ee823b 0xae4445412983ea 0x5de01381f509f2))) (q (q (w 0x4a40bb822f0861 0x4a6004802703ea 0xd7419f811d174d 0x21f410984f90a82) (w 0x4a40fa80270222 0x14e408b8308823b 0x7d408e821309f2 0x9bc0e8411790fa)) (q (w 0x9c09481171116 0x9e27c81f50222 0x9c27c80cf13d5 0x170c15785f68223) (w 0xf0c46341178222 0x30942a0802903a2 0xa627c857f03c2 0x23dc4198427083e))))) (q (q (q (q (w 0x4441af8027019e 0x2daa08ec11709f2 0x11dc6128541057a 0x20cc2bf802903c2) (w 0xd7c01380cf11ee 0x45c27c81111116 0xfcc1e44117823a 0x23dc08b8009023b)) (q (w 0x33e27c8027019e 0xc0c1f98a4b0671 0x15d42e38611183a 0x4444458881019e) (w 0x9c27c883311ee 0x146c2e38caa819f 0x30741cd840706c6 0x182c01a87c28223))) (q (q (w 0x1472088c1111102 0x109c01c82b910ae 0xd8c48285c711f2 0xc34088838706f6) (w 0x15cc067855709f2 0x222c4f54039804e 0x9c27c85730072 0x44633b853e8073)) (q (w 0xe627c803910ea 0x21fa088c4f90221 0x224c088836107e6 0x22ca013c02709f2) (w 0x9c2ab803906c2 0x29d40134111819e 0xd7445941118222 0x33c01385570072)))) (q (q (q (w 0x14e421e40278222 0x169c57982b48073 0x44601a8134819f 0x208208bcacb0179) (w 0x4ea094c76f0af2 0xefc01541778d22 0xeec1b1402b95da 0x12ac610816282f3)) (q (w 0x62e3408c7482c7 0x1bea0d8c3bf109d 0x2a8c1568d03007a 0x43c324867b09ee) (w 0x84e478802683f7 0x5a117ccfb07bd 0x92c0e4810d0fe2 0x2434167812500fe))) (q (q (w 0x1fca128c10f05de 0x66c67e427387ce 0xbbc486824b0337 0x9ce13987f8852b) (w 0x147c43381191069 0x2aac13981ef1256 0x94437e829500e2 0x2f2139c22f07be)) (q (w 0xa5608780c70d8a 0x7dc01e83070d2d 0x11f451f86b10312 0x62608784110902) (w 0x7240e78cbd0fa5 0xaa432180bc852f 0x941c481f4855f 0x16a422e40259676)))))) (q (q (q (q (q (w 0xae60728254856f 0x11b2175c0ed08ed 0x43c0cf819d00ca 0xbb435981088607) (w 0xc1e07d82128213 0x327a076c0ed0be9 0x43c41e430d837e 0x238402e86c2861f)) (q (w 0xce6087898280bb 0x18721a5c10f0e35 0x43c3114351821e 0xd56087862486a7) (w 0x1a721abc10f153d 0x43c333435d821e 0xd86087869e86bf 0x186a1b7c10f0c2d))) (q (q (w 0x43c25d437f821e 0xe8e0878ae08737 0x30621e4c10f15f5 0x43c26343cd821e) (w 0xf660878cdc87a7 0x34ca1eec10f1a09 0x43c50243f3821e 0x52e087814a87eb)) (q (w 0x2222133c10f04cd 0x43c692440d821e 0x5e08780168837 0x11b219ec10f0679) (w 0x43c10f4427821e 0xc860878320843f 0x126a03ac10f00e9 0x43c3784431821e)))) (q (q (q (w 0xaee08782ba886b 0x21d5c10f0755 0x43c3b04001821e 0x10e60878684886f) (w 0xfb203dc10f00f5 0x5ec149410f86ca 0x17e02f86648527 0x1321cec17b0739)) (q (w 0x5ec107404d82f6 0x1760d2805c841f 0x78c10a82770581 0x108c33b41a58716) (w 0x9de38b828c842b 0x1d043c98783061d 0x20143df830e87db 0xfb4231843b8e96))) (q (q (w 0x1e94314878087db 0xd321f6c0cd07da 0x19a4222c13b15a2 0xbb416789310d26) (w 0x113e1e08c648897 0xfb222ec2c307bd 0x13142278065010a 0xd0c19f83c10956)) (q (w 0x13c1e0886e810b 0x85431c89e5010a 0xcfc1a1808502aa 0x109403440858012) (w 0x9dc1a183ed833e 0x113e5f384c8884b 0x113c00788db0e41 0x2141e080090866))))) (q (q (q (q (w 0x109619f842502aa 0x12ac00788db1259 0xf040048433095a 0x24b2219c425010a) (w 0xa32227c47f17ce 0x21bc3698c11062e 0x1294007841d0626 0xd0c04283c1089e)) (q (w 0x10cc0278155084a 0x14643198a768627 0x32ac14582910582 0x112426581550c22) (w 0x3c34783f7112e 0xcfc1898425094a 0x10cc02783c1010a 0x214437892c810b))) (q (q (w 0x10941e08433009e 0x3941f884f6810b 0x1ee44c387808523 0x1fc418787488627) (w 0x1c4c42f43f18f76 0x109643087f51012 0x2a52219c9030ca9 0x25427e86d30852)) (q (w 0x1541e084930aba 0x4ea224c433009e 0x113e49880e51462 0x112427d80230d1d) (w 0x118e042843302c2 0x154435685650761 0x33bc3f383551952 0x3743dd882b0fea)))) (q (q (q (w 0x119e0e186ef01ca 0x33bc3c38bdd0fcd 0xb3c3188155025a 0x1124042843302c2) (w 0x14a4353823a88db 0x1efc48f81f306aa 0x1e5a237c921100e 0x36c23788090602)) (q (w 0x4ec008846708da 0x4e417c89310dc6 0x12341f1846305da 0x11240aa812d0076) (w 0x119e042843302c2 0x88c236c1f3072d 0x1e8c3d987b10f4a 0x11d60aa80cc88e3))) (q (q (w 0xab223fc68f0865 0x7cc237848b84be 0x20ec403880900f2 0x1b8c167867b0a22) (w 0x604297446f8272 0x19a423f845508de 0x119c0108463059e 0xec1f1844908e2)) (q (w 0x56c0b0812d010a 0x10043a5403b8866 0x20ec322806d0893 0x840728161025a) (w 0xf0401d89e1050a 0x11560428433009e 0x118e219815b08e9 0x1ee42778c6f1369))))))))) (q (q (q (q (q (q (q (q (w 0x1ecc08087070926 0x1e94490825d0272 0x8423184550f02 0x56c0b08155025a) (w 0x10cc02783c110de 0x102454a4101810a 0x1b4c25a859708ab 0x1ecc249855d09de)) (q (w 0x154096892104ba 0x13c1e080850f46 0x10cc0b0815b0f4a 0x336c18e87a088c7) (w 0x4b43c087a508c6 0xec0ad816102aa 0x113c17c44638866 0xa1409688b705da))) (q (q (w 0x13c1e0803b13c2 0x118c08080850866 0x108c4f2838c889f 0x23dc027886f089e) (w 0xec21980550782 0x1f9c4d683b6889f 0x102442e829119de 0x4b400489b5125a)) (q (w 0x4041fb836510de 0xec4f0828508c6 0x113c042804f0782 0xeda004c43302c2) (w 0x1e1c3f387fb0646 0x4b4004822d19de 0x118c080816102aa 0xf0401d89e1050a)))) (q (q (q (w 0x260428433009e 0xd9409684550521 0xa14231810107ee 0x1574369808513c2) (w 0x13c1e0800900aa 0x1672004c03b0866 0x118c00484011462 0x214219812d0202)) (q (w 0x244e48d7a8013 0xee610800903ae 0x8a027c4290951 0x6a43af4055885a) (w 0x1ee4093820a810b 0x1dd2042c7b9010a 0x5c1674101825a 0x82e161829c82ab))) (q (q (w 0xad4176858d1089 0x36616880d90dce 0xb342f6858d0551 0x1bdc28585828523) (w 0x1bb2154c02f072e 0xb6430f432385b6 0x305c14683df0652 0x1421dbc02f0d12)) (q (w 0x146447871d0b5a 0x10e17d804305f9 0xbf6485891308c1 0xea1e0c36f0c3d) (w 0x13e4473442d877e 0x337c1a382fa8867 0x4e416788ed0c62 0xdac100444f84ba))))) (q (q (q (q (w 0x115624a80ae8403 0x2f2157c0d1055d 0xb44157446390ee 0x238c05642af84ba) (w 0x6ac3c440ad937a 0x6ac3ce42d18e96 0x6ac3ae44678ebe 0x6ac3cb446f8f36)) (q (w 0xfcc0ec41ab8eb2 0x11d627c8b6a88e3 0x1e7223fc37f0d45 0x1c0c23b43cb8796) (w 0x754462418f831e 0x2d94046448f83ae 0x3fc5ff806f117e 0x2360cf845680df))) (q (q (w 0x6ae0d5892105a1 0x28240d58b690119 0xd0c010806f0116 0x28c0ce812d0682) (w 0x32da046c19f01fe 0x1bc00e8003029e 0x2345d38bff033a 0xd045b284fd0006)) (q (w 0x28240cf80ff0146 0x13b2001c0ff033e 0xc07f88fd016a 0x115c0344003833e) (w 0x1be1d08003033e 0xcc046c1270095 0x562019c00300de 0x17c38c40038006)))) (q (q (q (w 0x19dc27684c51836 0x3dc09180050186 0x63c019819f0006 0x140cf800301ee) (w 0x90c1f640038066 0xce07d8934800b 0x11ba02fc4c50951 0x100c05d846706d2)) (q (w 0x12bc25f89030f32 0xf6c045819f09da 0x1c5c23b80f300be 0x8a02fc3db00be) (w 0x75c36c80210602 0x56c0a783430192 0xcc001805f025a 0x1b64180802080bf))) (q (q (w 0x56c0a783430192 0x10a40198003025a 0x61c601406f80be 0x76c0d781ad19ce) (w 0xc36c81df03ba 0x318c23c40038066 0xce079819d00a6 0xc01984030039)) (q (w 0x10740378723033e 0xe002819f00be 0x306a019c19f1421 0x327c27680351136) (w 0x2c0c46d89ee80a7 0x13b4029801d01e6 0xce0018033033e 0x22c01082cb0931)))))) (q (q (q (q (q (w 0x67c1a18d430e2e 0x100c01880330922 0x234018c033033e 0x17e6c783c68067) (w 0x1be3c481a30f49 0x1c5c1fc802100be 0xcc28f8127019a 0x219a019c0310006)) (q (w 0x2844203408d8bd2 0x30e46d819f0147 0x3261e383470ae1 0x32c064803509d9) (w 0x6a43a581450186 0xcc00187c9033e 0xcf43db40c38062 0xd405d83910f72))) (q (q (w 0x13b420384af09b2 0x1ebc3cf87a51422 0x1a4001819f0186 0x1d62001c0310066) (w 0x28a05dccdb0352 0xc01080f911b6 0xc40cf80330e7e 0x1cfc18680688007)) (q (w 0xc400180338802 0xc631383608007 0x14a061c2750629 0x147c03440538e46) (w 0x3ce0cf81590912 0x145c0ae8ac70b09 0x17cc37984730a4a 0x1acc36686f70c56)))) (q (q (q (w 0x1664176802f0796 0x4dc223844d0346 0x10140c384030e6e 0x2d42578a1100d2) (w 0xcc0cf815909da 0x14e0cf805301e6 0x2d655581a90df9 0xe001834100a5)) (q (w 0x19ca029c1df091d 0x2d6408140f7847e 0x194c1ba40fb85f2 0x32c47840ff86be) (w 0x48e09f82f88207 0x53e00980150475 0x1a6c15682530841 0x248c1d3415b83e6))) (q (q (w 0x6764708846831f 0x6820d5c31b08d5 0x221c47686bd0522 0x776211890e83b7) (w 0x164412e84111005 0x76c0ce41df8b26 0xd7462f419d8d7a 0x2124385875283b7)) (q (w 0xc3c3a7423f8f5a 0x9d61bf8a7e8487 0x9360e581c90499 0x18da148c0630f0d) (w 0xb340824007800e 0x4163f78791108e 0xb4634480cb08c5 0x24607280910fd5))))) (q (q (q (q (w 0x13d4028834b0db5 0x1b72028cb5509de 0x1d2a180c4f506aa 0x5143ba435d85be) (w 0x136c6cd8a4486bf 0x61420884d701ba 0x32c039807918aa 0xfac32f86cd1312)) (q (w 0xd860a282ed0386 0x6121bac30f0891 0x1c4c41743a1823e 0xe9e3ff882d0fd6) (w 0x19ba1edc11910cd 0x1c5c08b43f987e6 0x47c57144218526 0x4940c1815488c7))) (q (q (w 0x1efc3ff84678eea 0x49c089446f900a 0x1a4c1a687710927 0xd7c0bd82cf0cbe) (w 0x136435f435f88de 0xc7c1498849092b 0x200c1a68775062e 0xbc37b82cf0d26)) (q (w 0x1d2a1afc35f1046 0x100421d449b861e 0x11aa251c35f093f 0x1ed42538223039a) (w 0x31541b082d50636 0x2624065834f069a 0x70c1f586930cd2 0xa7c1f18509059e)))) (q (q (q (w 0x146c3cd41cd828a 0xd34036831d0eba 0xb3c32f83db0d26 0x7361af84a3039a) (w 0x146c3b983230ea5 0xc744248791061a 0xb3c349834d063e 0x128c0e68323908e)) (q (w 0xc340cc41cd86be 0xd8640686290f36 0x7341b081ef0fcd 0x2f34148436186be) (w 0x192418e811f030a 0xd7c1b082cf051a 0x24244244361839a 0x2b8c08283110382))) (q (q (w 0x180c3a9811f030a 0x200c42387ef059a 0xd7c1f181cd06c2 0x70607280c8820b) (w 0xd2c1a9836d0215 0xf941d684f30db6 0x16bc1b387d506b2 0x203c32486c10d9a)) (q (w 0x1dac28f82cf05da 0x1efc3ff880d0e96 0x12f2085c411100a 0x1b7427987d5014a) (w 0x7361b783550da2 0x18641d6858f01c6 0x1424035875d07ca 0x366c36082cf0c92))))))) (q (q (q (q (q (q (w 0xf3c0bd81c31312 0x104417686cd03ee 0x51400185b109ae 0x18fc687881a8623) (w 0x11f407f435582f6 0x1cd40a98393002a 0xb3c32483af015e 0xbb436681f7079e)) (q (w 0x73207fc4d70822 0x37412488cb008e 0xd5407f818101c6 0x1ed46cd83cf0622) (w 0x19a4366898903ee 0xb3c17681c309ae 0x42c0a284110346 0xc2d881a9034e))) (q (q (w 0x1dca085c509020a 0x4dc0a9c7c91a1e 0x69c0bd810b026f 0x11c1d9410b820a) (w 0x38c06e88cb0492 0x7dc1e780ff0302 0xbb426b86690d9a 0x16c42088509059e)) (q (w 0x39428841cd8006 0x734200875c83ef 0x70c4c487b51b36 0xc2d8841107c6) (w 0x6a40858449028a 0x343c3b5410b820a 0x42c09b41cd8e96 0x4160bd8105034e)))) (q (q (q (w 0x42e1f580e50741 0x1e6c28d88c30eb9 0x4de18f831d10ce 0x1a2433f899705fd) (w 0x51442f8137069a 0x129c3eb8470826f 0x14142c142ff8cd6 0x37417f83118a06)) (q (w 0xc6c37b811f030a 0xbc1f582d505b2 0x4dc1ef828d0896 0x41401384a3028a) (w 0x200a09bc35f053e 0x4de1af81370646 0x1fe217fc105004d 0x37410f43238216))) (q (q (w 0x1fd43c383eb063a 0xb643f887bb00c6 0x87e0a282cd05aa 0x42c031863d0f0d) (w 0xc8c08f8185043e 0x4dc1af82ff0946 0xb3423184128217 0x42c40188470fde)) (q (w 0x332085c35f026e 0x6a4082817b039a 0x1d7209bc10b034e 0x1de20e6c81b1a1e) (w 0x5ec06680bb1a1e 0x147c417421f834e 0x1e84357806b063e 0x514013821f0972))))) (q (q (q (q (w 0x5ec00185b1026e 0x3340a9810b020a 0x42c0d3810502f6 0x334186873e826f) (w 0x42c082840102f6 0x4644174105826e 0x44c225410b80fe 0x54e1a9865c826f)) (q (w 0x21443ef830f0eb9 0x1f7c03a87f8843f 0x1fc225407590a2 0x19344ce88ee85ff) (w 0x941bc82bd1882 0xd3215ec4f90426 0x1c5c23c813105a2 0x1314261837d0f36))) (q (q (w 0xb46406810513ca 0xb4455d80570f35 0x20346ca8b790dea 0x203a168c82d020a) (w 0x1314261871706d2 0x4042554323895e 0x45a080c7ff0646 0x4c404580cb05b6)) (q (w 0xf2c38b8b1b08f2 0x279426284c306fa 0x26ac4514117820a 0x198c55d827686ab) (w 0x129420e8b7906aa 0xb4408081171842 0x7446124117820a 0x36545bc8d5503ae)))) (q (q (q (w 0x45e0828117078a 0x87c09281871ab9 0x33d210fc185105a 0x5ec092830f06ba) (w 0x1ffc19187bf100a 0x87e0828117043e 0x1fc17686b3042d 0x2bc403f835685a3)) (q (w 0xd3418f831905ee 0x1a2449887070282 0xbc17681390eea 0x14243ef882d101a) (w 0x15c1e543558a86 0x20c567882e80af 0x1314261871700ae 0x284a1abc105095e))) (q (q (w 0x4a43b8882f037e 0xbb4498828d0232 0xd5c255812d0eea 0x45c0c283550202) (w 0xe941684101820a 0x146c41741018202 0xa3408c874f0ee2 0x40441287c5061e)) (q (w 0x1d44064101843e 0x2ff45204075905a 0x12a44f688a3078a 0xf7a08bc6b70956) (w 0x16f210fc1010bb6 0xdf41e584790262 0x4144f284c50986 0xb4631487868263)))))) (q (q (q (q (q (w 0x22c536851f0e81 0xb4405682af063a 0x6fc157808a86ab 0x1dc4056408b80c6) (w 0x4b404583550fd6 0x198a045c11709da 0x11e41c484770856 0x2aec16685710196)) (q (w 0x8bc082805700c6 0x41410f81310116 0x6202bc10100ea 0x103200cc51f04d2) (w 0x95415a816904be 0x1d2c00c832f05f2 0x176c072832302d6 0x12343df87ff0fce))) (q (q (w 0x22e03182d08033 0x6404580e5010d 0x40403a8057030a 0x146c5a54019820a) (w 0xe2c45a840719a6 0x13e452a854f073e 0x7c43d4057857a 0x7e27c84bf099a)) (q (w 0x309401481e11775 0xeec0ff81f5166a 0x23ec15e8ba70cc6 0x7c599802989f2) (w 0x41415e88fb00ae 0x6600c84f902f6 0x21b421187ed0865 0xe7c2a7407589f2)))) (q (q (q (w 0x21e27c8a5506c6 0x660bd80190689 0x22b400789c90349 0x240c01d81ff17b2) (w 0x7dc2ed40ad877e 0x194056817700c6 0xe1c09683f7114a 0xec255816307fa)) (q (w 0x2408f81851206 0x5ec0828019077e 0x4060cf84888033 0x640bd811787da) (w 0x7a41274131820a 0xbbc48684071482 0xc450817b00d6 0x1daa0b1c1050032))) (q (q (w 0xf620b4c4c505be 0x164c052816b84b2 0x1c1c01787150b5e 0x86412440a58272) (w 0x294277855b00fe 0x19a45a386050ac2 0xbc16786890e4a 0x1d9418f85af06d2)) (q (w 0x69c2d8881b0efe 0x29600c800302f6 0x1aba0bbc4c505bd 0x58c0b48177014a) (w 0x5ec1f681a70262 0x1d2a052c1050032 0x100409680e50a22 0xefc05684ab0042))))) (q (q (q (q (w 0x6a400185b1014a 0x640bd83ed098a 0x15c01440a5820a 0xd946178d028053) (w 0x2d409c80af11da 0x16c4048802109f2 0xa421984090006 0xfb426281511576)) (q (w 0x294082817b0032 0x2aec01480750806 0x5ec00c83ed098a 0x22b2014c0a5020a) (w 0x2940148057842a 0x4140bd83ed098a 0x72412340198032 0x1f7c233882c8053))) (q (q (w 0x124c107409190a2 0xbb4498817b018e 0x100c4128242814b 0x102420e82b71b36) (w 0x1c1c23c847706ca 0x29605280cb0272 0x49408982df0edd 0x4a2098c17b018e)) (q (w 0x44c0c1807f05be 0x6142428131088a 0x1a240bd84c3014a 0x19a41768931005e) (w 0x4142378091059e 0x2940858444814b 0x1a24498866908de 0x29601782ed059e)))) (q (q (q (w 0x20e20a8c4c3126d 0x4a20b1c4bf0982 0x44c0c1807f0a3e 0x24c424281310896) (w 0x5ec176809108de 0x5440c281050986 0x112a048c105014a 0x246048846f0216)) (q (w 0x68c052c7230795 0x244082819f1426 0x40608080cc8263 0x6a420181131a75) (w 0x33426285b30202 0x5ec08280910262 0x195c14640918032 0x41401786f70986))) (q (q (w 0x464083875e8203 0x100416786690876 0x40600c80910202 0x161c3ac85630ebd) (w 0x67c50981a90802 0x64080802f0dee 0x9da048c091020a 0xb34046410180c6)) (q (w 0x218a082c3df011b 0xf3c60f4107861a 0x4426b845f01ba 0xc7424a879a8263) (w 0x1bdc146880d062e 0x1041a94151805e 0xbe409d85510022 0x10fc13082f705ea)))))))) (q (q (q (q (q (q (w 0xc6c31381d90e22 0x1c1c17689310632 0x54443341698272 0x1b9428f849a82a3) (w 0x5de1ef87bf100a 0x69616d88c90eed 0x69446486610f29 0xbc37b831d07be)) (q (w 0x5dc0488151051a 0x5441f3885a82ef 0x10b20a8c1770122 0x4644064177898a) (w 0x263c0f48b86834b 0x11dc1b2840912a6 0xd2c0c280f91636 0xb642b6856f03b2))) (q (q (w 0x305c16185db0dca 0x1b8c38385eb057e 0x4e429386890e2a 0x1efc403833b005e) (w 0x69408c85af100a 0x184a0dfc1510122 0x130c14683170baa 0x1ea0fac02f0dee)) (q (w 0x1d5a0fbc2010306 0x23f20ffc7770a3e 0x245445b42018196 0x85628f892a841f) (w 0x171210fc4010ebd 0x6940a842438986 0x93e1f1846e834b 0x3e448a8403047d)))) (q (q (q (w 0x51414e82db0ee6 0x17f40bd824f063e 0x3e437283de849f 0x5ec12786eb11fa) (w 0x6943ba824f8232 0xbe212cc1bf02a2 0x46412787ff0402 0x6fc0d2815104b2)) (q (w 0x9660f787ce849f 0x98612781a50eea 0xbe41308201074d 0x93c017868904b2) (w 0x6940df81510bfa 0x12cc29380508403 0x1bdc402880706d6 0xbb4360802f0e2a))) (q (q (w 0xbfc0c281390dc6 0x24410081bf0a86 0x2c82028c151034a 0x1efc40283df07e6) (w 0x9661b783b6849f 0x61412780c701c6 0x1a2460b82ed1262 0x50c01787bf100a)) (q (w 0xca41464143827e 0x50e401814304c3 0x50c0a28401047d 0x6940bd80510dd6) (w 0x1460a885fd0402 0x1a2460b8261049d 0xbb4498813b005e 0x4640c282f901ba))))) (q (q (q (q (w 0x54410081a500a2 0x50e2b18bf080a3 0x69613283f90275 0x203440381431011) (w 0x24408c802f0dee 0xcba028c05102a2 0x23c407c86e5098a 0x261c0a540f9809e)) (q (w 0x1ec022809901c6 0xbc344848d03ee 0x1141ba87fe808b 0x17f409680f9030a) (w 0x20140df805102a2 0x11604888070f7e 0x37403dc07304b1 0x32c00888f1030a))) (q (q (w 0x24c402282f90276 0x1440df815105da 0x11640687bf100a 0x3e628385050c09) (w 0x1160a881190089 0x6c43ff810f10d1 0x213c27d80cb074a 0x144048802311e2)) (q (w 0x8e0968045037e 0xca404f81490ba1 0x4e414e82b511da 0x544011818501ca) (w 0x20343df8805037e 0x176c3f38091100e 0x40c17c8023808a 0x612028c051037e)))) (q (q (q (w 0x1f9c0118051045a 0x8e0a88119008a 0xf9429b80e30311 0x1acc498873b06d6) (w 0x11617686cd0d82 0x14642c8537108d 0x14dc401831f0871 0x144240847d1122)) (q (w 0x1bac1eb84891ada 0x67c0bd817d0526 0xbc39281a30b62 0x1c1c3da82ed0d82) (w 0x422028c0030272 0xf9439d84410302 0x211c41684d70a6e 0x24c42d887df10b2))) (q (q (w 0x1ed417686cd0d82 0x38e00181390e0e 0x1e54081cd0f1a3d 0x43e0bd81a30ef6) (w 0x10c20a1c0910046 0x3304240814988fa 0x147c42485af0676 0x50c02287c90ee6)) (q (w 0x1bdc0d385b1052e 0x1ed4371802f0e2a 0x38c00181390e0e 0x244011817b00a2) (w 0xafc5a3816a808b 0x20bc4c784b10a4e 0x147c20884d71396 0x1ffc41188270f8a)))))) (q (q (q (q (q (w 0x38c02286af00d6 0x1c5434485b100a2 0x5ec09c8707005e 0x11604880230006) (w 0x5ec31f830d1035 0x144464810e80a3 0x24401786f7008a 0x17fc5f840458046)) (q (w 0xb541a44051911e 0x244081877a81c7 0x8c0bd8045019a 0x43e0d481cc8207) (w 0x8c0bd8045019a 0x52e0c08114808b 0x4a60358d0f0251 0x11608183e70089))) (q (q (w 0xcf41cd844100a1 0x1c5437b853116aa 0x212028c527005e 0x8c022817b022e) (w 0x8c08783ec810b 0x16c2081c04502f6 0xcea087c003022a 0x1bdc69c85310292)) (q (w 0x1b8c14b802f0e2a 0x45e00185b10272 0x45c18f80f900a1 0x1c9424685b1052e) (w 0xc09c86e3005e 0x24402280230346 0x50c08180850b5e 0x120423e83a280a3)))) (q (q (q (w 0x330419d82bf05aa 0x1ffc3e28b470a4e 0x16c42d7814300a2 0xc01787150d12) (w 0x14608180850046 0x4b425484230805 0x43c0354085898a 0x2160bd817f010a)) (q (w 0xdac0a584c509c9 0x1b0435980030b62 0x50c042812905da 0xbb4359893100a2) (w 0x8c0bd83ed0006 0x5ec1f68107008a 0xd8a011c0450046 0x93400b40458b9a))) (q (q (w 0xb241a740518cd2 0x50409e83d2810b 0x40e22883de8123 0x30da087c32510b5) (w 0x11cc06581e90812 0x14e41be8b6d0a42 0x17dc0b88baa822f 0x1adc20e84530aea)) (q (w 0xd8c57485cd0a6a 0x29545878129925a 0x1f5c1c187e2827b 0x21a0a0c1cb039e) (w 0x24b45ae414380ea 0x5261b2837d0cda 0x17da0a5c1fd1975 0x31041f741518b86))))) (q (q (q (q (w 0x16b42d3416b801e 0x36606c876a82e3 0xc020bec17f15a1 0x9fc0d24181839e) (w 0x1e8417c89310136 0xdca0c4c2ed094e 0x39407080db08fe 0x97c12b833881c3)) (q (w 0x23b412a82ad00f2 0x9f413341a58272 0xe5c1b883388363 0x2464295825f04ae) (w 0x20140f9891f055a 0x23b440487e7100e 0xaaa0dfc1390dc6 0x7cc03c82ad0362))) (q (q (w 0x60c1d441b1807a 0x2f40d880c6839b 0x1d2a063c6490cf6 0x6c640387ff0b96) (w 0x206040837f0c69 0x16e073805b1a2d 0x73e68b841b1649 0x2fc445d823501ed)) (q (w 0x7de21582ea81ef 0x604073815b015d 0xdac34d80770236 0xb3c33d854303e6) (w 0x165a03bc1390dc6 0x2dc35c415b89e6 0x33442a840b79182 0x4e438385970812)))) (q (q (q (w 0x8b608983a88403 0x20343ff852717dd 0x884058424d900e 0x254c0da83710302) (w 0x46c09c86e30a4e 0x2c6167867b03e6 0x2c441685cb0eb9 0x203429380f68163)) (q (w 0xb3c33488050f7e 0x3de0f9802f0dee 0x20320c0c1131199 0x3660c28d7f01b2) (w 0xd2c14482a311c1 0xd640b984f30db6 0x203440185af0faa 0x6d617686c1101e))) (q (q (w 0x33a127c0030b61 0x6543ca40cf8822 0x14e402285f6832b 0x1e65c8006808b) (w 0x266212cc11f0509 0xa7c310426189ea 0xc7c24c42658046 0xa7c37e80f30f72)) (w 0x99601187a504ca 0x6b60d781ad03fd 0x97406c85e10499 0x133c1390dc6))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,143617366974359995321851920390),(1,1761313),(2,14698135585),(3,69823362217048873356296358),(4,14698537099),(5,98967590600843),(6,9335047882586253582369),(7,14161666199),(11,15975330746489054158862),(12,1117021915707818015),(13,136903090692231),(14,85772108693537),(15,5111781309412621788988503651139698),(16,12214255649),(17,16644522015),(18,1058472920454586482),(19,129208120197234),(20,20267221027),(21,1135036313882026191),(22,837755302798901281),(23,413),(24,247613398103517349159771635746),(25,13892829217),(26,995415378846400626),(27,986406528108871734),(28,9187518990734413070488),(29,8670960626971927199878),(33,1414163272303001611),(34,9335174025712856826040),(36,9150404794859103969295),(37,86871888822305),(38,74961555096721893122908191),(39,990912328974418034),(40,1950113616380551182),(41,9298275986130812846194),(42,8338914727844826472562),(43,1058466873409658994),(44,9335043406478376927403),(45,4125794409231288888138392282597397246993645578),(46,2332702436106670055173256084897809),(47,65892287042749350055206967),(48,139102919057561),(49,12215099446),(52,86871888756769),(53,927828394321231905),(55,837756402578964513),(58,71032915284526946693070962),(59,71028598223926865468809271),(61,2535600812170365878114905330147334),(62,1396182408629731369),(64,193128923104871765245213884422),(65,9298276019114752237646),(66,175925551767584),(67,626468692793686946597150769266),(68,111829918476946136319320103),(69,100059517992992),(70,1135043461243150391),(72,255045873415228714428810911771),(74,8671005660219421343883),(81,113263120744592),(82,9298276026264463499292),(83,8671010166567827783815),(85,33798608172834084806772845579677294219875745857570),(86,614089292400833139998123810931),(87,47834259308566),(88,337598327469076804139093421992141428056119),(90,9150404802563201769505),(91,76473745587089785239273586),(92,121509457936414),(93,70730683554865774146175009),(94,1288047087694594070),(95,1139547055636545569),(96,9335174026812032729202),(97,465521978768795551508016021619),(98,12765561280206010277919),(99,1072090532207288853195393327126),(100,4243016879569996300310),(102,86871888511009),(103,75259875432023017860251670),(106,7933045807684426907800),(107,86871082917903),(108,74961296860323657812492343),(112,193140409412957761349448032266),(113,175929981108277),(116,563013182521401386),(117,136354878177310),(118,118207768846450),(119,10994750418568285085706),(120,344078),(121,16979836961),(122,1139547610359070834),(123,614074478742495783603556270135),(124,208915598712892),(125,7932514332890752081946),(126,118211795673235),(127,2454456319082185917624026996621334),(128,1135009372893003808),(129,139104931954720),(130,1135043461243133984),(131,113810057961505),(132,247615514129584102420701659150),(133,9298086787110593093647),(134,30239187271703),(135,9298194897142962077738),(136,9335174017465445892210),(137,113260302041103),(138,1504258906229694478),(139,75264155635157148459876407),(140,8389091360),(141,11437373171306787553299),(142,981896882577531018),(143,15503909071),(144,4612167953620597465117),(145,409845160357314579),(146,43432857034774),(147,1286289),(148,626472924181629550938157547706),(149,8523328107242841112599),(152,3858185466848698294028083097479201133080797199),(154,139104932823154),(155,7600770206278256689183),(156,420),(157,1288047087694594062),(158,626472924181683600182006702266),(160,16913350691),(161,5132031531365883466520559225323634),(163,1121522765885251784),(164,6774951275103083049049932136308767),(165,1040430481513177223),(166,86871955931169),(167,517972787932028935),(168,136903493353586),(169,1346594981489491974),(170,450378656582459406),(171,544992185599778830),(172,10604445729),(173,111838699127129623132520498),(174,1053928081825472543),(177,1040453024656056434),(178,12617969311018801094687),(179,963870386419859479),(180,1382809556954843590091062144868479267229663263),(181,8338860649461973041266),(182,129207314784410),(183,139103926083698),(184,134697892593714),(185,522480784801194034),(187,1058466322848129158),(188,1058466323184050376),(190,11142108172535646642203),(192,91282533384974787184558110),(194,14362820694),(195,14698094737),(196,282282669899700407778874220570),(197,69520835506141546326319119),(198,1540278906820018198),(199,3189142691458380711835854386085780607027331094),(201,1441288232415461408),(202,69518990575004807355654203),(203,1035927979517337616),(204,136351656902688),(205,1117019163639210016),(206,1042420474522404676952757035030),(208,1540279456911474710),(210,19109822904840388575423500195379535894),(213,50180425894266592825299672786744459298),(214,1139537156407304221),(216,69520835524148247247929399),(218,343045836346201145614348419279212912263223),(223,579425458483194323610227916822),(224,34759827313132031034253338),(225,416),(227,80273610948643),(230,463901000269520919),(231,503637012845616319352831089184252593659910),(232,91819019944070),(233,94018043199622),(234,98416089710726),(235,124804368777350),(236,14905419600110310195234),(237,289708195437664667596891717671),(238,1121520566727778418),(239,916141522391061676920597569591),(243,194621209362531),(246,11806618852287255412760),(247,8120623136),(250,1139531110368993312),(251,120410952900755),(252,6125540270295956658545212006924322),(253,71946777681972486200700469567958466566),(255,1139537156407230480),(256,66194370739048437453832234),(257,1035914782559182865),(258,767579045237236939775961128998),(261,12415631392),(263,968387729405649010),(265,1058472920454709362),(266,1139547057381580857),(267,183623744045070),(271,138552357650448),(275,10994736881380184383498),(276,1139539913509134509),(277,183623744012302),(278,927828394321436727),(279,1117005969499996192),(284,1139539913509404845),(285,517972787932479526),(286,183623744045126),(287,9298140900133566546010),(288,16913375373),(289,1139539913039601778),(294,886440030015578501526657122359),(295,704545),(296,100060859990047),(298,17594266599438),(300,127007486034006),(301,1024107),(304,108211921663782136048042039),(305,9298194907592080949304),(306,136351925387319),(307,42041865973796772560377277302591381555),(309,102816485367922),(310,171154380106678286),(311,100617327632498),(312,102816350888050),(313,1117019165250994208),(314,252563344724350982228952563718),(315,138550948626464),(316,252219173399347214),(322,14362787926),(323,138554170261582),(326,491552),(328,12214255644),(330,122414291183437625738649622),(331,1612415116274950179),(332,2150183024433192946639856491315210),(333,8671010155020405497970),(340,59380540923946),(344,16711614624),(345,1121525515402666098),(346,30790016974870),(348,391843406298734606),(349,309521583812335532926516396066),(355,1121522765885300838),(359,432),(363,2751725593),(367,14765203601),(368,11585690271164783878194),(370,1139547610493132953),(371,8671010166567828144242),(374,428),(375,424),(376,32438948806682),(380,17594266632214),(382,9335174024062515200114),(385,71947690556316422744263195372386787346),(387,8671010164365583343730),(388,9187537018878160076914),(389,9335070435223637811314),(390,13892821145),(391,450378656582459409),(392,3014757),(393,11807051201152098238494),(400,136122750940485778154724214206602305159174),(402,68723436568618),(408,1139535512979595432),(410,166031557738513),(411,63779392733266),(412,32342455257716895141478406),(414,37783396425433544525307938),(424,1787947744971800582),(425,1823976541990764550),(428,68727262109773),(429,1049465171444646094),(436,563016481593065532),(439,1751918947952836614),(442,62568773804244330600464415),(443,32989308665882),(444,1017933926738837618),(450,1139498677259403297),(453,16644907176),(454,1053963273782313099),(455,58827899101234),(459,344102),(460,9187577556224219463794),(462,819738698756382743),(468,6912663566),(469,1393953121746632990587091135090559083788517382),(472,12175256455500821782538),(474,463918595677020174),(476,76170812840636257952587798),(478,463901000336613398),(480,247603725516224686323537100806),(483,517946946456313882),(484,37783396465973088802471970),(485,1135043456009134108),(486,14942272545964605792262),(489,31133529438102815655477258),(492,62476251402708054862894843430483329058),(494,6125535306748698934758688518455302),(495,458784),(496,139098825359393),(498,856757880895007686586643243027),(499,991335),(500,16979845277),(504,819734300642770975),(505,1823976542863245327),(506,247605841542286926641138581510),(513,1736849),(517,1139547610627408053),(519,1135036313881780394),(523,157232243326993),(524,12323785255326086455310),(525,14942272559708702466054),(527,118211795902578),(528,623987673119892043589476409366),(529,120410819158130),(530,792357796619918102712984354848),(531,130869909587840966938738702),(532,120410953375858),(535,120410684416114),(538,15975330746489054158865),(539,7708226869975226601152781841039394),(542,1121523862779265176),(543,921139219441970303187357696050),(548,113811936198672),(549,32437740757006),(551,4243016879570600337430),(554,3357699275819103510550),(555,13423083677),(557,409868250168680467),(558,1515552),(560,1049465171444301974),(563,450403395728310303),(564,166030081343529),(566,6912663594),(567,927843781712281631),(570,8671014676762847412338),(573,968389382498762887),(579,10662668463157113323554),(580,16979853469),(581,11437499269896189689875),(583,76171477031510404481728626),(584,16979845265),(587,321),(588,491576),(590,108),(591,932347381339652127),(592,121510397894811),(613,9335038907277064642675),(617,50033080918045),(621,12765664862997775466522),(622,139104932823221),(623,481935743771099215),(625,4694475664285441633123424192337446827991564322),(628,1116971876116332560),(629,13423059089),(633,194620672491619),(634,194621209395299),(635,10551929453568162258970),(636,129208120270962),(637,15705358563),(638,15436898419),(639,15705333875),(647,69520835506133848738103310),(655,16979796113),(662,1288047087694594065),(664,991305),(665,4685796232327918672635962653196402),(674,30239120154649),(677,104),(680,58830449360938),(681,1058472916629209118),(687,1058470170803470504),(692,1058466322848489614),(699,1139528917520367730),(701,10670751777),(704,68727262240828),(716,927827290380050463),(717,5801393134317497642352485331558432),(721,134155586650226),(722,134154512908402),(723,63779392602162),(725,311),(731,30238650343438),(732,139104060121269),(733,126458267320526),(735,224307486441571),(736,139104933027954),(737,136905641074802),(740,1445673074652561430),(747,9335169523759611019379),(749,1116994974383554617),(752,139102113751193),(755,9187577554025263587538),(760,9187582057624823603383),(769,3758350353),(778,8670956116774760177821),(783,14315123789751604543522),(784,1116992773749473310),(787,15089887040847405711394),(791,3959660561),(792,3547451),(793,1058470171944542394),(804,3547423),(805,517946396431958042),(807,14794739135668052885538),(808,3187043),(812,3186987),(813,900806797161537566),(817,1135036308512653446),(818,995415378779332754),(820,3547439),(822,1504245711217672223),(824,3318087),(826,13577938674009791856670),(827,1736911),(828,9187460449436949430387),(829,3547447),(833,1139531115805499549),(837,139103053217825),(841,3547457),(842,14430126215),(844,113813212414094),(845,13208332681419566997559),(848,80273610948709),(853,1035908187906162790),(857,3514703),(860,1139547610090717298),(861,3383639),(864,3514711),(867,139103926132850),(869,136904634441842),(870,3514715),(871,819742001720664094),(874,886440030015614541323556929566),(875,1058466323049701515),(880,1117021357562339383),(881,3449191),(884,139104597278893),(887,3416427),(894,1116992773749678110),(895,1053922586415644778),(898,9298275992726473170974),(899,3449203),(900,931007081019862663705517293598),(902,990463861641951598581708652594),(907,138550948626493),(911,1139539913106628796),(913,14698152093),(915,8486322015906839584791),(916,927841589400092687),(917,1058466873409265803),(921,14698143901),(922,517963990832963606),(926,11807033228536776048672),(927,86871620321313),(930,563016481593188412),(936,1139547610560651485),(941,1135033560404377661),(952,927827290380279867),(954,43432857034778),(957,1035907085977788447),(958,11807051216545395441694),(962,98968060395688),(965,15502794766),(967,139104932913266),(986,1666451723256750181),(992,837749804301860922),(996,981871589849776161),(997,139104932528242),(998,981863889644036127),(1000,139104932905167),(1008,960732748074450556284108587042),(1010,1612345298024603689),(1029,68726657867831),(1044,8634112156672665083962),(1045,8634112154473641828406),(1048,1360145918250672183),(1051,13872514559911175979064),(1053,17044175241230),(1055,842271545871089778),(1067,233),(1079,113813011112078),(1081,166029074620433),(1083,3383583),(1085,76171477279255118197964914),(1086,1058473471284658290),(1088,124259646742642),(1089,10551947470165694996502),(1093,124259109585010),(1094,1121520566459342962),(1098,1040451375120064627),(1100,138555176853619),(1102,986399381619105906),(1103,981902930159935603),(1107,3481959),(1108,12765561280205473407007),(1112,1017933926738862194),(1115,14228775057),(1117,166033168457770),(1118,1135044010866090099),(1119,14765252761),(1120,1139547610090455154),(1121,3948013091777675517969),(1124,24697053287),(1125,166033436925966),(1127,120410952753266),(1128,1099002568590942322),(1129,13892837533),(1130,175930249535544),(1131,1139547610761625714),(1132,1139534962686836850),(1134,76473708729631534216478835),(1135,1121511768487010418),(1140,3481935),(1142,3449143),(1144,120410952876146),(1145,1139534963089514610),(1149,1017933924591100018),(1152,16980238496),(1153,14832853199),(1154,16980353224),(1157,139104932921458),(1158,3481903),(1161,139104932405362),(1162,118211795402866),(1163,32989040082969),(1165,3383607),(1166,13208413755560050876454),(1167,886435798775119776134854410298),(1168,517972784979566618),(1172,29058449422),(1173,136351656902713),(1174,139103053766856),(1176,3514655),(1181,32987899232270),(1183,3416411),(1189,1035930179346415677),(1191,1135035759427665981),(1197,8633787858466026315806),(1201,3481969),(1203,1139539913106604205),(1209,1035947773277192231),(1219,175930249314333),(1220,3416435),(1221,32988167667726),(1223,13651153631026661179442),(1228,1612345298024710199),(1230,129207784136843),(1249,66195662330929307807113371),(1255,14698537120),(1256,1616860993823768632),(1257,819754099772031030),(1263,24697086059),(1277,139104932503705),(1280,16710967353),(1288,1679520),(1289,16980336800),(1292,1135026966354985116),(1293,1139539912234213546),(1294,1053929182612791326),(1295,9335110971468507898056),(1296,1035911480870232088),(1299,1139539913039519931),(1303,16712106153),(1304,819734300642762767),(1312,15503794342),(1317,14295875741),(1322,1139539913509396685),(1323,1139539913509298381),(1333,136905573720217),(1341,104576695564619044209549341),(1342,136904701657257),(1348,12618090908207934595091),(1354,1058466323251216591),(1357,175925551693849),(1360,15089999657227509891106),(1361,10551929453568162258958),(1364,29922832695026112912244742),(1365,1116992772810154000),(1369,7248248864),(1385,136904768422005),(1387,1135036313881903306),(1393,8043744286519219970071),(1394,9335174026261874442440),(1417,127008022667399),(1425,1378133375638200343),(1434,127008761258150),(1443,1441220608355950633),(1446,1310813),(1453,1666466566462398514),(1461,1044962122311057576),(1463,16712106041),(1464,136905574121529),(1467,1121523315976560841),(1473,175930249535520),(1481,129758144053347),(1485,120410080870554),(1490,12027736552154121953286),(1491,1058470170803519626),(1492,139104932905173),(1501,1062978719843827884),(1520,1058466322848104590),(1525,139104932528309),(1530,3014889),(1535,118211392749703),(1539,4125806661722910743014263376384913609589063714),(1546,8043600130098720235574),(1549,14832697501),(1550,139102986346675),(1554,1117019716348870822),(1557,1135043460975263849),(1560,24697970796),(1562,3014893),(1566,1135036313881641130),(1577,1040455772025569414),(1578,127008023109782),(1580,6789122481387425939603),(1581,118207903088787),(1582,16711753912),(1590,1058470171944542378),(1594,1035941176207327271),(1595,11031603344631304355874),(1598,11437499272096421175334),(1600,1117021365884239977),(1603,139104932765865),(1613,10551947470165694996497),(1625,4612208486017445126173),(1628,124806650757288),(1629,98967590600871),(1638,355805263430934550),(1639,139104932765880),(1645,1040418382992457758),(1647,11437499272096421175318),(1654,963870386016215063),(1659,8486186851288941322263),(1661,1117005969499996217),(1662,1117019163639873575),(1665,11437373169657520111647),(1667,1139540462795194525),(1671,10537345169),(1675,111829881506892948957519927),(1677,11807051242930184871992),(1679,1035914785915191329),(1685,13208386729564038815799),(1686,11143175551487534530598),(1687,114861530230044502950117433),(1690,136905573703833),(1692,113648177664765879021682744),(1697,10738704529),(1699,708177872841491411418101317646),(1703,14765236377),(1709,24696561709),(1718,9298140900131283918875),(1720,1135035761441079339),(1723,1058470170803527819),(1726,1117005966950203407),(1735,981871590654828571),(1741,203417369329699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x240412684910161 0x99c09c86e3053e 0x67c2a181f3054e 0x19ec0f7824f0006) (w 0x2c613282cd059e 0x2c40d683e90f29 0x34e2058c1ef04ca 0x216a0d6c80f0b5e)) (q (w 0x337c0f98459131e 0x98c0d68c7d04ba 0xb3c33d802f0e2a 0x91a0d6c1390e0e) (w 0x19a407b849905ea 0xb3c33d81f3054e 0x2c42a182cd035a 0x216a07bc1ef049e))) (q (q (w 0xb3407b880711aa 0x2c6058802f0d12 0x3de13985e10325 0xa7c07b83e9017d) (w 0xbc34480230f6e 0x97427a40bf8162 0x39c00a82ad1332 0x1f8408d865106de)) (q (w 0xd241258221049e 0xc7c67e82470232 0x19ec37180bf10ce 0xb3c09c86890cd2) (w 0x20342a1829f005e 0x2c442c88510fbe 0x17dc5ad835a8163 0x1e41ee40bf8bf2)))) (q (q (q (w 0x72c07383dc81ef 0x7cc45d82ad0236 0x93614f8344835b 0x98e44f8ba906c5) (w 0xea445d803f0531 0x301a132c7bf100e 0x97418d81ad0fa6 0x2141ef828304ca)) (q (w 0x19a40178689051a 0x4e438382cf0cf6 0x98c14287b5035b 0xa7c27e863314ae) (w 0x1c1c2fe85df0a86 0x164a133c0b10272 0x54a134c5070a02 0x72c11982270136))) (q (q (w 0xa9c155803f0022 0x7cc1d488bb18fa 0xc640f58c0682a7 0x1f4c12e831b18fa) (w 0x9fe1a48153100e 0x15620a9c1530691 0xdac11e83a5186a 0x240412788070ffe)) (q (w 0xb14132423d833e 0x20141ef828d010a 0xb3c334802f0d12 0xb0c05f828484cb) (w 0x177c14f83df035a 0x97409c870704d2 0x17f42a1826704ca 0x1bdc11e40bf8162))))) (q (q (q (q (w 0x13f417686b3005e 0x441b7423d817e 0x7cc1d4811b055a 0x72c10d8c070c3e) (w 0xb24162804305f6 0x9a4127827f068e 0x2fc11e826784ba 0x1a242fe85df0a86)) (q (w 0x18c433d8669005e 0x2c409c8707059e 0x3d41cf890a817f 0x2b4a05fc0b1017e) (w 0x102428985a70a4a 0x32c23c847706ca 0x1b8c167867b055a 0x1e419040f58272))) (q (q (w 0x1ee43f18d4700e6 0xd3408c80850636 0xb3c324802f0d12 0xa2608c87b8847b) (w 0x7cc07ac0f50509 0x464161885b035a 0x9a42ef829f07be 0xa4e12e81390e0e)) (q (w 0x19a4017868904cd 0x1c1c16786310cf6 0x37c18142998272 0x56a14ec24f0196) (w 0x187c1b786dd082a 0x350c3a5415b8c4e 0x67c3d2806f0352 0x1ee46b681c080df)))) (q (q (q (w 0x41c02f41c1849e 0xa8e03781c1063e 0x1df42d6839f16e1 0x5140b984ed0172) (w 0xbc3448d43047e 0x70418f83c700be 0x1bc12e800500bf 0x93c0cf80b1017e)) (q (w 0x99405f82928173 0xdba0e0c5430162 0xab408d80e70086 0x2e40e0423f8fc2) (w 0x16d429480308173 0x181c2c4856f0ada 0x1dac45f84af0c12 0xb2c1a382c9058a))) (q (q (w 0x2014403880f02a6 0x1c9437b86890f7e 0xb3c33d8669005e 0x22fc16389728063) (w 0x7c40ec87770836 0xb2c16482c503e6 0x4b414e82b5055a 0xc941e381cb0436)) (q (w 0x9741348299063e 0x1c1c0e080b90062 0xa7c16781390cf6 0x2fc05885df0a86) (w 0x2fc39982768063 0x234c13b40b9849a 0x1dfc01a88be8383 0x20bc03b8a9b050a)))))) (q (q (q (q (q (w 0xbc344829f10b6 0x99405c81c10232 0xc405f8543049a 0x216c03b882e806b) (w 0x194400a82608173 0x72c11087e10102 0x46c24c88bb0752 0x19ec334824f03e6)) (q (w 0x5ec09c86e3059e 0x56127854300ee 0x1122040c1070199 0x22fa083c789035e) (w 0x100433b801d028e 0x20446989cf1432 0xd40cf8031017e 0x1d540c7401d8162))) (q (q (w 0x3940a280c51152 0x3174161877d0c06 0x131460d87c90722 0x1ac14b84ed095e) (w 0x67c066806f1a86 0x19240178689049e 0x1b8c17686cd059e 0x170c20140818272)) (q (w 0x6c434d84ef0732 0x1b8c12788070ffe 0xa7c01a801d0272 0x1e32062c0310162) (w 0x93c03b8015035e 0x5416384ec802b 0x115a03bc19f0e66 0x67c46a82c318ba)))) (q (q (q (w 0x31405c802f0d12 0xc401a824f003a 0x210208dc0b1017e 0x1dc08d8015032a) (w 0x31405c831f01f2 0xbc392801d0102 0xd41278031017e 0x1c5c48b40158162)) (q (w 0x760dc81b70efe 0x22fa018c9030075 0x192a006c51f001a 0x7641228353007a) (w 0xc6463e807d084e 0x19ec07380df0636 0xb3c15a824f0932 0x1e7c3d783df04ba))) (q (q (w 0xa7c3db86cf0f4a 0x1de0f7880c806b 0xb24162831b09c5 0xf7c08c828d0272) (w 0x9740f787df10a2 0x54284854300ee 0x361f4800c80fb 0x4b43258245084d)) (q (w 0x31f413481c90606 0x19ec38380cb01be 0x93c1678139056a 0x1c8c0da408184ba) (w 0x36424c800d0e2e 0x6401a85090a86 0x93c001819f002a 0x3640282cd00fa))))) (q (q (q (q (w 0x32058c69311a9 0x6401a82cd0102 0x165a006c07d002a 0x7c42798353082a) (w 0x76430f82ad0ca2 0x10c096821b053a 0x18c4383837705f6 0xd1c16482c50cf6)) (q (w 0x97404082cf0272 0x3440687df10a2 0x150c01a807d049e 0x3600a80190a12) (w 0xd607381f10559 0x1ee203ec21b02b5 0x20616780810162 0x9410983070a65))) (q (q (w 0xb9c0a140b989f2 0x642a980b9004e 0x2fe006829f002a 0xe040fe838b10f9) (w 0x14c1dd8363166a 0x10bc00f872b174e 0x2e4013807510f6 0x13e400c8553017e)) (q (w 0x36006829f002a 0x5400681170251 0x1ba422385e68033 0x7e44a83630b9a) (w 0x17e205ccc8706c5 0x13bc00c4045808a 0x6600a800d027a 0x2e205fc5b917d5)))) (q (q (q (w 0x1c1c0ef40b9912a 0xefc00340c58272 0x29f426e8cbb0abe 0x1e261813d0472) (w 0x32ec2af811d0a45 0x1d442f9400b8016 0x29f400585cf09ba 0x2c2b98bba8017)) (q (w 0x1d445b54007800e 0x1e00381e10472 0x8442e68a4106c5 0x2e29d85f9145e) (w 0x5b438f89c30499 0xa7c0038cb90016 0x3400a84c309ba 0x7a42d582048017))) (q (q (w 0xa1452080610586 0x6429c843d0bf2 0x259c2e683bb06c6 0x130c00581e10dd2) (w 0x2e14f8015001a 0x137448289fb0071 0x16b406240199972 0x2e451782850073)) (q (w 0x2c14f800709de 0x17e2030c015001a 0x1c7c18b853b0416 0x1c00c806109aa) (w 0x2e614f8015001a 0x2c27780c50509 0x13542b9860d0b5a 0x34003801900c2))))))) (q (q (q (q (q (q (w 0x2e200cc29f002a 0x1ba200cc0190006 0x7c14284ef0072 0x34003800b0032) (w 0x17ca030c29f002a 0x18448285390072 0x1c277801f050a 0x2c14f8015001a)) (q (w 0xf544b340078032 0x1e00c800709aa 0x4e438382690479 0x2aa005c25d000e) (w 0xf7c1468085058a 0x97413487e30033 0x10c0e5807c803f 0xd1c16282c905f6))) (q (q (w 0x1c1c01a82690102 0xb3c09c867b0c62 0x22201cc25d049e 0x19642c38d2d0c02) (w 0x187c37b86690e0e 0xb2401782cf0272 0x203c1ef828d058a 0x1c2a187bf100a)) (q (w 0x13b40c883448087 0x1861df89030956 0xc342d68cb30f11 0xb0c165876b0bee) (w 0x4fc13a407d801a 0x21dc35d80bd031a 0xd3c00980670d12 0x1742a284830b6e)))) (q (q (q (w 0x13ac186874b0ed6 0x1424072807d0842 0x203c3df83fd07c6 0x1844018411000e) (w 0xa7c00a811f050a 0x1c5c46987a480bb 0x176003828d00ba 0x17414f80610015)) (q (w 0x41a005c0070382 0xe202ec06f11a6 0x2c02e82a302f6 0x18400385090a86) (w 0x10a005c29f002a 0xa341948aa10b7e 0x203c0178689010a 0x14242a187bf100a))) (q (q (w 0x7a021c007002a 0x4e434487070232 0x14242a18043005e 0x3400380150bbe) (w 0x9740cf805e803f 0x93c006806f000a 0x28a002c007003e 0x10e0cf8d431132)) (q (w 0xb445f8bf51179 0xe401786f70086 0x14242a1800502f6 0x2c0068007002a) (w 0x14e41594005803e 0x29f418483bb06c6 0x3427c802700ea 0x16002829f002a))))) (q (q (q (q (w 0x1ee2003c0230e09 0x67c480400b9706 0x6a46a18758801b 0x560cf87b302ba) (w 0xce4327825f0e19 0x91c119814f003f 0x14ac1a682c50496 0x20241ef81f30a4e)) (q (w 0x20144038829123e 0xbc344829f0f7e 0x1c1c37182cf0cd2 0x3d2016c0050272) (w 0x9fc0d681f30586 0xbc344829f10aa 0x1c1c12e82690cf6 0xb3c3348139005a))) (q (q (w 0x7bc42f85df000a 0x341c4b94039800a 0x7640f885610836 0x252c04282470b0e) (w 0xc5c18c831b1062 0x88c490838f0052 0xb412e82690072 0xbc37b8689053e)) (q (w 0x4e438382cf0cd2 0xa0419b402d8bfa 0x91c23283390b2e 0x266429580e701be) (w 0x247c40481bf03e6 0xa7c40288071052 0x1c1c37182cf0cd2 0x54a01cc0050272)))) (q (q (q (w 0x1a2442a8267059a 0x18c433d8669005e 0x1409c8707059e 0xb412780390bfa) (w 0x4b414e87268087 0x2484418844f0052 0x97413480430446 0xa7c016824f0072)) (q (w 0x4e438382cf0cd2 0xe64ef880e805b 0x10e01786f71012 0x186016805f800a) (w 0x1a2414f82930849 0x1840168005005e 0x88c418810e80cf 0x8fc127406f84ba))) (q (q (w 0x19c058831f03e6 0x1bc3eb886110aa 0xb4030825d04d2 0x19a433d86310e0e) (w 0xb600282cf0272 0x186265892d15c9 0x11c06f854900b5 0x1b3432580c909b6)) (q (w 0x10446cd8d1705da 0x11e09c8707049e 0x2842014c1cb0051 0x176c16180450372) (w 0xe40178689069e 0xa7c4048a9b0ed6 0xbc37b8689005a 0x6201cc24d000a)))))) (q (q (q (q (q (w 0x974134802f0d12 0x19a401481390e0e 0x5c43074019859e 0xf42b0836f0142) (w 0x232c30f858703e2 0x1bdc3448085048e 0x4e43838269005e 0x88c16786690052)) (q (w 0xc6c18c83171242 0x1cf402dc25d071e 0x19e0178689053e 0x19c2ef805b0031) (w 0x1401685090bfa 0x46443040198072 0x1dfc26288be80b7 0x7640f8841b1092))) (q (q (w 0xc6c0428a9b048e 0xe3c17083250632 0xa402d82231242 0xe412e82690032) (w 0x19a40178689049a 0x4e438382cf0c62 0x2d3426f4019800a 0x3440187ff0822)) (q (w 0x93c0cf88091426 0xf0201cc0050032 0xc6418d80df03d6 0xf601e844f048e) (w 0x1c1c42181cf008d 0x232a023c24f0272 0x88c490838f007a 0x67c3348a13008e)))) (q (q (q (w 0xd409c870704d2 0x14167867b04ba 0x14240148039049e 0x641678669005a) (w 0xd60028043005b 0x346c16182b10119 0x67c002802f0d12 0xe601a802d0032)) (q (w 0x4b40be829d0f71 0x24841c7880b089e 0xb400c80390446 0x9a416786690052) (w 0x4e4383803504ba 0x2dc145840a8033 0x64002829f1182 0xb43c784fa805b))) (q (q (w 0x640818076805b 0xe606d83dc806b 0x203a01ac03500bd 0x151c10b403d84b6) (w 0x10e19a858700e2 0x1743ff84030e96 0xbb437b86690d66 0x64363802f059e)) (q (w 0xf401a80051012 0x13a201ac0051012 0x178428f822f066a 0x64c1678669053e) (w 0xbc344873d0446 0x9340028035053e 0xb201ec005020a 0x11e002803d0032))))) (q (q (q (q (w 0x234c02ecc5d0145 0x743bf82c31a1e 0x46454d83df0e2e 0x1a241268035051a) (w 0x76023803d005e 0x1e5a01ec1510805 0x100a023c759035e 0xc340c0405f8d8e)) (q (w 0x11a033c0cd0e7e 0x10c3b8404787d2 0xd2418e84890e82 0x5bc4658d7d059a) (w 0x8c02f8067008e 0x1acc00c819f006a 0xbc37b868905da 0x1400e82cf0cd2))) (q (q (w 0xb60028019005a 0xdbc15a809905e1 0x79c2a8804107ea 0x7ac313861f0dba) (w 0x20c446582470026 0xc6418d88531ae2 0x641a488d51a36 0xa40178689006a)) (q (w 0x1401682cf0cd2 0x14016808d0027 0xb0c0cf82b0800b 0x16002801d0026) (w 0xbf2009c21d1175 0x1784495400f801e 0x1e8c08c83df0ff6 0x8c00287e70042)))) (q (q (q (w 0x7601180ea8033 0x15ea00cc0190686 0x178c2a5402d800a 0xbd436e84f30b26) (w 0x19a438381f90c4e 0x4e418c831b05b2 0xd614683df059e 0x1e7c3d785430aa6)) (q (w 0x6428487b70f4a 0x6aa020c023000a 0xa341ef86690632 0x1e7c2848047859e) (w 0x1ecc111805f8f5e 0x1e9400280190082 0x12c41ec40418046 0x38c5a3860506d2))) (q (q (w 0x343dc8007063e 0x1c5439280ad0f5a 0x1e943db802f0d12 0x93c00287a30f3e) (w 0x8c00c85530082 0xc7c2f18580800f 0x343dc86750efa 0x1bdc34487a50f6e)) (q (w 0x10400387b3005e 0x22c3f340078046 0x661a1800d800a 0x14003857b000e) (w 0x11dc07e8678800f 0x32c0988185116e 0xf7c17c875f0586 0x1f8c6b6884900da)))))))) (q (q (q (q (q (q (q (w 0x46449f89311a8e 0xd141f181c305da 0x13f43198543000e 0x198c0de8c588083) (w 0x83c0c280950b36 0x1d7c06587170586 0x220c1a6834f00ca 0x1a246a388491936)) (q (w 0xbb401781191262 0x1c1a2801b0512 0x15a41ff808e80cf 0x241df803b125a) (w 0x86450d80448077 0x19a43da8029008e 0x70c16782c31312 0xec284800507be))) (q (q (w 0x1c1a2801b023e 0x1c63e8800680df 0x1efc40283750f49 0xa24038804100eb) (w 0x9da020c07100ea 0x1c1a2801b02ee 0x19c03a407780e2 0x106020807100ee)) (q (w 0x19e020806f00e9 0xd1400d83bf0061 0x24fc0984031800e 0x21240aa82f90386) (w 0x4643f188531ada 0xf8c03380750512 0xc408f81850a86 0x10401880270082)))) (q (q (q (w 0x1c3c21f40318066 0x1e403983f30002 0xc6418d80908003 0xa341118189072e) (w 0x1f0435581c70d42 0x1400488fb0dfe 0x10627d80070036 0x19e6b6818900b5)) (q (w 0x20244ef8103101d 0x1be003802f0dee 0x168a03bc6650269 0x5a203ec1d703aa) (w 0x19a411184f108d2 0x333c33b4081859e 0x22600383df0586 0x16c42d88530101))) (q (q (w 0x46414683df0282 0x1d401880070bbe 0x35c4023405b8112 0x1d40148b830622) (w 0xb3c34486f70cd2 0x22402d8509005e 0xd1202dc031000a 0x106018805b0082)) (q (w 0xa424f811900cd 0x5bc00282cf0cd2 0x106020803100b6 0x10bc2d285c30ced) (w 0x19e003834504de 0x7440b585f10581 0x19c0eb807d03aa 0x1c1a2801b0012))))) (q (q (q (q (w 0x16c018806e800f 0x2184461821e8037 0x46400d40679092 0x1c018816f00ce) (w 0x1e00d805b0082 0x1402f80710511 0x1e9401887b30446 0x142003c033000e)) (q (w 0xd0c003401b80ca 0xc400281008063 0x1d2431787e68063 0x6dc0dd83430f0e) (w 0xc400380051202 0x1e00280070af6 0xc61ef8a010a95 0x196a020c6cb0805))) (q (q (w 0x7d4144405b880a 0x8c3db87b10f4a 0xd8c22e8c5c80bf 0x19e0038a551496) (w 0x1be003846f0f49 0x112c00580670301 0x13f4093811300de 0xbc34482ef121a)) (q (w 0x1e02005c00700be 0xc443b8831d08ce 0xa40378067851a 0xbbc4b1890d0016) (w 0x1f2c144400b800e 0x44c1ef844b0586 0x19c0378007024e 0x258c486802900de)))) (q (q (q (w 0x2c003805f05de 0x1bc00381368017 0x1dd43b8828c80bf 0x1bc02f81271b1e) (w 0x8aa005c00b000e 0x44c2c4824b0a1a 0xa3418e8781024e 0x1bc00587b10f52)) (q (w 0xbbc4b1890d11d2 0x2e0068343000e 0x1c5c1618ccf0805 0x17e093828d07be) (w 0x11c111803519b5 0x1e943d7879f0a12 0x6401180050f6e 0x17c08940198016))) (q (q (w 0x243400382090496 0x55201ac3df05de 0x301c66d88d70216 0xbd42c38561006a) (w 0xc5c18c831b0446 0xa3408c8311008e 0x1424002806f0052 0x24344b185df0016)) (q (w 0x6409c870705de 0x2e0068343000e 0x360cf851f0709 0x12dc0d9856f090d) (w 0x38c21b82db1a5e 0x1df418f833d168e 0x1bdc392800d0f72 0x1edc01785310d12)))))) (q (q (q (q (q (w 0x1ebc3cf87a50016 0x1e2a006c0930046 0x1ea4006801d0226 0x841a180070046) (w 0x100a006c0050016 0x12c53582df089a 0xb8c02e40199a86 0x340cf80070e7e)) (q (w 0x64002800b0042 0x2c010800d033e 0x16005802d000a 0x1e05980a902e9) (w 0x12005c0770d71 0x3a4433400d85e6 0x1b8441b401990b2 0x1fd442f88611902))) (q (q (w 0x1ee200ec02f0e2a 0x9ac002402381d2 0xd61968004805b 0x12023c83f0009) (w 0x57c002405d82c2 0x19e18a800480bf 0x89a037c3330009 0xcfc0024071801a)) (q (w 0x1de1a0800480eb 0x1203ec3050009 0x289c002408184e2 0x22e44e80048113) (w 0x2c8a046c30b0009 0x1b5c002408f801a 0x24e0068d2c8123 0x1204ac8df0009)))) (q (q (q (w 0x35dc002409991e6 0x2a630a80048147 0x12055c3310009 0x3407740ad8452) (w 0x2ce34180048163 0x1205bc00d03f5 0x3406340058186 0x600680008173)) (q (w 0x1bc05984cf00b1 0x2744158596801b 0x123a02cc0db0136 0x10a402a88b10d2a) (w 0x1774440838c80ab 0x22c4468842900aa 0x1fcc07487fa80ab 0x1ec401187b280df))) (q (q (w 0x1e1c4c387fa8047 0x4cc148409b80c6 0x95409d8aa315c6 0x2ce1768931050a) (w 0x1e1c3fd8a7b0fd5 0x2f63f780630fea 0x26a037c06f0fe9 0x13427640c3892e)) (q (w 0x136066819f024e 0x31606588f102cd 0x24c409d801105f1 0x4843c340c785da) (w 0x1fd43fd87eb0fde 0x30ac69540c98f46 0x3663fd885b10c2 0x1bdc5f083110035))))) (q (q (q (q (w 0xbc167862104e6 0x24340cd82468037 0x30d42eb40e385de 0x1f603e802f0dee) (w 0x91c12488bb0315 0x9cc486802101cf 0x3ae27e802b05de 0x1ec4393817f01fd)) (q (w 0x92445d8cfd12e6 0x93c177890d048e 0x262400187b50042 0x86407580e30386) (w 0x640f7806e81d7 0x343c3ad40ef803a 0x3a43a287571a3e 0x6401180d910e6))) (q (q (w 0xbbc453890d003a 0x1f410c80eb01de 0x9540e6813a8033 0xa0c12280f68047) (w 0x81c13483df02aa 0x2b41298785012e 0xa3418b8067000a 0x262448680e30396)) (q (w 0x13f40e182ef0c42 0x8342c2407d8032 0x8c42b081d901c7 0xd4c46e85d701d3) (w 0x1403c8073012e 0xc5c141831102aa 0x1bdc14683df0052 0x1884177890d005e)))) (q (q (q (w 0x2d203ec01900fa 0x7fc0a9892b0a3e 0x2d601081a9034e 0x1ec43db86cf02a5) (w 0x1a2448688ed016a 0x8401782ef0272 0x1f6079807c816b 0xc442ad80e91879)) (q (w 0x158c071833881d3 0x3a400e80ef01b2 0x1403c809707e6 0xc5c1418311002e) (w 0x229c14683df0052 0xb3c31086f7121a 0x6427e802f05de 0x103c03340e380fa))) (q (q (w 0x14003806681d3 0xf2c2ad840f0482 0x1e0cf84fd0346 0x362075c6fd0e11) (w 0x3ac003801d13be 0x1bdc38a88a701c6 0x6403e802f05de 0x6645d81fe800f)) (q (w 0x76002809707b9 0x6403ec219048a 0xc5c3448a9b010a 0xc3c14683df0506) (w 0xa4167801700f2 0x1bdc18882ef121a 0x2a240004019805e 0x1bdc2c282a90a1a))))))) (q (q (q (q (q (q (w 0xbbc4868247005e 0xf4c06e829481b3 0x91c06c823703b2 0xf7c14182ef121a) (w 0xb3c00b8073051a 0x1f401786f70622 0x1fbc4e98285040e 0x295c5f080ad04c6)) (q (w 0x1e400c87f30fd6 0x13f4128801700ca 0xb3c2fe80070bbe 0x262417686c11262) (w 0xbbc48680290386 0xa341ef8283062e 0x36601786f70622 0x8cc049cc770125))) (q (q (w 0x7cc45d808501c7 0x150c06c87b10f46 0xbbc48680290d12 0xc4414683df0506) (w 0x76206cc02f0dee 0x27c10040eb9ab6 0x1417c87ef0432 0x404b80590246)) (q (w 0x5c00c882b0fea 0xb3c2fe80070bbe 0x243401481c31312 0xf7c141831705de) (w 0xbc37b8311051a 0x53c00e400181b2 0x22ec1d480850432 0x1ec43d187b303e6)))) (q (q (q (w 0xa0c18880d90002 0xa341ef8029062e 0xbbc34486f7121a 0x31dc0584001805e) (w 0xf340ec4007846a 0xac17c83291082 0x22ec073810d10b6 0x1a24042828d072e)) (q (w 0x55403c83df058a 0xa401786f70622 0x1f400cc2ef121a 0xc5c162815500f2) (w 0xf7c01480850622 0x1bdc34484fd051a 0x26c177890d005e 0x1c200ec02f0d12))) (q (q (w 0x187c01f807d8cb2 0x91c1258329064e 0x1ee40f9828d010a 0x1e7c3d787b10f46) (w 0xbbc344890d003a 0x216a00ec543005e 0x12058c85513be 0x22ec1ee8219012e)) (q (w 0xb1403c80b103e6 0x2141888017062e 0xb3c14683df0052 0x243401786f70d12) (w 0x277c3fa401785de 0xbc37b80170ff6 0x1ecc4ef87b8802f 0xbc37b801701b3))))) (q (q (q (q (w 0xb141534017803a 0x400b401d84ae 0x5e10c80e88003 0x7cc0cb81270f29) (w 0x91c129801681cf 0x68c0d480e7055a 0x8412784fd01ca 0x4e447682ef121a)) (q (w 0xfc0038586802f 0x74123824b0592 0x1ebc3d881f302a6 0x842a180170f3e) (w 0x243401786f70d12 0x5e09c88ed05de 0x97c03c83390029 0x91c156824b0592))) (q (q (w 0xc440738d03003a 0x93c07281a30352 0x243401786f70042 0x5609c88ed05de) (w 0x1bdc079801701b2 0x8a000c001005e 0x3ea011c2ed1262 0x211c25781d9079a)) (q (w 0x30741198311010a 0x6c033828d03de 0x9ec1cb81cb0432 0xd401786f70d12) (w 0x8c03c81f30002 0xa442883dc8037 0xab404f828d007f 0x39427b81ef010a)))) (q (q (q (w 0x7cc03c801b050a 0x24c4000827b0046 0x2434017868905da 0x6e09c88ed05de) (w 0x6c011c1ef10b1 0xaac06584608037 0x78c5f582c30be6 0x2dbc68140e78b9e)) (q (w 0x23b40f980e7050a 0xb92073c5cf0272 0x2a6c2c287770a4a 0x6c05f856101ce) (w 0xbc37b86890002 0x39e0f28c3c8037 0x39c10c84fd0031 0x6e00084fd0036))) (q (q (w 0x91a03ec07d0c3d 0xa341a782c901c6 0x1ebc3d881f301c7 0x413d801b0f3e) (w 0xbbc486802f0d12 0x30c42fd401b8a86 0x1fe405f85cf0ac2 0xf4a05fc2c31192)) (q (w 0x8641d2824708b6 0x1fec0738ad70652 0x2f841fd87ef017e 0x19403987291462) (w 0x1e8c1468155069e 0x6c3dd87f10fe6 0x1a24000827b09fa 0xbbc486802f0dee)))))) (q (q (q (q (q (w 0x119c07081a48037 0x140c11281cb0a56 0xbbc4538d2b072a 0x1f2073c1f30476) (w 0xc4411980e700e6 0xa416482470752 0x1bdc344828d069e 0x7cc177890d005e)) (q (w 0x2162073c27b00fb 0xb3418b80b10816 0x1a24073828d069e 0x165a073c02f0dee) (w 0xce412f82ad013a 0x14ac12383a9029e 0x1ecc4ad81f31a56 0x9ec07387af0f62))) (q (q (w 0x23b417788a7121a 0x1fea04ec1390e0e 0xf9c3fc840b13be 0x1fcc3fa828d062e) (w 0xbc37b801b013a 0x36c245401b8002 0x5e00b801a813b 0x1ec43bd851f1a3d)) (q (w 0x1a2c69a80b481cf 0x150c033828f183a 0x6c00b8001006a 0x3a410c846c81d3) (w 0x6c00b80e70042 0x5c00a801a802f 0x5c01786f701b2 0x1edc04e8352802b)))) (q (q (q (w 0x140c29581d906e2 0x8ec112891d0052 0x2d41238d2b0026 0xd4073840b03e6) (w 0x243445388ed002a 0x8400b82ef0272 0x413d801b049e 0x21419380068003)) (q (w 0x216c146849d0032 0x1a242a187d31096 0x316c3314007805e 0xbe4065899d17fe) (w 0xbb449884f7050a 0x2141ee4013825a 0x20943e2801d069a 0x1cc00381f30026))) (q (q (w 0xbe4063813b01b6 0x409684fd0eea 0xbc34482ed1262 0x4e447682ef121a) (w 0x2141948092800f 0x1ee40f9801d069a 0x1c3cf87af0f62 0x243401786890a86)) (q (w 0x26c09c88ed05de 0xf72003c02f0d12 0xd3404282c5054a 0x1f4c4258013869e) (w 0x31b45ff81d2802b 0x267452b826300be 0x21401f401789fa 0x5c146801d03de))))) (q (q (q (q (w 0x1a24063801503e6 0x23b4177890d005e 0xa1406d80cb0272 0x4b400382f901ca) (w 0x8cc03840158002 0xfcc32e8247069a 0x1cc00a8c750f8a 0x1a2448680db0276)) (q (w 0xbc17782f91262 0x4096877505da 0x7407140158a86 0x1a2448688ed0033) (w 0x150c01782ef0272 0x1ec40f987af0f3e 0x19f416e4015802a 0xa1406e80d306a6))) (q (q (w 0x1fe44e98017040e 0xa3414188c9017e 0x4ec056807307be 0x1fac49886f70196) (w 0xbb401782f9018e 0x1eec09684fd0eea 0x400387f30f46 0x14a40704007802a)) (q (w 0x1d5a00acd2b0476 0x14b43ba88270802 0x5e09682ed1262 0x5c0f9801d00f9) (w 0x36409c88ed0002 0x5e003802f0dee 0x6200ac1f30029 0x7cc0148015109a)))) (q (q (q (w 0x4ec068807303fe 0x4b417c852d0eea 0x1924334802f0d12 0x4e437182cf0cf6) (w 0xf7c106801e802b 0x34ac383814f03de 0xe5c10e81390dc6 0xb3c33d81f3003a)) (q (w 0x7cc16786690496 0x1e7c3d787b312b6 0x5c2fe80150f62 0x10fa00ac0070002) (w 0xa34047828307ce 0x1c1c0178689069e 0x19bc3f9882b0272 0xbe402c83f30e1e))) (q (q (w 0x4b409d81390e0e 0x1c16786490002 0x17f400a87a30f76 0x1f9414183dc802f) (w 0x1bc1a7828d048a 0xb3c334802f0d12 0x1eec41581390dc6 0x16400b87f30fe2)) (q (w 0x1e8c17c80c70276 0x4e43248707002a 0x4003812d059e 0x31544128012800f) (w 0x13dc06580db050a 0x1a2403f807905f2 0x19a40148649005e 0xc441ee4013859e))))))))) (q (q (q (q (q (q (q (w 0x1bdc344828d010a 0x561678669005e 0x27415682ab04fa 0x19a4014867b00f2) (w 0xd9422a4017859e 0xe941e883f70762 0x70c37785510a9a 0x95c16282b48033)) (q (w 0xd4435480191552 0x1fc03c807300ca 0x660f582450306 0x169c221839303b5) (w 0x28454482b50342 0x159c2b28019013e 0x1bdc00b8311093a 0xa417686c1005e))) (q (q (w 0xa140c182cf0cd2 0x5e0038013023e 0x208c002800d0f19 0xfcc14a8097025e) (w 0xb1418b840b01d6 0x8bc1a7828d010a 0x1bdc344807f104a 0x19a40148649005e)) (q (w 0x160c1812d059e 0xb1442183cd01d5 0xa340428b7700c2 0x5c426873d069e) (w 0xa40098005023e 0x1a2403c84ff000e 0xb3c334802f0dee 0x360f7882c800b)))) (q (q (q (w 0x24a4167401780fe 0x64152834e8033 0x6612a802f0d12 0x6200dc10d0495) (w 0x147c3a14005800a 0x1a2454d80430ec6 0xb3c334802f0dee 0x143d982ed0d66)) (q (w 0x7e15080ce803b 0x184125801b0f5a 0x1eac310834f16ee 0x1c00e87a9023e) (w 0x19a4017868909fe 0x1d8a00dc005059e 0xbc3448a9b0a3e 0x1400d801d8226))) (q (q (w 0xa9406f8014807f 0x1a641b2818d0022 0xb143d680450822 0xd3c5bb80610586) (w 0xfc08f87ab0c42 0x1a24360801b00ca 0x143cf802f05da 0x19b2002c4ff000e)) (q (w 0x11e41b28149182a 0x4428f8cec8023 0xc3c3a482550196 0x4aa008c7f10f76) (w 0x4b400887eb0a3e 0x24c435987490276 0x1c1768255061e 0x1fd43f887bb0f46))))) (q (q (q (q (w 0x1eec0aa4011800a 0x8541ef40158fe2 0x17dc2e688b68037 0xf7c161801b007f) (w 0x1e8c00887291462 0xa846034005800a 0x19a4383823301c6 0x3c416482c50d12)) (q (w 0xbc167828d0272 0x17f428481ef07be 0x143d7879f0a86 0x7600e8011800e) (w 0x7a01dc0a70075 0x47c07187ab021a 0x188416286890cd2 0x1eb41ef802f059e))) (q (q (w 0x44032801d0076 0x142a1879f0f5e 0x7600c8011800e 0x7200fc2b90509) (w 0x208a00bc011002e 0x3ac14a80450112 0x60c16182c9058a 0xf7c14686f70c92)) (q (w 0x209401782cf0026 0x5c00e807f0f8a 0x160088007000a 0x10545448ba502c9) (w 0xc44075867107e6 0x1b0433486f70052 0xb3c01782c9058a 0x1e41ef828d05da)))) (q (q (q (w 0x47c142801f002f 0xf8c00880070a12 0x1ca400a4005800a 0xfa008c0050f46) (w 0x5541ef8a310586 0x1fc43dd87a30022 0x5543d14011800a 0x5600287f10f76)) (q (w 0x4400a801b1461 0x164a002c0050f46 0x92c15082191726 0xa342b0860101e2) (w 0xb3c334849d07be 0x1ee4008c1390e0e 0x169a00ac0050032 0x38c1f982a10142))) (q (q (w 0xb24162860103b2 0xa3434986690ade 0xb3c009849d07be 0x20bc03f87c5104a) (w 0x150c00a800500fe 0x49c1894013800e 0x1416786930226 0xa1a009c0150026)) (q (w 0x4c002801900fe 0x6650e849c802b 0x5400287b90026 0x95407282588027) (w 0xa141f18016802b 0x4c2848015023e 0x1944374015800e 0x1a4c18980110152)))))) (q (q (q (q (q (w 0x5400287b9059e 0x5ca008c013077e 0xc9c30080e30542 0x1a4c24e834d07be) (w 0x443d682cf0cd2 0x1e7c009811f0f56 0x1c00287b90f5e 0x1ee400c8543002a)) (q (w 0x2aca003c005002a 0x1406140118656 0xd42054005800e 0x4e03c807a800f) (w 0x1d6200ac0dd0245 0xa344ef894f024e 0x28a00bc02f0dee 0x1d400240198786))) (q (q (w 0x6e09387cc800b 0x3cc27688571179 0x42200ec005033e 0x1cd41f2807f08fa) (w 0x2124433882f0fc6 0xbb436686c11262 0x2940798004803f 0x140d1801d033e)) (q (w 0xdb41d58216806b 0x10441f280af0726 0x1acc498807f0036 0xa417686cd0d82) (w 0x1bdc18882cf0cd2 0x39409c819d005e 0xf2415d401b849e 0x17ac23e825703d6)))) (q (q (q (w 0x20b415a8d0306b2 0x6c67d80831046 0xc44079801f0796 0x1bdc38a819d0052) (w 0xbc09c86690cf6 0x740d18035059e 0x14127802101ca 0x49c2cc401b8a12)) (q (w 0x39441d811300fe 0x4b4002824f0042 0xcc03a801b0002 0x16c0344001800a) (w 0x10642c4401b8096 0x1acc00d81270226 0x1bdc167866905da 0x43d48005005e))) (q (q (w 0x8200ec0050066 0x6c0938075045a 0x400e87b1000a 0x1dfa000c0050066) (w 0x161a782cb03da 0x2aaa000c0770001 0x1cf411783df0086 0x19a434982ed0d66)) (q (w 0x6e01786f7059e 0x2542aa84a100cd 0x2ac174860f005a 0x17043e58913026a) (w 0x90c043401d8182 0x427c8027011a 0x1dbc16587ea803f 0xc2429c8178805b))))) (q (q (q (q (w 0xd60ee8a7d08ea 0x42a98125045d 0x1d8c16587a28077 0x10e05c82ce807f) (w 0x18c3c384d30fdd 0x4092839d018a 0xf7c01f83df005a 0xb40a680cc805b)) (q (w 0x322016c0750002 0xf7a01bc03700c6 0x1e8c3b1803f8596 0xb603b802c808b) (w 0x12e0008163009d 0x19dc20f80d50aed 0x13e000802d00ea 0x13c00080750039))) (q (q (w 0x2cd40a58c52803b 0x222c0568a1f06f6 0x403a84f911b2 0x1e141c3829a809f) (w 0x26400c80ad008e 0x6600084f9009e 0x7603a801d0331 0xba2027c11f0059)) (q (w 0x1c03a87cb1226 0x1d40cc801d0002 0xc44028400787c2 0x7601782cf0dee) (w 0x1de2015c4f90055 0x14601f877f04b6 0x1fec3c385630021 0x1d402880630fea)))) (q (q (q (w 0xb4003802b0023 0x16600080270002 0x105c02880170ff5 0x1641678649008a) (w 0x1c03a804f02ce 0x13e214847a802f 0x2e6c002812d0b91 0x2882002c3bf0152)) (q (w 0x15a4032826d0b6e 0x712002c02d000a 0x144e7840100c6 0x22c331804f02ce) (w 0x403a83bf0012 0x160168017000e 0x1d8c3d183bd0f61 0x198c0278167000a))) (q (q (w 0x1c03a83bf0116 0x5c01680090002 0x1dda002c0070022 0x26000803f0086) (w 0xb4c19483d307b9 0x48c334807900e6 0x95416b83df051a 0x1fcc3f787fb059e)) (q (w 0x243dd87f10ed2 0x36c16483dc8013 0xa4061828319ee 0x1bdc33480790622) (w 0xb3c1ef828d003a 0x11403a8009005e 0x1400b800700ea 0x10a002c07702b2))))))) (q (q (q (q (q (q (w 0x1d401a40078002 0x11a004c00109f2 0x10a41bc80250122 0x1d22008c00109f2) (w 0x39401d4017886a 0x33f4666882c804b 0x246c63a82aa805b 0xd3c13c868900fe)) (q (w 0x9a016c02d059a 0xee2004c0010012 0x140c382c71a9e 0x104089801c806b) (w 0x1b2c01dc6770002 0x7a01fc0090002 0x39401640198032 0x130c0008056803f))) (q (q (w 0x1fcc0ab87ea805b 0xb4089801f0ff2 0x147c12182850032 0x6601f80050002) (w 0x30f2012c03f0049 0x7a410c8c2503c2 0x1e1c195893b1316 0x943fd80630e52)) (q (w 0x13e400882850056 0x4600c803f0002 0x14a012c4231529 0x233c21481f70122) (w 0x452015c0050002 0x61c3a484350d6a 0x1fc43f987290fd6 0x7e002801f0f76)))) (q (q (q (w 0xa1400f80250ced 0x400c80110056 0x9c1394011807e 0x6601f80010022) (w 0x7e00080ed0009 0x96274806d0039 0x6601f80190802 0x1d2421a87011191)) (q (w 0x1fc43dd80050a3e 0x1d22015c7f30ff2 0xac061402d8802 0xfc00880270032) (w 0xb1407140118002 0xbbc1ef8689121a 0x154c3d881f3005e 0x443cf87af0f46))) (q (q (w 0x4603a85430002 0x35c28783b50405 0xcc0048d4300d6 0x1d4010824f033e) (w 0x260008011019a 0x440008075009a 0x274418686d48033 0x1bf43db81f30a4e)) (q (w 0x642a987b10f72 0x1d401084890012 0x440cf8003019a 0x442001c0050002) (w 0x1ae4040800b001e 0x1a004c0011182 0xa405881f30072 0x1bdc48680790622))))) (q (q (q (q (w 0xbbc00e82c9058a 0x2e1ef828d005e 0x8a006c1250019 0x43c7400f800e) (w 0x10a433b85ba8023 0x7600081348033 0x147c001811f0035 0x952011c011000a)) (q (w 0xa14013c0e50092 0x44002851f0046 0x8e002851f07e2 0x2600e84c30011) (w 0x5e3dd87f1002d 0x761678285004e 0x241678025002d 0x147c001802309f6))) (q (q (w 0x13ec0044017800a 0xc00b86210022 0x422e803c8013 0x12c02e81d68023) (w 0x402a8b13003e 0x61c0024017800a 0xc00b801f803a 0xda00bc0310012)) (q (w 0x240018001001a 0xc420189150196 0x6a011c001023e 0x47c01180030062) (w 0x394200800c8037 0x36018801b050a 0x24fc00684010179 0x5c00480030386)))) (q (q (q (w 0x36018801b003a 0x5e00081dd0031 0xfc407280070069 0x13ec0048017050a) (w 0x1e0088003001a 0x13ec000888d0075 0x2da00bc003001a 0x28c403c819701ca)) (q (w 0x5c14280b300da 0x40088007059e 0x15400f4007801a 0xc27d80090002) (w 0x2a008c00d000e 0x2e004800d0006 0x1fc401b830f0059 0xc000800b0f76))) (q (q (w 0x394007400b8012 0x1fec00a8012801f 0x1eec3f887f90fde 0x2c14280b3001e) (w 0x2400680070022 0x1ecc12d87b8800f 0xc00480070017 0x1c68780cc800f)) (q (w 0x1d7a002c001000a 0x6a400280bb13be 0x67c244802f0dee 0x1c0018001019a) (w 0x44c1d4877a800b 0x840cf80331a86 0x140008007019a 0x67c06684890016)))))) (w 0x1d40018001000e 0xee 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H4 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h23 h32 h55 h56 h59 h61 h95 h96 h97 h104 h108 h112 h114
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u24 := (R u56 (R u32 (R u23 Z1191 23) 32) 56)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u48 := (R u112 Z2435 112)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4054,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z964 u87 87),(R u112 (R u104 Z2046 104) 112),Z3195⟩,⟨Z322,(R u18 Z1297 18),Z2231,Z3591⟩,⟨Z557,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3832⟩,⟨Z729,Z1782,(R (R u56 (R (R Z2880 u40 40) u55 55) 56) u64 64),Z3940⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4103,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u23 Z1037 23),Z2094,Z3324⟩,⟨(R u1 Z424 1),Z1343,Z2309,Z3642⟩,⟨Z603,Z1507,(R (R Z2645 u119 119) u123 123),Z3866⟩,⟨Z779,(R u104 (R u98 Z1838 98) 104),(R (R Z2959 u123 123) u125 125),Z3962⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4127,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1121 82),(R u34 Z2128 34),Z3462⟩,⟨Z489,(R Z1391 u123 123),(R u112 Z2357 112),Z3722⟩,⟨Z632,(R u127 (R u95 Z1595 95) 127),(R (R Z2699 u114 114) u120 120),Z3896⟩,⟨(R u112 Z818 112),Z1893,Z2992,Z3986⟩⟩,⟨⟨⟨Z281,Z4161,Z281,Z281⟩,Z1254,Z2181,Z3538⟩,⟨Z529,Z1429,(R u63 Z2396 63),Z3786⟩,⟨Z664,(R u98 Z1739 98),Z2753,Z3918⟩,⟨(R u82 Z906 82),(R u98 Z1950 98),Z3085,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4060,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z972 18),Z2064,(R (R Z3201 u61 61) u64 64)⟩,⟨Z335,(R u82 Z1316 82),Z2243,Z3614⟩,⟨Z561,Z1478,Z2594,Z3839⟩,⟨(R Z748 u31 31),Z1792,(R (R u56 (R (R (R Z2884 u24 24) u40 40) u55 55) 56) u64 64),Z3945⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4109,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1058,Z2102,Z3331⟩,⟨(R u65 Z440 65),(R (R Z1364 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3665⟩,⟨(R Z616 u108 108),(R u32 Z1515 32),(R u56 Z2653 56),Z3875⟩,⟨(R u32 Z785 32),Z1860,(R Z2963 u125 125),Z3969⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4132,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R (R (R u23 Z1153 23) u24 24) u31 31) u55 55),(R u98 Z2151 98),Z3467⟩,⟨(R Z510 u66 66),(R u32 Z1399 32),Z2362,Z3735⟩,⟨Z638,(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64),Z2719,Z3901⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1900 u97 97),Z2998,Z3995⟩⟩,⟨⟨(R u23 Z306 23),Z1265,(R Z2193 u59 59),Z3543⟩,⟨Z539,(R Z1441 u96 96),(R u63 Z2402 63),Z3794⟩,⟨Z671,Z1752,Z2762,Z3923⟩,⟨Z917,Z1976,(R (R Z3092 u59 59) u64 64),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4079,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z998 82),Z2076,(R (R Z3226 u125 125) u128 128)⟩,⟨(R Z349 u87 87),(R u82 Z1325 82),Z2289,Z3618⟩,⟨Z575,(R u95 Z1487 95),(R (R Z2616 u55 55) u59 59),Z3849⟩,⟨(R u95 Z753 95),Z1799,(R (R Z2933 u59 59) u61 61),Z3951⟩⟩,⟨⟨⟨Z159,Z4114,Z159,Z159⟩,Z1076,(R Z2112 u97 97),Z3339⟩,⟨(R u65 Z447 65),Z1369,Z2335,Z3684⟩,⟨Z621,Z1535,(R u56 Z2664 56),Z3880⟩,⟨(R u32 Z794 32),Z1874,Z2968,Z3975⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4149,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R (R Z1233 u87 87) u96 96) u120 120),(R u98 Z2163 98),Z3493⟩,⟨Z518,Z1404,(R u112 Z2367 112),Z3742⟩,⟨Z651,(R u34 (R u1 Z1663 1) 34),(R (R Z2726 u55 55) u61 61),Z3907⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1911 34),Z3007,Z4003⟩⟩,⟨⟨(R u23 Z310 23),Z1280,Z2211,Z3564⟩,⟨Z544,(R Z1446 u96 96),Z2499,Z3806⟩,⟨Z703,Z1766,(R u56 Z2769 56),Z3929⟩,⟨(R u23 Z934 23),(R Z1984 u55 55),Z3112,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4093,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1023,Z2086,Z3318⟩,⟨(R u1 Z417 1),(R u82 Z1332 82),(R Z2299 u61 61),Z3633⟩,⟨Z590,(R u32 Z1501 32),Z2636,Z3860⟩,⟨(R u95 Z764 95),(R u34 Z1815 34),Z2946,Z3958⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4121,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1107 82),Z2117,Z3434⟩,⟨Z460,(R u95 Z1378 95),Z2349,Z3706⟩,⟨Z627,(R Z1547 u96 96),Z2681,Z3884⟩,⟨(R u112 Z810 112),Z1881,Z2975,Z3980⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4156,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1242,Z2174,Z3517⟩,⟨Z522,(R u32 Z1412 32),(R u112 Z2371 112),Z3765⟩,⟨Z657,(R u34 Z1719 34),(R (R Z2747 u119 119) u125 125),Z3913⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1937 98),(R Z3015 u114 114),Z4008⟩⟩,⟨⟨(R u23 Z317 23),Z1287,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3577⟩,⟨Z548,Z1455,Z2525,Z3827⟩,⟨Z722,Z1777,Z2799,Z3935⟩,⟨Z941,(R u112 (R u104 Z2039 104) 112),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4055,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z965 u87 87),(R u112 (R u104 Z2052 104) 112),(R (R Z3198 u61 61) u64 64)⟩,⟨Z328,(R u18 Z1299 18),Z2232,Z3593⟩,⟨Z558,(R u95 Z1474 95),(R u34 (R u18 Z2557 18) 34),Z3833⟩,⟨Z735,Z1789,(R (R u56 (R (R Z2881 u24 24) u55 55) 56) u64 64),Z3941⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4104,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u23 Z1038 23),Z2096,Z3325⟩,⟨(R u1 Z426 1),Z1344,Z2311,Z3644⟩,⟨(R Z613 u108 108),Z1510,(R (R Z2646 u119 119) u123 123),Z3868⟩,⟨(R u32 Z780 32),(R u98 Z1841 98),(R (R Z2960 u123 123) u125 125),Z3964⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4128,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1126,(R u34 Z2131 34),Z3463⟩,⟨Z498,Z1394,(R u112 Z2358 112),Z3724⟩,⟨Z633,(R u127 (R u95 Z1598 95) 127),Z2700,Z3897⟩,⟨(R u112 Z821 112),Z1894,Z2994,Z3991⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4165,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1256,Z2183,Z3539⟩,⟨Z530,Z1430,(R u63 Z2398 63),Z3787⟩,⟨Z665,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u56 Z2755 56),Z3919⟩,⟨(R u82 Z907 82),Z1958,Z3086,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4062,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z974 18),Z2065,Z3220⟩,⟨Z341,(R u82 Z1319 82),(R Z2249 u48 48),Z3615⟩,⟨Z563,Z1479,Z2598,Z3841⟩,⟨(R Z749 u31 31),(R Z1794 u97 97),Z2912,Z3947⟩⟩,⟨⟨⟨Z139,Z4111,Z139,Z139⟩,Z1059,Z2103,Z3333⟩,⟨(R u65 Z441 65),(R (R Z1366 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3668⟩,⟨(R Z617 u108 108),(R u32 Z1516 32),(R u56 Z2654 56),Z3876⟩,⟨Z788,Z1866,(R (R Z2964 u123 123) u125 125),Z3970⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4141,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R (R (R u23 Z1154 23) u24 24) u31 31) u55 55),(R u98 Z2152 98),Z3473⟩,⟨Z512,(R u32 Z1400 32),Z2363,Z3738⟩,⟨Z643,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2721 u55 55) u61 61),Z3902⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1901 u97 97),Z3001,Z3996⟩⟩,⟨⟨Z307,Z1268,(R Z2194 u59 59),Z3553⟩,⟨Z541,(R Z1442 u96 96),(R u112 (R u104 Z2476 104) 112),Z3800⟩,⟨Z674,Z1763,Z2763,Z3924⟩,⟨(R u23 Z922 23),(R (R Z1979 u40 40) u55 55),(R (R Z3093 u59 59) u64 64),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4081,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1000 82),Z2077,(R (R Z3227 u125 125) u128 128)⟩,⟨Z353,(R u82 Z1328 82),Z2291,Z3619⟩,⟨Z580,Z1490,(R (R Z2619 u55 55) u59 59),Z3854⟩,⟨(R u95 Z756 95),(R u34 Z1801 34),(R (R Z2934 u59 59) u61 61),Z3953⟩⟩,⟨⟨⟨Z172,Z4116,Z172,Z172⟩,(R u18 Z1081 18),(R Z2114 u97 97),Z3341⟩,⟨(R u65 Z449 65),(R u95 Z1372 95),Z2337,Z3686⟩,⟨Z622,Z1536,(R u56 Z2665 56),Z3881⟩,⟨(R Z799 u48 48),Z1875,Z2969,Z3976⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4151,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1235,(R Z2166 u108 108),Z3495⟩,⟨Z519,(R u32 Z1406 32),(R u112 Z2368 112),Z3745⟩,⟨Z652,(R u34 (R u1 Z1666 1) 34),Z2732,Z3908⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1922 34),Z3010,Z4005⟩⟩,⟨⟨(R u23 Z314 23),Z1282,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3572⟩,⟨Z545,Z1447,Z2511,Z3809⟩,⟨Z704,Z1768,Z2787,Z3930⟩,⟨(R u23 Z935 23),(R u104 Z1985 104),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4097,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u23 Z1025 23),Z2089,Z3319⟩,⟨(R u1 Z420 1),(R u82 Z1334 82),(R Z2300 u61 61),Z3635⟩,⟨Z591,(R u32 Z1502 32),(R (R Z2641 u119 119) u123 123),Z3861⟩,⟨(R u95 Z767 95),(R u104 (R u98 Z1826 98) 104),Z2947,Z3959⟩⟩,⟨⟨⟨Z194,Z4122,Z194,Z194⟩,(R u82 Z1108 82),(R u34 Z2119 34),Z3445⟩,⟨Z471,(R u95 Z1379 95),(R Z2351 u48 48),Z3716⟩,⟨Z628,(R Z1549 u96 96),Z2682,Z3885⟩,⟨(R u112 Z812 112),Z1886,Z2977,Z3983⟩⟩,⟨⟨⟨Z244,Z4157,Z244,Z244⟩,Z1247,Z2175,Z3519⟩,⟨Z524,(R u32 Z1413 32),Z2374,Z3773⟩,⟨Z659,(R u34 (R Z1729 u2 2) 34),(R (R Z2748 u119 119) u125 125),Z3915⟩,⟨(R u82 Z901 82),(R u104 (R u98 Z1942 98) 104),(R Z3016 u114 114),Z4011⟩⟩,⟨⟨Z318,Z1288,(R (R Z2222 u111 111) u123 123),Z3579⟩,⟨Z551,(R (R Z1469 u31 31) u61 61),(R (R Z2537 u97 97) u114 114),Z3828⟩,⟨Z724,Z1778,(R (R Z2800 u114 114) u120 120),Z3937⟩,⟨Z952,(R u104 Z2041 104),(R (R Z3123 u108 108) u128 128),Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4057,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z966 u87 87),(R u112 (R u104 Z2055 104) 112),(R (R Z3199 u61 61) u64 64)⟩,⟨Z330,(R u18 Z1303 18),Z2233,Z3596⟩,⟨Z559,(R u95 Z1475 95),(R u34 (R u18 Z2560 18) 34),Z3835⟩,⟨Z739,Z1790,(R u56 (R (R (R Z2882 u24 24) u40 40) u55 55) 56),Z3942⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4106,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u23 Z1039 23),Z2097,Z3327⟩,⟨(R u65 Z434 65),Z1349,(R (R Z2323 u111 111) u125 125),Z3649⟩,⟨(R Z614 u108 108),(R u32 Z1512 32),Z2647,Z3873⟩,⟨Z782,Z1852,(R (R Z2961 u123 123) u125 125),Z3965⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4130,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u23 Z1141 23),(R u34 Z2134 34),Z3464⟩,⟨(R Z507 u66 66),(R u32 Z1395 32),(R u112 Z2359 112),Z3726⟩,⟨Z634,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2707,Z3898⟩,⟨(R Z824 u96 96),Z1898,Z2995,Z3993⟩⟩,⟨⟨⟨Z300,Z4166,Z300,Z300⟩,Z1259,Z2185,Z3540⟩,⟨Z531,Z1436,(R u63 Z2399 63),Z3789⟩,⟨Z669,Z1746,(R u56 Z2756 56),Z3920⟩,⟨(R u82 Z910 82),Z1971,Z3087,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4063,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z985 18),Z2067,(R (R Z3224 u125 125) u128 128)⟩,⟨Z344,(R u82 Z1322 82),Z2276,Z3616⟩,⟨Z564,(R u95 Z1484 95),Z2604,Z3847⟩,⟨(R Z750 u31 31),(R Z1795 u97 97),Z2922,Z3949⟩⟩,⟨⟨⟨Z146,Z4112,Z146,Z146⟩,Z1069,Z2106,Z3335⟩,⟨(R u65 Z443 65),(R (R Z1367 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3670⟩,⟨Z618,Z1533,Z2656,Z3877⟩,⟨(R u32 Z789 32),Z1867,Z2965,Z3971⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4143,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),(R u98 Z2160 98),Z3488⟩,⟨Z515,(R u32 Z1401 32),Z2364,Z3739⟩,⟨Z646,(R (R u32 (R (R Z1630 u24 24) u31 31) 32) u64 64),(R (R Z2722 u55 55) u61 61),Z3904⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1903 u97 97),Z3003,Z3997⟩⟩,⟨⟨(R u23 Z308 23),Z1274,(R Z2195 u59 59),Z3559⟩,⟨Z542,(R Z1443 u96 96),(R (R u112 (R (R Z2484 u108 108) u111 111) 112) u128 128),Z3801⟩,⟨Z697,Z1764,(R u56 Z2767 56),Z3926⟩,⟨(R u23 Z924 23),(R (R Z1982 u40 40) u55 55),(R (R Z3094 u59 59) u64 64),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4083,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1011 82),Z2080,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R (R Z379 u24 24) u40 40),(R u82 Z1329 82),Z2294,Z3620⟩,⟨Z586,(R Z1498 u125 125),(R (R Z2620 u55 55) u59 59),Z3858⟩,⟨Z761,(R u34 Z1802 34),(R (R Z2935 u59 59) u61 61),Z3955⟩⟩,⟨⟨⟨Z175,Z4118,Z175,Z175⟩,(R u18 Z1083 18),(R Z2115 u97 97),Z3384⟩,⟨(R u65 Z450 65),(R u95 Z1373 95),Z2339,Z3688⟩,⟨Z625,Z1545,(R u56 Z2666 56),Z3882⟩,⟨Z805,Z1877,Z2971,Z3978⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4153,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1236,Z2170,Z3496⟩,⟨Z520,(R u32 Z1407 32),(R u112 Z2369 112),Z3756⟩,⟨Z653,(R u34 (R u1 Z1668 1) 34),Z2733,Z3910⟩,⟨(R u82 (R u65 Z864 65) 82),(R u104 (R u98 Z1932 98) 104),(R Z3012 u114 114),Z4006⟩⟩,⟨⟨Z315,Z1285,(R (R Z2218 u108 108) u111 111),Z3574⟩,⟨Z546,Z1452,Z2512,Z3823⟩,⟨Z718,Z1769,Z2788,Z3932⟩,⟨(R u23 Z936 23),(R u104 Z1991 104),(R (R Z3119 u123 123) u128 128),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4099,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u23 Z1027 23),Z2091,Z3321⟩,⟨(R u1 Z421 1),Z1337,(R Z2302 u61 61),Z3639⟩,⟨Z594,(R u32 Z1503 32),(R (R Z2642 u119 119) u123 123),Z3862⟩,⟨(R Z772 u111 111),(R u98 Z1828 98),Z2948,Z3960⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4123,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1109 82),(R u34 Z2122 34),Z3452⟩,⟨Z472,Z1381,(R Z2355 u48 48),Z3719⟩,⟨Z630,(R Z1550 u96 96),Z2683,Z3886⟩,⟨Z814,Z1887,Z2978,Z3984⟩⟩,⟨⟨⟨Z262,Z4159,Z262,Z262⟩,Z1248,Z2177,Z3524⟩,⟨Z525,Z1418,Z2380,Z3774⟩,⟨Z660,(R u98 Z1735 98),(R (R Z2750 u119 119) u125 125),Z3916⟩,⟨(R u82 Z902 82),(R u104 (R u98 Z1943 98) 104),(R Z3017 u114 114),Z4012⟩⟩,⟨⟨(R u23 Z319 23),(R u18 Z1290 18),Z2226,Z3586⟩,⟨Z554,(R (R Z1470 u31 31) u61 61),(R (R Z2538 u97 97) u114 114),Z3829⟩,⟨Z725,Z1780,(R (R Z2802 u114 114) u120 120),Z3938⟩,⟨Z953,(R u112 (R u104 Z2042 104) 112),Z3177,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4059,(R u65 Z26 65),(R u65 Z26 65)⟩,Z970,(R (R u104 Z2060 104) u120 120),(R (R Z3200 u61 61) u64 64)⟩,⟨Z333,Z1311,Z2239,Z3613⟩,⟨Z560,(R u95 Z1476 95),(R u34 (R u18 Z2561 18) 34),Z3837⟩,⟨(R Z747 u31 31),Z1791,(R (R u56 (R (R (R Z2883 u24 24) u40 40) u55 55) 56) u64 64),Z3944⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4108,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1048,Z2100,Z3328⟩,⟨(R u65 Z437 65),(R (R Z1363 u31 31) u59 59),(R Z2324 u111 111),Z3651⟩,⟨(R Z615 u108 108),(R u32 Z1513 32),(R u56 Z2652 56),Z3874⟩,⟨(R u32 Z783 32),Z1854,(R Z2962 u123 123),Z3967⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4131,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R (R (R u23 Z1151 23) u24 24) u31 31) u55 55),(R u98 Z2148 98),Z3465⟩,⟨(R Z509 u66 66),Z1398,Z2361,Z3733⟩,⟨Z637,(R u32 Z1618 32),Z2710,Z3899⟩,⟨Z830,(R Z1899 u97 97),Z2997,Z3994⟩⟩,⟨⟨⟨Z302,Z4167,Z302,Z302⟩,Z1260,(R Z2191 u59 59),Z3542⟩,⟨Z532,Z1440,(R u63 Z2401 63),Z3792⟩,⟨Z670,Z1751,(R u56 Z2757 56),Z3921⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1973,Z3091,Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4064,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z986 18),Z2070,(R (R Z3225 u125 125) u128 128)⟩,⟨(R Z347 u87 87),(R u82 Z1323 82),Z2277,Z3617⟩,⟨Z565,(R u95 Z1485 95),(R (R Z2615 u55 55) u59 59),Z3848⟩,⟨Z751,(R Z1796 u97 97),Z2932,Z3950⟩⟩,⟨⟨⟨Z158,Z4113,Z158,Z158⟩,(R Z1070 u87 87),Z2109,Z3337⟩,⟨(R u65 Z446 65),(R u95 Z1368 95),Z2329,Z3680⟩,⟨Z619,Z1534,Z2657,Z3879⟩,⟨(R u32 Z791 32),Z1872,Z2966,Z3973⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4147,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R (R Z1232 u87 87) u96 96) u120 120),(R u98 Z2161 98),Z3489⟩,⟨Z516,Z1403,Z2365,Z3741⟩,⟨Z648,(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64),(R (R Z2724 u55 55) u61 61),Z3906⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1910 34),Z3004,Z3998⟩⟩,⟨⟨Z309,Z1277,(R Z2196 u59 59),Z3560⟩,⟨Z543,(R Z1445 u96 96),Z2488,Z3803⟩,⟨Z700,Z1765,(R u56 Z2768 56),Z3928⟩,⟨Z926,(R (R Z1983 u40 40) u55 55),(R (R Z3096 u59 59) u64 64),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4091,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1021,Z2083,Z3317⟩,⟨Z406,(R u82 Z1331 82),(R Z2297 u61 61),Z3632⟩,⟨Z588,Z1500,Z2623,Z3859⟩,⟨(R u95 Z762 95),(R u34 Z1813 34),(R (R Z2938 u59 59) u61 61),Z3956⟩⟩,⟨⟨⟨Z187,Z4119,Z187,Z187⟩,(R u18 Z1094 18),(R Z2116 u97 97),Z3395⟩,⟨(R u65 Z452 65),Z1375,Z2348,Z3697⟩,⟨Z626,Z1546,Z2671,Z3883⟩,⟨(R u112 Z807 112),Z1880,Z2972,Z3979⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4155,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1239,Z2171,Z3498⟩,⟨Z521,(R u32 Z1411 32),(R u112 Z2370 112),Z3763⟩,⟨Z654,(R u34 (R u1 Z1669 1) 34),Z2736,Z3912⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1936 98),(R Z3013 u114 114),Z4007⟩⟩,⟨⟨(R u23 Z316 23),Z1286,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3575⟩,⟨Z547,Z1453,Z2513,Z3826⟩,⟨Z719,Z1770,Z2789,Z3934⟩,⟨Z937,(R (R Z2010 u111 111) u119 119),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4101,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1032,Z2093,Z3323⟩,⟨(R u1 Z423 1),Z1341,Z2307,Z3641⟩,⟨Z597,(R u32 Z1504 32),(R Z2643 u119 119),Z3864⟩,⟨Z777,(R u104 (R u98 Z1837 98) 104),Z2958,Z3961⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4125,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1120 82),(R u34 Z2125 34),Z3460⟩,⟨Z486,(R u95 Z1384 95),(R u112 Z2356 112),Z3721⟩,⟨Z631,(R u127 (R u95 Z1592 95) 127),(R (R Z2696 u114 114) u120 120),Z3895⟩,⟨(R u112 Z816 112),Z1892,Z2991,Z3985⟩⟩,⟨⟨⟨Z275,Z4160,Z275,Z275⟩,Z1251,Z2179,Z3536⟩,⟨Z528,Z1424,(R u63 Z2394 63),Z3784⟩,⟨Z663,(R u98 Z1736 98),(R (R Z2752 u119 119) u125 125),Z3917⟩,⟨(R u82 Z903 82),(R u98 Z1948 98),Z3071,Z4013⟩⟩,⟨⟨(R u23 Z320 23),(R u18 Z1293 18),Z2227,Z3589⟩,⟨Z556,(R (R Z1471 u31 31) u61 61),(R (R Z2539 u97 97) u114 114),Z3830⟩,⟨Z726,Z1781,(R (R Z2805 u114 114) u120 120),Z3939⟩,⟨Z963,(R u104 Z2044 104),Z3194,Z4053⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
