import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2539082 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 97318524493969) (lf 4353854988144777773078) (lf 139104664527037)) (node (lf 7600842263877932630150) (lf 106115288604825) (lf 139103322218709) (lf 113259361976336)) (node (lf 10537361547) (lf 12953518256) (lf 136905372803273) (lf 105564793733166)) (node (lf 11745419399) (lf 15906480269) (lf 133605898215603) (lf 15369764960))) (node (node (lf 11208417415) (lf 11289920812058490978322) (lf 53332287332377) (lf 974911)) (node (lf 14161191059) (lf 103366643826842) (lf 4722803383716721328160) (lf 113259898847256)) (node (lf 990878240020267148) (lf 56630687948871) (lf 15772442795) (lf 117660227125306)) (node (lf 102816082665643) (lf 62128917192783) (lf 139104664576181) (lf 131956831289446))) (node (node (lf 11476787339) (lf 12685090997) (lf 123709622395033) (lf 3293455)) (node (lf 1253527) (lf 106115557187765) (lf 827491) (lf 117658213859356)) (node (lf 53328528777233) (lf 15638012103) (lf 139104127393965) (lf 128655746220096)) (node (lf 12685025453) (lf 132506252353681) (lf 66528306077785) (lf 12685025453))) (node (node (lf 1171471) (lf 35737953542169) (lf 14094516378) (lf 3342675)) (node (lf 119309428007061) (lf 7084401006900703232156) (lf 15638257863) (lf 13825064995)) (node (lf 1417379) (lf 15772278987) (lf 16175177961) (lf 15369617486)) (node (lf 11879702671) (lf 1089988771796639890) (lf 8389615731) (lf 11879702671)))) (node (node (node (lf 1204363) (lf 106114751766673) (lf 119311441649815) (lf 139104597409980)) (node (lf 97316511015049) (lf 9150449853405299277976) (lf 139103322218653) (lf 126453501706256)) (node (lf 12550627467) (lf 680003) (lf 8855486620552901755048) (lf 123156980039726)) (node (lf 11879653543) (lf 423382350740111374) (lf 1099011914909499570) (lf 133055940280416))) (node (node (lf 92919001325703) (lf 133603213615283) (lf 136903762043093) (lf 8658067569)) (node (lf 12013756563) (lf 1548349) (lf 15101296856) (lf 126454038577176)) (node (lf 990895282651824268) (lf 118210990497927) (lf 1941613) (lf 126456320278586)) (node (lf 129205167038635) (lf 62128917192721) (lf 9150688575524852891828) (lf 131957099724906))) (node (node (lf 13624500363) (lf 16443220149) (lf 9150593986187843240088) (lf 3326245)) (node (lf 14429659287) (lf 103916399665309) (lf 1876195) (lf 128653330300956)) (node (lf 53330676293657) (lf 14027399305) (lf 1974507) (lf 138551351017536)) (node (lf 15906349229) (lf 8855446076609906966672) (lf 4722911483302723125304) (lf 15906349229))) (node (node (lf 96216999387275) (lf 12953526453) (lf 68725987057741) (lf 3342697)) (node (lf 7969822186296669536392) (lf 4362592303) (lf 15504007335) (lf 15033720928)) (node (lf 1876137) (lf 1679437) (lf 16175145137) (lf 133054732320846)) (node (lf 11745419407) (lf 7852466261) (lf 8255332411) (lf 11745419407)))) (node (node (node (lf 1543626759) (lf 132504104607913) (lf 118761685827734) (lf 1056891)) (node (lf 7674638247921714299016) (lf 4501284810151336230954) (lf 6510338135) (lf 136349106503696)) (node (lf 12550627467) (lf 1745097) (lf 549498535348551754) (lf 128654538260526)) (node (lf 12416589993) (lf 14027448519) (lf 68727597867123) (lf 15436914790))) (node (node (lf 900812294115631238) (lf 133603213598867) (lf 123709622509721) (lf 8658034785)) (node (lf 99516339658901) (lf 68723839311931) (lf 63229100089443) (lf 136349643374616)) (node (lf 1261718) (lf 963883583378350214) (lf 139104396091627) (lf 136351925076026)) (node (lf 6862972516324592599178) (lf 132506252353743) (lf 8121147495) (lf 133057014022256))) (node (node (lf 95117487743115) (lf 12013854871) (lf 14832787659) (lf 3178821)) (node (lf 1237127) (lf 139100906021021) (lf 1892455) (lf 138548935098396)) (node (lf 417827) (lf 8560262142083443769480) (lf 1925351) (lf 15435874371)) (node (lf 34637770743847) (lf 14430150867) (lf 136905641107641) (lf 34637770743847))) (node (node (lf 113809185431687) (lf 12953526425) (lf 15101305037) (lf 3252619)) (node (lf 1270030489893355530) (lf 4722659250934311747616) (lf 1908841) (lf 15436374118)) (node (lf 1026919682631073954) (lf 14832738507) (lf 1085497268139327664) (lf 14362124374)) (node (lf 35737416622121) (lf 14295916693) (lf 68727732084797) (lf 35737416622121)))) (node (node (node (lf 13355786375) (lf 8855234388183685070992) (lf 53332287348809) (lf 1007735)) (node (lf 3422773267) (lf 103916399583387) (lf 53332555800657) (lf 95667712540696)) (node (lf 121506572230805) (lf 1876181) (lf 15906726091) (lf 138550143057966)) (node (lf 15637881001) (lf 13893165199) (lf 139104933028083) (lf 16242221170))) (node (node (lf 9597722763) (lf 12416622771) (lf 136904298930389) (lf 8657838145)) (node (lf 10268893331) (lf 35738221977629) (lf 1053968771944571042) (lf 102265050841116)) (node (lf 18143888220177) (lf 7047028807) (lf 130307900154029) (lf 117660629778496)) (node (lf 1417261) (lf 132505178579089) (lf 7986798679) (lf 138554706460786))) (node (node (lf 112710479126669) (lf 101167016493206) (lf 14765670602) (lf 3342661)) (node (lf 1253401) (lf 139101174472877) (lf 531481937547149350) (lf 12483584058)) (node (lf 1466531) (lf 12175328511995280900106) (lf 1892527) (lf 16912449603)) (node (lf 97318524510375) (lf 16309215443) (lf 136905573990584) (lf 97318524510375))) (node (node (lf 13892706443) (lf 16711622809) (lf 14832803997) (lf 10939924496)) (node (lf 1286299) (lf 106115490054320) (lf 108807751488355205353373736) (lf 16644333688)) (node (lf 10847144904496058220550) (lf 15906513101) (lf 4501537041969656250418) (lf 131955757547606)) (node (lf 62126769446929) (lf 16443482325) (lf 4722929499901061201980) (lf 62126769446929))))) (node (node (node (node (lf 1138823) (lf 106114751783057) (lf 4353854988144777674774) (lf 139104664395965)) (node (lf 1187857) (lf 136902151184553) (lf 123709890928797) (lf 117657408552976)) (node (lf 12550643867) (lf 106115490054320) (lf 136905372803241) (lf 11677491246)) (node (lf 15503581351) (lf 1695823) (lf 134156727894226) (lf 126458870415456))) (node (node (lf 13355901063) (lf 12550840499) (lf 53332287234073) (lf 778303)) (node (lf 10403111059) (lf 103366643761306) (lf 4722803383716452892704) (lf 117657945423896)) (node (lf 990895282651873428) (lf 118211393167559) (lf 15772246187) (lf 123157785346106)) (node (lf 96218878664843) (lf 53331750412305) (lf 139104933028053) (lf 133056342933606))) (node (node (lf 13624270987) (lf 12416622741) (lf 136904298930329) (lf 3293467)) (node (lf 14429659287) (lf 106115557187757) (lf 860261) (lf 123155772080156)) (node (lf 53330676293661) (lf 13490512009) (lf 8855504637150434525356) (lf 131954281152576)) (node (lf 11879686285) (lf 8855446076609906966728) (lf 4722911483303528562776) (lf 11879686285))) (node (node (lf 43433863553039) (lf 35737953443865) (lf 1810525) (lf 3318163)) (node (lf 828746454143238280) (lf 9298010295745849426076) (lf 15638257831) (lf 13825761358)) (node (lf 1482915) (lf 13893197963) (lf 16175177937) (lf 126457662455886)) (node (lf 96218744414351) (lf 6241820755) (lf 8389615723) (lf 96218744414351)))) (node (node (node (lf 1335435) (lf 132504104607917) (lf 118761685926086) (lf 139104597278908)) (node (lf 114908697059465) (lf 1531963) (lf 139103053717661) (lf 128652524994576)) (node (lf 1269899) (lf 811075) (lf 9150634525732254580904) (lf 11677769774)) (node (lf 12416524455) (lf 423381800648753166) (lf 1099011914909499570) (lf 136354475212896))) (node (node (lf 92919001391241) (lf 12550824083) (lf 119311441764505) (lf 8658067553)) (node (lf 14161240211) (lf 35738222026805) (lf 15101296848) (lf 128653061865496)) (node (lf 10403111055) (lf 127008023109831) (lf 68727060930667) (lf 128655343566906)) (node (lf 102816082649227) (lf 123709085573325) (lf 9298262528114529304756) (lf 133056611369066))) (node (node (lf 7453250302387237781643) (lf 12416606375) (lf 9150562459341049888920) (lf 3162407)) (node (lf 1237139) (lf 139100906021045) (lf 1908965) (lf 131951865233436)) (node (lf 53330676293649) (lf 15638143177) (lf 1974503) (lf 13825065027)) (node (lf 15906218125) (lf 8855446076609906933904) (lf 4722911482203211497528) (lf 15906218125))) (node (node (lf 113809185431691) (lf 12416622745) (lf 53332555702301) (lf 3342701)) (node (lf 972878684850667656) (lf 4228341807) (lf 127008828350631) (lf 1876003)) (node (lf 1482925) (lf 6241755211) (lf 16174948529) (lf 136353267253326)) (node (lf 792729753094504590) (lf 14564368595) (lf 8255266875) (lf 792729753094504590)))) (node (node (node (lf 2617368583) (lf 132503030800529) (lf 118211594469526) (lf 1056887)) (node (lf 936845489248256140) (lf 4501284810151336230938) (lf 6510338127) (lf 138548129792016)) (node (lf 1286173) (lf 1876169) (lf 549498535348551722) (lf 131953073193006)) (node (lf 11879653513) (lf 14027448463) (lf 68727597867093) (lf 15704342629))) (node (node (lf 900812294652502150) (lf 8929061900174174208146) (lf 136903762043081) (lf 8658034753)) (node (lf 954862087250813074) (lf 68723570860085) (lf 106994141352965631956762658) (lf 138548666662936)) (node (lf 1261710) (lf 1035941177416278150) (lf 132507057873101) (lf 138550948364346)) (node (lf 8633913991695816810658) (lf 123709085573265) (lf 8121147479) (lf 136355548954736))) (node (node (lf 112709673787531) (lf 101167016493206) (lf 14832787611) (lf 3227973)) (node (lf 14429642887) (lf 106115557138589) (lf 65427854647335) (lf 11677319203)) (node (lf 811043) (lf 1663051) (lf 1925327) (lf 15704342595)) (node (lf 279249568330498086) (lf 133605092925651) (lf 136904835801273) (lf 279249568330498086))) (node (node (lf 11745239183) (lf 16711688377) (lf 16980386013) (lf 3187075)) (node (lf 10537361555) (lf 4722659250934311682080) (lf 66528037642343) (lf 15704809578)) (node (lf 1368103) (lf 15906480331) (lf 1990771) (lf 15369683030)) (node (lf 35737416622097) (lf 14832836821) (lf 68727329366109) (lf 35737416622097)))) (node (node (node (lf 10134610055) (lf 1466419) (lf 66526963769431) (lf 1007711)) (node (lf 10134659219) (lf 102816351084699) (lf 4722803383716721393744) (lf 102264782405656)) (node (lf 121508719730837) (lf 125358554317000) (lf 15906726059) (lf 105565599039546)) (node (lf 15637749897) (lf 936862535504150670) (lf 136905641320661) (lf 16644874360))) (node (node (lf 10403029131) (lf 12685058227) (lf 123709622493337) (lf 3162371)) (node (lf 10268893331) (lf 35738221912093) (lf 1089997568963535010) (lf 105563585773596)) (node (lf 35736342732825) (lf 5973352521) (lf 139104396091597) (lf 123158187999296)) (node (lf 11879686315) (lf 132506252353737) (lf 2039929) (lf 138555109113976))) (node (node (lf 112711552966797) (lf 12349390998) (lf 120960373571738) (lf 3162443)) (node (lf 101715094462613) (lf 139101174472861) (lf 531481387455791142) (lf 12885426211)) (node (lf 1859747) (lf 13893214411) (lf 1695919) (lf 117661569302606)) (node (lf 11879702699) (lf 14430134419) (lf 1121530463204868280) (lf 11879702699))) (node (node (lf 11745222791) (lf 106115288703129) (lf 16980353229) (lf 95667175669776)) (node (lf 102814874558611) (lf 106115490054320) (lf 136905372803303) (lf 16912449571)) (node (lf 11745435815) (lf 14027432077) (lf 134706483716307) (lf 133055269191766)) (node (lf 106114751783085) (lf 14832803989) (lf 4722929499900524331068) (lf 106114751783085))))) (node (node (node (node (lf 1204359) (lf 132504104607919) (lf 4353854987594686316566) (lf 139104127525053)) (node (lf 2951695242168969052172) (lf 136902151184537) (lf 139103322218701) (lf 123154966773776)) (node (lf 12550627475) (lf 581699) (lf 132506789159081) (lf 113261375242286)) (node (lf 15503515783) (lf 423382350740144198) (lf 134156727894194) (lf 128657893703776))) (node (node (lf 13356032135) (lf 12148170899) (lf 66526963769369) (lf 576527830432333886)) (node (lf 12013723795) (lf 846779546229620890) (lf 123709890961617) (lf 123155503644696)) (node (lf 990895282651873420) (lf 113812943986823) (lf 129207851638955) (lf 12483076154)) (node (lf 129204361732267) (lf 62127843434513) (lf 139104933028021) (lf 136354877866086))) (node (node (lf 11476885643) (lf 16443187381) (lf 136903761928345) (lf 3178789)) (node (lf 10268893319) (lf 106115557187741) (lf 893029) (lf 15369207836)) (node (lf 35736342700049) (lf 14564335817) (lf 9298226494919463764140) (lf 133053792796736)) (node (lf 15906250925) (lf 8265082710607389065360) (lf 4722911483303528562744) (lf 15906250925))) (node (node (lf 9961448974183116652550) (lf 66524816023593) (lf 68725987057749) (lf 3162467)) (node (lf 972861642219094152) (lf 9298023808193998979228) (lf 128108608413863) (lf 14362001443)) (node (lf 1417385) (lf 15772246155) (lf 16175177905) (lf 128656685744206)) (node (lf 11745452199) (lf 7852433491) (lf 8389615675) (lf 11745452199)))) (node (node (node (lf 1335443) (lf 132503030833297) (lf 972895731106496662) (lf 139104060407996)) (node (lf 792713258540826760) (lf 34638710399019) (lf 139103053652125) (lf 131951059927056)) (node (lf 1532059) (lf 11953940565911115726914) (lf 9150666052578913616040) (lf 15369355310)) (node (lf 11342766217) (lf 14027448523) (lf 133605831098546) (lf 138553498501216))) (node (node (lf 110511187435657) (lf 16308986035) (lf 123709622509769) (lf 8658067521)) (node (lf 14161436819) (lf 35738222026797) (lf 15101264080) (lf 131951596797976)) (node (lf 10335993998) (lf 118211393151111) (lf 68727060930637) (lf 131953878499386)) (node (lf 129205167055019) (lf 132505178595533) (lf 9298276040562678857908) (lf 136355146301546))) (node (node (lf 42333143965709) (lf 12416606359) (lf 9150593986187843141784) (lf 3162419)) (node (lf 14429642899) (lf 103916399599773) (lf 1941733) (lf 133051376877596)) (node (lf 1335331) (lf 14564270217) (lf 1974479) (lf 14362001475)) (node (lf 8707709976289488486540) (lf 1728595) (lf 136905641238745) (lf 8707709976289488486540))) (node (node (lf 9731956871) (lf 16711622837) (lf 68725987057693) (lf 3285391)) (node (lf 972878684850651272) (lf 1581121) (lf 15503777959) (lf 1876131)) (node (lf 1876141) (lf 7315497035) (lf 132507057856721) (lf 138552290541646)) (node (lf 1450033) (lf 14832804051) (lf 2072701) (lf 1450033)))) (node (node (node (lf 9597689991) (lf 132504104607889) (lf 1777753) (lf 1056863)) (node (lf 936845489248239752) (lf 4501284810151336165402) (lf 6376054863) (lf 85772107743256)) (node (lf 51131384569869) (lf 1745101) (lf 549497984988561450) (lf 133052584837166)) (node (lf 15637815465) (lf 113813078204559) (lf 68727597867061) (lf 15705350250))) (node (node (lf 5033287691) (lf 3825639475) (lf 119311441666201) (lf 8657969249)) (node (lf 954862087519248530) (lf 68723570860077) (lf 106994141370980030466244642) (lf 10940022812)) (node (lf 1228942) (lf 1035945575865442438) (lf 139104127639757) (lf 12885450816)) (node (lf 8633859947400709554314) (lf 132506252353741) (lf 7986896999) (lf 138554572243056))) (node (node (lf 95118293049483) (lf 12349489318) (lf 14832722075) (lf 3260741)) (node (lf 1761431) (lf 139101174472885) (lf 531481937547378758) (lf 11678277678)) (node (lf 1368227) (lf 58829174317131) (lf 1925295) (lf 16107044931)) (node (lf 279249568330498062) (lf 16309199059) (lf 136905574121688) (lf 279249568330498062))) (node (node (lf 13892722831) (lf 12416524441) (lf 15101304989) (lf 83572547584016)) (node (lf 10537361547) (lf 4722659250934043246624) (lf 66528037642313) (lf 16107462768)) (node (lf 56628003282983) (lf 13758980237) (lf 4501537042520553046098) (lf 126458199326806)) (node (lf 62126769446959) (lf 16443449557) (lf 4722929499901061333084) (lf 62126769446959)))) (node (node (node (lf 11208351879) (lf 63225878454323) (lf 53332287348761) (lf 1007679)) (node (lf 10403094675) (lf 846779546229620890) (lf 3579091739248066953248) (lf 105563317338136)) (node (lf 121508719730829) (lf 1630279) (lf 130307900334283) (lf 12482797626)) (node (lf 1400875) (lf 1712209) (lf 136905641320629) (lf 16913309820))) (node (node (lf 13624254603) (lf 12148170901) (lf 136903762026649) (lf 3326211)) (node (lf 118207768879251) (lf 68723839311901) (lf 1089999767986790562) (lf 10469531676)) (node (lf 53328528777241) (lf 14027399367) (lf 139104396091565) (lf 15369502784)) (node (lf 12684992683) (lf 123709085524113) (lf 66528440393785) (lf 12684992683))) (node (node (lf 918828891648401546) (lf 11946737814) (lf 14765670554) (lf 3244363)) (node (lf 119307280507029) (lf 139100905971869) (lf 15638257891) (lf 12886237248)) (node (lf 10773348927599370633250) (lf 15772262603) (lf 1080992568866095278) (lf 123159127523406)) (node (lf 97318524477583) (lf 133605092909203) (lf 136904768684216) (lf 97318524477583))) (node (node (lf 13892706439) (lf 136902151184565) (lf 14832738461) (lf 102264245534736)) (node (lf 10537361555) (lf 12953551032) (lf 136904835915977) (lf 16912769148)) (node (lf 11342766215) (lf 15906611405) (lf 134706483716275) (lf 136353804124246)) (node (lf 97318524526737) (lf 1761367) (lf 4722929496601989447740) (lf 97318524526737))))) (node (node (node (node (lf 1335431) (lf 132503030849681) (lf 119311441748119) (lf 139104597410012)) (node (lf 97316511015053) (lf 136901614182553) (lf 123709890863261) (lf 15369109520)) (node (lf 1269907) (lf 614467) (lf 136904835670185) (lf 117659421818926)) (node (lf 8486285992611741450374) (lf 423382350740144142) (lf 134156727763122) (lf 131956428636256))) (node (node (lf 7305658333200028598407) (lf 16308936883) (lf 123709622509781) (lf 8658067577)) (node (lf 14161207443) (lf 102816283967642) (lf 123709823844560) (lf 15369175064)) (node (lf 8117414155484147122316) (lf 127008023060679) (lf 1062978719843958954) (lf 15369453626)) (node (lf 102815948431499) (lf 62128917192781) (lf 9298276040563618513076) (lf 138553901154406))) (node (node (lf 13624369291) (lf 12685058197) (lf 8265118743802991411352) (lf 3309861)) (node (lf 118207768879239) (lf 139101174472891) (lf 958565) (lf 126454307012636)) (node (lf 53328528744465) (lf 15638077641) (lf 9298240007367613317292) (lf 136352327729216)) (node (lf 12684992653) (lf 8855378520966094717072) (lf 4722911483303528431672) (lf 12684992653))) (node (node (lf 9731956875) (lf 66524816023577) (lf 53332555767837) (lf 3309923)) (node (lf 972878684850667668) (lf 4362592315) (lf 15504007367) (lf 14362632278)) (node (lf 1482921) (lf 1053955576194228362) (lf 16175145169) (lf 131955220676686)) (node (lf 11745452175) (lf 6241853525) (lf 8255332459) (lf 11745452175)))) (node (node (node (lf 89070240874630) (lf 106114751733905) (lf 118761685926038) (lf 1139544861982818492)) (node (lf 936828446616682632) (lf 67624059232299) (lf 9298167940976408625308) (lf 133050571571216)) (node (lf 12550627475) (lf 1679561) (lf 1925227) (lf 126455514972206)) (node (lf 15637749927) (lf 114912858300559) (lf 2007157) (lf 15435874405))) (node (node (lf 110512261243017) (lf 16308920467) (lf 136904298930391) (lf 8658034801)) (node (lf 7748434236364146507923) (lf 35738222026781) (lf 1859683) (lf 133051108442136)) (node (lf 10335993998) (lf 127008023044231) (lf 110016824881924623227781164) (lf 133053390143546)) (node (lf 129205167022219) (lf 123709085573321) (lf 8121147507) (lf 138554169589866))) (node (node (lf 86321394720907) (lf 12416508055) (lf 9150593986187708924056) (lf 3350935)) (node (lf 14429642899) (lf 139100906021037) (lf 2007269) (lf 136349911810076)) (node (lf 319523) (lf 15638012041) (lf 1974447) (lf 15033172035)) (node (lf 1433647) (lf 12470512450370236071954) (lf 136905641238713) (lf 1433647))) (node (node (lf 96216999387271) (lf 12953526441) (lf 15101305045) (lf 3309941)) (node (lf 1269787) (lf 4722659250934311747632) (lf 1044962122311188646) (lf 15435874339)) (node (lf 1876149) (lf 14027432139) (lf 132507057660081) (lf 123159664394326)) (node (lf 35737416622125) (lf 16443416787) (lf 68727732084829) (lf 35737416622125)))) (node (node (node (lf 11208302727) (lf 8855301943827497320616) (lf 53332287348821) (lf 1056831)) (node (lf 5570224147) (lf 103916399648923) (lf 1843297) (lf 10939990040)) (node (lf 103914386186389) (lf 1876173) (lf 15906726115) (lf 136351119769646)) (node (lf 12416524425) (lf 13893197967) (lf 112434528969722038816768052) (lf 16108003440))) (node (node (lf 5033385995) (lf 7852236853) (lf 136903762043033) (lf 8657969217)) (node (lf 1237015) (lf 68723570860061) (lf 133606435250403) (lf 95667980976156)) (node (lf 10335993998) (lf 1646665) (lf 139104127639725) (lf 113262583201856)) (node (lf 8633913990596238000266) (lf 123709085556881) (lf 7986896983) (lf 136355683172466))) (node (node (lf 95118293082253) (lf 12349489302) (lf 14161633435) (lf 3293509)) (node (lf 14429642887) (lf 106115557073053) (lf 531481937547378726) (lf 12482723875)) (node (lf 1400995) (lf 58829174300683) (lf 1892559) (lf 16643981379)) (node (lf 279249568330465294) (lf 14295916691) (lf 136905574121656) (lf 279249568330465294))) (node (node (lf 11745222795) (lf 16711622825) (lf 16980353237) (lf 85771570872336)) (node (lf 12550643867) (lf 106115557171377) (lf 66528037642281) (lf 16241680498)) (node (lf 56628003266567) (lf 14832771277) (lf 4501537042520553046066) (lf 128657222615126)) (node (lf 62125695688721) (lf 14564368533) (lf 4722929499901061333052) (lf 62125695688721)))) (node (node (node (lf 13355835527) (lf 63225878437907) (lf 66526426882073) (lf 974943)) (node (lf 12013707411) (lf 103366643826858) (lf 4722803383716721393696) (lf 10201096216)) (node (lf 846763051944411276) (lf 47834058006599) (lf 15772442827) (lf 113262180548666)) (node (lf 58827831894059) (lf 53331750412361) (lf 139104664576213) (lf 128658296356966))) (node (node (lf 10403045515) (lf 16443154611) (lf 136904298930377) (lf 3350935)) (node (lf 10268893319) (lf 68723570810909) (lf 1876069) (lf 113260167282716)) (node (lf 35736342732817) (lf 14564270279) (lf 132507057627309) (lf 126456722931776)) (node (lf 15906218155) (lf 132505178546321) (lf 66528440164409) (lf 15906218155))) (node (node (lf 918828892453707914) (lf 1515577) (lf 14765605018) (lf 3277139)) (node (lf 101715094446217) (lf 139100905906333) (lf 128108608643271) (lf 1335363)) (node (lf 1384611) (lf 13758980235) (lf 1974385) (lf 13825253454)) (node (lf 11879702695) (lf 16309182611) (lf 1121530463204868280) (lf 11879702695))) (node (node (lf 13892968591) (lf 136901614280857) (lf 16980353181) (lf 105562780467216)) (node (lf 102814874558603) (lf 12953551024) (lf 136904835915945) (lf 102266258800686)) (node (lf 15503532199) (lf 14832738445) (lf 134706483585203) (lf 138552827412566)) (node (lf 106114751783081) (lf 4353854988144777773126) (lf 139104664527069) (lf 106114751783081))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c223dec3d90815 0x1c023dfc68503ee 0x19fa3e0c1f703f2 0x1f063e0867b03ea) (w 0x1f0e1d084930709 0x1f16182830b09a9 0x13523e3c3450635 0x7cc17a47c98b62)) (q (w 0x1e0c279878a8f97 0x1f3e0fc82f48f9b 0x170a3e8c4350635 0x95a3e9c4f30b62) (w 0x16c431247d58316 0x1f660b984d68faf 0xd8422c47db84aa 0x1f7e12f82568fbb))) (q (q (w 0xffa3f0c36f0f8d 0x7d417a47e3863a 0x1f9e15786ca8fcb 0x1fa609a80a30265) (w 0x128a3f5c17304b9 0x1c023f6c3a9028e 0x16cc3ba47ef85d6 0x16e43be47f18b62)) (q (w 0x1c1a3f9c7f10f4a 0x7523fac7170b66 0xb9c37f47f7833e 0x8c400747f985d2) (w 0x19cc32647fb82b2 0x8860ae82210c8a 0xbba326c0d5026d 0x9142d647fd8562)))) (q (q (q (w 0x165415985f68fff 0xd1420842b38c4e 0x13cc2e44801867a 0x20162d886271007) (w 0x1822403c4ed0821 0xbc2404c1bd037e 0x11cc3a4480b8562 0xfac3f0480d8e76)) (q (w 0x117c22e84a90956 0x204621b85dc901f 0x1cca409c5990b0d 0x5c240ac749058a) (w 0x1104256481784f6 0xb6c168871a9033 0x30c0984815902a 0x4c240ec7071037))) (q (q (w 0x1b9c007481f8182 0x38a411c0771043 0xb9c179482584ea 0xa1422185de904f) (w 0x20a626584cf0f36 0x12b2415c2110601 0x404007482d8776 0x18e4391482f81fa)) (q (w 0x18b43c648318e36 0x40c36c882e9067 0x20d637e800e905f 0x3a41bc6dd001d) (w 0x1b6400746e98dd2 0x20e60e082e28db3 0x196241dc2fd0602 0x20f6324830d0c7e))))) (q (q (q (q (w 0x120441fc3af0635 0x210625484ad090a 0x12aa41fc471107d 0x10ec18d84850756) (w 0xc6a421c8410882 0xbfa422c4850902 0xb643068847838a 0x205e14088169093)) (q (w 0x117a425c3630e6d 0x1f42426c47b06b6 0xb84304442b8856 0x5b40b784cd099e) (w 0x1ba403c875c8fa3 0x1d6c03c800e909f 0x214642784910dce 0x214e24984950edd))) (q (q (w 0x124439c485190a2 0x156c38048558e76 0xeac18d48578e6e 0x216e39e873710b3) (w 0xc6c42ec6ed001d 0x41c085800e90bf 0x218e24a86e710c3 0x181a432c21b0525)) (q (w 0x1f84433c4cd099e 0x21a623984ab08b2 0x21ae3bf85b30f75 0xc6c2d483790c0d) (w 0x9c406080e290db 0x21c60fd82fe90df 0x11ec18d487385b2 0x21de03f813690eb)))) (q (q (q (w 0x21e63b785b30f15 0x4ca43dc46f0635 0x7ec0b8487d80f2 0x1e7437e871910ff) (w 0x220e433880e9103 0x1c62442c5e10bf1 0x5c2440c88103fe 0xc32443c7730dce)) (q (w 0x133c30448898ca2 0x1bf40b8488b899a 0x16cc39846fd8f3a 0x18fc324488d8e42) (w 0x1dc099463f82ba 0x223e05c81308c93 0x16642ec4891820a 0x225608882a29127))) (q (q (w 0xa7a43fc1ff10fd 0x225e16182fb0376 0x132444cc4cf0b09 0x2276022829e9137) (w 0x103a44fc10d026d 0x1e441b48a187b6 0x229639b83db1147 0x229e03c80770e09)) (q (w 0x22a60aa815904b9 0x424455c077026d 0x228e4518736915b 0x22be3a385af0e89) (w 0x22c639c85b70e89 0x4c2459c5990b09 0x41c00748b5820e 0x22e6239845c916f)))))) (q (q (q (q (q (w 0x22ee31686270e8d 0x211418d83b5094d 0x17642ee85a30a02 0x22fe2cc85d4917b) (w 0x230631786370e8d 0x230e31586270f15 0x231631786350f15 0x231e39d86310e8d)) (q (w 0x231c31c86330f15 0x9240ca8170918f 0x23260e085d90bba 0xb64465c20b05fd) (w 0x5540ac8254919b 0x110c41488c9119f 0x9c417e83010b76 0xfec08d80b49053))) (q (q (w 0x8ec12a411b848e 0x233c43f81df11a3 0x46e04d811a91a7 0x235607680eb0952) (w 0x233c0c188d110fd 0x27408b80b490ff 0x4c41fb8247119f 0xbf4060886f11aa)) (q (w 0xd8c22c48d184e2 0xac415786d091ab 0x23662f0862491af 0x236e39482af0d8d) (w 0x237636682af0e5d 0x237e35b82bd0e31 0x228a470c6d5001d 0x3a471c863020e)))) (q (q (q (w 0x46405a48a99152 0x3a08cc09d07f6 0x12c43c248e58dc6 0x23a611e80b491cf) (w 0x23ae26484cf0b05 0x23b624682df024d 0x1dea477c155030d 0x1eca478c5b90b6a)) (q (w 0x231646287870c62 0x23ce1608223053d 0x23d626584cf0bad 0x23de05d822b04ad) (w 0x23e6383841b0e2d 0x23ee26683790a8d 0x4da47ec5910b8d 0xaf417848ff81f2))) (q (q (w 0x240e20f85c69203 0xd9a482c10d0541 0x241e22e846106e2 0x104099490980fe) (w 0x243606681309217 0x17d2487c3cd0ae9 0xf4418d49118a56 0x245610d85769227)) (q (w 0x3a48bc24105c5 0x151248cc0d3019a 0x1854401491b899a 0x247e15b8294923b) (w 0x248611c82410541 0x22d2491c10d0265 0x6f40da4925819a 0x18ea493c2a1054e))))) (q (q (q (q (w 0x57400086450ce6 0x24a608682a68c77 0xc2427c07d109d 0x7cc0ea492b869a) (w 0x32c098492d8c46 0x3a498c107125f 0x4ca499c0d10196 0x14ac2fd493581f2)) (q (w 0x24e615482fc926f 0x4d249dc1070dd1 0xfb4247493d8042 0x25062588514927f) (w 0x8444a1c2e305f5 0x251e0b28167128b 0x17e24a4c10d08b9 0x29c1f0494b856e))) (q (q (w 0x29c098494d8262 0x56c26484ba929f 0x254603e81348977 0x11824a9c46d0be9) (w 0x12443ad494f929e 0x163c30349558eba 0x256615782f092af 0x182a4adc6230c2a)) (q (w 0x181a4aec58f0552 0x7dc0e9495f8a62 0x258e022890a92c3 0x21d24b2c1f703a9) (w 0x25a622c896788ee 0x253a429c85312a9 0xfd42d4494f820e 0x10ac05e840c92ab)))) (q (q (q (w 0x25b611f860a92d7 0x255e2ba852912ad 0x259a4b7c10f08b9 0x92430349718646) (w 0x9242d449738c1a 0x23924bac60d0c0e 0xf824bbc6e90926 0x9bc17d497987de)) (q (w 0x15be2b7854292f7 0x15d24bec5290c19 0x188c4b2497f8c36 0x2606052813092cb) (w 0x4c24c1c2a905e5 0xfe43064985821a 0x196e339865a930f 0x12b441fc46f107d))) (q (q (w 0x1fc47049898952 0x13c42e4498b80fa 0x263e08386d8931b 0xa9c493c157124d) (w 0x264e1a680949323 0x1a324cac2c70c15 0x17224cbc71303e6 0x7d44cb4999883e)) (q (w 0x1f044cb499b839e 0x247630f891c932f 0x117c055810b106d 0x154c39b499d88b2) (w 0x268639c8495133f 0x23bc05680a70fa9 0x238c451855708c2 0xc6c1d7839b00fe))))))) (q (q (q (q (q (q (w 0x1cf44ce846f08e2 0x1ce424a873710aa 0x1c6c0cf81d28fab 0x4dc3a1810d0f82) (w 0x15342ad88570766 0x1f5403e80210736 0x1cdc42a81730c46 0x26843a08739092a)) (q (w 0x238e2d685848fab 0xc6c19f83af0959 0x218422f846f08e2 0x125439b8855004a) (w 0x1cf436e87d50e72 0x24f443081328fab 0x125439b83970dba 0xc6a3eac7d50e72))) (q (q (w 0x2686213842d06b6 0x103c19184270635 0x218409849a38826 0x1f563ea86dd01aa) (w 0x118249ec01d1279 0x24f43ea49a587b2 0x4dc45284608fab 0xebc42d48a590c2)) (q (w 0x11c418d485b8e6e 0x269e2388458927b 0x11624d4c2b70d75 0x13cc2e249ab88de) (w 0x840128412935b 0x26c61f9831a935f 0x228e39b807d1145 0x1d1a4d9c107026d)))) (q (q (q (w 0x26d62c785910baa 0x247e311861b123d 0xc6a4dbc3f50635 0x103c4dcc427085a) (w 0x26f612f825a9377 0xc6a4dfc32d0825 0x270e1f589c1887e 0x4c24e2c5910ae9)) (q (w 0x4d41c784ab08aa 0x104c1ed88a2938f 0xe544e388551393 0x13ba4e3c1350706) (w 0x1f5430f8615131a 0x272e0b28288931b 0x163c2c886070e91 0x263439f84b112fe))) (q (q (w 0x1d1c3a084bd137a 0x10bc3a2837306ba 0xf6422884151372 0x187c2098411079a) (w 0x1cec3ea86dd0e7a 0x1cdc24a87390926 0xdc422e497f938e 0xf6c20789b9131b)) (q (w 0x25fc00f8861001e 0x4d402186dd0e7a 0x125439c84930e76 0x12a24bfc9c70e6e) (w 0x12ea4e3c73d1372 0x273e29389cd8aa2 0x7540ce819f0e82 0x1ec38d87010f82))))) (q (q (q (q (w 0x188c22f899d021a 0xedc3a1806112fe 0x4d425583b506f2 0x25fc22c89c707b2) (w 0x1cdc4a8899c938f 0x25fc4e38739092a 0xf6c4518134938f 0x215439d84130926)) (q (w 0x26e420849d1938e 0x20041f6831a93a7 0x274439e83770826 0x27544e4839a93ab) (w 0x274a4e4c97f0e6e 0x2724249873b08e2 0x9724e4c9d10e7a 0x228c0838461015a))) (q (q (w 0x1cdc237885b0736 0x272439c8855092a 0x1f564bf87d513a2 0x17542ee82450b55) (w 0x2b4020800e9393 0x4dc15082a3003e 0xadc38d810d08c2 0x228a4e8c6dd0552)) (q (w 0xf7c09b8739092a 0x1cda4eac45307b2 0x218439c8325092a 0x25fc36e8461081e) (w 0x17e2192c7d5067e 0xc944ea8745136a 0xc6c19f834113a2 0x11d423784710d76)))) (q (q (q (w 0x186c30a8463101a 0x125c3ea897f0e7a 0x247e0cf891e864b 0x12aa4dac23b05c1) (w 0x11bc49e4325864a 0x275648f870093a3 0xcf44e3837710f5 0xc963ea873d064a)) (q (w 0x25fc36e832d1149 0x1f5439d84930e6e 0x21f2192c32510aa 0x35419247d58216) (w 0x25fe4ea8740914b 0x14224abc9570a21 0x271e2ea85d90332 0x11824eac1950bb9))) (q (q (w 0xd8c49949d786ca 0x125439b83250dba 0x17ea4ecc8a50e72 0x216a4edc61b0c2a) (w 0x6c1cd84a907d6 0x20344ce84590046 0x25fc35d499d8e6e 0x3e42ad85530e36)) (q (w 0x1cdc22f80ef021a 0x125424889d9133a 0xc9445288550e72 0xe6c19f84ac92ff) (w 0xc6c19280a71146 0x11bc42d873d08e2 0x125439b885512fe 0x26764ec88a50e72)))))) (q (q (q (q (q (w 0x218409580230735 0x27744ce846093bb 0x1b744bf846f10b6 0x125439b8855064a) (w 0xc964ec88a50e72 0x1e54393891f0e19 0xc6c36286dd8f3a 0x27741d7855b0aa6)) (q (w 0x11c423080ef021a 0x215622c847508e6 0x11c41cd83af10bd 0x216e23084590256) (w 0x216a1d7c3af10b1 0x12b4238885f067e 0x3437683af0956 0x26ac42a80070016))) (q (q (w 0xbfc2a6821890ab 0x58c22c847305c6 0x434430815f02c2 0x188c3fb485981f2) (w 0x1fc03a885890b7 0x215409a813100fa 0xecc03a839a90ab 0x23ec0e4884690b3)) (q (w 0x22960c588ee908f 0x247e12e88fb84ae 0x25fe06581310152 0x102a34bc697001d) (w 0x171a1c8c4ad0722 0x26ae2c3899d8b1e 0x2766180824105fd 0x27760b3816b0432)))) (q (q (q (w 0x24c1078033011d 0x155425c49df80ce 0x9242d649e18ab2 0x57c00749e38c06) (w 0xb8c0f082fe82bf 0xedc43681350102 0xd141d78407085e 0x1bb425584a91372)) (q (w 0x2184229816102c6 0xf64085810d01f2 0xeec18d49e587a2 0x27a60b789dd13cf) (w 0x27ae2ea84cf1391 0x27944f6c0d50261 0x27be033813293cb 0x217c2a5810b078e))) (q (q (w 0xe44066833d0666 0x11bc20784ad0816 0x10c48c439188e2 0x218423081310266) (w 0x11c41c889b90dda 0x109c42f439193ca 0xdbc0238107068a 0x116422e84ab0952)) (q (w 0x9721c8c9e50722 0x27c64f489e58466 0x27c41da89dd13c9 0x4341ec84530956) (w 0x9724f2c3eb0262 0x279420849f1845a 0x74036801f0826 0x1c069813500f6))))) (q (q (q (q (w 0x12a21c8c391000a 0x112c4f2c4ad06ee 0x1d824f9c30f062a 0x12a24fac773092a) (w 0xc444fbc4ab0fc2 0x239424a882093f3 0x1154098801b13f7 0x27d4498804313f2)) (q (w 0x18542e449f98722 0x8b4153461f8c3e 0x89c41c82fc93fb 0x9bc17e49ff849a) (w 0x280e0b882e31403 0x59c134818704a9 0x13cc12f861e940b 0x82c0e0876705fa))) (q (q (w 0x1b8c2688a051406 0x154442d8764940f 0x7b44ff8a070ec6 0x15443b149ff8e3e) (w 0x216c30f876509e6 0x7242b8876703ee 0xc0417f825f122e 0x1dac4fe871f13fe)) (q (w 0x10541a2843f0696 0x107c48e461f93ea 0x9542ea825f0ed6 0x1d8c0c385810af6) (w 0x216c3b285510a4e 0x27f438f8a0302ca 0x125437189f50d42 0xb0c151418783ee)))) (q (q (q (w 0x211c46881868dc7 0xd241a383bb0ece 0x1a0430f84ad13d2 0x1dc0338041114e) (w 0xc3c030849511ca 0x11cc23a81310036 0x11841f089f5101e 0xe44498831113f2)) (q (w 0x164c41e815c830f 0x17e40ba852d0b2a 0x186c30a81d70bf6 0x232417e45958c46) (w 0xc3c4e182730602 0xc040e082fc8c3f 0x1ddc2a88774907b 0x1dc40fb885b0b2a))) (q (q (w 0x12e22cac6e50e9a 0x16543bc85490a96 0x16b441e824d0b0a 0xcdc1888a030372) (w 0x1b0439082b70dce 0x28122cac77d0efe 0x165411389dd0a96 0x1c1c34189fd0c3e)) (q (w 0x208403b80670082 0x11cc1f081870dce 0x118400d846308ea 0x1844988131101e) (w 0x27e4188839113ea 0xa4c10d825c830f 0xadc2cac6230c36 0x1b043bf8721003a)))))))) (q (q (q (q (q (q (q (w 0x3bc49883911042 0x3e4086812b0216 0x3bc2ca461f830e 0x43438f812b0b2b) (w 0x42c49888e5003a 0x1c7c15b8847892a 0x216e24a86bf0eda 0x61c07c810d0c3e)) (q (w 0x12ac1a284a8830f 0x61c464c4730c3f 0x2476154860c830f 0x61c1e3884706f2) (w 0x1254472806d0956 0x27d4407810b1262 0x181a423c4730722 0x158c18d89c387ea))) (q (q (w 0x205c07149e9876a 0x181c1f0859913e6 0xc541bc8869016a 0x1b400a89dd078e) (w 0x211c373882100f6 0x42c09580f913d2 0x212425584a9101e 0xe444fa893108e6)) (q (w 0x65410c40b5830e 0x1b9e18085d7107a 0xadc4fa8595101d 0x743bf87210d82) (w 0x4ac05a89311042 0x203c08580f9021a 0x3e442d839113ea 0xe444fa880f021a)))) (q (q (q (w 0x27d40c389d1016a 0x10fc47140b58722 0x217c0ac815b0dda 0xf842398471001e) (w 0x215425584ad07d6 0xe4c03c807d13ba 0x156c2a68075072e 0x2d64988391016a)) (q (w 0x61e22a845310a9 0xebc36288670db9 0x12a41c6885507d6 0x156c2a981870956) (w 0x4cc07c810d01de 0x12543bb4187816a 0x125434043938eca 0x34447245958d06))) (q (q (w 0x1bb606888628dbb 0x125438348178dba 0x12543b348478e0a 0x205c09a48558ef2) (w 0x24c405a81330216 0x181a05ac391030e 0x24c440b41878b32 0xe46099810b026a)) (q (w 0x211a40bc3470959 0x265c2a6859503e6 0x7cc382485b864a 0x218e4cb854d0d02) (w 0xb92471c5070ba9 0x12e24eec6030492 0x124c38444b98992 0x18e43a449f98e0a))))) (q (q (q (q (w 0xcfc19849ff8c56 0x280e1d484a28663 0x117a502c3d9081d 0x160a503c47b06ba) (w 0xf5422e8a0987f2 0xfc00e88e09417 0x283609881350152 0x1c42507c2af104d)) (q (w 0x127a508c5e713ae 0x284e30d8611083a 0x176250ac4730c15 0x103a50bc5d50332) (w 0x118250cc413067e 0x8b42c6498d931a 0x89611282569437 0x189250ec3b70955))) (q (q (w 0x10bc2074a1f8b5e 0x116402383669443 0x18b44804a2388ba 0x8fc2bf85a89203) (w 0x289e31982f0944b 0x18922a2c37d0a89 0x14ac2884a298c6e 0xd0c0194a2b8bc6)) (q (w 0xc6a00cc1970032 0x27021a1c4410876 0xed44f349c18872 0x8fc124829e93cf) (w 0x13cc21285c8945b 0x24c00a8032945f 0xcac2094a31812a 0x28d613385c89467)))) (q (q (q (w 0x161251bc0750269 0x19c0964a39845a 0x28f605b84029477 0x1ada51fc2a90545) (w 0x27f2520c13d01ea 0x109424f4a43835e 0x291e27884d4948b 0x127a524c3a30945)) (q (w 0x6244774a4b88c6 0x293e16d82fc949b 0x127a528c3210805 0x9d412d4a5388da) (w 0xc3252bc17d14ab 0x179431246598cb2 0x296e3e9871294b3 0x1a6252ec4f30f91))) (q (q (w 0x1e409b4a5f8192 0x298e0a482f094c3 0x1752532c6ff0562 0x145c2c14a678ada) (w 0x29ae2dc862494d3 0xe1252dca5b0e1d 0x10c0994a6d8642 0x218636a886094df)) (q (w 0x103a538c4a90e11 0x1c12539c40b0046 0x9e42ec4a758642 0x11641fc8a6894ef) (w 0x97c1804a698a32 0x29ee0cc830094f3 0x102a53ec4150951 0x17d253fca730666)))))) (q (q (q (q (q (w 0x105424d4a818b1e 0x2a1621789c69507 0x23ba543c42f094d 0x2a2612a82570042) (w 0x2a2e1be837308b1 0x29a63868a690636 0xa42546c3a10935 0x9e434c4a8f8562)) (q (w 0x2a4e1f789c69523 0xffa54ac32107fd 0x12d45234a978922 0x198c14386670bba) (w 0xc342ce865702e2 0x107420b89c70d32 0xc8454b84150832 0x1b4c38185530e0a))) (q (q (w 0x15cc386870b0daa 0x16e453483cd0a1e 0x1c1c1b485390e1e 0xc6c299870907b2) (w 0x14e63868a6907aa 0x1794523c10d0dfd 0x2a662a98704952f 0x124429c88f9152a)) (q (w 0x1c241ec87070b72 0x14e63878a69079a 0x2a6e1be8379094d 0x2a761e9842f0636) (w 0x129c54fc41507fd 0x1c1c1e6837d06f2 0x2a4a550c553108e 0x2a82549c31b1382)))) (q (q (q (w 0x1c1c2dc855314ea 0x2a864238a9494eb 0x14e454e8a751525 0x29d6387870d14d2) (w 0xfbc1f68a67094d 0x29d4299831b1382 0x14ce29c8a690e1a 0x10541ec8aa10e0d)) (q (w 0xf342a984a70e0a 0xdf438b85b114d2 0x19cc3284a6786f2 0x14e2328c30d0cca) (w 0x14ce387853314ce 0x1c3429983d50635 0x9bc12a453394d2 0x299e05382568a73))) (q (q (w 0x1a62299c5510a65 0x9e4116870114ca 0x1612532c25f04e6 0x2a42534c59d044e) (w 0x194c1864a75883a 0x2a4627d85d48ca7 0x96a549c3ef0ba9 0x29fa54ec70104e6)) (q (w 0x128a550c3a11506 0x2a963808aa38292 0x2462553c4630935 0x27e45504aa98daa) (w 0x116423185530e0a 0x1c3418d849706ba 0x154c53f4aa18e26 0x2a865508709085e))))) (q (q (q (q (w 0x1c643848845030d 0x2aae38686290c6a 0x2ab61d084910935 0x269a54bca970c49) (w 0x2abe38489a786ba 0x1422558c967030d 0x2ad62ee8ab3831e 0x9cc12b8a0d04b5)) (q (w 0x42c3fc89330e02 0xc6c4c686d5021a 0x1c3c2dc8a970e1a 0xc6c4c687070922) (w 0x1c4c5558aa10e1a 0x1c3418d8aaf0a66 0x1c2455687049267 0x118c24284150aa6))) (q (q (w 0x1c642cc8187138e 0x1c1c386831b1266 0x14cc3898aab1542 0x195e32b830c9267) (w 0x28361d0862f0935 0x118c54bc35d08b1 0x27e453f8415141a 0xc6c38485530e0a)) (q (w 0x24cc38b87130e1a 0x2a86133869893f3 0x160c2c6823f0b59 0xc6c4d389f8955b) (w 0xc843e449f98e1a 0x211c47c8a0c8f93 0x11c42a987090e0a 0x27e41ae845908c6)))) (q (q (q (w 0x1c5c389870d0636 0x4ec17849339266 0x170a506c26713f3 0x2abe27985b10c5e) (w 0x29fa55bca6b0e0d 0x2f434c4ab9885e 0x2f620a8425081e 0x4d4079806d001d)) (q (w 0x1adc33d80f51232 0x1b540a1814b103a 0x152449946d587fa 0x24ce1f984589233) (w 0x2aee2a4851f138e 0x1f0a55ec11108c1 0xd843828abf8642 0x1c3455d4ac186a6))) (q (q (w 0x2aee48c859b0b06 0x1c4a561c32109a9 0x2b1e3e18ac58a92 0x1c1453f87070642) (w 0x1c3c22c835306c2 0x29c448c83f907ea 0x29c648c83f907ea 0x160c564c51f08b1)) (q (w 0x2466538891907e6 0x1c4c38384f30f91 0x154c2a4870514fe 0x12bc55d87170e1e) (w 0x1f2648c8a710b06 0x1fe248cc13b12b5 0x50424f4a71845a 0x2b2e08687f89577))))))) (q (q (q (q (q (q (w 0x167c566c4810c0d 0x2b4623184a0959f 0x12b2569c21b0521 0x1f7256ac4ab07e6) (w 0x2b042304ad788de 0x260605489809583 0x1f2256cc8450c0d 0xcac20547c98aa2)) (q (w 0x2b76314862495b7 0x4c456fc03f0269 0x9cc565870095c3 0x2b962dc8a9495c7) (w 0x1c5a573c267144d 0xc741c44ae994b6 0x16e454f89e495d7 0x1c1c423831b0642))) (q (q (w 0xf3438683d907aa 0x154c382870f0f92 0x2aac3178716953f 0x2bb613985d89557) (w 0x12e2474c09f11d1 0x56411944b982b6 0x16a626785a88467 0x12f22d5c4cf0b55)) (q (w 0x55c0d844bd82b6 0x6ce0ab81b28363 0x6d20dbc157036d 0x133c2d341b582ae) (w 0x1ffe26787fe8b4f 0x150a2d6c4cf0b59 0x132c2844543899a 0x1436265850c8a13)))) (q (q (q (w 0x142a2a3c4cd0a8d 0xbb44cb450b8996 0x262e03c898a932f 0x27824aac4cf12a9) (w 0x133c51249e182b6 0x278e1fc89e2944b 0xd62159c5e50565 0x130c27c4359860e)) (q (w 0x131e26385968987 0xf3a27cc4c50a5d 0x53c0bc43cf8612 0x12ce0a984b282f3) (w 0x23b20a9c1530969 0x13342b744b580b6 0x15be17688628a5f 0x1fb22cbc0c514ad))) (q (q (w 0xb9c3fe47ed8c6a 0x218e37c88b68ffb 0x88245bc6351405 0x18cc3e9415182a2) (w 0x1f4e17b887e8443 0x100a43fc4830951 0x12944f448ed8922 0x295e31c849e93d3)) (q (w 0x126a577c4930945 0x23d445e4af18c6a 0x2bce31688d8917b 0x21b2517c631145d) (w 0x18f4000486d90ce 0x18f6322815c8003 0xc320aec64702b9 0x19cc332430d8caa))))) (q (q (q (q (w 0x191e339864a8c8b 0xc32325c6710ca5 0x198c320430d8cda 0x190e33186428c83) (w 0x2329c6630cad 0x55400740018c9e 0x58e0b1800e82ab 0x3a0adc15b001d)) (q (w 0x55c007414d829a 0x5660ac800e82af 0x3a0b0c161001d 0x1bc4007464f8dbe) (w 0x195e37b800e8cab 0x3a331c6f5001d 0x1be400746658d6a 0x19c6379800e8cdb))) (q (q (w 0x5c2007c679001d 0x2c0b84007800e 0x3600681708017 0x54a0b8c30b0965) (w 0x13040b841538616 0x54e260815282e3 0x2782259c4c90979 0xfbc51244bd8992)) (q (w 0x19ce26789e28983 0x1ff2297c3790a5d 0xbdc46946798c5a 0x1b7e1dd89e88d6b) (w 0x2b92378c5b1145d 0x154454f46f3892a 0x1bde49b87108deb 0x129a37cc2730e01)))) (q (q (q (w 0x288c1fa87fd871a 0xf54237858308b2 0x1bd425c870d0636 0x278600e825c91a7) (w 0x278e005800702b1 0x12ac1da83ab0ab9 0x1fe417e870093d3 0x28be2e782fa944b)) (q (w 0x97254fc0450369 0x29c48f4ae5914a 0x6f40da4af5800a 0x24055899095ef) (w 0x2bee2b782f295f3 0x117a57ec2b1104d 0x2c060868aff86be 0x234c23886f513d1))) (q (q (w 0xed4555871291a7 0xd7c57b49e986f2 0x1fe422f82a70542 0x1892555cacb14e2) (w 0xfb45044af78bc6 0x16141f7858c9413 0x2c162ab87049607 0xe12583c7f50c49)) (q (w 0xe0c5114b09863a 0x1bd4386831b08de 0x2c3613382f09617 0x2c2e4698b0b1609) (w 0x2c3e30581c90a85 0xf545854acd959a 0xa82585c70d0636 0x237c1794b1181ee)))))) (q (q (q (q (q (w 0xe40904b138f82 0xbfa58ac0f50266 0x91c0594b1785ae 0x4c409081250136) (w 0x2c6e0c2825a9633 0x2384380827301a2 0x3dc07a80f30ff2 0x287258ec4431632)) (q (w 0xaf42fd4b1f890e 0x3400388e09643 0x32c12b4b238016 0xb8a593c22f164b) (w 0xed458e821902ce 0xc541db837706f6 0x9c458d4b1d8382 0x42c4f988e10182))) (q (q (w 0x11641ec83df08be 0x6144704b2988e2 0x8b40888b2b84aa 0x279458e8300965b) (w 0x61c1398b2d144a 0x116422f83df1652 0x2896238836f06f2 0x12aa58ec353070d)) (q (w 0x1bd45558701144a 0x1832512c47111a6 0x17ac3124aab858e 0x1c4408686ff1653) (w 0x1fd45858a250dea 0xdbc22c845f07b2 0x238237acb0b08e2 0x11c42554b2d81ae)))) (q (q (q (w 0x1bd4598cb0b165f 0xac408186fe8deb 0x2cce48082f10d6e 0x2cd609d80f90d6d) (w 0x952599c2671666 0x8642bf8b378312 0x9cc180883d0dce 0xdbc1da84590dcf)) (q (w 0x11c42558471143a 0xbcc07c88de9673 0x110c4f24b3b828a 0x117c4cb8b3b0d32) (w 0xedc1b783b50cf6 0xf3422e4b3b88e2 0x8b449389fc967b 0x1c0459d8b2e924f))) (q (q (w 0xdbc22c4b399672 0x2cee2388a8707b2 0x2cfe0c383790955 0x11c451286f51672) (w 0x155c42346f59616 0x34c1978412944b 0xd7c08388e11673 0x28941ec898d08b2)) (q (w 0x234c58586f508e2 0x234e1d884aa8deb 0x1bd458589e91661 0x27a625885748deb) (w 0x289638088df0bf1 0x1c42585c2a905fd 0xa0c5914b319222 0x1be25a0c70d04fa))))) (q (q (q (q (w 0x1c3443d46f98ff2 0x34406588e09687 0x2d1e1f7860a968b 0x296a5a4c8030e1d) (w 0x2d0c2544b4b8b1e 0x2d3e2a8870e969b 0x16441c68a23155e 0x4d25a8c4590e26)) (q (w 0x3441e38b5380da 0x41c2a188e115ae 0x2d4438c86071092 0x105437a87150956) (w 0x1c0422c804707ea 0x2d341f5845d1596 0x2b5e5a1870d0636 0x1c5a5a8c591155d))) (q (q (w 0xf341ff4ad795ae 0xec4536870496ab 0x152c38784ab073a 0xfac383845906a6) (w 0xc6c56b84a9084e 0x2382536cb430e1a 0x2b5e2078a730146 0x18925abc3cd0801)) (q (w 0x97c17a4b598bce 0x28c02388e096b7 0x103c539845908ba 0x296a5afc3d116bb) (w 0x18925b0c5910aa2 0xb1c37f8b638bd2 0x16bc5b08719142a 0xaa459a82f096c3)))) (q (q (q (w 0x99c5998719142a 0x2ccc5b087009667 0x2382599c45d1446 0xe3c083813501a2) (w 0x11740238b330956 0x1c3a1c7c41508b2 0x15245114b338a96 0x1a641c788d3166b)) (q (w 0x2d341f5843b07ea 0x2d0c386831b14da 0xe3e37a87150e2e 0x25ae4b580c711c1) (w 0x29ea536c52b0bed 0x4d253dc50d032a 0x23844c58b6181a2 0x211c22e88d5020e))) (q (q (w 0xe3c254842707d6 0xe3e5a1870d0636 0x1845a1c0b70269 0xbf40e0821896cb) (w 0x2d942014b678602 0xb0c17f4b658712 0x10e45a64b698416 0xe3e386831b071e)) (q (w 0x18925a6c5b70c49 0x2db63878b6b8b6a 0x168c5b7cb0f0c0d 0x2dce21c84a896e3) (w 0x181a5bacb590e21 0xd4c22c4b778b46 0x2dee137821896f3 0x16a257ac0ad15e9))))))))) (q (q (q (q (q (q (q (q (w 0x9c417e4b7d8492 0x4c406e812096ff 0x7040c982189703 0x234413882fd0602) (w 0x2e1600f84129707 0x2df63038b7d0c19 0x295a591c70d1645 0x2a343894b878286)) (q (w 0x2e2e061840e9713 0x122e245848d0635 0x270a246c63f0cd5 0x270e5be866b87e6) (w 0x1a625c6c1490d31 0x85417f46d58daa 0x19ec35b82db171f 0x5240a3813d0e02))) (q (q (w 0x1b560a486d49723 0xa045c9c27b1645 0x2e5e0618410972b 0x2e662cf83d30b05) (w 0x25cdc5a10b09 0xe241c280350022 0x100c04b83ce8003 0x4330401187fe)) (q (w 0xffc2018097079e 0x181c1f78b7c8003 0x1f2419b830c812f 0xffc00883cd0cbe) (w 0x4638a87030e16 0x2c8a186c0f908b9 0xbf418082d5041e 0x504380867b1092)))) (q (q (q (w 0xf342c143378286 0xfd45af43cf8802 0x197e298895f16fa 0xe241c2803506b1) (w 0x1c045ca869886b3 0x19860a1813d066e 0x11745afcb3910c1 0x16bc387871507b2)) (q (w 0x118c38b86250b62 0xc742084b9d960e 0x2d761ec8b5c973f 0x2e864d28101091d) (w 0x2e745c485b11665 0x2e82599c7170c4a 0x1f241b2830f0622 0x6f40d84b9d87b2))) (q (q (w 0x25ae4b5840c9743 0x24425d1c3d91715 0x198435b49118b22 0x16bc5d18714974b) (w 0x23e421286990c4a 0x2cce38b8b33082a 0x28425d3c4631291 0x28462f486ff0222)) (q (w 0x2ea62f385510e21 0x4445d5c36508bd 0x2ccc5d48714975b 0x2ec62a48710975f) (w 0x2d545d34bb38bce 0x2ecc38983a10936 0x18645d7870f0642 0x17a437f88f90e0e))))) (q (q (q (q (w 0x3a25d3cb330e2a 0x6c47048e991d2 0x117c0308b1c975f 0x2ed60868b1d826e) (w 0x1c4c578c3a115e1 0x2ee61d084a2976f 0x1c442f589490dfd 0xa9c16781b49777)) (q (w 0x2ccc2a88bba977b 0x18342bf8bbc9777 0xd9c22b83730c0e 0x2efe086845e88af) (w 0x1bfc2f1871908ae 0xa8a22bc7110bd6 0x29bc22f4bc1858e 0x1bfc22b81111787))) (q (q (w 0x15441c187110bd6 0x115e5d38bbb1666 0x118c5d3c54b1711 0x2b1a22bc8f908ae) (w 0x17ac388845906a6 0x252438783210dfe 0x2b1e599870708ae 0x161c24786731621)) (q (w 0x1f24116830f0622 0x178c2f287110dfe 0x28f40984b118e32 0x2ec25ddc3210c32) (w 0x4345dd4bc58bd6 0x2a343898bc50dfe 0x115c3878ac708c6 0x2b1e599870711f2)))) (q (q (q (w 0x2b1a5ddc2490b59 0x115c387832116aa 0x23e43838b330c32 0xb445d284a288af) (w 0x14dc52d858f0c16 0x1c5c38983a116fa 0x197c4a483d11752 0x179c38885e90dfe)) (q (w 0x115c38a85e10e32 0x2c242064ac79666 0x43c1a988e1018e 0x1c4c1d0845d08b2) (w 0x2c2638c8bad0cbe 0x2ed25d2c32f0821 0x1c542f486ff0742 0x2ed6194831a9753))) (q (q (w 0xf6c47080c71751 0x105421286991612 0x2eb432f8713158e 0x179c38c86ff0e22) (w 0x1c5c38a85e10bd2 0x2cb2063c4571666 0x1f2419f84130146 0x252232fc5eb0e22)) (q (w 0x11c32f86ff07b2 0xf645ae845d08b2 0x31e22b8b33018e 0x10542128a5f081d) (w 0x2f1438983a10936 0x118c2f4871507b2 0x2ccc5d987148cbf 0x25ae386896a94bf)))))) (q (q (q (q (q (w 0x43c23083530f85 0x25ac18e832911c2 0x2e2420a84250d32 0x2a9a4b5c7131422) (w 0x1a62563c7130742 0x114c5638425103a 0x259c23d8a5f12d6 0x1c3438a85e10e32)) (q (w 0x197c37f846307fa 0x1c5c5998457018e 0xca43fd82a692d7 0x2b1e2f18bb094bf) (w 0x2e4424f4b098e32 0x118c20584350d32 0x269402482a29723 0x160c3fd86030222))) (q (q (w 0xca419384b90b1a 0x2e425d4c3d90a92 0x259c5d4840b082a 0x2c261ec870d1612) (w 0x2c461ec84971621 0xe842318a830815 0x26941a983849507 0x2e2405e88e10222)) (q (w 0x259c541831d0652 0x2c2438983a11622 0x197c37f896b07b2 0x1c5c38680c708c6) (w 0xf8205ec4571666 0x269c063c45f0156 0x115e18a847106ba 0x12aa32fc0a904ad)))) (q (q (q (w 0x3bc432496b93ce 0x2a0e0568af890cb 0x2c4c3804af987c2 0x19ec35b8701027e) (w 0x191632281709613 0x2b1e38c8ac7160d 0x2c22588c4150b91 0x2a845884b09877a)) (q (w 0x13cc58484ad0882 0x187c23a85510e1e 0x1c0438986f50e2e 0x1c5c5a487129543) (w 0x1c443fa8aa09613 0x2c1c2f087150bc6 0x2b1c05e87090e32 0x3ac08d80ec9543))) (q (q (w 0x6a415140ed85fa 0x2e54076411b8586 0x1a6420f8b649623 0xd24086811b1622) (w 0x187c38b84ad073a 0x2c8a08dc0bd0e12 0x20f4160822d166e 0x2c2412f82fd0602)) (q (w 0x1c3c190811b082a 0x1fd43838aa10aa2 0x179437f85e30e22 0x2c1c2f087150dea) (w 0x2b1c05e87090e32 0x25ac21384a88237 0x1c542d788d88feb 0x1ef246cc7190e2e))))) (q (q (q (q (w 0x10b4550c4ad067a 0x46c46c86f5158f 0x2df208dc0bd0e12 0x12ac1c78379062a) (w 0x1c2408d84730c3e 0xd9c22f48d9817a 0xf8400480ab160f 0x8b412a4b099446)) (q (w 0x2c4e12f85c89623 0x236437a88c90235 0x2c8a05ec0bd0e12 0x11b4250411b859e) (w 0xc6a599c6b711b3 0x2e9223cc47d08f2 0xd044e4447d81a6 0x2d7e2298b5e9693))) (q (q (w 0x19ea5b2c3a10941 0x2aa434c8067028e 0x1c1c098881d0266 0x1c542a88b6c903b) (w 0xd6432d88889713 0x1064190836b0cb7 0xdae1f383a1157e 0x2b121f3c3290821)) (q (w 0x3e458e48898742 0x2e5613982fa9723 0x1c1c06a8b911665 0x1c4c1d086250b6e) (w 0x1442599c7190a96 0x2bcc38c45f38be6 0x15c42808a309753 0x2d0414281c9038e)))) (q (q (q (w 0x85418082ff0506 0xe8c33d8ba90e02 0x2ea605e85b5073a 0xf341a985f30ae9) (w 0x1adc07c845d08be 0x2ea438945f388da 0x12c42f984a10742 0x1c44599870f0b6a)) (q (w 0x2e2438487150e32 0x29c0218bae8be7 0x2e4422e845f0266 0x7454e4b3381f2) (w 0x4c409a86d510c2 0x18942db870701aa 0x1840994a9d817a 0x1c5454e85f29723))) (q (q (w 0x14ec30345f38e12 0xf341a98956953b 0x2d824abc45d08be 0x255c4308ba980da) (w 0x152c38785b50962 0xe841d187130cf6 0x8e41194baf8e22 0x6145d8c25d04b6)) (q (w 0x21840838bb381a2 0x35458e8bc5821a 0x1c5431285b70e0e 0x10441908706963b) (w 0x9740b9802509b6 0x2f1e2da821b01a2 0x2f1c149895d0aed 0x43443084150dfe))))))) (q (q (q (q (q (q (w 0x12c44ab84a301de 0x2ebc58e870f0b6a 0x1c024aec7110e2a 0x1adc33081431092) (w 0x3545e281308cc3 0x1c5431285b70e0e 0x255c07c8660963b 0x2c7438785b50962)) (q (w 0x1c2438a85f312ba 0x1c4a2f9cb890e22 0x255e1d086618a96 0x1c1c5688b5f1039) (w 0x2db44ab86250b6e 0xc9c219841092af 0x1c544ab85f2864f 0x10cc1f345f38e12))) (q (q (w 0xf844abc31b01aa 0x181c05685a311c2 0x1c342918519054e 0x281c5d6845d08be) (w 0x2b024aec0bd021a 0x238258ec32116aa 0x2d7e539840f019a 0x1845754a119422)) (q (w 0xa8a575c1370822 0x6bc2938b6d8c0a 0xf6c57580d311c2 0x178438c8a1108a2) (w 0x1bfc08685e70e22 0x2e41f04a118bd2 0x1842308699026e 0x2c741c48353083a)))) (q (q (q (w 0x2c763838321157e 0x1c4c58e84331421 0x1c3c08686190a92 0x17a437f85510976) (w 0x1c344b3888908ee 0x179c38885e10e32 0x1bfc388895d0e2a 0x17842f485e70e32)) (q (w 0x1c2438a80bd0be6 0x10cc214831a8be7 0x284602281b092bb 0x2c7623284170935) (w 0x2e26222843d0635 0x27225d7c2850601 0xddc3e34bc587f2 0x14044e447c787e6))) (q (q (w 0x13f44e44bc78622 0x31e06384589793 0x17725e5c2411645 0x3f422e4bcd850a) (w 0x169413685d6979f 0x14dc167860c97a3 0x1694165860a97a7 0x183414c852697ab)) (q (w 0x2f5e1ae8a070a6a 0x2f5a5ecc2771645 0xd1c4e449cd939a 0x12a42f94bdb8622) (w 0x1c3c5b5871497bb 0x11bc238838f1792 0x1c3405e85f317ba 0x2f7623984a89793))))) (q (q (q (q (w 0x1c625e4c5f31792 0x2f242f08bdf97ba 0x2dd25e4c5f30e2a 0x10bc38385b708ae) (w 0x1c342f98bc91382 0x9722f9c715017a 0x9b42ec4bc98456 0x2f8e12485aa97c3)) (q (w 0x2f9629b82df0c19 0x13fc5f3c2770bb9 0x2e365c6870097d3 0x2fae1888315071d) (w 0x2fb628481670b55 0x2fbe16e82df1645 0x2d3a5f8c0ef0259 0x1f225f9c7070b72))) (q (q (w 0x16e4383843307b2 0x2f42f985510e1e 0x2fde1a0840a97eb 0x16745f04bf98f92) (w 0x2fe61ec8bf897c3 0x2d741ec8b9d16bd 0x2fee1ef858c96bf 0x17cc5fa8b5f17e5)) (q (w 0x1c342998ab096bf 0x1c1c2dc870e8a67 0x2fd62198bf29563 0x17545fc84fd1561) (w 0x2d7c2cc853317ea 0x295a558c0bd0be6 0x8342b84b5f8292 0x724305453f8a7e)))) (q (q (q (w 0xb640a1870097eb 0x9045f78b230d6e 0x1c4c27d84b897fb 0x10542e68af10b06) (w 0x30062a584b897ff 0x14fc5914c038b06 0xe8c2b8867b0426 0x300c2ce849b073a)) (q (w 0x10545ff8af10e26 0x1c3405e895d1516 0x61a5ffc5f307b2 0x13ec5db4c0388f6) (w 0x198420a8af0976f 0x2ffc38385b90e1e 0xc32578c7091562 0x2de4515430d87b2))) (q (q (w 0x2de62e68583095e 0x28ac18f865102e1 0x31458d4171870a 0x117c080831f91c2) (w 0xf7c223817106a6 0x174c1a58b7907d6 0x11942b987030e16 0x1c1c2dc870f08d2)) (q (w 0x118c23686b7061a 0xe8405e85f315e2 0x194655887110e12 0x17cc2eb8a650b0d) (w 0xc7c2234a65817a 0x1174187810101fa 0x29942e8859b1446 0x1c1c2dc870f0706)))))) (q (q (q (q (q (w 0x118c23686b7061a 0x2f42f98ab115e2 0x1a6218fc6510e12 0x105413c8273154a) (w 0x299638483a1017a 0xc6c22280b30241 0x40402a845f06be 0x5fc0c28b2311c2)) (q (w 0x175c2ce857f04aa 0xc7c1f583df14ca 0x1c1c2dc870f0e1a 0x118c23686b7061a) (w 0x1c2405e85f315e2 0x16e438786610ca2 0x11b435b830d0e0e 0x118c38485f30e32))) (q (q (w 0x2a2c4ae431f95e2 0xcdc251465187b2 0x1c4c5f783a10d6e 0x10542e984fb09fe) (w 0x2f445ec85d6866f 0x1c1c2dc870f066e 0x61c30581c90ca2 0x2bc4231831f0b32)) (q (w 0x17cc38480bd0e1a 0x160c2958a80863f 0x29fc27d84df0e26 0x1c6438883830682) (w 0x175226fc40b08c6 0x14ac5ae84631502 0x9342c64a658e32 0x17742a584b91503)))) (q (q (q (w 0x103c26f8a650e26 0x1c4430c8b5d07b2 0x163c53b869889bf 0x14ac5db85f5083a) (w 0x1162532c4fb0e26 0x11a40b8835308c6 0x15cc381870b14ca 0x1c4c1d08b1d0be6)) (q (w 0x5c638780bd09f6 0x1a64380841d1545 0x2caa53bc27904e6 0x17dc15481250202) (w 0x16c2ec858f0afe 0x2c8c231846d0d6e 0xf7c27f8be114ca 0x1c3427e83d50636))) (q (q (w 0x1c4c1d0852b14ee 0x17cc05e817109f6 0x8b4150405b8e1e 0x177453b80bc82e3) (w 0x1c1c2dc805b0742 0x1c6405e85f309be 0x1c3c33086190e22 0x17cc26f87070b72)) (q (w 0x2fdc4b3405b817a 0x137e3868b5d07b2 0x2c8c4b38bf5030d 0x16e43878be109fa) (w 0x175450b84df0e0e 0x2ac418f805b0b32 0x1c2405e85f30e1a 0xc7e57b871080b7))))) (q (q (q (q (w 0x2f41ec84330f92 0x160a532c5f300b6 0x1c3c25c832116aa 0x2d540868ac094ef) (w 0x1c2431285e50dfe 0x1c3c190841500b6 0x2b1453287070aa2 0x2a2e58e800094cb)) (q (w 0x16c38c8a65063d 0x14dc1208bd894cb 0x126c23181870c16 0x14cc1a588890bae) (w 0x2f42cc84150e12 0x300a299c5f314ca 0x1c22328c95d0ca2 0x1a62444c415174e))) (q (q (w 0x2c8c380828714c6 0x175c12f82411682 0x182c15481c9066e 0x1c244448463030e) (w 0x2f42f98a650b32 0x14cc328870714ee 0x1c3420a8a650b32 0xcde02d80bd0be6)) (q (w 0x2e32299c05b0c49 0x22265918b4104fe 0x192a532c321169d 0xd64008865d0832) (w 0x1c0c385850f14ca 0x126400843598ae6 0x462b98a6506b2 0x1904009814b00c9)))) (q (q (q (w 0x54c33384d90942 0x2afc1c4803509aa 0x17f201ac3210742 0xa142ec858f1272) (w 0x196c01a852d0e02 0x106420b841d0d32 0x15443878321151a 0x15cc381870b0742)) (q (w 0x2fe438384f10e32 0xdac54540358e22 0xe8401a870f0642 0x1c1c2a487130aa2) (w 0x1b4c381870b17f2 0x1c642f187110ae6 0x16342928a5e806b 0x102c56b87fb134a))) (q (q (w 0xf645ce8a730f92 0x15c046406596ba 0xd66081813282a7 0x18425081430d6e) (w 0x2f3438083a10712 0x2994546841d0d32 0x179437f80650e0e 0xd438c85e30e22)) (q (w 0xcdc384805b0a66 0x1c4456280bd0be6 0xd629987190bc6 0x1c1c23484650021) (w 0x1c4401a846316ba 0xcdc29987190bc6 0x462f9870900b6 0x97c1548bfd05e1)))))))) (q (q (q (q (q (q (q (w 0x1adc0a184a0806b 0x1c0401a860b08fe 0x126c20e8699050a 0x1c241d084df0e0e) (w 0x16642ea85d9142e 0x2f400885f3066e 0x16e29e8608806b 0x61a032c2410235)) (q (w 0x259c08dc31b0a76 0x12e42c1836b87aa 0x1c4c27d85010a92 0x16642ea870d006a) (w 0x2f42f983370022 0x182c0e48bca806b 0x176401a8463030e 0xcdc0088599142e))) (q (q (w 0xbea008c0bd0be6 0x8b454440358586 0x1bd421f8816866f 0x105e05e80110be6) (w 0x2d7423a82731449 0x17742ea858f0e32 0x2cc45f986f5087e 0x105c2ea858f0e32)) (q (w 0x2f42f986f5087e 0x2a8220bc6250022 0x12b220cc6f5087e 0x1844914465887e) (w 0x10643838a650712 0x2f400885e50dfe 0x1c6420b85e30e22 0xe7425644178be6)))) (q (q (q (w 0x17cc37a843f082e 0x103a20bc0bd0022 0x1bd421f83d91502 0x2adc05e80110be6) (w 0x152c2f1870f0972 0x14042ee85490e22 0x1bd421f84170e26 0x1c6405e80110be6)) (q (w 0x105c23184a8882f 0x442f986f5087e 0x11cc2534417817a 0x16642ea83470833) (w 0x2f42f986f5087e 0x4ca008c4170022 0x4454c40bd80ea 0x1f741f580c6882f))) (q (q (w 0x137e0ca850888d3 0x290403a8aa90269 0x14960a3881d0cf6 0x1f72296c1470d31) (w 0xff4292453387d6 0x17ce1ad80c68a4b 0x17f618885a3138d 0x1ae038806b11c1)) (q (w 0x190628184fb11dd 0x1822325c5a30635 0x155c387465b8a6e 0x4438285b50cbb) (w 0xfe41f787dc8ccf 0x205e0088b048f93 0x17ca40ecb710635 0x2ddc18d4939862a))))) (q (q (q (q (w 0x5042504a2592ce 0x154c5ba4a418752 0x1c5400887050cce 0x297e12482a08ccf) (w 0x19ea53bc47908bd 0x14d45be4a818282 0xfcc2994a8b8636 0x22162c888848a67)) (q (w 0x2a6616c82d51645 0x542550c2c7053d 0x9cc17e4151846a 0x194c33784c6846b) (w 0xcb401588ee898f 0x324208825b01d6 0x149434c843704f2 0x4438285570cdf))) (q (q (w 0x155c535870e9547 0xea433d8aa30e0e 0x1c442f1849f0936 0x443828719082e) (w 0x29ae38b87130e12 0x182403581cb011d 0x22245fe834f07ba 0x175450b89c70b06)) (q (w 0x19ec21b84b90bb2 0xe741d486990aae 0x1c3424f849b0a4a 0x166438980110e0a) (w 0x199c38b8a6b082e 0xdc44d848898e12 0x1144587818686e3 0xe6a551c59906b6)))) (q (q (q (w 0x2b40358aa30fc6 0x16e42c18585079a 0x19ec40b870f0972 0x1c1c24d839d0752) (w 0x29ac2cc84171112 0x1c2400887050e2e 0x160a035c7130cce 0xc7a3f1c4b91696)) (q (w 0x154c3f1431f882e 0x1f8e008870507b2 0x16c452d858f079d 0x1d45a183cf8e1e) (w 0x12e424d83a90cf6 0x205c3f187070aa6 0x1c24008870500d6 0x131a035c7130cce))) (q (q (w 0x103a11bc23707d2 0x160a1f4c3dd019e 0x1b9c20744c78b36 0x19bc34c87010192) (w 0x17d2292c5250daa 0xcec1d385fb046e 0x1c4429585250942 0x18642dc87070aa6)) (q (w 0x1c4c2b987030e16 0xc7c3878717082a 0x443828719102e 0x8de03586670e12) (w 0xd042c2824d0821 0x1c1c40b89c70972 0x1764384870d14ea 0x199c11b85990baa)))))) (q (q (q (q (q (w 0x105c38b806b082a 0x1c3c1958b96846f 0xc7c38c433b8b62 0x23e421286990676) (w 0x4438284150b76 0xcee11b870900d6 0x1c343de897116b9 0x8dc2dd88f90676)) (q (w 0x44382806b082a 0x2c8a035c6670e12 0x153438242378422 0xa9a035c06b0022) (w 0x8245c942318462 0xe9e2f08b6a8677 0x1972292c0890061 0x1c540088705074e))) (q (q (w 0x118c18643a78e32 0x1c641d3846d0d6e 0x2f3a186c70900d6 0x16e418f465d87be) (w 0xc3438388170e1e 0x29c56d430d8e32 0x28ca18fc32b0822 0x2df2337c0ab0146)) (q (w 0x175a36ac3150a76 0x2ba2373c4ff04ee 0x150a3f1c58f0b32 0x19bc5964889862a) (w 0x34c20949719466 0x113c054832311c2 0x25c425c8b990b1a 0x11743ee835b0856)))) (q (q (q (w 0xf64328845911aa 0x1ac231870d16ba 0x44382830d0cce 0x1940e482e08857) (w 0x182c5f7827f050a 0x61c50b85d90d32 0x105447c841d0b32 0x17ac14940658e0e)) (q (w 0x213407782970dfe 0xaa40e4821b0a86 0x1c14303860b0b0a 0x15343f187110022) (w 0x205c03284170972 0x1c1418686670856 0x1ac23187090022 0x1ae19d869880cb))) (q (q (w 0x12aa097c0f3025d 0x1fcc312430d88ea 0x105e1d784aa8677 0x31a215c4710be5) (w 0x199e4e0842f08e2 0xf3c05b898b0269 0x1c5c556870707be 0x1c3420a843f085a)) (q (w 0x15342ab84b917d6 0x1bd400887050aa6 0x102a1e7c065074e 0xf3c55b83d90646) (w 0x1c3c2f183a70dea 0x1c642a985570e22 0xe9e008870500ca 0x9521e7c8451515))))) (q (q (q (q (w 0x11cc25547e38436 0x2fac1d783a7102f 0x4438280650e1a 0x19654c82fc8023) (w 0x18221d3c5a50bb1 0x173418d8a9906fa 0xfcc386834b0a06 0x182c29d864a92e3)) (q (w 0x14042818a990c1a 0xfe418d464b8e1a 0x2a641bb86091467 0xd1c2b685030c96) (w 0x180417d456d8e1a 0x2a64517860894b7 0x28be28185610ad2 0x2d0459185a50bad))) (q (q (w 0x175a535c20b0422 0x29ac29e8b4114b6 0x12ac21f884494b7 0x82c11b4a75895a) (w 0x29ac52d8570846f 0x296a535c64b14b7 0x18e43808a6b12e2 0x18d438986310e2e)) (q (w 0x288a4b8c62b0e32 0x14c418d8a6b87d6 0xf344f44a8b8a76 0x163c22c870f0e22) (w 0xdbc2a585490e2a 0x2a2c51281870c0e 0x1c644b883450f8e 0x18d431587170e26)))) (q (q (q (w 0x184c308870d0c62 0x11c44b549718022 0x1c4c38b89c10872 0x2a8e38686290c4e) (w 0x1c3437a8a8b1385 0x205c38c4a8b88e6 0x444b887091546 0x10e41b780c6954b)) (q (w 0x1c4a554c9c1085e 0x2aa438b8a8b0c5e 0x11cc55283450dea 0x25c43848aa30e32) (w 0x27024b8c0110e1a 0x1c343158709165e 0x18d42a687129517 0x11cc37a85f29547))) (q (q (w 0x10fc4e0842f0872 0x2a2c38c8aa30e12 0x17ce4b880110e1a 0x175a545c3ab1381) (w 0xc6c29e83f51682 0x1c641d6864b144a 0x18d431587010e26 0x1f1c54587090c72)) (q (w 0x4438685f3068a 0x11cc46943ad92e2 0x1c2438c87130be7 0x1c5c31886270c5e) (w 0xeb60088971075a 0x1c4c38c8a2f14b5 0x18d431587010e2e 0x1c22325c6390c62))))))) (q (q (q (q (q (q (w 0xeb4008864b095a 0x234e23784a88c97 0x18a4384871313ce 0x4438687190c56) (w 0x17724b8c64b075a 0x183454c8a2f8506 0x14f45a085dc94b7 0x102a52dc56d14b6)) (q (w 0x2a8e38a833d121e 0x2a8c383841d0939 0x1c3c38887150962 0x152c2a4858f0b32) (w 0x18445e685d50d32 0x118c2b6839d0c26 0x19ec23f86b70282 0x1c0452d8967077e))) (q (q (w 0x1c344b883ad0c72 0x4431a87130c96 0x2f744b8449d8e12 0x2f7a24ec49d075a) (w 0x18c438483ad0c4e 0x46008849d0e2e 0x4ca1d6c1c50c11 0x15b6033849d8216)) (q (w 0x95c0c280cb11c2 0x2c8c5b3823b04aa 0xbf40ca81c10a12 0x192e2e9834b0602) (w 0x29ea4b8c3a911b1 0x16aa325c64b0696 0x29ee2eb8a5b87ea 0x8ca551c2490bad)))) (q (q (q (w 0x2a9612a825b0196 0xb1435b846d1575 0x624107867b154a 0x22dc0a086b69553) (w 0x7045548b229563 0x105438c86170602 0x17e2554c0111546 0x185c2fb4ab788da)) (q (w 0x29944534abb8c3a 0x14ac09988ed0e22 0x1c1c4708abb01ea 0x96c06a80b701a2) (w 0x62455b86b7164e 0x163c18081c11646 0xaa45518aa90bae 0x188430e861705fa))) (q (q (w 0x1c2438c87130022 0x19ea325c64b082a 0x1a6417f82090fda 0x1be45a082850586) (w 0x1c2438980110c96 0x30409a464b882a 0x11b459986b694cb 0x1c141d0849b08c6)) (q (w 0x4420a86170aa6 0x30429688b69553 0x83c12d867b0a5b 0x7041698b230312) (w 0x1adc23685fa9583 0x2aa4388852b1582 0x4430e86170602 0x1c2417e82a9082a))))) (q (q (q (q (w 0x3840944aa98e26 0x1fb424d869908c6 0x8240e1867b0752 0x185c47e4ac19646) (w 0x9a456048fd8c42 0xbfc0c884150c2e 0x185c2e44ac18022 0x10540088ac58c42)) (q (w 0x1ac33d4ad784be 0x11b424f8141027a 0xbfc0c88ac10d6e 0x1ae20a80110c2e) (w 0x90416b826f1645 0x2ba630b88849583 0x13cc38785510ded 0x2b0435b846d15ae))) (q (q (w 0x187430b806b0552 0x192c38b8aa90022 0x1ae38487190e26 0xc6c059843507c1) (w 0xdd61ba805c886b 0x1d409e8a650d31 0x83c59182d30d6e 0xe841d487050cf6)) (q (w 0x70430b849f0936 0x192e00882fd0602 0x10c05983f108b5 0x30400d88e1162a) (w 0x24d407c8131125e 0x118c23686b705a6 0x9244ea8b228def 0xbf418081c10bb2)))) (q (q (q (w 0x64c0448b669553 0x30c56bc0eb026a 0x1c5c47c84250d32 0xbf437b864b1552) (w 0x1c2438c87130602 0x9a4591406b80d6 0xea433d82090c97 0x185c17f81910936)) (q (w 0xb0c5a04aa98022 0x71c0494af18df2 0x1c1414080751646 0xe741d0867b0d32) (w 0x127c24d8141027a 0xbdc1208ac10d6e 0x2aa600886171552 0x2d0457181c30249))) (q (q (w 0x70c04382189583 0x64407c8935024a 0x11b437b86b705fe 0x1bde3898aa908c6) (w 0x19ec1d481470941 0x2d0414282090d32 0x1a62554c0110c2e 0x2b8e38b842504e2)) (q (w 0x118c2368ac10d6d 0x2b8c57882ff1552 0x1ac38980110dee 0x552035c7090e32) (w 0x4da37bc021014e 0xcb42084aa981a6 0x2b8e525845c9583 0xa8a578ca4b08bd)))))) (q (q (q (w 0x11b452b4af78356 0x104c1ca8460960b 0x6b4153439587b6 0x2c6e1338678961f) (w 0x128a58ec425116d 0xa9a595c41d0922 0x7e41794b2d835e 0x24de2f18936965f)) (q (w 0xc6a598c1f505e5 0x572599c4870906 0x2d8a5a0c1ef03e2 0x40c1514b438b6a) (w 0xfd41f585829697 0x41c05c8136969f 0x2d7611d860a96ab 0x24f2234c36108d1))) (q (q (w 0x2ac22c493d87e6 0x7c09a4b6388be 0x1124188844c96d7 0x113624a80008893) (w 0x2dc6169827b05f9 0xbf258bc209162d 0xd3c5184b7585a6 0x16120cdc0950336)) (w 0x114c2290b3a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,160632220592387296293308930691800809095202),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,95663820357678),(12,109413823348873),(26,869297544769175725),(45,1139544862318100653),(50,9334921797191863697454),(53,76171182081789449672048686),(75,9335169527061367455955),(90,15101075551),(94,13892796561),(99,1089992070465749194),(118,8154433764214355206280),(140,121508115734677),(141,626472924476876542457211945160),(151,86321730314382),(166,80273610948643),(168,34458075464564892649193490),(169,6494033123002691993736),(170,91819019944070),(171,94018043199622),(172,98416089710726),(173,124804368777350),(174,14905419600110310195234),(175,92918531571846),(176,95117554827398),(177,99515601338502),(184,133603280773274),(188,1324114368224616454),(195,1139547611231781084),(205,8597119583838369095820),(216,837765199746654346),(217,1053944579064430763),(218,1053937981860438154),(219,1053944578930204810),(272,4464634545523806371905),(274,101167217688723),(276,1121529913046163637),(280,1094477525197996179),(281,1089973376486105234),(282,16711688380),(283,8892199937224012578862),(345,563016481123033141),(390,15101198493),(399,1040450275608486035),(402,12885680192),(403,1121523315238314134),(408,977398780709625990),(411,8966153550553823953064),(413,74961887282221612415041598),(417,1026944424662892697),(428,12550643854),(437,76473745663681218561597640),(440,1026942225639629000),(442,914325292021031050),(455,8301953677456122576942),(456,117661569761375),(457,1053959974374162527),(458,7933032281490435760271),(467,1139547609419415733),(470,1139544858761240749),(471,1026944424327389391),(487,626472622208501129055070486728),(499,972895730502123655),(500,133605160050835),(523,1026944424864284879),(524,139103322177744),(533,8929237559253554290893),(538,4908907690333666459953158031581330),(548,1117015867454570648),(550,19608425350426069565976366481379180578),(555,1090000317541171405),(562,136904298856649),(564,8929282598548698480847),(572,125359158263965),(574,127008090284167),(581,1139536064882999453),(582,13466573562360965169186),(590,1163403),(601,16242262243),(602,9334975834338937225364),(604,15705358563),(605,16242229475),(606,1859759),(608,136355885244595),(609,13282196226605859799080),(611,1121529913046376658),(623,1080992019110232241),(636,13429788193594314162220),(644,1080992019110232232),(645,1117020816129196200),(646,1117024664621220008),(658,7379494858986439647366),(662,430848774790403849421406453777),(663,1067481768574460076),(665,129207180632271),(668,106114818842790),(671,8892375593004521857169),(673,1080994218401956012),(674,9298226494919463903404),(675,1135039063399170220),(694,1187979),(695,783705505234690097),(714,963883579619401744),(715,11342651527),(723,1135043461982863540),(724,1117027414004367540),(725,1135041812513849524),(726,1135043461982617780),(761,139104395993295),(766,76473745650164372365574357),(783,15101296841),(797,2028404384168011861222355525255174),(798,14315123789751604543522),(799,15089887040847405711394),(800,9187564044322335940742),(801,3318043),(802,213862662848611),(803,3186983),(804,11745312907),(805,7121276474052006182958),(806,14429667470),(807,80273610948675),(808,9335174031210213744855),(809,14942313105852063088706),(810,1035908187906162790),(811,1089951383434608754),(812,15052993570294320398402),(813,1139544861915447469),(814,133605428011155),(815,101165472858259),(816,127005270868014),(817,1080944184179867760),(818,702641815480746012),(819,75264561522086766211399882),(821,139104060383445),(822,1116972981198831736),(823,1040449725315375251),(824,1053922586415644778),(825,136355885326525),(828,562985691509096496),(843,684627416971264024),(858,1026926830597578927),(874,9335169527061703000269),(876,837749804301860922),(878,927824546165243982),(879,9335137994166656245969),(881,869297544030929050),(883,136905574113449),(884,1008886590141939808),(886,963855542542655567),(888,4464621029226963206169),(889,463919145969926223),(890,1094498417932353582),(891,116009685147786),(892,9187316319954550644782),(894,1135006073687965820),(990,133605160050886),(991,8264925050529462878257),(992,864786795631353905),(993,508960089509019718),(994,64878166204483),(995,125359158403281),(996,134705946730703),(997,38688024583651682209234961),(998,9150621011627119288416),(999,38689795484596856347164689),(1000,1139536612692541596),(1001,8523422688884410425519),(1002,1695883),(1003,4722915988551550877758),(1004,752166015937077346),(1005,6789203524736953147490),(1006,129207381934287),(1007,11946606649),(1008,1026940026280878283),(1009,12349390899),(1010,38689795484596856347287584),(1011,8855139778499468304443),(1012,1204366),(1013,11946606631),(1014,4169401061505165893649),(1015,864786790262235195),(1016,126458199482487),(1017,136354878636151),(1018,1085492869623152855),(1019,3947882487389555646478),(1020,102266258858047),(1021,1094477525801844870),(1022,1013430876934627531),(1023,1135043461982617785),(1024,118211527385238),(1025,38690090871220856651710520),(1026,4612231016111619637304),(1027,1040450275608158358),(1028,139104596893867),(1029,38690238206454625577926688),(1030,995401079087431744),(1031,125359426863258),(1032,1121523864993988761),(1033,1139547611231568050),(1034,851266649557827642),(1035,16980386000),(1036,123709018415257),(1037,14429667481),(1038,626472924366164552817562976456),(1039,1261721),(1040,963850593868234838),(1041,7895994673756424421462),(1042,761192459732680840),(1043,4722659249834732945440),(1044,136904298733721),(1045,132504104665257),(1046,132506252411081),(1047,86322065752122),(1048,1008911882130563130),(1049,1135030260057505857),(1050,1134987379708313724),(1051,864771402066083904),(1052,9298010295745849467036),(1053,9298028310144627409052),(1054,12953518253),(1055,1026944424931369167),(1056,1139536065151566031),(1057,1139536065151492249),(1058,1139536065151606984),(1059,963883581632667694),(1060,139102986444973),(1061,914336286801248320),(1062,139102114128026),(1063,8265073670418690998350),(1064,8265105195616082903135),(1065,123159665295455),(1066,1080981572138434655),(1067,105558351282222),(1068,1013423729169449105),(1069,7896071250343319298097),(1070,125903880405126),(1071,7822338331537795268742),(1072,95667914588206),(1073,1116977929001156728),(1074,6604632503404632440891),(1075,16980418780),(1076,1139534415347220690),(1077,1135043459901522039),(1078,626472622208433566263493066932),(1079,106113140949128),(1080,106115489980589),(1081,139101174358189),(1082,1139536064883097800),(1083,113811198787734),(1084,1117015867252465760),(1085,1026944424931328200),(1086,13892796555),(1087,123709555384477),(1088,9298028306845622304814),(1089,139103322210458),(1090,4722929499351238279228),(1091,963869287847886934),(1092,1080994218402029740),(1093,16980418748),(1094,1117010367815278650),(1095,10336018579),(1096,12550611091),(1097,1139547611231617208),(1098,103366643761291),(1099,869297544769192109),(1100,133606032556210),(1101,16309330098),(1102,846779546229497995),(1103,12550586510),(1104,118761685434515),(1105,864771402401169472),(1106,1035929630799093894),(1107,78624410157102),(1108,82473171107974),(1109,96217603424395),(1110,102816082477195),(1111,1117025761380720704),(1112,1089988770453708864),(1113,1139547611231699122),(1114,1228947),(1115,4169401061505165950993),(1116,139103322128538),(1117,136352327803005),(1118,9335174030110500782264),(1119,1139547611231748312),(1120,136352327802993),(1121,136354475286653),(1122,136355549806721),(1123,136354475802753),(1124,16980385993),(1125,132504104698029),(1126,139104395731117),(1127,954867036932235413),(1128,123708011389064),(1129,15101264085),(1130,120960373612683),(1131,1134992872366907451),(1132,38690238350587407248916509),(1133,8486340029205837258813),(1134,8929061886975671803965),(1135,9297942725251046023214),(1136,783706608773414958),(1137,1121530462131003561),(1138,927821796849270862),(1139,8634085096041432768608),(1140,534854176828931903333271257224),(1141,16309330130),(1142,4353868498943659786262),(1143,1035923583082487942),(1144,133055269232743),(1145,106115422920874),(1146,16711983288),(1147,102816686481555),(1148,9150548926544216793134),(1149,8486304010308785717382),(1150,4612231017210124427320),(1151,10537320590),(1152,4611978786491785805853),(1153,38690090871222504845148185),(1154,12617998514),(1155,1053957775351300234),(1156,8634022078635421327498),(1157,11476877451),(1158,14429667475),(1159,7785075503138941591650),(1160,316950433490470860305430569052),(1161,1026938926702100680),(1162,6604483882421530288226),(1163,9298010295746184970396),(1164,3505174140419945242649),(1165,1135037413930401964),(1166,139104060407869),(1167,1035925782508257414),(1168,102816753819802),(1169,1532046),(1170,1761427),(1171,8966171564951662182538),(1172,12550815914),(1173,977373487780929670),(1174,3505174133821935853582),(1175,1261715),(1176,147),(1177,119311307522250),(1178,1286286),(1179,4722929494952654897212),(1180,1089992070465708237),(1181,1008891537944264800),(1182,1026944424931434696),(1183,9298167940976341516444),(1184,4501523526773063106602),(1185,623980117333645621126086623388),(1186,5111763965556690314089785361506460),(1187,76171218835662161023672476),(1188,14765670587),(1189,38690238463189493366611997),(1190,1089988771796639898),(1191,1654931),(1192,13892763783),(1193,38690238463189494440665117),(1194,1117027414004408500),(1195,9187505487634125914247),(1196,38688024583653332080656413),(1197,3505174140419945267229),(1198,1121521666105204940),(1199,1139544862318485724),(1200,4169243409676597772305),(1201,1400971),(1202,4169392028464300826638),(1203,139103523545288),(1204,1139536064144818376),(1205,1085492869623152852),(1206,1139531664621740211),(1207,120960373448851),(1208,316950433158321369037293199377),(1209,139104060407989),(1210,76473708765686722736128212),(1211,8265069166818728394847),(1212,1103514963975757970),(1213,106115489988777),(1214,139102986403949),(1215,126455515340934),(1216,1466515),(1217,6973445756352802979872),(1218,1532054),(1219,1139545411738575036),(1220,125359426830543),(1221,113809252540462),(1222,14094540954),(1223,837754752104185914),(1224,8633918497494601515146),(1225,8006823787225169404044),(1226,1139544860908855483),(1227,1080959577744744497),(1228,38690090871215907775381529),(1229,1080943079768596527),(1230,9039481123398356762680),(1231,129205501804608),(1232,8412728726839155613899),(1233,68917073721256414755258518),(1234,133605092835482),(1235,129207717478605),(1236,7084252354570109820987),(1237,601702334265841999153923293240),(1238,38690090871222506590363704),(1239,118211594215559),(1240,1026942225639637192),(1241,10067533966),(1242,7084401006900636123292),(1243,1103507267595632840),(1244,1026944424662982860),(1245,8412728725739308417174),(1246,11141300281),(1247,968389382498336903),(1248,1121521666642092236),(1249,9335169527061367455961),(1250,37783433413511580656353362),(1251,75264635363109006095352008),(1252,76171514204269013838266580),(1253,9150449853405299318936),(1254,9335142501614238671035),(1255,1090000867967975594),(1256,125359426871496),(1257,8412728725738905714838),(1258,1121515066820534441),(1259,129206710386827),(1260,12953493680),(1261,563009333425307708),(1262,9039899997201130422428),(1263,515043509754826765136007618694),(1264,97866602373255),(1265,8412526043962317013138),(1266,15101264077),(1267,1085492869623087313),(1268,36876591452328371157786706),(1269,9298280542513307254996),(1270,1761434),(1271,10335953035),(1272,133603213492374),(1273,1117016417008984216),(1274,125908444364895),(1275,1026944424864284875),(1276,38688024583653881836445721),(1277,7896134285344537362527),(1278,133603213525146),(1279,138551351058529),(1280,12953551017),(1281,38689795628729638756548625),(1282,133605160050838),(1283,139103993176218),(1284,133605831188693),(1285,133605831123098),(1286,38690090632502035968401433),(1287,4722659249284238802973),(1288,837765199746654363),(1289,4538335941879778246681),(1290,139104597319868),(1291,136905573990569),(1292,118211594494102),(1293,133605831098555),(1294,123709823754385),(1295,4722915988552356184126),(1296,1121520016703504534),(1297,1053963273178300620),(1298,9335174027361922941128),(1299,4464404833902378024992),(1300,4501537040869876047934),(1301,563012083009732682),(1302,134702725243050),(1303,1121523865061171369),(1304,62871522110316104501043340),(1305,1103507267864068296),(1306,38690090871215907842564121),(1307,13892763793),(1308,134156727894203),(1309,84672462856331),(1310,5571448186699267104838),(1311,102815746965565),(1312,38689795628729639024959505),(1313,1094503914617913483),(1314,38690090776634818377809945),(1315,95667913965614),(1316,38689205319405182029922321),(1317,8154037394664548139040),(1318,1035925232752582790),(1319,139101174431901),(1320,35667112131297494145032214),(1321,38690238350587407785787421),(1322,92919873872022),(1323,3579091739248066830368),(1324,4722929497700561305659),(1325,1135041812513890484),(1326,544997684231815238),(1327,1103484725191131290),(1328,113809789468811),(1329,38689205188786497910145049),(1330,1253518),(1331,116010826219667),(1332,136905506963637),(1333,8634067137725399154892),(1334,38690238463189494776291388),(1335,13624361099),(1336,1094473127419191359),(1337,118761685926023),(1338,1139547610225058000),(1339,1026931779137937562),(1340,12953452601),(1341,76171514204269013099806900),(1342,15101296729),(1343,8486475169637500305608),(1344,6420115509326666539037),(1345,1053958323832209555),(1346,616567892894588977933727752392),(1347,1121520017039089872),(1348,1035929081311772840),(1349,9187505493132019638479),(1350,38689795628729639025442895),(1351,37783433161279211439538218),(1352,1121530463808970968),(1353,1121523865061335251),(1354,35667112131297494145056847),(1355,129207381934285),(1356,9334921799940642766894),(1357,130307229155533),(1358,1139544862318362829),(1359,1053937981860438171),(1360,1139516821147631786),(1361,1121523863249158325),(1362,1089973376754548902),(1363,8154037394664548139088),(1364,118207835914375),(1365,1139540462862344379),(1366,76171477315282266889027794),(1367,544999334170386520),(1368,430850285947678367707874836497),(1369,8855486620552901755047),(1370,616566683599825468032359530663),(1371,38690238463189493702164509),(1372,75264118786712700272099528),(1373,563013732343996476),(1374,115462278439051),(1375,4169428084752130891850),(1376,972895730904776839),(1377,4353900032388126924879),(1378,544992735422570552),(1379,133605764030665),(1380,129207851778258),(1381,95667914022975),(1382,626471413208890032881827225804),(1383,1139544312227045589),(1384,8154037394664548073504),(1385,6604483851631446155306),(1386,15101239504),(1387,594276507972513694028794110102),(1388,9335151509363786260680),(1389,1040450275608510671),(1390,4612235522460697215038),(1391,10403102859),(1392,1228939),(1393,63474287703456819140296736),(1394,8486335537705670328454),(1395,4464404833902377828377),(1396,4612231017210392862780),(1397,65289927052778482837356623),(1398,136905573990593),(1399,4722803380417381130272),(1400,61056436064227560790884384),(1401,4612217506411644985406),(1402,126457998590099),(1403,846779546028163211),(1404,73148646126798443791212718),(1405,430846659723536261694053908512),(1406,4722929468561154244640),(1407,120960037634187),(1408,120960037904523),(1409,133605831123122),(1410,37782510954694209209368605),(1411,8634067131677480796298),(1412,73148646153821141134328012),(1413,12953452605),(1414,38690090632502035968426009),(1415,1058448728716075162),(1416,133603213639846),(1417,6825871834553210699864),(1418,120956816359563),(1419,106114483200145),(1420,8117522241875204046988),(1421,4612230989720387452953),(1422,36574175444404033942659089),(1423,123708816728209),(1424,38690238463185095320150045),(1425,810743601982406702),(1426,12349489299),(1427,16308961427),(1428,4722897966455855759419),(1429,4722803379867624931353),(1430,1058448728715903115),(1431,38689795484596856615600145),(1432,38689795484596856615723040),(1433,1026944424931295389),(1434,1085488470569894092),(1435,101167016583337),(1436,127008023134343),(1437,1121529912979284173),(1438,14765211731),(1439,9335174031210012442829),(1440,122105197422654854925770786),(1441,4722884453457950392379),(1442,95667646185518),(1443,1139531666299707580),(1444,623997044361353740367232049351),(1445,103366643761309),(1446,4722915985252411957310),(1447,133605831155925),(1448,4612231017211802476632),(1449,10067517575),(1450,10268860558),(1451,7785057475544413298710),(1452,4722897970854774947902),(1453,6825871803763126566944),(1454,1139544860908757171),(1455,3579091739248066830361),(1456,1163399),(1457,14765605011),(1458,38689795628729639025369120),(1459,8855306451275415355536),(1460,132504104689837),(1461,13355892871),(1462,9335119975917305544858),(1463,9335151511563212128460),(1464,106115020071065),(1465,136904298954965),(1466,106115221594269),(1469,72542670453353451890245776),(1470,9335169527061367455956),(1471,12953551001),(1472,8117544759873340907660),(1473,8855450571411293413520),(1474,968389378673074311),(1475,3579091739248066830365),(1476,1121521666105114777),(1477,118761685926041),(1479,132504104698001),(1480,1261583),(1482,136902151209136),(1484,1139544311555875029),(1485,1139544311555596466),(1487,118761685434439),(1488,851282595832750218),(1489,133605160050841),(1490,1040450275608019079),(1492,1187975),(1493,129207381475467),(1494,129207381745803),(1495,136902151110809),(1496,1089973375546343570),(1497,1089998115900113031),(1498,8412683688093364576391),(1500,38689795628729638756933664),(1501,1135043461982617789),(1502,626468389012561405766419038346),(1503,14765605051),(1504,1139516821147566234),(1505,14765211787),(1506,623997044472097264001439473880),(1507,76171514204273961640591561),(1508,102815478497427),(1512,139104932921525),(1513,1139539913106481325),(1514,1139547609687875765),(1515,9335110971469044752571),(1517,76171514204266814009647305),(1518,16980386008),(1521,1135041812513849533),(1522,1139539913106366621),(1523,136904768684201),(1524,136904701575337),(1525,1013427025824710702),(1526,623995835435588178280642674888),(1528,10067492891),(1530,1139544862049927341),(1533,133605830836371),(1536,16175153379)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539082,get4 s2539082 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539082 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dde15180a9053d 0x48409181c700b9 0x2e360cf851296f3 0x1c619680710735) (w 0x75a5c9c96708b9 0x28c2304b9782e6 0x2e9e5e285d4973b 0x2ede4e48bed138d)) (q (w 0x2f16052801b02b1 0x14525e5c3f308b9 0x67c4964bcd833e 0x2f3e1b783c4925b) (w 0x26ca5e5cbcb0635 0x8ec17249b3819a 0xa9a5efc1c117b3 0x2940ac4be184a2))) (q (q (w 0x2fbe25884da97db 0x4cc069810b12ed 0x2fce42989b3026a 0x1dc03d892512ed) (w 0xcca5fbc85317e6 0x104c2078bf9867e 0x16325ffc3db17fb 0x8fc2c64c0387b2)) (q (w 0x2fda602c3d90b06 0x7e457e4bf78ab6 0x42c0838976980f 0x2f2e4c68bca9813) (w 0x1e12605c18304b5 0x4fc5074c0d8aa6 0x1042607c1f3141f 0xcb619689bf07d6)))) (q (q (q (w 0x4ca49dc10b1275 0x213e1c1892f109e 0x24ec608c07d16c1 0x1854179484f909e) (w 0x303c3424c138c46 0x302439186c300da 0x1c2430a810d01f2 0x214c5f989ed17ee)) (q (w 0xdf42a34c0f909e 0x305e4f68852982b 0x97412d82690465 0x7c20983d91833) (w 0x30240958c1b803a 0x2fcc60b810d020e 0x213c607873b10a6 0x29c06a8850909f))) (q (q (w 0x214e098801b08c2 0x10c3ad80cd12ed 0x4c400d8853072e 0x214e42784930922) (w 0x12443ad8c1b1811 0x41c086884f0926 0x25924bbc8530256 0x1b643388663033e)) (q (w 0x1f42a9854d001e 0x41c4bb898b00ea 0x184429810d0216 0x4343fb86d892cb) (w 0x262c428867113da 0x1f403c80610c46 0x154c1cb856f129e 0x213c2498bf700ea))))) (q (q (q (q (w 0x2bea1cbc965064a 0x1afc0368143055e 0x43407c8c090e3e 0x2594192839710a6) (w 0x124c5fb86230c2a 0x33434b4397909e 0xe5c09a48518d46 0x1274068882090a7)) (q (w 0x214c1cb884f0922 0x253e23f8124909f 0x1fa442980d5109d 0x8cc12b4397872e) (w 0x2ec447781670316 0x5dc0ba863a909f 0x18ee0fa882682ef 0xd2429c8f50f35))) (q (q (w 0xd0420849658416 0x147c49949778696 0x2bee03181d69267 0xa425f1c60317c5) (w 0x7c5fc4bf3833e 0x149a5fbc413081e 0x2fe61ae845f06fa 0x2ec2604c1c90a8d)) (q (w 0x752607c84f003a 0x17343034c1783ea 0x259c22f837316fa 0x12cc27789770636) (w 0x306e5d2801f003a 0x117a60ec3e108c1 0x208260fc0f908fe 0xa82610c0d10196)))) (q (q (q (w 0xfb422f4bbd977a 0xd8c611cabd07c2 0x309e6108136984b 0x74a614c615104d) (w 0x5cc3f14c2b82e6 0x2fb23f1c1d30522 0x30b612d825501a2 0x2e4a617c3ed07c1)) (q (w 0x2d1e1888477168e 0x250e0b281891285 0x95406888ef02ce 0x15043064c3184ae) (w 0x30d65458a749867 0x256a61bcb9704a5 0x2a2c255495b827e 0x30ee1cb84a91873))) (q (q (w 0x15da61ec0f50265 0x166451c4c3f8962 0x310e3148a589883 0x1a02622c3210711) (w 0x18d45dc4c478742 0xd74238845e9893 0x313607b81309897 0x1ed2627c1910bad)) (q (w 0xf642c14c518c6e 0x315608682a298a7 0x2a3a604cc090545 0x80c3a24a8f8bca) (w 0x1c32b4c578d1e 0x1a62cc7990016 0x278a62dc1ff03f6 0x6da62ec1ff03f6)))))) (q (q (q (q (q (w 0x1c36c4c5f837a 0x4d2630c7270016 0x319605f8c6380f6 0x3182633c107111d) (w 0x6ec62a4c61801a 0x18241fc85a898d3 0x20da636c60d18d7 0x185c4d64c6f801a)) (q (w 0x2c6374c718c42 0x1ffa637c73d000e 0x20da639c5851606 0x11b45744c7580f6) (w 0x2e4082813695d3 0x1d142c88c3e98ef 0x31d603b8c7498f3 0x31e263dc0c104b9))) (q (q (w 0x1c04175871b13e2 0x4d4310861d18ea 0x1d1c6338c7b0436 0x9c439f82790182) (w 0x4d40558c7498f3 0x1fc4774c7b8262 0x1c0263ec13512a2 0x1c6c41b82eb0302)) (q (w 0x2d5409b810d0216 0x319c63a4c7f8182 0x9c463f801d11de 0x20da63ccc790316) (w 0xa8263fc1050212 0x1c6c640c2a7037a 0x60c637870105d6 0x62c138826b0496)))) (q (q (q (w 0x31fc175871a9907 0x32160c181850e02 0x320a643c3a30941 0x31e663c8271190a) (w 0x1c6a3f7c7ef0e35 0x32161388c83930a 0x31d44c0c98104b9 0x31e464282eb0e02)) (q (w 0x31e653280c104e2 0x9c438082eb1905 0x1cfc19087389907 0x31e42aa8740990b) (w 0x31e60608c8304e2 0x2f4a641c241053d 0x31ae167853718d6 0x6a4167829f045a))) (q (q (w 0x9e413a871b18de 0x155438082eb04d6 0x32261388c790e92 0x6fc4c3c9870b51) (w 0x9e413a8c6f1012 0x9c463c87490546 0xdf42a785429917 0x20243058609036a)) (q (w 0x322e0868c8a991b 0xa8414f81091919 0x1d246458239048a 0x322e644827118f2) (w 0x31dc09b80bf106d 0x31ba63bc1e70356 0x322c12082cf04ea 0x31e61388c790e92))))) (q (q (q (q (w 0x3044938041026d 0x322413889fd18ee 0x181a63bc10d18f2 0x2a412e4bf597ea) (w 0x4d441b81e918f3 0xbac3808ae118ca 0x9c463b871b0182 0x31c263bc0c10262)) (q (w 0x1ec09b4c718b22 0x320e11c8c829913 0x322e0c8818b03d5 0x1d9a2d3c9870b4d) (w 0x1b624c3c3a30752 0x323e0858107021a 0x1c8c08481050dd1 0x324e08586d89923))) (q (q (w 0x323a64ac10705ce 0x207c63b82e718ca 0x325e59c8bf6991f 0x207c63b8c8f1595) (w 0x414393800c9597 0x323e00e813498ef 0x128a64cc6f10e85 0x188c30b88b7188e)) (q (w 0x35408388a8988f 0x327625e85849937 0x327e36784250d29 0x326a3f7c7f90fdd) (w 0x25dc2854c9b8216 0x188c30b8a489943 0x328e37887129493 0x329606a8c9b0261)))) (q (q (q (w 0xa240c0823904b9 0x6da653cacb0fde 0x1fbc03d81eb0aaa 0x59413781910316) (w 0x328c3844ca98006 0x328e38b86990e1e 0x325a655c6f10e59 0x30644a8813507b2)) (q (w 0x32946548ca7000a 0xe8c46c4c1981aa 0x3546478c18992f 0x17442c14c19994a) (w 0x12f41ec8c8f881e 0x9cc3f781811762 0x35465280051832 0x32b621287ec9833))) (q (q (w 0x2852657c55917f9 0x3cc4864cb18482 0x12ac1bd81289967 0xf745fe4cb5890e) (w 0x2436082890c996f 0x1ec0398077001d 0x32ee0698c889973 0x26ce1ed89091365)) (q (w 0x6ac0868cbb02ae 0x3544544cbd835a 0x33060c0825c997f 0x3062661ccbd1831) (w 0x43460c49239246 0x4c45f682a6998b 0x248c03d8077198a 0x4c2491cc191986))))))) (q (q (q (q (q (q (w 0x43465d4cc38212 0x31bc1748b22998b 0x33261b989b8998f 0x354033806d1151) (w 0x3336086864c9997 0x333e069801f026d 0x1a3a522c46d1489 0x171a668c6930b22)) (q (w 0x23f2669c6210c2e 0x34c4c248fd884a 0x4cc02082a299ab 0x15246004cd78212) (w 0x335666a8c189803 0x335465f810913d9 0xa8266acc19121a 0x18225e2c133178a))) (q (q (w 0x18c1c44cd98b32 0x149c2a4854699b7 0x151e021804117f2 0xbf25e2ccd71789) (w 0xdf42a14cdd8582 0x33860ac82a699bf 0x182a671c2830601 0x29f266fc60919be)) (q (w 0x185c5224a7d88c6 0xef418d4ce58c46 0x259c3064ce7876e 0x17641a58ab299d3) (w 0xc4455a4ceb8bae 0x2ad667585ab07ea 0x33b61b2810108bd 0xf261e4830f0795)))) (q (q (q (w 0x12ea1e5c3150789 0xb445a54cef8afa 0x33c616382fa9697 0x142a181c1890605) (w 0x1822285c5710a96 0x1892679c5a50596 0xe5c5af4cf58c72 0x33de20e8b5f892e)) (q (w 0x298a67cc9e7094d 0x5245094a638c72 0xefe1df831a99f7 0x182a67ec10308b9) (w 0xd2c2864cff85ba 0x174e2e981991a03 0xd2681c4630c19 0x18c43dd4d0584e6))) (q (q (w 0x1cea461c8c30f1a 0x183a419c9ff1066 0x9524ffc48b05be 0x23e43844d0784e6) (w 0x342656580e691f3 0x342e398841f0d35 0xc02286c3470a19 0x306409a825b03ba)) (q (w 0x93c0f54c1981aa 0x80c1e34d0d8602 0x343e0228d0d040a 0xa2c60c877310f5) (w 0x9cc35a830090f7 0x1a5c42e841f0cda 0x32c068855b1a1e 0x279425681350266))))) (q (q (q (q (w 0x107c3364d0f882a 0x153c1e34d118d2e 0x12b4687807f00e6 0xf1a687c41513ca) (w 0xbfc10282030ab6 0x2794256887b1a1e 0x343243dc4150952 0x1ad417e4d0d8346)) (q (w 0x344e18982691a1f 0x344268ac2730bb9 0x316c0058887001a 0xbf418081c11a26) (w 0x6040134d178626 0x3432013c07b01a2 0x1dc005813503f6 0x343468888209a1b))) (q (q (w 0x345c13480271262 0xcf41a48c191a2a 0x12b443d8313068e 0x30b2013c28b082a) (w 0x2c006887b82aa 0xc0412481c118b6 0x9cc47a85d905fa 0x106c20f86a49a2f)) (q (w 0x1ac420e878a9a33 0x30643be4d199a32 0x1dbc21286a29a37 0x346468d8c191a3b) (w 0xa2c20a80271a2e 0x345e1378300804f 0x9e0138d1b83fe 0x166c28389e50635)))) (q (q (q (w 0x1d1c39d85d917ce 0x8cc39c841f083a 0x96c12a80cb01aa 0x347e0b3873d082a) (w 0x9dc39c841f0e8d 0x347e0bd8d1f1246 0x348641b8c750939 0x34824c0c0cb1301)) (q (w 0x260463a813501a2 0x18462287369a43 0x93c39f813518fa 0x12b41ce8d210306) (w 0x248c39c841d0e76 0x28ca491c623082a 0x12b44f284a9068e 0x35463d840e9467))) (q (q (w 0x176451985dc98f7 0x107c20e87470e76 0x347c4918c7b0e72 0x1054013873d0d3a) (w 0x8ca013c2e70516 0x248e11f857f015a 0xf1a63dc10b026d 0x129c63ec311062a)) (q (w 0x5524e4cba71392 0x1df268fc1070216 0x136268ecd191a3a 0x10743ad4d2182e6) (w 0x8fc12a4d238d42 0x103c49182569a4b 0x5ec0ff81ea9a4f 0x34ae0ef82fa9a53)))))) (q (q (q (q (q (w 0x34b6205834114fd 0x96c03b83db02a9 0x34be3268cbb081e 0x34c6357841d0f11) (w 0x1632697c0d51a5d 0xb6417d4d338972 0x150c3074d3583f6 0x200269bc3150902)) (q (w 0x1c5c20f870701aa 0x12b418d83471a2a 0x1c3420a8beb13ca 0x2bb406a8d2693cb) (w 0x107438b87070df2 0x1a644f28709084a 0xa2c20a80270fde 0x2c8a013c2eb0c2e))) (q (q (w 0xc040e082470326 0x30468480eb05fa 0x1be656584150fde 0x4d404f807702a9) (w 0x96c12b81811a12 0x1be456584150182 0x9e01382eb0516 0x183401d838100b9)) (q (w 0x20b202ec1230252 0x22a21c0c30f0686 0x193408486f9820a 0x22dc3d449e581aa) (w 0x78c1534d098d16 0x349e065822b026e 0x2fba69cc32111d9 0x111c2ea4d3b8642)))) (q (q (q (w 0xc4c26783190996 0x34fe23a880e9a7b 0x8626a0c9b90959 0x253a6a1c9e719ce) (w 0x50c179494f81f2 0x10b449e4d45855e 0x3526170860c9a8f 0x352e1878315088d)) (q (w 0xe5a297c1c50a5d 0xfe45f140b5816a 0xdd601e837497c7 0x2aca2a2c4cd0a89) (w 0x3546104ab38996 0x35363168afc9843 0x278a29fc3b90a7d 0x189c44249e3801a))) (q (q (w 0x24de3148936910b 0x33026a7c0bf16a5 0xc4c5e34cc181ae 0x1ae1cb806a978f) (w 0x309a624c4931891 0x18d45b24c278c9a 0x31ae0b58c6a96cb 0x2ab25c6c5eb1719)) (q (w 0x179c4884aad91d6 0x17f618c85fc9aa3 0x301a5d9c0051765 0xba460b4c078c6e) (w 0x2d1e18c8b46982f 0x33aa519c4cb1465 0x50c5824ceb91ea 0x27fe0b689fe960b))))) (q (q (q (q (w 0x287a4efc00313bd 0x18b42fc4a1f8c4e 0x35563188b0c9aa7 0x2a3a6abc2e903a9) (w 0x53c0bb4a8f85ce 0x5de01f8546829f 0x128a2a3c49507fd 0x10e43334d598c62)) (q (w 0x356e17487e48ccf 0x1f8a6aec6270c49 0x6c60d47e385d6 0x32be2ad8cae9837) (w 0x3542249c49316c9 0x11ec5eb4b658c5e 0x287e2f08a1e97af 0x2bf26a8c62b11b1))) (q (q (w 0x5246aa4afd8c72 0x2b762f18adc9aab 0x27326afc5b516b1 0x18dc6ad49cd88f6) (w 0x11362dc844c9ab7 0x150a5acc5b716b1 0xe8c66d4d61837e 0x3182248c4910642)) (q (w 0x16b42c24c618e4e 0x6c5c24cdb9606 0x358e0c08bb0970b 0x7aa6a9c2bd1aa5) (w 0xe8c3844c5f98be 0x66c1a5867b095a 0x71c0e485710a16 0x153c2a68b230e0a)))) (q (q (q (w 0x2764565826f04e6 0xe74175830105fe 0x9cc2e487169acb 0x359e310861704be) (w 0x35a613482d505f5 0x2bb26b5c26905f5 0x32c1124d6d9382 0x35be2a787ee844b)) (q (w 0x126a6b2c28b1aca 0x4da6b8c6230c2e 0xa2c6b749099212 0x1dbc6a8877e9adf) (w 0x9bc3254d738d82 0x35d605482328c97 0x153c09a80d110c1 0x23ba430c2eb0266))) (q (q (w 0x151a6bbc233000a 0x9cc18045478642 0x1db419087a69af3 0x35be1808d6e9af7) (w 0x35bc66a8c450e0d 0x153c2a6870f0e0a 0x188c43080610a96 0x96a430cd6505d6)) (q (w 0x185c55b4d658036 0x3cc4974ab78c3a 0x35f60c18cea9adf 0x35fe065822f04b9) (w 0x4dc12b823f1ae9 0x360600581549aeb 0x7a40c08d1f026d 0x242605489089b07)))))))) (q (q (q (q (q (q (q (w 0x24226c2cd7d04b5 0x242663a8077015a 0x4d26c3c3a115dd 0x1fbc2aa825d1212) (w 0x360c1738d790516 0x36266bc828b0fde 0x2dc06a8a510e71 0x215c2ac873f1b12)) (q (w 0x188c3108d790fde 0xb9c01382eb0516 0x30b46548ca69b13 0x41c41b818101a2) (w 0xa2c3f782e70216 0x188c3108a3c994f 0x156439f8321004e 0xbac42b828b0fde))) (q (q (w 0x242412e4a3d85ce 0x329c51e813703d2 0xb9c14587ef0aaa 0x7a465381369213) (w 0x1ce466a80d504b6 0xb9c14587ef1212 0x2426589825283d3 0x7a2589c13d0d75)) (q (w 0x32c0ab4ca79b12 0x188430b88029953 0x8ec17c4d8b804e 0x363e1808ca69b1b) (w 0x198a6c8ca490d21 0x4d45708d9380f6 0x4cc02281ea9b2b 0x18845284d9780ee)))) (q (q (q (w 0x239432a8a518c46 0x9c05b80d11842 0x4d403d81589b33 0x26046cb8d9904ba) (w 0x34e26cbc55b0ab2 0x9c5624d998c42 0x896112800c958b 0x366e3d384f30f75)) (q (w 0x3676065865f125d 0x4c409a803f02a9 0x93c6c148b5916a 0x129a6c1cd971b1e) (w 0xc4418a83ed078e 0x365e07c881e9b1f 0x1c5c4308d8b0e25 0x362e1758d891b06))) (q (q (w 0x17b4430806b194d 0x1c426cfcd8305d6 0x118c2a88da1926e 0xaa44f9838f0c3e) (w 0xc0417f8acb19aa 0x185c6c5870f1b3e 0x360c4308713194e 0x192a430c2eb1b12)) (q (w 0x1c6418082ff05b2 0xbac6c18ca710c2 0x35c2430cca714f2 0x192c17e4a79804e) (w 0x83c1048a99194f 0x19ec6c1c06b1ae3 0x362624b855f0752 0x96a6c1c4971b05))))) (q (q (q (q (w 0x192c10c81890a5a 0x1c042af80270c46 0xbac33d886105ce 0x714681806a8a5b) (w 0x29e46c1852d0382 0x1c0443084971b12 0x14b62af82eb05ce 0x191631e86450a25)) (q (w 0x17ec1598b65051a 0x1b4c30e86170a56 0x154438882eb0e16 0x187c231871709a2) (w 0x2b2c66a89f3071e 0xb9c380861704e6 0x11cc38c428d85d6 0x13dc1c7861f051a))) (q (q (w 0x9cc66a871713e6 0x6e40e082fd1596 0x1c24173870110c2 0xa3617586170a5a) (w 0x62455288c90de9 0xbf44308a9905aa 0xbac17387010516 0x1b4e274858489a3)) (q (w 0x1c6417e82a91b41 0xb9c380864b09a2 0x2a92385c55105d6 0x350c0b38a798312) (w 0x118c255861f0dea 0x2fac146864b0e16 0x218430b852d0e12 0x1c3417387010516)))) (q (q (q (w 0xa36175866105d6 0xb8a296c03b13bd 0x218417e81c109a2 0xbac17387010516) (w 0x1c040138d6689a3 0x2a02330c2eb05ce 0x1c4c6c484a31b06 0x218401386230c2e)) (q (w 0x2a0617582e70e02 0x21842688709046e 0xbac35b82e70e02 0x1c242a58a80846f) (w 0x1c4a268c2eb0d6e 0x12ac231854b0e16 0x5ac2688beb1a86 0x218430b823702ce))) (q (q (w 0xa3433082eb0e1a 0x1ac3308a4e846f 0x8dc14682e70e02 0x2c545a244d185d6) (w 0x1c2c12d80b308c6 0x2c8c0c9818911a2 0x2dd46ce82fd0382 0xb9c380823710c2)) (q (w 0x185c2688beb0e26 0xa36146866105d6 0x8443258b751645 0x218411b828d0416) (w 0x8de17582e70e02 0x19417e823b1861 0x2c8c5ba823700cb 0x2184105864b0422)))))) (q (q (q (q (q (w 0xbac14582e70e02 0x9a45ba8064851b 0x13cc330406582ce 0x328a268c2730e2e) (w 0x1c0412f8acb04e6 0x198611b82eb05ce 0x19ec3308a4f1561 0x188c384806b1ae2)) (q (w 0xb9c3808861004e 0x1986175828d0e26 0x1bd4436842f018d 0x12ac30f84a90fc2) (w 0x1bd6386847305aa 0x262c6b280390101 0x24d4468892f1632 0x64c0c4847501f2))) (q (q (w 0x70459182e3041e 0x134417e86f500ca 0xa34389866117d6 0x1c0414588610c2e) (w 0xbac11b870f05ce 0x30b40c0815480cb 0xb9c1758856846f 0x80c2ad8680851b)) (q (w 0x21841d483a1051a 0x344007428d80ca 0x2602268c1350fd2 0x13462688cb903ba) (w 0x1fc0ee898111c9 0x1fa436e466180f6 0xe94330855b026a 0x1346032886109a2)))) (q (q (q (w 0x4d406580d1106d 0xb9c268820300e6 0x12b2268c06510c2 0x8040478033069a) (w 0x156c39b83a50cfe 0x4cc09a803b0182 0x1cec03b8003073a 0x194146886105ce)) (q (w 0x1424551844a8cc3 0x7fc1348d1305fa 0xe9434346dd87e6 0x156436e8d0d0ec2) (w 0x12ac60c80c10ab6 0x157c1458135095a 0x7fc1018077073a 0x218403284d10cc2))) (q (q (w 0xe942ad875c8dbb 0x198410186dd0d0a 0xa34032886109a2 0x1a141d2875c851b) (w 0x1986039813489a3 0x1b762eb823f04ad 0x195237ac2e10c15 0x7ec62d800b001a)) (q (w 0x1cfc134870b83fe 0x34336486d8f22 0x2a063cd80070016 0x6440fd826904e6) (w 0xf941f185f49533 0x1d24295844d07fe 0x15cc66c83210e82 0x3445d888570aaa))))) (q (q (q (q (w 0x187430b88370302 0xbac14586230c42 0x1cd436d828d004e 0x19443081c50382) (w 0x28f409b402785ce 0xb9c66a828d8e72 0x156443680270216 0x9b4637806518ea)) (q (w 0x335439c88610322 0x31e409b402785ce 0xbae06581e103be 0x1d1c013886100ca) (w 0x19443082e71532 0xf96065865e804f 0x77468f80cb026d 0x8da226cc2d02aa))) (q (q (w 0xa32226c44d000a 0x19403b810b0c9a 0x194430844d05ce 0x1dc24e428d804e) (w 0x8da32fc065089b 0x343a36dc79b044a 0x9c32f86db11ea 0x19414681ff03f6)) (q (w 0x1dc09a402790c2 0x21b232fc065051b 0x97c56284f30ab2 0x2184032802705ce) (w 0x7741f281368db7 0x19436d825b046e 0x7a20eec65f10c2 0x1dfa0f4c0270b76)))) (q (q (q (w 0x217232fc77b0b22 0xbf409986b50216 0x2184562825f03c2 0x344065802700ca) (w 0x343a0eec1e903ba 0xb9c2ac886d0f22 0x13cc430806503d2 0x95a013c02703ba)) (q (w 0x9a417e41dd99aa 0x344331800b03d3 0x7840ed8d2905d6 0x1d0c0fd87970d6a) (w 0x153c013886105ce 0x153c1758d9500ca 0x9e013806510c2 0x182a032c42519a5))) (q (q (w 0x92c14f41db92ce 0xb9e05182a083c3 0x5ac4798a9f0541 0x8444bd42eb8582) (w 0x215e06482568db7 0x1adc3848ae90e31 0x25ee1168c7290c3 0x28f666d817f0971)) (q (w 0x2a7e29e85a700b5 0x2942558c4730c19 0x6245884a51883e 0x16443ce4ac5866e) (w 0x3162574c79b0f32 0x3433688350b22 0x2ba657480070016 0x56a0f0c1e103d5))))))) (q (q (q (q (q (q (w 0x1324003800b001a 0x31e611189e29833 0x2c669c00d02a9 0x34360fd80349a07) (w 0x1da2689c3ef0b55 0x15e2694c68f074a 0x16443d84d678962 0x76417d4d718f6a)) (q (w 0x30fa0ecc2c111e6 0xa82479c6210c3a 0x7fc17d4d83815a 0xf645394d898506) (w 0x3656081845e9b17 0x29026cfc58f18a5 0x24da520c6230c2e 0x4441534da1857a))) (q (q (w 0x36960be82529b47 0xa8a55ec3651579 0x369e1538c79059a 0x36a616482230539) (w 0xa726d5c22d053d 0x8412b4dad81f6 0x95a6d7c22d1622 0x36c6010817d18f2)) (q (w 0x36ce26084530c15 0x103c209833f1361 0x6a46d58c6a9363 0xf645c24c6b8586) (w 0x31b444485a89b6b 0x746b2488999be 0xd1c1a285dc9acb 0x8b411185aa9b6f)))) (q (q (q (w 0x36e605182a68b57 0x36ee44481c518d9 0x9526dec0cf04ad 0x5fc63c4dbf8306) (w 0x22226e0c25704b6 0x107c5574dc38446 0x371e53d8d149b8b 0x26e4c0d704b5)) (q (w 0x106c24f40018642 0x12a40c980ec9b97 0x9dc60c4dcd8602 0xb2c1504dcf84da) (w 0x297e52f8a389ba3 0x1ab434e852b1641 0x186c313854d016a 0x1a842a986ab08c6))) (q (q (w 0xe5a590c6a3092a 0xaf45974dd3895a 0x270459086b0965f 0x1a9c23a86951ba6) (w 0xe5c23986b308e2 0xe5c2388d409643 0x2cba590c6a71642 0x2cbe3118615027e)) (q (w 0xe5c353883f1641 0x42c5378460907f 0x1a742c88d529643 0x118c4e480b50d62) (w 0x1acc23a86950c36 0x339c1dd834708e6 0xc6c19e87bd0d5e 0x1a9c23889b908de))))) (q (q (q (q (w 0x1a8424a86a3072e 0x11c44dc8dd3107e 0x125435183970d4e 0x214241fc83f0d42) (w 0x1a5a428c3fd01a6 0x1a5a4e4c0cb01a2 0x1c353800b001a 0x1c3384d538d4e)) (q (w 0x374e3ca800d0016 0x55a6eac1a116ed 0x336a6ebc00d000e 0x3766139826f1832) (w 0x34005800711c9 0x9c14a4ddb8ec2 0x4401386fe9bbb 0x377e01387f68dff))) (q (q (w 0x18442f3849f0f11 0x12c45c64de1872e 0x2fce0138bf29bc7 0x34003815504a9) (w 0x16ec429800b13c6 0xbf416a82d91bcb 0x37a62cc85d69bcf 0x338a6f5c7e1018d)) (q (w 0x9cc6f38ded8422 0x175425286069bcf 0x133c2d189e69bdf 0x1da26f7c5711bde) (w 0x179c3954df180c6 0x18c42504df38bd2 0x3400386e89beb 0x4f433a4df78016)))) (q (q (q (w 0x2c0074df98282 0x37de3c08df69bf7 0x2c00680070ca9 0xb5417e4dfd8f22) (w 0x31660068c589bff 0xf644c689b108b9 0xd041a587bc931b 0xcf41a287bc9c03)) (q (w 0x310e0138c429c07 0xbba702c0270525 0x6a46d54e0783ea 0x381e1548e069c13) (w 0x231a705c4ff145d 0x8da706c8330b4a 0x9c3124e0f8196 0x176451985dc9c23))) (q (q (w 0xe5c3124e138886 0xd2404580309c2b 0x133c26585d48117 0x266c3e087429c2f) (w 0x19e462882ee8f83 0x18dc31987b28cf3 0x1b0424383429337 0x36aa70cc4310ee6)) (q (w 0x284270dc2c3034e 0x28462938bd70aaa 0x112a70ec22d0b0d 0x14840da4e1f87ea) (w 0x82417f4e21897a 0x272e0b589ca9c47 0x16c430c82650c89 0x3d441042658b5e)))))) (q (q (q (q (q (w 0x2f1409846458266 0x194a712c0f7178b 0x4c0bc45938b26 0xd62009c1d303aa) (w 0x5ec443417980e6 0x3ee07d88208ca7 0x4a447c0f3111d 0x1c82009c63d0c8e)) (q (w 0x97c177463d9a9a 0x389e15482ee8c8f 0x4ca714c25f1ab5 0x3d44f74e2b80e6) (w 0x16f62de82f09c5b 0x16f62de86190bf1 0xbc2487c90f19f9 0x17947084e2f804e))) (q (q (w 0x38ce0138e149c63 0x339a1d9c3b30959 0x38d625684a90906 0x4ba71bcb1f0686) (w 0x325c360412f8172 0x38e616b8886992f 0xc0416b8281110d 0x221a71dcb7105fe)) (q (w 0x38ec5b881ff03f6 0x10ae18a842a9c77 0x176271cc2d31c71 0x2dd271ec59d04fa) (w 0xadc7024e3f84fa 0x153c60387789c83 0xb7416f88869c87 0x391e01389829c8b)))) (q (q (q (w 0x24aa724c3430951 0x91c07380e3002e 0x18e417940178482 0x392e1bc83429257) (w 0x3512726c3af094d 0x17a47084d458c72 0x26d60e489b49c9f 0x208a728c5991939)) (q (w 0x208e09881330172 0x19125b9cb7312d5 0x2082729c12f18ca 0x394c411807701e6) (w 0x17a4719482398ca 0x39561fb81289ca7 0x12a4255843b19cd 0x39662f587769caf))) (q (q (w 0x26d672889b5030d 0x20b2728c5990c15 0x17fc2ea4e5b887e 0x397e2f4877a9cbb) (w 0x3532730c2d9110d 0xce42614e6383ea 0x1de219cc4d709b6 0x72c2a244c38a96)) (q (w 0xd2c1a68571012a 0x2b544b584ad127a 0x11bc4f34e658782 0xdfc0cd85709ccf) (w 0x12ac4e0844306fa 0x1de434183c1095a 0x1dcc0f681f503e6 0x39a623889c08337))))) (q (q (q (q (w 0x2702735c0611269 0x121e25584ad090e 0x2fca736c0f90261 0x11fc7284e6f8436) (w 0x25f623f897c9ce3 0x1de2730c2d51cc1 0x12aa739c1f50a92 0x82c3bc4e758782)) (q (w 0x12a472589c29cef 0x1b02725c4730956 0xaa41578e510912 0x39ee42284a89cf3) (w 0x39f62a884b309dd 0x208c36081431201 0x1dbc0138d550d46 0x208e3be87210562))) (q (q (w 0x17943b786391c65 0x7d42614e338e42 0x9c71987f305de 0x1c84158876f0c72) (w 0x95a261c8230e0e 0x1b4410482398e6 0x1dfa73fc12d1476 0x16bc71944c38986)) (q (w 0x16f62de86249c67 0x1b02740c6391c21 0x22a2741c46d1b2e 0x4d4341806d007e) (w 0x3a0c2de814b103e 0x1dbc31c8397004e 0x30439082b10bca 0x1a8c12f877f164e)))) (q (q (q (w 0x130e3be84c304ce 0x130c3bd8e330ef9 0x9dc44344c38efe 0xac431d45bd84da) (w 0xee41df4e338c72 0x3a0e31d8778877f 0x221a742c2271511 0x542743c213041a)) (q (w 0x9c14a82910132 0x35340f881ef05e2 0x15243838777033e 0x18e401387710a9e) (w 0x1dfc15885e50ede 0x20820a8c5730e42 0x2c9c73f80f51a9e 0x1a8c34182790182))) (q (q (w 0x50c0a4814b0d82 0x546261876f02a2 0x8da148ce630e0d 0x97c099829581ea) (w 0x1cc6b982f11ade 0x390c3ad86830742 0x18e41cb80270ab6 0x1c843bf82b10ede)) (q (w 0x1dfc14881510ef2 0x5460a887790e42 0x2c9c12b88651cfd 0x1a8c34182790182) (w 0x9c0a881490296 0x1dfc15885e50ede 0x1dd20a8c4c30e42 0x9c5a148659686))))))))) (q (q (q (q (q (q (q (q (w 0x2a22721c6391ae7 0x15644324e6f9cde 0x1dbc31c8397004e 0x390c3ba48658ef6) (w 0x390e1cb87790a96 0x1c1c731877b0ede 0x5443bf872110ca 0xa5409648658e72)) (q (w 0xa560608073025e 0x1dbc3bd8e430e41 0x33ac11f8ab49c87 0xa4c0308bf09cff) (w 0x17940fa802703ae 0xa543838e430562 0x95c12d821b02e6 0x1a8c34182790182))) (q (q (w 0x50c0a4814b0d82 0x1dfc261815110ca 0x5463b787390e42 0x1822149c8270e41) (w 0x2a9214ac2450482 0x23c431244c38ca6 0x21962d7877a8ca7 0xcea5f8c0bb1041)) (q (w 0x17ac31c8e43804e 0xd2c26f4e898e42 0x122a26fc8931bd2 0x224c6f48e510696) (w 0x3a3627e81da9d17 0x17625a1cb430ef5 0x2f442d285090696 0x3a461138b9a9d1f)))) (q (q (q (w 0x123427c4e93896e 0x18e41cb8e42891b 0x16c2de44f98ede 0x3a563b985991d16) (w 0xaa415786c10ca6 0x1c842f58027104e 0x2d0e0138b428ca7 0x209c15786c11ce2)) (q (w 0x39c63bc81f50eea 0x4d274bcc2b1549 0x9c3fb8e9980c2 0x353c01f88209d37) (w 0x3046b7881f026a 0x13f422285dc9d3b 0x3a743414e9f84f2 0x52c3608e9d8d46))) (q (q (w 0x307a750c1430292 0x1b043068ea38a32 0x124c15482af08c6 0x7d431c802705e6) (w 0x15243bc85550e0e 0x3a9639085530eb6 0x3a9e38385591d11 0x3a24741c54b1d05)) (q (w 0x3a2631c87211d4e 0x1fdc13380631d39 0x3a76390802705ea 0x13e639085eb09f1) (w 0x1de43ad81f51d39 0x3a9c27c854b0aae 0x1df474482af0d82 0x3a943bb86390e42))))) (q (q (q (q (w 0x312227cc3970ede 0x2a944498e89882a 0x391416e827702f6 0x17ac7404e458ef2) (w 0xe5c75287210eee 0x3a063b781510e72 0x26d474ec4630925 0x1dd47228e8111e2)) (q (w 0x13e42ac855b0eb6 0x1de439c876f02a2 0x18e45a149b58a9e 0x39425a1c7750e42) (w 0x1d6c4da8b431d3a 0x153c2ac855b0ef2 0x54427c83970ede 0x2b4c45949b58e72))) (q (q (w 0xce2569c2a9004e 0x8740a7863f0cd2 0x25045f98357043e 0x2b4c3bd88f10962) (w 0x7bc3bc854d0eb6 0x12e441381f503e2 0x1b943b8874d0eea 0x13e42dd85eb0c72)) (q (w 0x1c844da8707033e 0x1dbc0a88ea50eee 0xaa474182a90e72 0x1c844da87070c72) (w 0x2e320a7c7390ede 0x3a543bd84b112fa 0x16f46f4421f8e42 0x166466c805b0ac2)))) (q (q (q (w 0x8742468b8c8673 0x12c44a08bf306aa 0x1b0415783390ef6 0x1d6c0f881ef043e) (w 0x39c42af854d0ca6 0x17b437287710eea 0x1ddc390819f0bd6 0x182c2d28e9683df)) (q (w 0x1b047458e9d03ea 0xbcc3f282af04be 0x155c3bc875b03ea 0x67c0a781ef0a96) (w 0x1ddc27c89b50e0e 0x1c8401387731d4a 0x1ce43b78639072e 0x1ce43b78ea102a2))) (q (q (w 0x8ec1208254829f 0x221453e8aae82a3 0x1dfc31e873883df 0x14c429a83c6843f) (w 0x210c255861f1c6e 0x1b0435184890c1a 0xbd415482af04ce 0x18cc0138773104e)) (q (w 0x8bc5fd43399ce6 0x27042de88bc86ab 0xd5e3b9853b0a7a 0x130a27cc17b1549) (w 0x18ec38344c38b7a 0x1c84158862d0ab2 0x9c2a5833a8b7b 0x18f6390862d0bca)))))) (q (q (q (q (q (w 0x18f43bc85bd0675 0x1c8431685e5004e 0x399442d45bd8e72 0x153c2a48d4d03da) (w 0x18f63bf87390ee6 0x4ca329c55b0521 0x1a0c03986610dda 0x194c3ad8d4d03f2)) (q (w 0x1de414887210e72 0x53c39085bd0c7a 0x12a2148c7390efe 0x18f61db85bd9382) (w 0x153c383819b1a99 0x1ce43bf8291029e 0x39a4256419b8e42 0x270446946538956))) (q (q (w 0x1a0c32983b719ce 0x18f631e84aa8ca7 0x87c334c1f90ca5 0x1ce43b9819b0ef2) (w 0x1df20cdc291029e 0xef4422421f8672 0x39c2148ca750c7a 0xce63bc86371c8e)) (q (w 0x1ddc4a0c5eb0675 0x9c2ac855512fb 0x25f24dac77d0c66 0x1c84013854b0a92) (w 0x1c1a4bec77d0c66 0x384210fc9b5043e 0x2b4e39085eb0c66 0x14a4569826505e9)))) (q (q (q (w 0xaa415682ab0c1a 0x87c3bb819f0c76 0x26d4383897d0ef2 0x1c8401386e50ee2) (w 0x18cc0cd814f08e6 0x250210fc7390efa 0x39cc3bc87770a96 0x87c4da870703ea)) (q (w 0x1c84013877d0c66 0x17443f1421f8e72 0x67c15485a319f2 0x1ddc30686070bd6) (w 0x153c2a483570e0e 0x99623987210ee6 0x130a149c6370525 0x168c2d28b090a82))) (q (q (w 0xaa473c8a150c1a 0x1c842ad85550526 0x9943bc84730e72 0xaae0a7819b043e) (w 0x18342d18519018d 0x11cc1548e79142a 0x1de439c87210526 0x53c0cd821f04ca)) (q (w 0x1dcc03186528527 0xce42ab875b0fee 0xaac38382930eee 0x1ce4390802704ca) (w 0x99610f819b029e 0x181c2b385cd094d 0x1de2149c3571bde 0x9940f682930cd2))))) (q (q (q (q (w 0x1ce43b98473043e 0x355a10fc19b029e 0x3e4407426580c6 0x1dcc41382af0d82) (w 0x1ce410f84730c2a 0xa4e0cd814f0e42 0x153c42d84731ce9 0x11cc376880e8557)) (q (w 0x1c1c2ad875b0cc2 0x1de40fc81f50d06 0x66c10f82930556 0x66e0a787390ee6) (w 0x121a10fc1450d45 0x1a0a149c48313ce 0x1dcc31e8443043e 0x339c40c421f8952))) (q (q (w 0x4ec09f86a30d06 0x11bc23886c10636 0x1b02155c77308ea 0x207c341813f01f2) (w 0x39b2156c7731cae 0xfdc3608b151842 0xab4351844b0276 0xaac30f84a9043e)) (q (w 0x53e0cd814f0e72 0x8ec0b3801704a5 0x13ec1028a88802f 0x3984711419b84e6) (w 0x53c134826f110e 0xc041078e60840b 0x8160a7820505fa 0x1eda10fcbdf0545)))) (q (q (q (w 0x31e2155c5b30b6e 0x40c6d342ad8342 0xc1418484048673 0x178c2f087aa86af) (w 0x1a041d0868c8987 0x6ec371463b930e 0x178432b4035806a 0x19a62368a408ca7)) (q (w 0x348a371c6290f0d 0x1b96250849f0746 0x175c1f9834b088d 0xba434c46ed8bb2) (w 0x2c6eb47718d3a 0x83410989e29283 0x1ecc29887ac92fb 0x26d64758798930f))) (q (q (w 0x29063b285e70ed1 0x128a569c79918b1 0x7cc1324b438c76 0x2f7e2f387b084cb) (w 0x2fee39b80630cfd 0x261a62cc5e70f29 0x20da4c3c7b70bce 0x19626d3c8e105d2)) (q (w 0x1ce2233c46b08ce 0x2a92235c76f0c72 0x294c35c4dd782fe 0x39166a6876c9bdf) (w 0x75c17a81731379 0x391e27d85dc937b 0x1f926abc19d1aad 0x3fc07d47e58c72))))))) (q (q (q (q (q (q (w 0x399602b812481f7 0x39c60058c791ba1 0x37ee003800d1bf5 0x39ce3da85e50e59) (w 0x1da273cc5a30bb1 0xb7c7324e818bd2 0x1ed452c872c9ccb 0x2c416e81229d07)) (q (w 0x6360c6825a8163 0x1f8a74ac5af0ed1 0x16ac2ec47e3833e 0x50c0a586768b57) (w 0xaac432877c9d2f 0x1ed42f187a88557 0x4b6036812c90cb 0x3a863b2852b0ecd))) (q (q (w 0x2c003800d0cc9 0x3a9e0a184929d4b 0x3182495c1431255 0x1e8a754c2df05ba) (w 0x23c647887750b6e 0x28ea755c2e905e5 0x343314a3b81ea 0x1afa756c00b000e)) (q (w 0xf8c1ff4eaf8286 0x106c1d08a8d0002 0x16dc6b340018642 0x6360c680ea87c7) (w 0x18922cec59d0bad 0x15f42eb4a8d8fde 0x3ac62f4871a9acf 0x374a759c1bb1281)))) (q (q (q (w 0x1eaa75acc610bd6 0x3ade6f9872f0bd6 0x222c444821113c5 0x179c3bb4889858e) (w 0x179c3d74eb98ef6 0x1a0c64b877e9d77 0x1ca4248867c992f 0x1c7c2f587649d7b)) (q (w 0x1cb44d687309d7f 0xb5460c49ad8e52 0x67c3d64ec185b2 0xb5475a4ec38e62) (w 0x17ac3d64ec585b2 0xb5466f4ec78e62 0x17943954ec982d6 0x17ac2f187329d97))) (q (q (w 0x18d431587b49d9b 0x1cb40cf87a89d9f 0x19f43fb868a9da3 0x325e64b875a9da7) (w 0x1d7434280630fed 0x3b5e060825a9dab 0x215e06488e910ad 0x23a60b3816b0431)) (q (w 0x3b6663085e50df9 0x3b6e2f485e50f71 0x3b6c39985e10e5d 0x3b762d9876a9db7) (w 0x388a76fc36502bd 0x82c17d4ee18586 0x1ab40a487429dc7 0x3ab63cb8eac9dcb))))) (q (q (q (q (w 0x1daa773c2ab0c49 0x1cc2774c6a1084a 0x109433a4eeb884a 0x128477483a30d22) (w 0x9b41d34ee9893e 0x31e44a08aa0874f 0x1a0a777c88b1ddb 0x37ea778c6a3028e)) (q (w 0x51c33b4dfb8d0e 0x3a926fccdf90d2a 0x388a779cd53027a 0x10943dd4ef585b2) (w 0x3bac34d4ef78d66 0x1afc236876c9dd7 0x1acc20e877e9df3 0x3bf62d988869df7))) (q (q (w 0x6240ca8b111b8d 0x20aa77fc26f02ce 0x3b743ad482b84de 0x1dfc2dc87a69dbb) (w 0x3c0e20e86a89e03 0x3c1636785b30d81 0x1eca783ca1f15a5 0x1b12784c7790b66)) (q (w 0x3bce7798d53027a 0x17ea785c1511549 0x17e22fdc76d1d42 0x197e3bf877d0cbe) (w 0x47c09283fb0165 0xfee42989e2824b 0x3b2a786c20905f1 0x278c4594ecb9d9a)))) (q (q (q (w 0x2fd416a8ec11e1f 0x111a788c5991ca2 0x37a44498b4f0a0e 0x286c29089269e27) (w 0x2457a80a30462 0x111c7608b4e9e2b 0x224c376834b1ca2 0x1cb278bc5991bd2)) (q (w 0x25ea78cc7a90bd6 0x3c6e2a583371802 0x1ee2704c2c31c11 0x1eba261c4c31d76) (w 0x1e7a75dcecd1d96 0x2ff2765c7290bd6 0x3b3612d8413004a 0x341c78ec4e90b19))) (q (q (w 0x359e26e8d669e3f 0x3c8668a84e10f79 0x13ba276c4ed0825 0x3c842e682510812) (w 0xf6478f8d6718a6 0x3c7678e82549acf 0x3c7e18883f514fd 0x147c3ff83f908b1)) (q (w 0x1ef2790cc730b0e 0x161c27387ff07ea 0x1ffa791c3d918e6 0xfe45114f1f9e3e) (w 0x1ffa1fcc7ff062a 0x1f242d647ff8f92 0x9a44f18dd89e4b 0x3c3616b8f0c9e4f)))))) (q (q (q (q (q (w 0x36022c4c3f50b11 0x360678682fd05a6 0x3ca639485b10e61 0xcc00c834d0821) (w 0x3cae18a844e8033 0x28f60b38a3d0a71 0x12e26ecc2691bb1 0x9cc4bd8f2d89d2)) (q (w 0x3cbe116825713e2 0x3c1e37e8f071501 0x3cc62d785b10f45 0x310a799c5b50f6d) (w 0x16bc3484f358b6a 0x9cc36e8dc69e6f 0x1da41d1868e9e73 0x128c1d08ef89e77))) (q (q (w 0x3cc43124f3d893e 0x1ccc0cf87ae9e7f 0x1e9479a87b29e83 0x3cd639887bb0f6e) (w 0x3d0e5d881851151 0x2bd45d88025109d 0x375e0b38dd69e8b 0x1e927a3c37308bd)) (q (w 0xbaa799cf311e66 0x174c2774f498446 0x3ab45dc8dda9e97 0x3d3e79986249e9b) (w 0x1eca7a8c4c30c49 0x3a543b54f538b5e 0x3d562da87a09d2b 0x16d43b44f578f62)))) (q (q (q (w 0xcac2084f598ec6 0x3b8e16c8ee29eb7 0x33a272cce590e41 0x14f410585711002) (w 0x278c003891e9ebb 0x3d7c16c8f5c9ebf 0x379c6508c011d22 0x133c6294ca18a96)) (q (w 0x67c6ee4f5d9942 0x3d8e1ec8ecc9ec3 0x334a7b2c4531555 0x25b2669c00b000e) (w 0x359c12d496d85aa 0x37a427f84e31e2e 0x139c5cc844e9acf 0x2e662078413067e))) (q (q (w 0x196a1d6c3ad19bd 0xcfc227465b85b2 0x1ca2227c40f0826 0x96a655c7311956) (w 0xc0c5444807900e 0x25b4119430384aa 0x14dc2d3865a92db 0x36bc0ab45a785b2)) (q (w 0x286c4a08af504de 0x157470485211d22 0x8b415080451116 0x3d92290c2c71b56) (w 0x62463c465b837e 0x222c678825704b6 0x9bc7af4cdf858e 0x286c32d82a09c13))))) (q (q (q (q (w 0x196e163822d1b56 0x3c5e5b882d71d59 0x8e01184090661 0x175c2be855709de) (w 0x382c27f825b1a0e 0x67c615440982fe 0x382e0e282189857 0x2e527afcedb0c49)) (q (w 0xe227b2c8e90492 0x7dc31281d709a6 0x23d455a8aa49ecf 0x3dae11d8a889ed3) (w 0x1eec3b680010f4d 0x179437d87590f6a 0x3db62d88a588df7 0xb8a7b7c02511dd))) (q (q (w 0xc0441e820f1d0a 0x35dc5524e8585fa 0x2fcc3454d779512 0x2fcc3cf4f718cfa) (w 0x35c461f4f738e52 0x1aaa61fc7b10f52 0x137c5d747f78fee 0x259c7884baf84e2)) (q (w 0x37a45d784ff09fa 0x397c3904baf84e2 0x3c7400586f69e23 0x154442988971e92) (w 0x2c440bf822d04ae 0x3d242748cda912f 0x3c762a8822d1622 0x55466d8e1b1831)))) (q (q (q (w 0x15445888a3d05d6 0x30bc55e42eb845a 0x1bf255ec4c3175a 0x3dde5698f758bc2) (w 0x1182752c6c51d49 0x2a2249fc45f127e 0xb1c445896518f2 0x3de66db8ce892cb)) (q (w 0x8446308e6f1ba5 0xbf418082a905ae 0x1dda737c1cf16ea 0x3d8a7bdc79f0b72) (w 0x124477c4f7d81aa 0x3dcc7b88c970dca 0x86c6fc854d1efa 0xfec1058b950552))) (q (q (w 0x39bc61882270b76 0x152c0e785491d76 0x15347be833a8dcb 0x152475d854b0dca) (w 0x25160b289448dcb 0x1c7c390841d1491 0x19f4013854d1efa 0x1b94013869b004e)) (q (w 0x37e46188227128a 0x152475d854b1cde 0xd8c43d46e5839e 0x1ae46728730992f) (w 0x3396013869b0e66 0x2dd418082111aed 0x8fc2b485d69cdf 0x251c6bb823b05f6)))))))) (q (q (q (q (q (q (q (w 0x251e0e78e6f1862 0x339477ccf331ebd 0x73c7378df9128e 0x2d0a372c54b0dca) (w 0x1fdc34d49478aae 0x15447698947028e 0x96c06a8d1d03da 0x3d40998061092e)) (q (w 0x5fc2048301185a 0x1fde0e786e516ce 0x19f43988cad0e59 0x1fdc656c0270d36) (w 0x73c3728b670812 0x1ab420e87788fef 0x1b942048b6699cb 0xea43654409839e))) (q (q (w 0x3544034e6f8cee 0x155c5a184151a3a 0x37e437284970812 0x25c439644098fee) (w 0x9c399867d0d72 0x3d40bb81328fef 0xb5c2eb8cef185a 0x10c53b417785fa)) (q (w 0xd4461680f50266 0xf2419a81770892 0x5a40c984090aa6 0x96c06a80d10a72) (w 0xc040ca84970312 0x5de0e786e516ce 0x30b419ac0f510f9 0x2d9c0c481770aba)))) (q (q (q (w 0x73c37284090602 0x1e842dc877882ef 0x1b1c2dc86c086a3 0x1c8475e871e8793) (w 0x1b942a98b428893 0xf22403c1771bf2 0x107439048d991b2 0x236431249718d36)) (q (w 0x201c77d89710bca 0x3df4372863b1bf2 0x201e20481770aa6 0x201c224c0270891) (w 0x201e2a984091efa 0x39ba46cc1cf0ab9 0x1ed2677c4a314a6 0x1cb2501c6931406))) (q (q (w 0x280a75ec67d116e 0x252c7374a0399de 0x107436044998932 0x1264250846d0d2a) (w 0x3bec4b885d90b1e 0x3aec6fc8a03082a 0x26fc4a188ee8933 0x35412d8ceb1246)) (q (w 0x89c37288d90932 0x10240e781771862 0x34745014409900e 0x1ed224ccdf9092e) (w 0x250e3498f4112c2 0x250c67784151409 0x126406a825b02e6 0x5dc6fc86e50812))))) (q (q (q (q (w 0x5dc6fc87f7100e 0x258c0d841778dca 0x3da46568ef88363 0x73c5ba8b671bae) (w 0x3632204c1770dca 0x3d3c7b48c3111d2 0x371c7b285d68fef 0x1ae4334872c900f)) (q (w 0x250e01387330cfa 0x17647b284e31549 0x73c4038a03082a 0x5dc37284091bf2) (w 0x252e6fc8cee900f 0x1eec3da83a91ab1 0x252e6fc894b0d26 0x354208832b1dd1))) (q (q (w 0x3bdc64f8d1d08da 0x125c403894b082a 0x1fdc37284091bf2 0x5dc76d84091286) (w 0x21ea0bbc1cf0dca 0x4d407a84099aca 0x37e450146e58262 0x1b94068887a8fef)) (q (w 0x201e71686e5964e 0x250e43d81851859 0x36745d4856d10f5 0x19b423688849297) (w 0x221632b88350cca 0x22120bbc94b02ed 0x1b6441a8665056e 0x252e06a8134910b)))) (q (q (q (w 0xfc20449619996 0x35bc0608131026a 0xc0400b88388813 0x20e6060840905fa) (w 0x39024b1cb2710f5 0x1b6441a86650436 0xfc0778d9d04ae 0x102476d8131026a)) (q (w 0xfc41c8d4f12c6 0x5dc0608131026a 0x56c1268c7282ef 0x35bc0bb82731cda) (w 0x49416b8dd88813 0x4c4099824d0072 0x35bc138826901ea 0x258e0688e6c9073))) (q (q (w 0x10260bb88390812 0x31ca41cccab0d35 0x9cc2a4854b0972 0x10243fb497182ee) (w 0x9cc13884971a3a 0x25c45014c3182ee 0x125c06a824d1a3a 0x9c42048df904e6)) (q (w 0x13ac2c4497182ee 0x19922c4c413089e 0x1a5c3368835148a 0x152c477825d045e) (w 0x37e41378273039e 0x25c40bb82710812 0x9742c4891e9407 0x22a411783dd07d2)))))) (q (q (q (q (q (w 0x125c0e78a031862 0x25c40bb827304e2 0x280e75d86248b13 0x37bc3994a458a92) (w 0x152c3f98a45004e 0x37e413984971a3a 0x29160bb82710812 0x314c1ec854d1e3d)) (q (w 0x152c639c5490972 0x29160bb8273148a 0xf6408588eb1319 0x16244b88c31193f) (w 0x16042774589948a 0xcbc59c85d312e3 0x9742a58c3108fa 0x16240688177030a))) (q (q (w 0x1fcc2248624948b 0x3aec2a68c730893 0x24cc5a74c318a92 0x125c1ec8d8b089e) (w 0x26fc1fc493381a2 0x24cc25c83d918a6 0x3445228c310932 0x5dc13982710b12)) (q (w 0x19bc45444098812 0x26022c4c03f0102 0x22a2337c00511de 0x58479349339b6a) (w 0x24c4522c85d04de 0xca618cba90ada 0x24e04680930692 0x10221a4ce110db1)))) (q (q (q (w 0x287a204c1771862 0x19b436c8835004e 0x23f43984cab8cae 0x9c34d87330e5e) (w 0x3b6c2a6844891fb 0x232e16b88ca8893 0x35409885890269 0x31840138f06995b)) (q (w 0x4cc01c812505ae 0x33be6b78cab01ea 0x32b468e854b0fee 0x9a424b81cf1766) (w 0x5dc137827304e2 0x102422487f78812 0x4d2224c17704e6 0x3543378d8d981e))) (q (q (w 0x12644b18cee9b6b 0x73c3fb8db50892 0x9bc139827104d2 0x582224c40902ee) (w 0x38b465544998196 0x2ea467747f79ade 0x24c1048f0699df 0x221403381330076)) (q (w 0x33bc47e8ba91262 0x1024134826f0892 0x5dc12f827104e6 0x1a44031876a8077) (w 0x5de6f8868e8127 0x772045c0150115 0x73c3e041dd81aa 0x112606188508813))))) (q (q (q (q (w 0x3aa23e0c0c11391 0x1e44385485185a2 0x221624a8c448e17 0x169a4e4c2c71d89) (w 0x9b436e45a782d6 0xb9e05282e68dbb 0x3732481c5b31205 0x88c52f4c458502)) (q (w 0x254e315895294bf 0x1f2a0cdc5030335 0x2455e47cb85d2 0x12062408acc957b) (w 0x2a7a566c31317b5 0xfac6c74a9f82d6 0x33be0828d2697b7 0x2fca33cc0270cf1))) (q (q (w 0x90400b4bf38bd6 0x1236262848c802f 0x171a24cc0d10931 0xba417744c58c62) (w 0x349e1398dc68b8f 0xa8a1f1c5e707c5 0x23d455a4d8f88aa 0x371e47a8e7e956b)) (q (w 0x30fa6e6c0271da9 0x16c40004c3f8b62 0xe0618983808003 0x120255ecabd1db5) (w 0xd1456644818b3e 0x76613481d8959b 0x28426a2c0271a89 0x219461f4a118a6a)))) (q (q (q (w 0x631a800090cb 0xf2a61fc0431845 0x335431243cb8622 0x37c606a89849bdf) (w 0x2ba4752852b12a5 0x130c6e98ead0dfa 0x32a60688ca892a7 0x21963d988650f41)) (q (w 0xf841f68315160d 0x35c448143ed920e 0x2c1e35687b30ef2 0x198c41a89110cad) (w 0x1992488c66d0ce2 0x24bc03387c1027a 0x39065d481330262 0x3382737c00b1285))) (q (q (w 0x24bc00d8c3f1952 0x338608681330262 0x290c51e4e7f8076 0xbac43d83370212) (w 0xbae5938daf045a 0x16ec44b8ac50601 0xec0e78e7f05d6 0xbfc0e18218866f)) (q (w 0x3dc1628d6f024a 0x225e138826904de 0xb0c6d581bb05fd 0xcdc73f822d1bb2) (w 0x261401d43378076 0xa7a01dc33701aa 0x31b40e281b51112 0x250219bc2c71e92))))))) (q (q (q (q (q (q (w 0x31ac7764889837e 0x8d419b826f04d2 0x222c66b82fd05fe 0xcde01d81cf058e) (w 0x18ec4268543012d 0x127c231845d0946 0x8cc6d2815e812f 0x31ae0b3810b020e)) (q (w 0x41c63580d102bd 0xcdc10780970216 0xec17e82d90602 0x4cc0778ddc812f) (w 0x31846e98075033e 0x3adc04b8b671e9a 0xb5415481cf066e 0x25e01d82fd05b2))) (q (q (w 0x105468e80c115ad 0x4644b64ad78602 0x3040988253013a 0x6240c98df910de) (w 0xb541808a4f041e 0x30474d409d85fa 0x2747798c611ba6 0xb640f68ad7012e)) (q (w 0x293c17e830105aa 0x73c19b803b092e 0x1c1d4800e812f 0x219c756800d0016) (w 0x127c25184631092 0x25b67088c608753 0xaac1d48c6b9dea 0xea624b8d1d1d6e)))) (q (q (q (w 0x369633e81470d35 0xea46358eb71c22 0x25c137826904e2 0xaac19b803b1d6e) (w 0x29e42a98f4c812f 0xc0419b80970b4e 0xb540e7849715ae 0x94a1d4c03b05fa)) (q (w 0x86c61b4a7982e6 0x3bc09a8e0500c2 0x390401385e90182 0x2d9c6308ad31de6) (w 0xb540f683a9013a 0x293c17e83010552 0x25c2d38337039e 0x393c569409d8076))) (q (q (w 0x9bc13483a998c2 0xec04b85a7013a 0x377a04bc2ab066e 0x67c6ee80ef1722) (w 0x7b41088c611ba6 0x3b8c18082a905aa 0x23344b6409d85fa 0x3adc04e826f04d2)) (q (w 0xec15580970a92 0x8947374097866e 0xb544748d6a813b 0x62404e8d76844b) (w 0xc0416a82d9154a 0x25c13988f5046a 0x25e01d81cf066e 0x3af204ecc9708bd))))) (q (q (q (q (w 0x17ac68442d59c86 0x18c2d98682866f 0x1a422d3cedd0126 0x2a025c8c6830b66) (w 0x7dc6ef4c379dfa 0x325e3bb877918d7 0x16cc3d98c6b0f59 0x22342d38b91192e)) (q (w 0x335c0dd81b4992f 0x34261638dab05fe 0x73c01d809705aa 0x25c6848ebd066e) (w 0xb564a381cf0076 0xcde68e827115ad 0x38424a3c20f1a2d 0x345e6308ad79d6a))) (q (q (w 0x3b5a6ffc2691bfd 0xc045b38df90312 0x70c4a74e41949e 0x37e416d82ff0432) (w 0xb54720826f04e2 0x73c01d8497066e 0x1fcc4158d1685ab 0x37fc16a88cd0a96)) (q (w 0x73c01d80971a12 0x318461b8ad685ab 0x342416a8ef5128e 0xec6ff8097039e) (w 0x8645538be485ab 0x9c46fc82db05fe 0x18ec5a18e4104de 0xb542a483370aa6)))) (q (q (q (w 0x253e0e784970076 0x19540a6864f0001 0x3ab43378ddb0ada 0x81477a89471502) (w 0x1524290894f1752 0x73c16a85510aa6 0xec6ff80970ae6 0x2ebc6b384de8003)) (q (w 0x9cc6f388f50602 0xec24b80970002 0x222c7048cde8003 0x328454f4097858e) (w 0x3d242a5809702ca 0x25e2a482c71116 0xbfc0e28ccb16f5 0xb1c636890d05fa))) (q (q (w 0x9bc6ce414d9bfe 0x35409a8db5181e 0x113c18c800c85ab 0x2ac77a894704e2) (w 0x2ecc7a185891b3a 0xfc6ff814d05aa 0x53606a8131026a 0xfc6ce8d651151)) (q (w 0x162606a8131026a 0x4c409a803f1265 0x2e64337493381aa 0x3540a6893307ba) (w 0x5362c4827104de 0x1624137854b1b69 0x233404b8c191eba 0x9bc06a8dff029a)))))) (q (q (q (q (q (w 0x42c482730b12 0x60e784970076 0xee3c587cd0b85 0x2aec042811516c9) (w 0x1d742688add00c6 0x16440e787bf0d0a 0x15443c285570a56 0x1e342c886c30076)) (q (w 0x3844391403b8f16 0x4560138b28812f 0x1e0c0a6c0631109 0x154c2a8875d09a2) (w 0x45634281150f0a 0x170e39483210e3d 0x16a425387c918f9 0x1f262398a1512aa))) (q (q (w 0x1f3634785e90cf9 0x253e35785e90d35 0x2a9e3c285510f05 0x2aee35585eb0d35) (w 0x12c428981d109ad 0x7462f0852b0c4a 0x1e1c3c58337155d 0x1e2c3c4878d0b22)) (q (w 0x1b0c09c803a866f 0x225c17e403b8d0a 0x1e1c0e7803b058a 0x36744a1403b8002) (w 0x347401d86a489af 0x42426b403b8002 0xec06082710262 0xcdc3c187890556)))) (q (q (q (w 0x385201dc001039e 0x1e243c685e10556 0x401d8723004e 0x24bc03386e88077) (w 0x2ea449d8ba90266 0x225e1348cdc866f 0x2b5e4158b691bee 0x2b5c3918d730f05)) (q (w 0x152c00087890002 0xee00083370076 0x26620e8c4f303a1 0x2b5422543379b36) (w 0x27cc1e38999895a 0xfdc58a815e95af 0x2ca6254861f0896 0x8cc12980d108ea))) (q (q (w 0x23a40c482e31ade 0xbf41808b670382 0x73c670803b1706 0x2dee70887329687) (w 0x310c39481d10e55 0x3b6c1558f3516f6 0x6c0b041d1960e 0x4cc098892f160f)) (q (w 0x6ec4e7845506ca 0x1c825bdc2191c16 0x2c1c0984b999a16 0x11541b2866f0266) (w 0x245c0de81c90a4e 0x187c23a8b7b05fe 0x2e0c0e8855315ae 0x12ec67081cf0076))))) (w 0x7465a1826f04be 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,869265103337013295),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,95663820357678),(9,16949685340738325224707203461143658530),(11,851279845644222608),(12,64986588856281901023961222),(17,119310837670039),(19,516155),(26,869297544769151130),(29,5111781311527983687357575958609967),(45,1139544862318100653),(46,76472675504789025985822864),(50,4464634536725028732953),(53,9298240000218438680622),(56,7933036814230610911367),(69,114910240563337),(73,9150512881256066572303),(75,67706708663742484169097310),(78,8117499738720474120326),(88,9335043392731394293913),(90,1581151),(94,13892796561),(99,1089992070465749194),(118,8154433764214355206280),(125,7896048723000072126550),(138,37221304865908887819980185932336160815),(140,121508115734677),(141,626472924476876542457211945160),(146,56826155056903920744022156),(150,84672462856327),(151,86321931640974),(166,3800421136337515962385),(167,117660630597718),(168,12685058214),(169,6494033123002691993736),(170,91819019944070),(171,94018043199622),(172,98416089710726),(173,124804368777350),(174,14905419600110310195234),(175,92918531571846),(176,95117554827398),(177,99515601338502),(184,133603280773274),(187,8929151952371149299727),(188,102816082534545),(195,1139547611231781084),(198,972878685924434070),(205,9187564044323611099313),(216,102266259734699),(217,1053944579064430763),(218,1053937981860438154),(219,1053944578930204810),(232,2810231495336859307104940449922287066743029807),(236,869297544567840935),(237,1139544861445783740),(238,14429863999),(240,56826413437433838415724686),(244,12953551029),(247,557110801074918627490304679996),(258,1139528365952344150),(271,623979815139061685968404971674),(272,4464634545523806371905),(274,9335133471322622247056),(276,1121529913046163637),(280,1094477525197996179),(281,1089973376486105234),(282,16711688380),(283,101166815002762),(306,355820107844632593),(326,11745280139),(328,1139547610225057937),(329,9187564041576979865757),(330,139104060121269),(341,136355683942519),(342,8412557569159909957800),(345,563016481123033141),(362,8929260077800171716782),(371,103366643605651),(373,76171477315263022818066606),(385,8486371572000918749358),(390,15101198493),(399,1040450275608486035),(402,12885680192),(403,1121523315238314134),(406,968391031765778567),(408,977398780709625990),(410,13892821131),(411,343045836589446462534247928774559422414873),(412,1026923530787553437),(413,74961887282221612415041598),(417,1026944424662892697),(420,460557825498482313298187305054),(424,1080990368768385136),(426,16309305491),(427,531476438915244054),(428,12550643854),(437,76473745663681218561597640),(440,1026942225639629000),(442,111611974123661),(448,132506252288153),(455,8301953677456122576942),(456,117661569761375),(457,1053959974374162527),(458,7933032281490435760271),(459,1835103),(467,139104932790453),(468,599219200706338711346713903198),(470,9335151511563211866289),(471,1026944424327389391),(473,123709555335313),(479,1085492868750647441),(484,1035945572509343772),(485,1008923428546789520),(487,626472622208501129055070486728),(497,4243233078744013488178),(498,12349300883),(499,972895730502123655),(500,133605160050835),(502,73148646126795141430788234),(508,76171477324292763604861113),(509,6789212565475876470904),(516,1080969473349263407),(523,1026944424864284879),(524,139103322177744),(533,1089994819244777677),(538,4908907690333666459953158031581330),(548,118207634554904),(550,1433739),(551,74961665925842512922214550),(555,1090000317541171405),(562,136904298856649),(563,123314123386407213708361757),(564,8929282598548698480847),(565,1008923977161121878),(572,125359158263965),(574,127008090284167),(576,76473524289237686672859340),(579,1121521666642018461),(581,1139536064882999453),(582,307042983687456028022492430370),(584,3800466176182080364561),(585,508960090381475872),(588,11611070602),(590,1163403),(601,16242262243),(602,9334975834338937225364),(604,15705358563),(605,16242229475),(606,1859759),(608,136355885244595),(609,138554707361915),(610,4464643554371925901368),(611,1121529913046376658),(616,8265069165717538734161),(619,15503655050),(623,76473745663680668939780273),(630,1040449725516800150),(636,8929061902373264679081),(644,1080992019110232232),(645,74962293209714411527602344),(646,1117024664621293736),(656,626471110977417104378851451054),(658,7379494858986439647366),(662,62871522186870151340761227),(663,130307833077937),(665,129207180632271),(668,106114818842790),(671,1085495067303846033),(673,1080994218401956012),(674,1135037413930541228),(675,4353895520541424107599),(694,1187979),(695,783705505234690097),(708,1761464),(713,1002769215217660021804796280898),(714,963883579619401744),(715,11342651527),(718,1121529913448792245),(723,74961296950391252581736463),(724,1117027414004367540),(725,76171514087164425658630323),(726,1135043461982617780),(734,1121521666642116812),(737,8486430117690052501562),(739,4722659249834531618863),(745,131957033476281),(761,139104395993295),(765,5111761502068839011908662646652988),(766,9335174029561080512725),(783,15101296841),(797,1080977169931051089),(798,1121521666642116753),(799,15089887040847405711394),(800,9187564044322335940742),(801,3318043),(802,7895913608963064643670),(803,6825871803763126665264),(804,11745312907),(805,869296444586426414),(806,14429667470),(807,80273610948675),(808,9335174031210213744855),(809,8928881733096315003003),(810,1035908187906162790),(811,1089951383434608754),(812,15052993570294320398402),(813,9335147000264251629741),(814,133605428011155),(815,5111781311527614365127498734944316),(816,11745280145),(817,1080944184179867760),(818,702641815480746012),(819,9187568545176607203530),(820,4612194978515822813201),(821,139104060383445),(822,1116972981198831736),(823,126455515512979),(824,1053922586415644778),(825,136355885326525),(828,76171181365643983679062064),(843,684627416971264024),(858,1026926830597578927),(873,1099011915244781735),(874,9335169527061703000269),(876,837749804301860922),(877,132504104698025),(878,136904768397462),(879,9335137994166656245969),(881,1080987064529297504),(882,133603012092042),(883,136905574113449),(884,1008886590141939808),(886,75264635291046463315312792),(888,4464621029226963206169),(889,463919145969926223),(890,626471412470831097305934168220),(891,116009685147786),(892,842258352536895622),(893,23021416407075630486450655981656936442328882274363),(894,1135006073687965820),(895,102266259095598),(901,8486371567602402451558),(952,864786796167815192),(990,133605160050886),(991,8264925050529462878257),(992,10134568984),(993,508960089509019718),(994,64878166204483),(995,125359158403281),(996,5132063721132225748185070303608976),(997,4722659247634904252433),(998,1089973374069727248),(999,38689795484596856347164689),(1000,1139536612692541596),(1001,8523422688884410425519),(1002,1695883),(1003,4722915988551550877758),(1004,752166015937077346),(1005,6789203524736953147490),(1006,129207381934287),(1007,11946606649),(1008,1026940026280878283),(1009,55615089189745076604370991),(1010,34155733365231638236487712),(1011,8855139778499468304443),(1012,1204366),(1013,11946606631),(1014,4169401061505165893649),(1015,105565599940671),(1016,126458199482487),(1017,136354878636151),(1018,1085492869623152855),(1019,623996742129709653085498949726),(1020,102266258858047),(1021,1094477525801844870),(1022,1013430876934627531),(1023,9298276040563148579001),(1024,118211527385238),(1025,38690090871220856651710520),(1026,4612231016111619637304),(1027,133603012092049),(1028,139104596893867),(1029,38690238206454625577926688),(1030,995401079087431744),(1031,125359426863258),(1032,1121523864993988761),(1033,1139547611231568050),(1034,851266649557827642),(1035,16980386000),(1036,123709018415257),(1037,14429667481),(1038,626472924366164552817562976456),(1039,1261721),(1040,963850593868234838),(1041,9298276039463032733846),(1042,761192459732680840),(1043,4722659249834732945440),(1044,136904298733721),(1045,16174817449),(1046,132506252411081),(1047,86322065752122),(1048,1008911882130563130),(1049,138553499058305),(1050,1134987379708313724),(1051,864771402066083904),(1052,614090803521065521106926387256),(1053,9298028310144627409052),(1054,12953518253),(1055,121506236194840),(1056,1139536065151566031),(1057,1139536065151492249),(1058,1139536065151606984),(1059,963883581632667694),(1060,139102986444973),(1061,914336286801248320),(1062,139102114128026),(1063,73148498426724169733521542),(1064,1139514620849135674),(1065,15369437304),(1066,1080981572138434655),(1067,65289927314005957083865224),(1068,1013423729169449105),(1069,7896071250343319298097),(1070,125903880405126),(1071,7822338331537795268742),(1072,5111721869851849879584009670328366),(1073,1116977929001156728),(1074,623996742129952889802278699058),(1075,16980418780),(1076,1139534415347220690),(1077,1135043459901522039),(1078,8486335537155981230144),(1079,106113140949128),(1080,106115489980589),(1081,139101174358189),(1082,1139536064883097800),(1083,113811198787734),(1084,1117015867252465760),(1085,101164868780166),(1086,13892796555),(1087,123709555384477),(1088,9298028306845622304814),(1089,139103322210458),(1090,463918595744325646),(1091,963869287847886934),(1092,1067478468093370536),(1093,16980418748),(1094,1117010367815278650),(1095,10537345171),(1096,12550611091),(1097,1139547611231617208),(1098,103366643761291),(1099,12953542837),(1100,133606032556210),(1101,16309330098),(1102,846779546229497995),(1103,12550586510),(1104,118761685434515),(1105,864771402401169472),(1106,1035929630799093894),(1107,78624410157102),(1108,82473171107974),(1109,96217603424395),(1110,102816082477195),(1111,1117025761380720704),(1112,1089988770453708864),(1113,1139547611231699122),(1114,11208409222),(1115,4169401061505165950993),(1116,139103322128538),(1117,136352327803005),(1118,9335174030110500782264),(1119,1139547611231748312),(1120,136352327802993),(1121,138555109933185),(1122,136355549806721),(1123,136354475802753),(1124,16980385993),(1125,132504104575133),(1126,139104395731117),(1127,954867036932235413),(1128,123708011389064),(1129,15101264085),(1130,120960373612683),(1131,1134992872366907451),(1132,1080992568866095151),(1133,8486340029205837258813),(1134,8929061886975671803965),(1135,9297942725251046023214),(1136,783706608773414958),(1137,1121530462131003561),(1138,927821796849270862),(1139,8634085096041432768608),(1140,1080963428250927248),(1141,16309330130),(1142,4353868498943659786262),(1143,1035923583082487942),(1144,133056343752823),(1145,4280162597888548397106),(1146,16711983288),(1147,102816686481555),(1148,9150593984535890436142),(1149,8486304010308785717382),(1150,623996742129709650333498073144),(1151,10537320590),(1152,4611978786491785805853),(1153,4722911482202070384665),(1154,12617998514),(1155,1053957775351300234),(1156,440756829941709134368380616792),(1157,11476877451),(1158,14429937811),(1159,544750140360461448047842189410),(1160,343045836833112709593250365733031795179612),(1161,1026938926702100680),(1162,6604483882421530288226),(1164,3505174140419945242649),(1165,1135037413930401964),(1166,139104060407869),(1167,1035925782508257414),(1168,102816753819802),(1169,134704335896755),(1170,1761427),(1171,8966171564951662182538),(1172,12550815914),(1173,3578961118364319481885),(1174,32342270848831749764554766),(1175,1261715),(1176,147),(1177,16309215378),(1178,1286286),(1179,563012083009683516),(1180,1089992070465708237),(1181,123155705282656),(1182,1026944424931434696),(1183,9298167931629888307354),(1184,1026919682631098536),(1185,127005942235274),(1186,623994624701744423106663227548),(1187,12953395345),(1188,14765670587),(1189,1761422),(1190,1089988771796639898),(1191,1089973374606598168),(1192,13892763783),(1193,41875712504042078807922961117080682593),(1194,1117027414004408500),(1195,9187505487634125914247),(1196,38688024583653332080656413),(1197,3505174140419945242641),(1198,1121521666105204940),(1199,1139544862318485724),(1200,14429601937),(1201,1286279),(1202,626470506145405771957895807144),(1203,139103523545288),(1204,1139536064144818376),(1205,1085492869623152852),(1206,460568102622480757045752414302),(1207,120960373448851),(1208,73450803871286449283686566),(1209,139104060407989),(1210,76473708765686722736128212),(1211,128107534688406),(1212,1103514963975757970),(1213,9298276039463032807609),(1214,8892357563211104788625),(1215,126455515340934),(1216,1360019),(1217,6973445756352802979872),(1218,1532054),(1219,76473708765687265444692080),(1220,125359426830543),(1221,113809252540462),(1222,1094500068206264470),(1223,837754752104185914),(1224,8633918497494601515146),(1225,8006823787225169404044),(1226,1139544860908855483),(1227,1080959577744744497),(1228,9150598488137800417432),(1229,136355549028417),(1230,9039481123398356762680),(1231,129205501804608),(1232,8412728726839155613899),(1233,68917073721256414755258518),(1234,133605092835482),(1235,129207717478605),(1236,7084252354570109820987),(1237,601702334265841999153923293240),(1238,5030631862444568640833098671931448),(1239,118211594215559),(1240,8412710711340798935190),(1241,8634044596633558212746),(1242,15369650290),(1243,1103507267595632840),(1244,1026944424662982860),(1245,8412728725739308417174),(1246,371420699810197729753899991054),(1247,968389382498336903),(1248,1121521666642092236),(1249,9335169527061367455961),(1250,37783433413511580656353362),(1251,75264635363109006095352008),(1252,9335106449725394845819),(1253,1116998273120706712),(1254,1139543762403958971),(1255,1090000867967975594),(1256,125359426871496),(1257,8412728725738905714838),(1258,1121515066820534441),(1259,129206710386827),(1260,12953493680),(1261,563009333425307708),(1262,9039899997201130422428),(1263,62871522186868501603516555),(1264,97866602373255),(1265,1026919683100868776),(1266,118210050506886),(1267,1085492869623087313),(1268,36876591452328371157786706),(1269,9298280542513307254996),(1270,1761434),(1271,10335953035),(1272,133603213492374),(1273,1117016417008984216),(1274,125908444364895),(1275,1026944424864284875),(1276,38688024583653881836445721),(1277,7896134285344537362527),(1278,133603213525146),(1279,9335151509361906786461),(1280,12953551017),(1281,76170960549688041431351358),(1282,133605160050838),(1283,139103993176218),(1284,133605831188693),(1285,133605831123098),(1286,38690090632502035968401433),(1287,4722659249284238778385),(1288,76473229078266168074403995),(1289,4538335941879778246681),(1290,139104597319868),(1291,136905573990569),(1292,118211594494102),(1293,133605831098555),(1294,123709823754385),(1295,563016481593081918),(1296,1121520016703504534),(1297,1053963273178300620),(1298,9335174027361922941128),(1299,4464404833902378024992),(1300,4501537040869876047934),(1301,563012083009732682),(1302,134702725243050),(1303,1121523865061171369),(1304,62871522110316104501043340),(1305,134705812611288),(1306,38690090871215907842564121),(1307,13892763793),(1308,134156727894203),(1309,86321730297995),(1310,76171477315285563209040041),(1311,102815746965565),(1312,1089999766509543502),(1313,1094503914617913483),(1314,76171292622637903555674246),(1315,95667913965614),(1316,3579064710501799034897),(1317,8154037394664548139040),(1318,1035925232752582790),(1319,139101174431901),(1320,36573806464478319221088278),(1321,38690238350587407785787421),(1322,92919873872022),(1323,3579091739248066830368),(1324,4722929497700561305659),(1325,1135041812513890484),(1326,544997684231815238),(1327,1094498966815809690),(1328,113809789468811),(1329,3578961118364319547417),(1330,1253518),(1331,116010826219667),(1332,136905506963637),(1333,8634067137725399154892),(1334,38690238463189494776291388),(1335,13624361099),(1336,1094473127419191359),(1337,118761685926023),(1338,1139547610225058000),(1339,1026931779137937562),(1340,101167016362023),(1341,76171514204269013099806900),(1342,15100256345),(1343,8486475169637500305608),(1344,1116991675178483832),(1345,1053958323832209555),(1346,616567892894588977933727752392),(1347,1121520017039089872),(1348,1035929081311772840),(1349,9187505493132019638479),(1350,58035302313994332433989726),(1351,562985691509047338),(1352,1121530463808970968),(1353,1121523865061335251),(1354,35667112131297494145056847),(1355,129207381934285),(1356,869296444787777656),(1357,130307229155533),(1358,1139544862318362829),(1359,9335169527061702738093),(1360,1139516821147631786),(1361,1121523863249158325),(1362,1089973376754548902),(1363,123152416686176),(1364,118207835914375),(1365,1139540462862344379),(1366,9298276039463033012434),(1367,544999334170386520),(1368,139104060448956),(1369,1080992019110232231),(1370,623997044361407791257462669479),(1371,4612208489314705178653),(1372,75264118786712700272099528),(1373,1053944577587634200),(1374,1135040161366761595),(1375,4169428084752130891850),(1376,972895730904776839),(1377,4353900032388126924879),(1378,8966153550553823977646),(1379,133605764030665),(1380,129207851778258),(1381,12416393279),(1382,1135044011537080521),(1383,1139544312227045589),(1384,8154037394664548073504),(1385,1089970077414260850),(1386,15101239504),(1387,614090803336724210853124178064),(1388,9335151509363786260680),(1389,1040450275608510671),(1390,4612217505313006010430),(1391,10403102859),(1392,1228939),(1393,63474287703456819140296736),(1394,8486335537705670328454),(1395,4464404833902377828377),(1396,76171477310752275358351477),(1397,65289927052778482837356623),(1398,136905573990593),(1399,4722803380417381130272),(1400,61056436064227560790884384),(1401,4612217506411644985406),(1402,126457998590099),(1403,846779546028163211),(1404,73148646126798443791212718),(1405,2914864813214439620625),(1406,4612122903329330561056),(1407,120960037634187),(1408,120960037904523),(1409,133605831123122),(1410,4612122919274195460125),(1412,73148646153821141134328012),(1413,12953452605),(1414,38690090632502035968426009),(1415,1058448728716075162),(1416,133603213639846),(1417,7084252339176946802713),(1418,120956816359563),(1419,106114483200145),(1420,8117522241875204046988),(1421,4612230989720387452953),(1422,36574175444404033942659089),(1423,123708816728209),(1424,1720459),(1425,810743601982406702),(1426,12349489299),(1427,16308961427),(1428,5030594721222108732725434111901830),(1429,4722803379867624931353),(1430,1058448728715903115),(1431,4612194977416445403153),(1432,38689795484596856615723040),(1433,1026944424931295389),(1434,1085488470569894092),(1435,101167016583337),(1436,127008023134343),(1437,1121529912979284173),(1438,14765211731),(1439,9335174031210012442829),(1440,122105197422654854925770786),(1442,95667646185518),(1443,139102516641946),(1444,623997044361353740367232049351),(1445,139100771664029),(1446,4722915985252411957310),(1447,133605831155925),(1448,4612231017211802476632),(1449,10067517575),(1450,10268860558),(1451,7785057475544413298710),(1452,4722884455656973852734),(1453,6825871803763126566944),(1454,1139544860908757171),(1455,436899747295928345),(1456,1163399),(1457,14765605011),(1458,4612231017211802509404),(1459,8855306451275415355536),(1460,132504104689837),(1461,13355892871),(1462,9335119975917305544858),(1463,9335151511563212128460),(1464,106115020071065),(1465,1121528813669064924),(1466,106115221594269),(1467,103366643761299),(1468,66498447057536491931697290),(1470,9335169527061367455956),(1471,12953551001),(1472,8117544759873340907660),(1473,8855450571411293413520),(1474,118211594018951),(1475,3579091739248066830365),(1476,1121521666105114777),(1477,118761685926041),(1478,486447590205251631),(1479,132504104698001),(1480,1117010364996706320),(1481,1139536064144801946),(1482,136902151209136),(1483,752135225852944398),(1484,9150548933144977547322),(1485,1139544311555596466),(1486,115462278144147),(1487,118761685434439),(1488,851282595832750218),(1489,133605160050841),(1490,1040450275608019079),(1491,76171514204269013838307544),(1492,1187975),(1493,129207381475467),(1494,129207381745803),(1496,1089973375546343570),(1497,133056410632327),(1498,8412683688093364576391),(1499,5111783787408652626005325860470984),(1500,38689795628729638756933664),(1501,1135043461982617789),(1502,76473192009122789901680778),(1503,14765605051),(1504,1139516821147566234),(1505,14765211787),(1506,12617998490),(1507,9298280542513911234761),(1508,102815478497427),(1509,1026940026146586778),(1510,4501487493026295537711),(1511,8265082710607321956496),(1512,139104932921525),(1513,1139539913106481325),(1514,1139547609687875765),(1515,1139539913509281979),(1516,9298023808193931870364),(1517,8855450582408893153424),(1518,16980386008),(1519,1090003059474301035),(1520,842266600015085719),(1521,134706416558269),(1523,136904768684201),(1524,136904701575337),(1525,1013427025824710702),(1526,98416425255046),(1527,4353949574183386660902),(1528,7895895597313065795670),(1529,481918149437308975),(1530,139104597278893),(1531,8486470663288824971407),(1532,1058470171004715162),(1533,7600923328665922953231),(1534,8486470663288824971398),(1535,8486470661086043594886),(1536,1974499),(1537,133605831139506),(1538,133605831139509),(1539,4612194960923368357905),(1540,76171182140342293014855834),(1541,127005942472854),(1542,123159194714208),(1543,73148498426724169733521551),(1544,1695879),(1545,427877702755024928),(1546,1135039063399309484),(1547,508942495175229454),(1548,124806650757288),(1549,42041744289247810449149895093815206023),(1550,8929188018557470064786),(1551,16980197533),(1552,10134569046),(1553,73147908202978552159813771),(1554,73147908225496550296666251),(1555,84671925928022),(1556,3505174140969902538784),(1557,6161694439867939160111),(1558,12349390986),(1559,1089992620221554834),(1560,1135040709713666193),(1561,1139531665762648237),(1562,9335174022963675209935),(1563,9150548929847785488503),(1564,9187505493132221030607),(1565,1121521666306465887),(1566,10537255051),(1567,73147908135406415270502539),(1568,1139547611231699131),(1569,563014832191422523),(1570,1013428676367556761),(1571,62264992881406720961142816),(1572,508960090113040416),(1573,129207717437594),(1574,12550643862),(1575,1121530463204548777),(1576,1135039056150757441),(1577,134156727894231),(1578,12617998506),(1579,8929021365024385925136),(1580,128658229387379),(1581,8412584591307564245127),(1582,68915892971992665942253714),(1583,579413066993516285054074077322),(1584,837768498281513018),(1585,11745280135),(1586,11745304711),(1587,1253523),(1588,103366643818669),(1589,4169446078257234583566),(1590,9335169527061367193780),(1591,864790096045736000),(1592,37783396492999085888364600),(1593,76171477315289413983068345),(1594,864787345521631296),(1595,6641602578040726118458),(1596,1026923531391565992),(1597,10067493003),(1598,1080981022584717456),(1599,864793943195304000),(1600,102816283992218),(1601,102816753819818),(1602,8486466149785069477952),(1603,38689205319407381053177873),(1604,96217603424391),(1605,833262149740863630),(1606,9335151508261589835914),(1607,75264598406562216347639958),(1608,1008891537675518010),(1609,837754752641056826),(1610,837754751835185215),(1611,5030631863654527829434011791319087),(1612,594269251760900024081905549337),(1613,14429675654),(1614,134156727500975),(1615,133605092409483),(1617,614090803521236669991085342766),(1618,1761414),(1619,869298093853868078),(1620,11476852874),(1621,623996742129709647037715234910),(1622,1040449723100692614),(1623,968389380350853254),(1624,1139544861244334261),(1625,14429692051),(1626,1013422628717961364),(1627,73450730012249808406995078),(1628,96217066496016),(1629,118209245298823),(1630,118210050777259),(1631,118207299010694),(1632,118209446797447),(1633,12550586507),(1634,118210050777223),(1635,7084360467906450227263),(1636,8744783635362990448843),(1637,118207299068047),(1638,14429937806),(1639,118210855911559),(1640,9298248963432396005392),(1641,1026919682631073959),(1642,14429921343),(1643,12617998475),(1644,1139547611231781052),(1645,9298276039463032750258),(1647,9334921798841802260630),(1648,16242098363),(1649,136902151110825),(1650,8855401009271242760281),(1651,1026944424327389329),(1652,1139540463399272636),(1653,9187577558973266985127),(1654,129207381500043),(1655,102816082616467),(1656,1139516821147680944),(1657,1139547610761617589),(1658,4501537032073783025726),(1659,436899747228819481),(1660,8892357587952868196564),(1661,4538335941879778517017),(1662,120960373448861),(1663,1139544860908757149),(1664,1117024664621359272),(1665,8412526040113757872262),(1666,1121502422638133421),(1667,136902151127206),(1669,9150422813659485626426),(1670,869297544769167533),(1671,1026926830262034607),(1672,74959009283906837427200087),(1673,1135041812513841332),(1674,136904768684225),(1676,1117015863091470423),(1677,12953444521),(1678,1117015867252736089),(1679,11208450182),(1680,752166015937077318),(1681,7896134288640320413774),(1682,134702523916454),(1683,9298280542513307066548),(1684,8929151952371149840465),(1685,869298094524981415),(1686,8597218685024632193230),(1687,972895729361477786),(1688,8929233021562488823895),(1689,1094503367748239538),(1690,1139516820946280621),(1691,626471413208890032881357258924),(1692,35667112144808293027143702),(1693,35667554911710304667295782),(1694,1121522216330772632),(1695,125359426347162),(1696,1026944424528707788),(1697,564568667813847565138505597096),(1698,436884901942657053),(1699,1026944424931434711),(1700,626468994619191868047584755868),(1701,1008925627905581208),(1702,562985691509030944),(1703,10268844167),(1704,4612122919273658318877),(1705,810742502202212376),(1706,4464548950739855573017),(1707,770151273629868046),(1708,4464548966684519170080),(1709,508942495779250208),(1710,4612235524110300201022),(1711,4722884455657577889854),(1712,1080994218401956011),(1713,8929061897423448850567),(1714,12349202567),(1716,139101174407344),(1717,106115490029744),(1718,9187577552375861838017),(1719,1286291),(1720,9298249016208954138736),(1721,576523981135003707),(1722,9039994569494434594958),(1723,73148498426729669305155752),(1724,16711688368),(1725,9298194954321929101383),(1726,9187577558970179903655),(1727,16308813971),(1728,4624867290104531573915252033724550),(1729,950362888018804883),(1730,9187577558970179903638),(1731,4722875442959758254112),(1732,1121502422705234089),(1733,133605160050823),(1734,8929260061855977750674),(1735,995407130697097386),(1736,614061785242710218238216101920),(1737,8855225365589321138288),(1738,120959836577949),(1739,1286297),(1740,31133418919791602168225814),(1742,1507475),(1743,133605831139445),(1744,4612194984015327404061),(1745,102816283967627),(1746,6862873421734660751393),(1747,7084333430913241235519),(1748,842272647530389658),(1749,133603280773290),(1750,6936818042713054355603),(1751,133603213639815),(1752,8412557571908487667847),(1753,9335169510015715664027),(1755,136903225057464),(1756,842270998262898835),(1757,626472622208523650349258932401),(1758,118209849475219),(1759,127005942497455),(1760,8523422685585539956886),(1761,5132063721132225743661129644007596),(1762,4464634545523806363673),(1763,623997044361407791257462661287),(1764,118209849376903),(1765,38690090776634818378260512),(1766,554659402592704747726302478383),(1767,136904432885932),(1768,1139513522210095258),(1769,1053941280395296874),(1770,846779546028318867),(1771,1089998115900424361),(1772,9298253493974353723564),(1773,927840490828922958),(1774,549472143847800858),(1775,481917598943272974),(1776,73148276782031671162241056),(1777,4243237584543737667631),(1778,1121497474366013608),(1779,139104932995265),(1780,1139547611231748280),(1781,73148424792893906021417169),(1782,136905372475561),(1783,7932933188003103162462),(1784,1761467),(1785,128655343706227),(1786,4464548966684787605536),(1787,1008905284121591904),(1788,702645114417979425),(1789,810742502202146832),(1790,1035926881885814886),(1791,16980123829),(1792,133606300901577),(1793,133605092892873),(1794,549472143847866394),(1795,57126467852216594332057647),(1797,8855504605810728960144),(1798,1103505066894467201),(1799,101166815043722),(1800,576527830432333883),(1801,136904298659993),(1803,16711983320),(1804,8302030247994227081244),(1805,1094480824873885835),(1806,134156727763131),(1807,9150688561780017922200),(1808,124806113878154),(1809,106115489964177),(1810,12617998493),(1811,6973445756352803045424),(1812,833228057832972320),(1813,11745312913),(1814,10537279627),(1815,4722659249834733010976),(1816,576529479699775547),(1817,37783101264002722010882080),(1818,1026944424595398801),(1819,1026944420635943057),(1820,7896075762190894997590),(1821,7896075754493575372886),(1822,1121529912375124149),(1823,136902151151773),(1825,74961887282221612415041595),(1826,76169927045596515364372512),(1827,1121528813870317752),(1828,1026944424864219289),(1829,9335169527060830625945),(1830,8412728728488490205391),(1831,576525631207751739),(1832,1139547611231649980),(1833,1008876693194956859),(1834,8117544790661948219532),(1835,1026944424863801489),(1836,1053959973032124502),(1837,136905372737737),(1838,9335174027911947329752),(1839,1089988765822926907),(1840,9335016377732847435862),(1841,4612194960923368480800),(1842,9335043388333347782801),(1843,1085492869623161041),(1844,1121521666642125017),(1845,1286159),(1846,1286294),(1848,76472970648190606449524875),(1849,1135039059975954544),(1850,132506252443793),(1851,7896075755594160406614),(1852,1139547609419653304),(1853,1139536065151566024),(1854,1089998668676251814),(1856,1089984367776350267),(1857,623994322211773857350600605758),(1858,5111768928499669550472635169865873),(1859,8892294512816187121750),(1860,977343248056573984),(1861,76473745663674069051441309),(1862,76473745668180420343922876),(1863,76473745650164369412497576),(1864,139104530219189),(1865,1139544312159985845),(1866,1117025762320244814),(1867,702640713217089569),(1868,1228815),(1869,675598771937476655),(1870,995357646566055968),(1871,136904701452441),(1872,8855491110951476633678),(1873,139104127639709),(1874,810742502202245148),(1875,4169401060405050613789),(1877,4722659249833994739744),(1878,1080962878159519856),(1879,7600761173241754034209),(1880,864793391291850816),(1881,1026919682966642856),(1882,8633913994994351669371),(1883,133056611958907),(1884,1089999767046414422),(1885,138554170097787),(1887,1053955574985613390),(1888,1139535513248047272),(1889,9150639005135377129515),(1891,1117021362931589240),(1892,9335151511563211907253),(1893,1053968769125146726),(1894,8486470663288825249942),(1895,138554572284001),(1896,8855491099955487432747),(1900,9297996781647895527547),(1901,138554706968699),(1902,1117010369157455950),(1903,1058457524204880006),(1904,106115422855313),(1906,8855301930079440609313),(1907,74962330004079381444280382),(1909,9150422813660022513722),(1911,76471679380617293550944424),(1912,7895891089862395871265),(1914,139101174341777),(1916,623996742129907827410880675902),(1917,9298122867041077305433),(1919,9298280515572252156073),(1920,1135033564296872055),(1921,8486186877131357364311),(1922,1117010365802012700),(1923,623996742129682639735615111230),(1924,1117024663345487984),(1925,1089975026156241062),(1926,869295894763380881),(1927,626472924476817994559859818664),(1928,1089988770051088470),(1929,5132066197314019215469570044534936),(1930,8966153550553152675987),(1931,72542670471362901456396400),(1932,1080992565912625264),(1933,76171477315289411097051304),(1934,623996742166805823010178007214),(1936,76171477315286114105761970),(1937,76171477315283915418050738),(1938,9298276040563148578996),(1939,76171292780268291177676968),(1940,1117019163908300858),(1941,9150593986187239162008),(1942,15705333927),(1943,9298253516514879037590),(1944,133056342990967),(1945,136355684073591),(1946,623996742129952887600302719070),(1947,1116971880411979792),(1948,9298280542513307066518),(1949,8929151952371149709393),(1950,5111677298569236363921463737778208),(1951,73148498165486802097127486),(1952,9298212957725321977899),(1953,8929264565453994475658),(1954,73148498539327906729279638),(1955,130306893521050),(1956,1053948428227616942),(1957,72544072590572630381633702),(1959,74962330076136975482208318),(1960,76171255913766002897961022),(1961,1117024656970113136),(1962,1080990362393010288),(1963,1090003066655006832),(1964,1089997567486255182),(1965,1040450275608486038),(1967,76171255697593220784177214),(1968,4501487472134567878682),(1969,8966153565948463218838),(1971,174244844882623542533749724119440925270030),(1972,623997044361407791257596919988),(1973,8486353555403184652456),(1974,38690238458678747047903291),(1975,1035937327380496551),(1978,9297969755651815989363),(1979,9298248983227028275323),(1980,76473745632148873069166776),(1981,1053968771004162154),(1982,1094501167718318264)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539082 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaac0e88e110e5d 0x2d9a0e8cce11db6 0x10c60e49179bae 0x155c56b80810622) (w 0x32aa583cb830266 0x73c5d98b070216 0xec67081d11262 0x4d4044830083a3)) (q (w 0x226060827111a2 0x2ea42b689311955 0x25b20e8c1d119c2 0xc2583cedb0556) (w 0x234409a80150112 0xc641580c10702 0x4d2044c03f0101 0x2025a1c0d11aca))) (q (q (w 0xec422583f7162a 0x11d425584a90c3e 0x2c840b14b7b926a 0x116a56acad507c2) (w 0x4cc254804307d6 0x1b644f3810b08de 0x4cc021845a9643 0x112c1f581630216)) (q (w 0x2b541dd8e670952 0x8545bd82e302de 0xbf41808b430382 0x116e4988031039e) (w 0x12b42b8834b1331 0x3445d98d8c9333 0x2dee76d8ee695ab 0x2b544cc8b21004e)))) (q (q (q (w 0x5b410582ff0392 0x24c422d8269160e 0x744415803119c2 0x12a201dc1cf0076) (w 0x2c1a0e8c4831caa 0xb04540445b84de 0xb045694ad58586 0x37ac2554b218586)) (q (w 0x2a0249ec93d175f 0x10ec4b54be585a6 0x3bfc6fb4c1d8952 0x178404b81c10582) (w 0x1dbc3c4878d0b6e 0x8d413983010002 0x55468340978076 0xfec003800b001a))) (q (q (w 0x23d42dd82c11dfe 0x349a650c1c104e6 0x3602655c167032a 0xb8c5528007001a) (w 0x339c02989de99bb 0x23d436c80539ada 0x9cc2ec84391052 0x23d40298c209a13)) (q (w 0x9cc2ec84391052 0x36746848027169a 0x95c0c280971db6 0x9242eb815109fa) (w 0x2d9c66e823b1512 0x8d447a81c11942 0x73c13983011956 0x14b44f740538076))))) (q (q (q (q (w 0x3674029865719ce 0x17640c284fd0872 0x9240a88a890bae 0x20a45b38cdd0476) (w 0x70447a81cf012e 0xc0465582351942 0x175a029c03b04e6 0x9cc11d82490336)) (q (w 0x349c27d8d76812f 0x32846558053012e 0xec13982350602 0x393c391403b839e) (w 0x4c2029c0010f12 0x14ba044c1350112 0x2ebc4e18ad70a66 0x11cc25584a90c3e))) (q (q (w 0x251c0b482ab00a6 0xec17e82c70602 0x14c180819311a2 0xec15582fd058e) (w 0xbf416382d90752 0x14e155803b1bfe 0x14dc4448c791541 0x66e4458c6d1b76)) (q (w 0xaac3c48e530e45 0x12a44aa860a8a5b 0x14b4444c4730a5f 0x14c13782ff0336) (w 0x14b601d8dff0002 0x14b416382d90751 0xec6ff805304de 0x22246fb40538556)))) (q (q (q (w 0x37fc41588cd0002 0x3bc23988828753 0x3adc6e9819f1bba 0xaa4163854918c2) (w 0x23344158df70752 0xec6ff800100a6 0x2a940c48cd280a7 0x8d418082c705b2)) (q (w 0x37fc029827311ea 0x6ec6ec403b8076 0x1c8a029c22d1b56 0xea643c878d1c62) (w 0x3ab4296cc4318c1 0x222613486fd1107 0x2142fa804d0b25 0x1ae415f813902ba))) (q (q (w 0x18c2318475126e 0x2b5c38f861f074a 0x1ca427b84f50aae 0x1cac29588050b92) (w 0x1c94398869b0c3a 0x342c39686d70e3a 0x136013867d0e42 0x1544042c8030e51)) (q (w 0x1ccc3968d0b009a 0x13601387210e62 0x1cb4042cd0b0109 0x22120aec7210e62) (w 0xcdc35942bf874a 0x17943bf87bb066f 0x29643da44f58c4a 0x15440ae84f50b27)))))) (q (q (q (q (q (w 0x6e4104804d1406 0x14c1d481ed1112 0xbfc17e825f04e2 0x136000803b1402) (w 0x377a0aec5570fe5 0x1ddc0ae83a98b4e 0x5763f98551111a 0x16cc3d685570751)) (q (w 0x1fcc2a8888d02ba 0x28040268c370412 0xbfc02981ed04d2 0x25b2026c03b05fa) (w 0x3aec134820b186e 0x152478d82fd05fe 0xec0e78a01009a 0x57678e8ac4809b))) (q (q (w 0xea63c28bf30e45 0x24dc5a184631651 0x384415487330e56 0x8bc0e0816705c6) (w 0x14e410d83a91d76 0xec17b815d0312 0x402682a9039e 0x1ccc49b872a89eb)) (q (w 0x1cb45f987a88b4f 0x200c5c184f49007 0x62429c821b0752 0x5741548001128e) (w 0x73c01d804d05ee 0x5443698a8889eb 0x70463082270492 0x13417b815d1007)))) (q (q (q (w 0x3aec70881cf0076 0x73c17b815d09ea 0x325a27ac03b009a 0x1fcc4a388898aae) (w 0x25b63698150926f 0x30dc500c2270492 0x70427a87f3126e 0xec02682f702ba)) (q (w 0x18c15f44f5839e 0x19f4394871f057f 0x1d3249bc7210e5a 0x1fcc621435786ae) (w 0x1db2594c55114b3 0x1dfc34987a7057e 0x154c4a389371652 0xbdc0ae84f50aa2))) (q (q (w 0x164c0e7803b009a 0x5744a38937004e 0x154c0e7804d05ee 0xec27a85510fe6) (w 0x2d9c4038e848b27 0x57427a85510b26 0x13401d81cf05ee 0x8b41618dd882bb)) (q (w 0x169c231861e89eb 0x155c618872d15ae 0x97c15488050e52 0x1ccc39880010e46) (w 0x9c43908d0b0e5a 0x1340ae830109ea 0x13d475d8e110076 0xec026815d0602))))) (q (q (q (q (w 0x30c444487f28b27 0x57418084f50b26 0x1cc22c9c03b009a 0x2163f98721010a) (w 0x169e25689931461 0x1fcc52c83370efd 0xcdc62187ba866f 0x13d4138825f010a)) (q (w 0x1fcc026815d0602 0x21601d85930aa2 0x2143da8e310e59 0x13d42c985510fe6) (w 0x13401d815d0602 0x1344018300810b 0xec042882b1e36 0x2824254415d839e))) (q (q (w 0x279c2a584b9169e 0xbdc63081c91332 0x1c9c0ae826904e2 0x152402680010e46) (w 0xec042882b1e36 0x9c501404d839e 0x5742a587f282bb 0x2144158f1b0a92)) (q (w 0x13602681cf0076 0x2163bb841f0d55 0x27cc5a788c90635 0x12e42ae88431082) (w 0x232456b415d839e 0x27dc2c08968866f 0x1104198848509de 0x31142cb843b0686)))) (q (q (q (w 0x155c0ca8947066e 0xaa416383a902ba 0x62429c821b0002 0x5a413782fd0602) (w 0x3bba0aec03b009a 0xb1c6d582ff0376 0x82408a41bb9bfe 0x1dbc3c387231bee)) (q (w 0x3475a8348822b 0x2122005c0070016 0x133c005833188e6 0x6ec17f8115075a) (w 0x401d8dff02ba 0x82464b400b809a 0x2c3f98c370aae 0x5740dd8dff05fe))) (q (q (w 0x203a005c03b009a 0x161407784cf0ce6 0x2fcc0cf821b1bba 0x3b046308df71ba6) (w 0x2c15482d91392 0x37fc000815d0376 0x1a12005c03b009a 0x2a9c3ae84d1029a)) (q (w 0x28420aec76f0f0e 0x12ac4b483c70b02 0x11042398edf08be 0x57419b8c450b2e) (w 0xc040c48539045e 0x5940b4826f128e 0x2c2a9850f0002 0x8620aec04d0076))))))) (q (q (q (q (q (q (w 0x205a19bc1cf0662 0x2854267859f1a86 0xbfc08a83370412 0x14843f98dff0002) (w 0xec00585510aa6 0x4560ae81cf009a 0x149a19bc47310cd 0x1614300867313ee)) (q (w 0xcdc4a089e31606 0x45416c8ec11bee 0xec000800b02ba 0x25aa005c04d1bfe) (w 0xcdc4f18b0308e6 0x23344158c011bee 0x40268dff0016 0x8ac0ac400b8076))) (q (q (w 0x2ba40328d528077 0x1966b98730809b 0x1cb433e88b70e45 0x106c3914115804e) (w 0x9c08a815d8e42 0x1a642c88dc48753 0x1c5c38c87070e1e 0x1aca2c9c7150e26)) (q (w 0x342c5a8459f8b22 0x1ccc397872d0e52 0x1ae234cc0270e42 0x1cb4391867d0cd2) (w 0x19a679f80270e66 0x3b6c39880271dcd 0x1bf45368eac9007 0xb041618dd315d2)))) (q (q (q (w 0x2c8a403c4c30552 0x210e37f82c10586 0x222601388fd0e45 0x218638a88610021) (w 0x2a64783804d1bed 0x7fc17e825f04d2 0x155440348c983f6 0x23260ff88c9100f)) (q (w 0x37dc540804d1e0d 0xc04161825f04de 0x13646489d905fe 0x37da464c41b155d) (w 0x7fc160855512a6 0x9c418082fd1a1a 0x3ab2026c06b009a 0x21b468e8881100a))) (q (q (w 0x9a40c88a9903f6 0xbf417f8b7f04be 0xbb42ac804d058a 0x2c1a026c00b00d6) (w 0x23f60fd81ff04d2 0x80c4018edb0cd1 0x5e06080168cd3 0x1564334480385c6)) (q (w 0x9c44448b7a8cd3 0x19a6334830104be 0x2a045748aaf0e15 0x23f417e82d31d5a) (w 0x7ec0ff86691a3a 0x232438548898ab2 0x3c5c6fb8a8115d2 0x22245bf8e3b16e2))))) (q (q (q (q (w 0x19a40ff81fb0ab2 0xc0416b845a9113 0x19a444489d905fe 0x136005806b009a) (w 0x201222dc00b0b25 0x354c7568887083e 0x9a454c886d1102 0x7fc17682fd04be)) (q (w 0x116c0ff880703f6 0x118c5b2445b8016 0x1c5c38c838f0c3e 0x156438887150e26) (w 0x2c4f9845b0aa2 0x110449e438f809a 0x1c345f58843188a 0x9c417e804d0016))) (q (q (w 0x15545368dd288b7 0x7fc7568f770552 0x7fc57481c10582 0x704160888108b6) (w 0x2c1c7827105fa 0x9bc403864a871f 0xe3c17f83010586 0x5bc35a438f8016)) (q (w 0xbf40fd82e308b7 0xe3c00586ff11fa 0x2a045748dc48b27 0x38e43858d531d5a) (w 0x23f417e859305a6 0x1bfc2ac81fb03fe 0x200a2c9c00b071e 0x9c417e81fb0406)))) (q (q (q (w 0x2ba40f78ad28c97 0xb4c78b88810e16 0x7ec0ff804d0c96 0x2c1c786ff0ab2) (w 0x164c13882fd0552 0x13400b8a80809b 0x7ec2c9827105fa 0xe3c37f81ff0406)) (q (w 0x1a645bd40178016 0x7be7088730809b 0xe3c76d82ab009a 0x156400b830104e2) (w 0x5e005838f0dfe 0x20ac2a78843194d 0xe3e2a786fe809b 0x2c00b804d16d2))) (q (q (w 0xbf402982fe802f 0x13427a82ea809b 0x336c0ec8b10809b 0x8b402684bd12f6) (w 0x14e2aa8eba809b 0x97c3938d0f0601 0x1cb43998731100a 0x1bfc01387291732)) (q (w 0x15640058017009a 0x2c00b804d0dfe 0x1bfc029833a85d7 0xbac00b800b009a) (w 0x7fc0fd8be485d7 0x21c227ac30105fa 0x116c17e459385ae 0x220222dc2710602)))))) (q (q (q (q (q (w 0x7fc0fd845b1106 0x1fcc17582710602 0x2c02686ff0ab2 0x28f4544404d802e) (w 0x12e4116897b0a9e 0x134005838f0a92 0x5e026854b002e 0x12c4479821b0fb5)) (q (w 0x5a026c4f30b22 0x17843da42eb8b12 0x116e2f087ba871f 0x5a325c10d1789) (w 0x1dc4f246699be2 0x8ac12d82370302 0x1a6606a81dd19aa 0x1ad655281891aed))) (q (q (w 0x1cb4395804d0e51 0x189401387330e5e 0x1363348f331d76 0x1343db80650f49) (w 0x31c4394404d8cd2 0x9c399872f0e5a 0x3ccc3348ebb0c4a 0x19a479a804d04be)) (q (w 0x1966cf85f6809b 0x1f8c37f42b7856e 0x3aec6f780168bef 0x172a3edc2eb0cd2) (w 0x13dc6cf85f514fa 0x67c3c786ef0026 0x19415a852b0566 0x1e0c29585b10c42)))) (q (q (q (w 0x1e7c38586ff0002 0x1f6c2d887a70e52 0x3aec25c801703da 0x9a412f804d0cd2) (w 0x367c2e2401385d6 0x12e400b84f304be 0x1ca2032c2eb009a 0x19a475d80651c22)) (q (w 0xb5c15b86c680cb 0x1e7c29582ff1bfa 0x1942d887a70e52 0x3aec25c80170026) (w 0x9bc134804d0cd2 0x16c4708401385d6 0x4c3d0872d00cb 0x1b3a009c6691d76))) (q (q (w 0x1cc475d8017056e 0x1eec3d987ad0a56 0xaa40f685f68567 0x1cc417e830109ea) (w 0xade030894a856b 0x7b454c86ff1bbe 0x9bc54082d705fe 0x1eb415982b504d2)) (q (w 0x3aec02680130e62 0x4e33480170972 0xb8c11d85551511 0xc0478581c10312) (w 0x136334801305fa 0x5c02685531ef9 0x16444d6404d8026 0x3844799825f0e5e))))) (q (q (q (q (w 0x13479986691db6 0x1ccc6b987b88567 0x19a415982b58f4e 0x269c12689ba8567) (w 0x1c9c39183d91e42 0x17943eb878285d7 0x269c4dc8a7e89eb 0x14ae56384f787b2)) (q (w 0x13d462185b10f22 0x13466a855305d6 0x155437f8001002e 0x13633480130566) (w 0x1343cb852b0f0d 0x1bfc00080170aa6 0x19a400982b30aaa 0x1e74295878c809b))) (q (q (w 0x154c37f8001009a 0x19a400b82b30aaa 0x2c7433e404d8026 0x13e2159c69b0e46) (w 0x7ec17d44f982ce 0x7fc29645c585ae 0xc0416b82d30d6a 0x19a40268f3305fa)) (q (w 0x1ca466a87d685a7 0x19a476d8f331c22 0x1cb2169c2d3002e 0x3b6c79982d31c22) (w 0xad633482b50cd2 0x1c8a169c5b11885 0x32d44e944f589ea 0x4d404480b3003e)))) (q (q (q (w 0x70c0e880d51ade 0x70e16b8b1705fe 0xbac16987911bfa 0x9a437f80010aa6) (w 0x5c2aa826f04e2 0x1e847b6872c85d7 0x335427a82eb0a5b 0x400b804d0b12)) (q (w 0x4c15a85550dfe 0x70c79342eb8cd2 0x1624134827104de 0x4175879d0f1a) (w 0xad42aa85530dfe 0x4c3348017009a 0x70e0138f4e809b 0x1eec33487310bca))) (q (q (w 0x1e6c2954271809a 0x43c580170aa6 0x4c13885550dfe 0x375a009c04d0cd2) (w 0x386c522404d84de 0x35c0678cdb1832 0x3cbc51e8f491e3a 0x9c62a8822d0ab2)) (q (w 0x104a15ac3d908b1 0xfe4126858309ce 0x2582175c3d91e46 0x3540988cad020e) (w 0x2c2c6ee43f99766 0x5c1fc801289cf 0x280417143f98cd2 0x13d617e83010382)))))))) (q (q (q (q (q (q (q (w 0x13d42ab855105d5 0x4c00b83f904e2 0x22a2138c0130ab2 0x3546b7813101ea) (w 0x9c400980171766 0x25c412e42eb8cd2 0x2e940c2832f0ba6 0x3d409a88a9170a)) (q (w 0x3542c48d6f0262 0x1c8c6e6878487f3 0x5c1fc82ea89eb 0x32b2009c2710026) (w 0x335478342719766 0x20ac5b4858904d2 0x2dd2175c013002e 0xb5400b43f984d2))) (q (q (w 0xbae009854b05d6 0x14ae0b3826f1289 0xbac0098c730b11 0x7b42734017802e) (w 0x3540988e9b01de 0x152c00b42eb833e 0x4e009854f0026 0x66a00bc26f09f1)) (q (w 0xbfc44b82fd04de 0x6d20cdc013058e 0x154c25c84e78cb6 0x36ac29082a1008a) (w 0x4c163819b045a 0x3bbc13489648337 0x13e616386db153e 0x12e4150804509cd)))) (q (q (q (w 0x13e42a4822d1b56 0x66e00982c70336 0xb1c17f88971b75 0x139e009819b0aaa) (w 0x7940d085391ddd 0x8b46d584b91736 0x66c2a784e70aaa 0x2a0cdc013058e)) (q (w 0xb560cd86ff05aa 0x2fca273cb371511 0x19bc49944f98436 0x1bfc2c4800a8a43) (w 0x9bc29045398336 0x1bfc00582d50a72 0x42c11b42d58336 0x2a0420d8df68a43))) (q (q (w 0x17a45694539910e 0x17a439445cb98c2 0x17a43c445f58f46 0x17a439645f78e46) (w 0x1e1a334c7b10cb7 0x19be3d987790836 0x1ad63db85e90e61 0x1ad420d8e5f02b9)) (q (w 0x57439846ef8bee 0x3b1c2f5808482bb 0x17ac3c240859732 0x2a023c7c7230e17) (w 0x318475a8dfd00ca 0x66c6ff88731a36 0x19600982d50aaa 0x7520cdc0631bbd))))) (q (q (q (q (w 0x9bc0dd42d580c6 0xb1c17f82fd1b76 0xbac6e941bb9bfe 0x4c44b08ef518ee) (w 0x2c6ff80d504e2 0x4c2a88eb70dfe 0x15440dd8065009a 0x2602138c01300ca)) (q (w 0x24cc1ee82eb89da 0x1bfc005827101aa 0x4c03285510376 0x1942a580650ab2) (w 0x1961158dbc8017 0x1f620ddccd50b11 0xacc3964271895e 0xd944d242b38e62))) (q (q (w 0x1f661178dbc895f 0x33c2c383f5089d 0x1f6e1ee83e9045e 0x87a3f1c0cf1141) (w 0x189210fc1091c5a 0x356a401c7f3157a 0x198c34b880584ce 0x99c34b4807906e)) (q (w 0x292c4b74843906e 0x1d0c45b867e90db 0x99c651487185d2 0x1dc424b88710e02) (w 0x1d2452986ba90e3 0xba446f886090e7 0x125c4388e2d10e6 0x4cc033867e90c3)))) (q (q (q (w 0x42443081470292 0x194a430cda70ee2 0x1d12329c625157a 0x19fa439c74916a2) (w 0x4144974881828e 0x21b6053886c9107 0x22261b1810b08bd 0x21ce39f88730e85)) (q (w 0x2c67087ef1ebd 0xd8c62348a18fe6 0x3a464c10d1846 0x347446488df916e) (w 0x99c26248c9892e 0x23243a18d710d5a 0x125c68e87f30016 0x94410f81ea9193))) (q (q (w 0x1cc09b81ab054e 0x23240868237043f 0x94a479c8a10016 0x94e11580cb19de) (w 0x248410f815f0511 0x228447988c9021a 0x22dc6b8421f8016 0x4dc03984c519a2)) (q (w 0x94c065810504be 0x125c68e87f3043e 0x52c65c421f9142 0x52434b48c998ea) (w 0x4cc0848c7f11e7 0x20d247ec8831192 0x194e3f988030ca6 0x1fcc15381ad1ea1)))))) (q (q (q (q (q (w 0x87c329822b021e 0x87e450800b11fa 0xacc52987f70d71 0x125c68e80270e66) (w 0x87c76d8ee7043e 0x1c6c0a4869a8567 0x3b6c15981c30ca7 0xb920e1c00b043e)) (q (w 0xa840d384b914be 0x42471689fd1486 0x22944f8421f845a 0x87c6d38b270196) (w 0x125c68e800b10e2 0x794516421f8386 0x32744bd8cdb1622 0x336a0f2c22d097a))) (q (q (w 0x8b452184b914be 0x8b447d89f08567 0x200e08482b28fef 0x443fb8f15100e) (w 0x70c00581e5043e 0x228613386f0843f 0x1c6c39687290d36 0x3cf2499c00b004e)) (q (w 0x157249bcebb0aa6 0x2bc449ec36506c6 0x18924a2c4971a3a 0x34743f98101126e) (w 0x24cc7418945092e 0x2b8a49bc7f3043e 0x59c477494587be 0x3cf43ff8f2504b2)))) (q (q (q (w 0x12e44a280a301fa 0x8bc1ef85870b1a 0x1bfc7418937100e 0x70c10f89330016) (w 0x1ffe3f984971a3a 0x189249bc2b11aa9 0x87c49987ff00a6 0x52441b421f8fe6)) (q (w 0x1fdc06588030f82 0x2dc5ab47ff91fa 0x42c49e8ae108c2 0x53c24b8d1d0fe6) (w 0x179441a49458016 0x1fcc4a2897f0692 0x87c0e187ff0ca6 0x1cc6fc49458016))) (q (q (w 0xd240658d6f026a 0x1ffc4a28053089a 0x2c3f981c3043e 0x77411588608387) (w 0x70c0058771084a 0x302210fc1c30d32 0x24f40d789cf17f2 0x247a1a4c4bb0222)) (q (w 0x130a3ffc22b019e 0x3ccc7a848618692 0x35457088a8928b 0x25142aa87ff1297) (w 0x247a10fc1c3043e 0x87c11681e501aa 0x24dc354421f8386 0x3ca42d887a70e7e))))) (q (q (q (q (w 0x70c4bf894a926f 0x14c49b86248387 0x87c499800b0386 0x330c4488da68387) (w 0x1644110421f8182 0x20dc32b8655106a 0x2b2c0608253115a 0x22b43314933843e)) (q (w 0x2b2c060893784a6 0x2c0e1821f1266 0x30446481349267 0x96c0c688ee9193) (w 0x63606084151596 0x252e3a182e90e25 0x30412988ad1151 0x70c5658933031a))) (q (q (w 0x19545a88834831b 0x22945e449338cae 0x21847a748a591ee 0x2ee05d88a490c3) (w 0x2ec0c688611265 0x24f422f48618386 0x127c365846301fe 0x38b434648a594a6)) (q (w 0x22940a1814b0d96 0x2ec43086630f6a 0x218600588730386 0x2512439c9830541) (w 0x21840c688a58aaa 0x24ce44888c890c3 0x208449ec0c91151 0x3d3c26180bb0692)))) (q (q (q (w 0x218420d818d0386 0x295a0c6c18d114a 0x25ec43d43498bde 0x2ec40185ef82b6) (w 0x2ee0e1818d03ca 0x3b6c799800b1519 0x1054697418d8176 0x52c11083a9192a)) (q (w 0x164406086610cfa 0x1ccc39687290e5e 0x125c0138acb0e36 0x70c05d818d1df2) (w 0x2b45d8418d8016 0x15543d441e584ba 0x198446481148443 0x1fbc56580c1164e))) (q (q (w 0xb4c38d43a9892e 0x1e9a169c73f0e92 0x189479485b11c66 0x1952401c00b05a6) (w 0x1b1c344897f1c5a 0x200c0a1814b0fae 0x200e37f800b05a6 0x17941a48aaf0e51)) (q (w 0x53c2a986fa8693 0x3aec30c800b0192 0x3d8c0a748618e66 0x15cc00585530df6) (w 0x295a37dcebb0c32 0x218437d48a588c6 0xd243998d5b04be 0x200c37f82d30ae6))))))) (q (q (q (q (q (q (w 0x70c0c6800b0752 0x20bc40f43498176 0x365c36846fb8d72 0xd240a186fb0bca) (w 0x6341d482d31006 0xb4e00581c30176 0x32ba1a4c7d70e7d 0x18943f880c907b2)) (q (w 0x6341d482d300a6 0xb4e00581c30176 0x198a37dc10114ed 0x14b43da48039c5a) (w 0x70c00583a905a6 0x53a169c18d0176 0xb4c20a841b1746 0x2c0e180bb031a))) (q (q (w 0x8ac47d8bc88177 0x4dc0338da7031b 0x36644258c228387 0x3540658739100e) (w 0x1c0443881c3016e 0xb4e0058c7f0e7e 0x4cc33f80671b4d 0x31fc169814712fe)) (q (w 0x1cda169c00b0ee2 0x207c16943a99772 0x1ce2169c00b18fe 0xb4c20d852d8376) (w 0x28d43b842d38016 0x1c3c279800b0c42 0x2c10f82d305d2 0x87c0dd88f8843f)))) (q (q (q (w 0x87e24b82d305d2 0x12451c860308bd 0x290c15082a70972 0x32c6d3810905a7) (w 0x2c10f822d0fee 0xb3c738421f8176 0x424324482f8546 0x210c37886549097)) (q (w 0x41409846f18d2e 0x212c44186f09087 0x22b433088de8de3 0x1bc456580c104a6) (w 0x94c45688208de3 0x106c68e8acb0182 0x23f2430c699092e 0x218437888719266))) (q (q (w 0x21860d58da28de3 0x87e00586f1043d 0x9c34d82671071 0x30433081148de3) (w 0x1c6c3f784970de2 0x4560058027043e 0x5745658c951a5d 0x9c24b84151dd6)) (q (w 0x232407986b88de3 0x4543298143103e 0x87c3f7871b0de2 0x198a08ac0270016) (w 0x198a10fc0cb1096 0x1c4c10f88ad1086 0x4543a1872d05d2 0xea208ac00b004e))))) (q (q (q (q (w 0xb4a10fcc2306c6 0x20dc10f82d3845a 0x87e63f80cb01aa 0x87a1d4c04915e1) (w 0x273a10fc69d084a 0xea45d6836516da 0x1d141a485e70e82 0x109410f88370fee)) (q (w 0x87e41b81110d3a 0x1cdc08785531779 0x87c004822b1772 0x2f1210fc69d084a) (w 0x4f435d8c7f05a2 0x207a10fc69d043e 0x69c73843a998fe 0xea410f46f1905e))) (q (q (w 0x87e08a80bb0016 0x356c45b82670ce9 0x2ee461286a08753 0xb4c6ad82670012) (w 0x19c1d4482f81aa 0x4405d882f026e 0x21ca417c21f022a 0x2c41788070456)) (q (w 0x454008821f03ea 0x4440878806905f 0x454008800b105e 0x125c06a8d1c905f) (w 0x34743ff86971986 0x20be24b882f084a 0x52434a82d11c49 0x87c05d882f0286)))) (q (q (q (w 0x6bc0d38dc2905f 0x290241cc2a30542 0xd941b18a291b0e 0x2410f81151846) (w 0x20bc06482d30fe6 0x260c41c48438176 0x210c3fb801103ea 0x20e605d8115043e)) (q (w 0xa8c150822b02ad 0x20e4439c9831087 0x454008821f03ea 0x273c2ae4839821a) (w 0x10422f82a30c0a 0x237e09b80790086 0x215a47ccc590f31 0x237a42bc275005e))) (q (q (w 0x20bc05d80c10fee 0x23ee0648bf091bf 0x87c0fa88df10e5 0x1be2439c1150022) (w 0x106c439811111f6 0x20ba37cc82f1072 0x3dc332482f903e 0x50c4178109020a)) (q (w 0x1ea210fc21f0df2 0x1ec4611836516b2 0x354004877905a6 0x87c05d81150262) (w 0x20be2f387a88df3 0xaa46aa88910d59 0x45437c86631086 0x1be610f800b0e86)))))) (q (q (q (q (q (w 0x44441cc10f0cc5 0x87e10f86f910e7 0x154c39b8c8511d9 0x1c6c3eb85eb0e82) (w 0x3540a780b70e7e 0x2aec2318baa8df3 0x99c34a87d7170e 0x2eac76548df9ab6)) (q (w 0x1b1c5c38a2908c6 0x1be41d48e2d11be 0x2c06a87f31a3a 0x87c08a8011092e) (w 0x2b4422f43a98182 0x19c03c80430c76 0x16fc6ad46f9826e 0x237e740871e8b7f))) (q (q (w 0x19d21d4c3a90df1 0x1a7237cc81f13de 0x207c4f788819102 0x52c0a486f891db) (w 0xea600583a911da 0xea4005892f106d 0x99c3e081308df3 0x55412c48fb9ab6)) (q (w 0x23ec008425982b2 0x23ee08a86f90752 0x24bc47ec81f0d2d 0xea437c88fb0292) (w 0x128c1d0899e8753 0x53c5d1869c8df3 0x1be420a841b084a 0x17ac2f487410e8a)))) (q (q (q (w 0x53a37cc71b0692 0x23ee20a841b081e 0x1aec060813d0d39 0x24ce01f80f5026a) (w 0x41c41b46f98df2 0xea237cc6f9128b 0x41c12c49538216 0x356c12f82670f82)) (q (w 0xea437c89530022 0x9660058115043e 0x254e07a80c10d29 0x19924b2c03f026a) (w 0x5244b280f9020e 0xea437c82590286 0x96610f81150016 0x269422f866f1495))) (q (q (w 0x17a43d487b106ca 0x45424b87d70bd6 0x9643d0821f0e5a 0x147c23043a98216) (w 0x1ec411783df0b1a 0x1f5c2f585e90f52 0x289a37cc6630e5a 0x1b2c15787df8fbe)) (q (w 0x1be405480a301fa 0x1d0c08a83a90cc6 0x1e8410f872d0016 0x35bc401421f84b2) (w 0x50c0a586cb0d1a 0x2c12c8743043e 0x118c59e8578843f 0xe842f384b11bea))))) (q (q (q (q (w 0x156c2aa87370e82 0x8b410d873f0e8a 0x19d212cc1ab054e 0x1a461f825b0192) (w 0x97c0f681f903d6 0x246aa82f105e6 0xa9c11682a30552 0x23e4378817b0356)) (q (w 0x3ccc12c86250aaa 0x2c0d582a7045a 0x1aa446d8d5484b3 0x263422e80c908fe) (w 0x3cc42d8879107b2 0x2c1a486250fe2 0xd8c75f434984b2 0xe84231845f06ca))) (q (q (w 0x2aea1d4c4a3093e 0x155475b46f98aaa 0x32447d83d91007 0x106c212814f0df2) (w 0x2c12c83490752 0x42c10f81150176 0x1fc40678bc884b3 0xb3c4a0817b0c4a)) (q (w 0x8ac42182a71ba2 0xd263eb87910caa 0x1ca21d4c93d0d2d 0x38405746f99c86) (w 0xf741f487d90fb6 0x33c3128f31045e 0x1f5c32a84970df2 0x87c08a80bb0692)))) (q (q (q (w 0x8ac153434984b2 0x55c15341ad835a 0x155433846f982b2 0xa223edc6d90bd6) (w 0x21ec0af816301b2 0x1be43ed43a98752 0x2f240bd89408fe3 0x286c51c80a7099e)) (q (w 0x1d042f3874491f7 0x8ac4368908927b 0x23e44a0817b0836 0x12e416788fb1d72) (w 0x6b442182a71ba2 0x3ada436c6190456 0x1554484c4b906aa 0x23e2436c4f310da))) (q (q (w 0xb3c0bd894111f6 0x2f241538dd10972 0x33c11581ad1086 0x11841b08bfc92cb) (w 0x33c4b283db1212 0x179c47d87a292d3 0x374425c879f059e 0x8ac0d68843054e)) (q (w 0x25c42aa8eca92e3 0xd243f8896910da 0xd2612c821f0176 0x33d23f8c7d70ca9) (w 0x4543eb873f0fe6 0x28c0558caf0016 0x96410f81150fe2 0x4343ed47f18692))))))))) (q (q (q (q (q (q (q (q (w 0x974138858c90db 0x9c630c84f31006 0x1cfc07e88db0fbd 0x28c055810f04e2) (w 0xd243f8886d0152 0x87c08a800b04b2 0x9c623f845c84b3 0xd2641b814911f9)) (q (w 0x87c005892f0c92 0x52434a47df84b2 0x232449980f50286 0x45431247f18012) (w 0x35bc36341158b62 0x45439f86550286 0x87c12c87df0fe2 0x19243ed47df8016))) (q (q (w 0x232447947db925e 0x1f6c3f88107106e 0x2c12c87df10e2 0x4543d04259843e) (w 0x1554417411584b2 0x6ac153822d0f62 0x1cb42f582208fb7 0x2f7a3edc7db0443)) (q (w 0xa9c25c87a911f6 0x8ac0d682cb059e 0x1f6c11086631086 0x96410f80bb022a) (w 0x45443982208177 0x2ee12c821f0176 0x1eea08ac2e90c49 0x4543a3421f9cc6)))) (q (q (q (w 0x263208ac7170016 0x4543f98f3301aa 0x1daa08ac0bb0f36 0x3041b18d1d1b32) (w 0x22b43be8c23016e 0x8b400484970d32 0x1e9431281ab054e 0x3cca110c1150176)) (q (w 0x4540d5822113fa 0x1dac0398d908443 0x2b2c43b81371a3a 0x125c34c82530196) (w 0x6840bd800c84b3 0x19411889f11242 0x18943f98f33019e 0x1e6c110866d04b2))) (q (q (w 0x7bc110c1150176 0x1dc32641ef8176 0x7be08a81ef0fe6 0x2ec1108e430e61) (w 0x90c07082888463 0xfa412e80af02f6 0x33c11783dd0fb2 0x19b41188f4f015f)) (q (w 0x884398802703de 0x38605d800b022a 0x1eb208ac2d30565 0x1edc61185e706ca) (w 0x1c5a08ac009022a 0x1b3c6a281f50aaa 0xd943dd845f08fe 0x4543988ec70bca))))) (q (q (q (q (w 0x2cc438b41158e8e 0x1edc16588fa83df 0x1eb42f185e70f76 0x6f40f781ad0972) (w 0x210c11582a9054e 0x38408a866d0c3a 0x2ec3d9800b0e8e 0xd84249876a83df)) (q (w 0xf7c22e846108c6 0x19b40f78ec70d6a 0x2c05d87b3022a 0x154c3d6411581c2) (w 0xd8c4d287b70bce 0xf642f387b683df 0x3a745d6845d0f5a 0x1ad20f7c1ef0ed6))) (q (q (w 0x7be0f78ec7095e 0x6b44b280af0985 0x263435a40af8ffe 0x7bc33680cf015e) (w 0x1ecc3cd80e1022a 0x42c057c00b0176 0x2be05780bb10c6 0x1a446b78e2d0cd9)) (q (w 0x2bc0a1814b0d9e 0x2be00580bb0e8e 0x3d3a05dc7ff0751 0x2461140e18fde) (w 0x45662a88430092 0x243a0d6caf71085 0x127c35d81ef88c6 0x3ccc3a084b114a6)))) (q (q (q (w 0x88600587450e7e 0x882118c3651845 0x1d142c880af0a92 0x27a43a042218016) (w 0x103c1e685490e7e 0x109439c869d0192 0x164411084150836 0x2bc00587450e92)) (q (w 0x7bc35b42219e66 0x12c42c88ab70bf2 0x1c5438887190e1e 0x2411841ef85d2) (w 0x7bc0208a3e8463 0x2c34c864d0176 0x3d3c67082211e66 0x1dc205dc0af0a92))) (q (q (w 0x2dc6cc41ef903e 0xd8c09b87370443 0x1cfc0048c23187e 0x8ac41b42598e72) (w 0x27b412c43a9977a 0x88438242598752 0x308c61f8363026e 0x88617487070012)) (q (w 0xea65de822b1b4d 0x70c4538a490cf5 0xea411080d50c9a 0x152412c82e90e1e) (w 0x2bc79980bb0c4a 0x7bc31240bb8016 0x3ccc00580bb084a 0x2c07080af0a9e)))))) (q (q (q (q (q (w 0x38649786d88177 0x2d720e1c0ad14cd 0x153c05d41ef847e 0xacc2f740bb815e) (w 0x96664287368443 0x22ac0ad81591045 0x53c3f98401016e 0x106c546800b0442)) (q (w 0xf643f98221029e 0x2c22e83cd07be 0x19cc70e42b38176 0x8b411082a107be) (w 0xfa606a840e8753 0x105420d814f07b2 0x2ec1d484af893e 0xace00582b308c6))) (q (q (w 0x8b42a482d31779 0x11741ec833a85a7 0x2ec15982d30fde 0x12ba19dc00b015e) (w 0x2bc169833b08c6 0x153c00580bb0566 0x152426140bb815e 0x1be2159c0af0176)) (q (w 0x1aba19dcbbd0456 0x3241d4c6ab0bce 0x106c2128eb9081e 0x152449e88a5082a) (w 0x2ec057800b08ba 0x1e8c2f3879e895f 0x186454a8eb88b23 0x17be520864d079a)))) (q (q (q (w 0x17bc20d864d1d71 0xcec02183630b22 0x2ec159845f095e 0xea22c8c0af0a92) (w 0x292c20a842510ae 0x2a0c4b38c230de2 0x11fc05d88f90676 0x164422882b308ee)) (q (w 0xace0578549095e 0x2bc15985491d6d 0xace057854f0176 0x3aec55683df0441) (w 0x19340a742218972 0x118c0ac80431b96 0x12e422e84610b1a 0x3afa19dc2d31212))) (q (q (w 0x2bc430c8363152a 0x3b2c1e683d9029e 0x884057800b05a6 0x3ad2212c4b91416) (w 0x106c212816102be 0x242419d83d9029e 0x3a44057800b05a6 0xacc05d8a0b0442)) (q (w 0x2ee057854f0972 0x8866bd85e50b85 0x2ee05785490175 0xace3a4846d0d75) (w 0xb4e3128027131d 0xf9219dc10d0175 0x28c054854f15ca 0x2ec08582d2884b))))) (q (q (q (q (w 0xb4e19d8eb71e66 0x1cfc38d8de30e89 0x1524169446d8e82 0x17ac36c42d3815e) (w 0x164608584af8ce2 0x2c3f9833b1519 0xcee05d833b0b22 0x164605480ab0b19)) (q (w 0x12e42c88c9b0675 0x2bc2a780bb05a6 0xb4e2f2876c8177 0x2ee05d8549015d) (w 0xcee0a581490ce9 0xd2447680c113de 0x254a1a4c92f0262 0x24cc09a81430292))) (q (q (w 0x50c33245c3807e 0xd242e1883701f2 0x2ee05d800b1262 0x3a5c35d81410cfd) (w 0x170e12f8a788693 0x45462a80410c99 0xe5c217847c8bdf 0x1c7c48c86a08ce7)) (q (w 0xc940a784950d7e 0x3e412f827304f2 0x19cc08685571286 0x3942339c0050006) (w 0x30a415488d708e6 0x2fd437a467b872e 0x1bd60028d8c8d6b 0x19ea37cc0d10ce6)))) (q (q (q (w 0x1c7c340856f027e 0xc940a784950d7e 0x2ea407c86f9016a 0x15be0688c631822) (w 0x15ba33dc989072d 0x2a6c674456f821a 0xe5c67c831b176e 0x1e960028bb08df3)) (q (w 0x1be43d2829704b9 0xf4401283291c2e 0x103c6c5841108a6 0xe5c2b780d7085e) (w 0x34409843298ce6 0x216c61443298652 0x15be1928ba90aaa 0x304a339cc630ab9))) (q (q (w 0x15bc339854f10b6 0x1afc38f82af027e 0x2d4192814f092a 0x15be5d4859501a2) (w 0x125435f895b0e3d 0x250c12f8325029e 0x1400180f90ade 0x4c405a8ba90b2a)) (q (w 0x2f6c1f0456f81a2 0x3444c2856e8ce7 0x16b22b7c0d112a2 0x3014629842710d2) (w 0xca41cb83d91b16 0xf445da43298ade 0xe5c4dc8a730822 0x15bc06b89508df3))))))) (q (q (q (q (q (q (w 0x1ec6668bb08f4b 0x1f6606b80050302 0xca42b787a50aba 0x35c37a47db8972) (w 0x1f6c2a784b90652 0x15bc06b89850ade 0x152c2e9825a8653 0xcbc1ec84b309de)) (q (w 0xca40c28b3908fa 0x1be2194c56f01ae 0xe5c1ec89a711d6 0x315412f8e268deb) (w 0x5cc0ce8bb104b6 0x1d8403181d703aa 0x188c30a870d0d0e 0xc944cb87a5000a))) (q (q (w 0xca437a87d9016a 0x188e5d4856f01ae 0x1be4625810d1b19 0x141cb87d90c46) (w 0x15bc06b83290dea 0xca42a883290a92 0xc3c29a8ad88653 0xd8c03c839a8adf)) (q (w 0xa24225815f067e 0xca433d82450ba2 0xebc05a80c10196 0x12e42c283971606) (w 0x21ec68f887c867f 0x32c194833f04aa 0xcfc3ea8158867f 0x217219fc0cb0652)))) (q (q (q (w 0xca4065833f0faa 0x188e0858a60867f 0x188c1948159123d 0x12e41aa833f0ab6) (w 0x308424a88e4867f 0x19242ae46878652 0x12e41aa86870216 0x6ac15346f5867e)) (q (w 0x1e9619f855c8df3 0x1bd43d2828d13f5 0xca425c8355067e 0x1c7a19fc553051b) (w 0x7e40a284951c8a 0x1654239883f029e 0x42c4f7845f1486 0x32c060868706ca))) (q (q (w 0x1a1e05a8325072e 0xca41178555123d 0x1bd457089fa8deb 0xa3419f88550d0e) (w 0x11c446a428d8652 0xe5c06a89a302b2 0x16341aa88eb0652 0x3545fe433f87b2)) (q (w 0xcfe1ec8329067e 0x12e44d389b907d1 0xf644758397067e 0x141c5f3428d851a) (w 0xebc1e989a2867f 0x8ac5de43ab8756 0x25e45b743e9821e 0x240888c228d0f))))) (q (q (q (q (w 0x1e962ad884e8deb 0x118422f846f07c1 0x101c72647d9872e 0x1f6e1cb845907a2) (w 0x1f6c22f81110f49 0x219c004832906c6 0x385a3d2c39708e6 0xd7c22c47db885e)) (q (w 0x1fbe20a8b508fbf 0x5ac0e489551429 0x150a3f8c4731386 0x11cc4e187f108d2) (w 0xa3433d83970856 0x11a61cb847310ce 0x1e9461383951151 0xca41fe80d51936))) (q (q (w 0x11a62348395851a 0x17f4253838d018d 0xe5421584691382 0xe5c2398867051a) (w 0xc541b980c6871b 0x1f6408589fa872b 0x24c44fd446996c6 0x1fc41ca854306ca)) (q (w 0x11cc1c684691386 0x12a4194828d072e 0x22a233dc39708e6 0x4dc22f83db0086) (w 0x1e9606a8c9b17fa 0x174408381c3120d 0xdcc1af860713f6 0x11a443389c108ae)))) (q (q (q (w 0x12a4194839708e6 0x11cc1c687a50cf6 0xe361468329072e 0x19b432a87ef0cad) (w 0xca449888350cc6 0x11a6444828d071a 0x21ec12e80c10511 0x58c0af815502b2)) (q (w 0xe5c23484a88cf7 0x186c30a891088d3 0x42c1b187d88fdf 0xca449887ef1007) (w 0x118c146838d0aa6 0x11a61948ca508d2 0xe42339c673072d 0x10c3ec439188d2))) (q (q (w 0x27ec08583910fdf 0x11a414683291262 0x30ea1c8c329194a 0x22241c8832910ba) (w 0x2d46d0832488d3 0x198c33285530ce2 0xe5c23a8463106a 0xa3419484691006)) (q (w 0x22a2234c931071a 0x35421786230fc6 0xe44194839708d2 0x3a8415e89da88d3) (w 0x1dfa311c76d0d7e 0x188c24a86c1165e 0xc94231847506ca 0xe5c05a845d0fb2)))))) (q (q (q (q (q (w 0xf1a311c10b10aa 0x19cc3114665959a 0x27ec08589ef0b2a 0xe3414683291262) (w 0x2d24199462388d2 0x2ff470b841107a2 0x11a431180d5085e 0xca41cb838d0722)) (q (w 0xe362a6828d851a 0x1c7a1c8c4ab072d 0x27f40a78495125a 0x18402180410fb2) (w 0x42c4f781330b2a 0xe4c194893113f6 0xa342a788470a92 0xa361c680b5064a))) (q (q (w 0x1c7a1c6c10b15fd 0x12543b6876b1636 0x33c5ff4393829e 0x188e1a0833288d3) (w 0xa34339c3291949 0xc923ecc557051b 0x27744b643938726 0x27f415081a705ca)) (q (w 0x15442ac822d124e 0x12542fd4803821a 0x118c30d86150cbe 0x454154839708e6) (w 0x7d41c9810d1006 0x154405a8847064a 0x215414683290ab2 0x20fc1cb847508e6)))) (q (q (q (w 0x27d4237831b1032 0xe441cb87d908e2 0x11c4237831b08ca 0x1f644fa83970722) (w 0x27ec0858bc28723 0xe421c9c3291262 0x25ba1c8c28d0a96 0x1f7c511446587b6)) (q (w 0xe4633983908bf7 0xe4a30ac54b0519 0x1fbc09943938ce6 0xca449889fb0216) (w 0x186e14685570ce6 0x301a32fc9611959 0x1a843b6871f028a 0x42c24a8595103e))) (q (q (w 0x21544fd814f19ce 0x1564401865f13ea 0x11cc23784751262 0xe4419483970726) (w 0x186c05a83250c2a 0x2d61468557051a 0x3aaa146c3630de9 0x18c6354325857a)) (q (w 0xe4609f86748653 0x2c621c9c0d316a5 0xf644d3439781e6 0x109c43383cf1372) (w 0x16562298130892b 0x19da30ac9d10955 0x1a5230dc13b028a 0x51435643918722))))) (q (q (q (q (w 0x42c5d546738d1a 0xe6e22a839a8fb3 0x102a3efc1090cc5 0x1e5c18d47ef867a) (w 0x208e08489ee9007 0x4da417c2a90b8d 0x2744724483f80fa 0x275a423c3bb076a)) (q (w 0x6f44e748558216 0x6f429348579422 0xe4630d839090b7 0x186e34d813b0d71) (w 0x1ed2312c0b50c49 0x104242ec62f0c4e 0x1eca431c01f0036 0xcca436c6270c52))) (q (q (w 0x354326841110c6 0x1cdc0a5868090e3 0x9c40548778eba 0x222605a8c429017) (w 0x2cca24fc0b5093d 0x67c13248a5905a 0x23b605a8c869193 0xcec35281450d09)) (q (w 0x23ce0a486e88677 0x1cfa47dc50317cd 0x12b247ec7470b62 0x2d47084909877a) (w 0x244670b89c6921f 0x2466314862d0e85 0x249e14189d519c5 0x128242ec85d0f75)))) (q (q (q (w 0x16c43d044a1816a 0x24ce0ff8ce2925b 0x142e285802b0129 0x236c15785b10d9d) (w 0x23044cd87428d9f 0x24b649687b29183 0x38ba367c28b0d9d 0x35c1f3495b855e)) (q (w 0x18d431c874287cf 0xcec440873a92cb 0x1dac31787669103 0x37dc3188a8092d3) (w 0x25c6216884492db 0x1d0a4bdceaf0e6d 0xe8477247e78fce 0x1eec31987489307))) (q (q (w 0xba459848bb9176 0x2176436885c9313 0x21b60c280d713e1 0x1a5a40dc0f71035) (w 0x3dc554498f9c5a 0x246462887489327 0x26660d581569233 0x1b8e76786e30f19)) (q (w 0x137a4bdc97b0eb9 0x3064787499b8322 0x5c40228daa933f 0xffe05a83fe9347) (w 0x1fb2251c0b50945 0x2d424d47ed816a 0x100e05a84028937 0x1002202c0b50809)))))))) (q (q (q (q (q (q (w 0x2d41c34401816a 0xe2605a8388870f 0xe2a1c2c0b50709 0x2d4579438b816a) (w 0x26b605a8a56934b 0x287a45bc0b5116d 0x2d46ae49bb816a 0x272605a8aea938f)) (q (w 0x35ca4e9c0b51aa1 0x2d400849d5816a 0x275e05a8b048023 0x357a4edc0b515b9) (w 0x2d46ac49dd816a 0x1bfe05a86fe93eb 0x1f5a4fdc0b51451 0x2d400047d7816a))) (q (q (w 0x280605a8f668003 0xd5a501c0b514a5 0x2d40054357816a 0x4e05a80128017) (w 0x2ba05dc0b50175 0x1e644e840af816a 0x2f1c4e840b58956 0x1e643bd842f150e)) (q (w 0x232c71f8ad29413 0x140c51748cb9bda 0x59c281828314f6 0x2f8c2eb4a0b9bce) (w 0x12ac569827d05fa 0x35e42b585690416 0xeec73d456b9416 0x252236fca750dbe)))) (q (q (q (w 0x1b7c3dc4a0b95f2 0x1e642b587450c5a 0x46e433811a8ad7 0x27042a589a70971) (w 0x1ce236fc8eb0b06 0xffa475c77f0c5a 0x18b412c4a1f8c26 0x23ae4758a1f1af6)) (q (w 0x23ac13988f512d5 0x1b7c1e6854b0a9a 0x10fc08d842f082a 0x23ae11383fa8dbf) (w 0x287e3ce862d0e79 0x752513c3cd07fd 0x1a4a514c6171e82 0x2fec316876d00c6))) (q (q (w 0x1b7c267896a945b 0x1b7c70b8cf88dbf 0x1db431687368dbf 0x1b7c21c84a6945f) (w 0x28c42b385d49463 0x15ac36f84390b36 0x6442a285708ad7 0x396c4e8419182ca)) (q (w 0x15ae2b58a1f0b37 0xc542b38a931445 0x153470b8cf9094e 0xc5c5d745678a92) (w 0xe1e1a983868dbf 0x100a518c82d13a1 0x18444244038642 0x28f62ac8508946b))))) (q (q (q (q (w 0x2a4472382451a25 0x290e1548988947f 0x4c4055803f0cad 0x97c33c4a45826a) (w 0x196233cc1f50bb2 0x1cba210c4210846 0x33432b44239016 0x196661e813501a6)) (q (w 0x29262b6806d0cad 0x12a2525c4930f11 0x11cc5434a5388ea 0x289252bc54b11e2) (w 0x14f452b83bb076a 0x1e6445e826d15a6 0x152c478842f11f6 0x279c1e88ab88777))) (q (q (w 0xeec5e387990762 0xec62a588f1085e 0x282252bc9d1150d 0x1e8c2dc83bb0762) (w 0x156400843b18a96 0x1b32504c9890777 0x34942ec4a5988ea 0xb1c6504a5f84da)) (q (w 0x245e139891714c3 0x2ac012810d1761 0xfbc1d788710666 0xec43cc8801150a) (w 0x10bc06a840f0822 0x23c421784ad11e2 0x29b60a287ca94cf 0x21145d34a798c26)))) (q (q (q (w 0x29e434789090952 0x9e435785590e2a 0x34542ee874504be 0x1cba53cca670f32) (w 0x1d1408282bd0cf2 0x2bb432b87b90d9a 0x1c5403388451666 0x4d425481311466)) (q (w 0x1ec43cc86611752 0x19e653384fd0762 0x9e417a81450d5d 0x7e4310861304be) (w 0x1c540bb81d694fb 0x29f412d8c0b02e6 0x29f6347862103f2 0x29f43a28a3315d9))) (q (q (w 0xec43d88a790cf2 0x614044467994ce 0xec42e9825b1816 0x135a044c67914ce) (w 0x4c409a8a33807e 0x24747554a7984e6 0x296c56988450a82 0x302c2eb817f0e2a)) (q (w 0x270421f861304b6 0x7e404486dd0f32 0x1d140a283b10f62 0x1abc3478a6714f2) (w 0x5145ad86790886 0x1884309868f03f2 0x110c35783b10f62 0x299c53c87450cf2)))))) (q (q (q (q (q (w 0x1ee409d83248113 0x1c5453a86cd03ea 0x22433083b7163e 0x27043578a790e8a) (w 0x184c3cc86790886 0x22653383b10f62 0x23742ac89890e29 0x27bc36681090276)) (q (w 0xec43d886131c5a 0x344065865714ce 0x492192c0c10d5e 0xd6402080391b52) (w 0xaf439786cd0212 0x32c32b80c11a9a 0x1832092c2a901a2 0x36dc18d884506f2))) (q (q (w 0x4943dc8a7518fa 0xbd44c4825f0552 0x7e431086130f32 0x1a3c0a283b10f62) (w 0x22406086af064a 0x49653386210776 0xc043e9856d122d 0x4943a28273046a)) (q (w 0x22406880cb0cae 0x155c53383b10f32 0x26044b0408994ce 0x18843238588824b) (w 0xaac309800b0e8a 0x152c3d843258112 0x1d1479981f90763 0xede04486130016)))) (q (q (q (w 0x2ea40928a4509d9 0x35479983b70d1e 0x2372092c0890556 0xede4b08d6f121a) (w 0x144c081831959 0x13b40868f4289db 0x3ccc09a8131007e 0x49419283b701aa)) (q (w 0xaac309800b0e8a 0x7d43a240898112 0x2243c486130002 0x7ac13b82ac824b) (w 0x604660825b1762 0x62156c00501ae 0x1440f58091049e 0x9b413c8ad30346))) (q (q (w 0x391a00cc799055a 0xab61558d3104f2 0x1772192c0d71581 0x2b4a1dbc25b1566) (w 0x371c11f84ed9a6a 0x4412d8c0b04ae 0x2243c486130002 0x23c2323c2730c42)) (q (w 0x41dd46798ab2 0x188404487890c26 0x1fb462b43bb8e8a 0x40088249172a) (w 0x1e2431086130e8a 0x23c421b86af0112 0x296a36ec4150776 0x14242eb86dd09da))))) (q (q (w 0x441dd88f10866 0x2243c486130002 0x1d14139855f0c42 0x96c0bd864689db) (w 0x1e2430980010022 0x35413986210112 0x19e43a28aed0abe 0x1e2430980010022)) (w 0x191e3a286210112 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,106111462809647),(3,1026919682631073927),(5,16644579456),(6,1026919682631073939),(7,657604719695413264),(8,11677450286),(9,138555109679232),(11,1089977225179422889),(12,2776772206275463635562016832073566388652957810),(17,119310837670039),(19,516155),(24,132506252222617),(26,869297544769151130),(29,102816350814342),(38,1089998116370202793),(41,138550948782203),(45,1139544862318100653),(46,76472675504789025985822864),(50,118210050850963),(53,9298240000218438680622),(56,7933036814230610911367),(66,74962034856206089942163545),(68,133056007430258),(69,114910240563337),(73,9150512881256066572303),(75,9187564022333110132913),(78,8117499738720474120326),(87,9150666050923337351265),(88,9335043392731394293913),(90,1089994818842067058),(93,9150620962150102802529),(94,13892796561),(99,1089992070465749194),(112,837754202348372026),(118,8154433764214355206280),(125,7896048723000072126550),(138,8929188005362323898502),(140,121508115734677),(141,76473745663681218024734920),(146,8928760122710826557487),(150,84672462856327),(151,86321931640974),(166,3800421136337515962385),(167,117660630597718),(168,12685058214),(169,6494033123002691993736),(170,91819019944070),(171,94018043199622),(172,98416089710726),(173,124804368777350),(174,9150593984536695742522),(175,92918531571846),(176,95117554827398),(177,99515601338502),(184,133603280773274),(187,8929151952371149299727),(188,102816082534545),(195,1139547611231781084),(198,8486344542704291176582),(200,623994626214584623076549796009),(205,3947959048583220944913),(214,846779546028163206),(216,102266259734699),(217,1053944579064430763),(218,1053937981860438154),(219,1053944578930204810),(221,1761343),(225,14161477779),(232,1013427026764472460),(236,869297544567840935),(237,1139544861445783740),(238,14429863999),(240,56826413437433838415724686),(242,1089987120783999126),(244,12953551029),(247,139102986346675),(258,1139528365952344150),(271,623996737628375285744263356448),(272,76170813065839330475040839),(274,9335133471322622247056),(276,1121529913046163637),(280,8929282595248149840011),(281,1089973376486105234),(282,16711688380),(283,101166815002762),(297,102816686661779),(300,8486466157489234174016),(306,355820107844632593),(312,139102315061402),(326,1089988771460898955),(328,1139547610225057937),(329,9187564041576979865757),(330,139104060121269),(341,136355683942519),(342,40214035505204191173613716689595867223),(345,9298023790046486437952),(346,133605428486346),(347,1761295),(351,4169428079254035619857),(361,1135020364050055227),(362,2914864813214439653393),(371,103366643605651),(373,1040449725516660883),(385,8486371572000918749358),(390,15101198493),(399,1040450275608486035),(402,118761685901447),(403,1121523315238314134),(404,4169446089253156413457),(406,968391031765778567),(408,139103321989293),(410,13892821131),(411,16980418785),(412,1026923530787553437),(413,1008889889078911009),(415,136903694819497),(417,1026944424662892697),(420,864776900026572833),(424,1080990368768385136),(426,16309305491),(427,117655663566870),(428,12550643854),(437,76473745663681218561597640),(440,1026942225639629000),(442,111611974123661),(448,132506252288153),(450,43985767317574),(451,111605799575566),(452,43985767284750),(453,43435675926542),(454,14765629579),(455,1135039055748030576),(456,702645114417717281),(457,14429593735),(458,1090001416717254861),(459,8117522241875069788300),(461,8154397743114857177230),(467,139104932790453),(468,1089999762885664792),(469,73450656270314461604733078),(470,9335151511563211866289),(471,1026944424327389391),(472,133056410042480),(473,123709555335313),(475,75264487744112721684529302),(477,1089998111403556928),(479,1085492868750647441),(484,1035945572509343772),(485,1008923428546789520),(487,626472622208501129055070486728),(497,4243233078744013488178),(498,12349300883),(499,118761685852295),(500,9335106446425853157514),(502,73148646126795141430788234),(508,12953493661),(509,6789212565475876470904),(511,531473140380483654),(512,531473140380483606),(513,4353895520541424082966),(514,531472590289027094),(516,1080969473349263407),(523,1026944424864284879),(524,139103322177744),(528,123314123386405014953541657),(529,599219198787665628807391805472),(530,1085493964436562054),(533,1089994819244777677),(538,4908907690333666459953158031581330),(548,118207634554904),(550,1433739),(551,74961665925842512922214550),(555,1090000317541171405),(557,1135043453794582643),(562,120960708993171),(563,123314123386407213708361757),(564,1035946125620830342),(565,1008923977161121878),(566,599233709660938576154574979119),(572,125359158263965),(574,127008090284167),(576,76473524289237686672859340),(579,1121521666642018461),(581,1139536064882999453),(582,307042983687456028022492430370),(584,3800466176182080364561),(585,508960090381475872),(586,626472621950201671628279701704),(588,11611070602),(589,576514084792107088),(590,1163403),(591,576514084792107040),(592,576514084792041504),(593,576514084523606048),(599,8633913976300372017275),(601,16242262243),(602,9334975834338937225364),(604,15705358563),(605,16242229475),(606,1859759),(608,136355885244595),(609,138554707361915),(610,4464643554371925901368),(611,1121529913046376658),(616,8265069165717538734161),(619,15503655050),(623,76473745663680668939780273),(627,1035929081311797422),(630,616567287582849660120770420800),(634,579423645832352694956879904815),(635,601709891971126391395910795464),(636,806203161198420015),(644,1080992019110232232),(645,5030634340138847922045896944132236),(646,1117024664621293736),(656,101166815076498),(658,7379494858986439647366),(661,9298244486775166017692),(662,105558888153151),(663,76473708765680674885042356),(665,129207180632271),(668,74961665921321318558793817),(671,1085495067303846033),(673,1080994218401956012),(674,1135037413930541228),(675,4353895520541424107599),(691,1121528813467697368),(693,76171514199761563503566962),(694,1187979),(695,9335151508814030446797),(708,1761464),(712,133605830647955),(713,106114617548957),(714,14832787606),(715,11342651527),(717,1121528813669064925),(718,1121529913448792245),(719,9297843626821280489496),(723,68009751991583457846370444),(724,1117027414004367540),(725,76171514087164425658630323),(726,1135043461982617780),(734,1121521666642116812),(735,36574396877387765930909728),(737,97866601668647),(738,869295894897729693),(739,4722659249834531618863),(741,8929061900173704495227),(745,131957033476281),(759,8929070911220041736326),(761,139104395993295),(762,1089997566144110694),(763,1089994267609227360),(765,1053963273178300555),(766,9335174029561080512725),(778,125359426765000),(781,6862891440529069260833),(783,15101296841),(785,1049465170840576134),(786,70376932425790),(797,1080977169931051089),(798,1121521666642116753),(799,15089887040847405711394),(800,9187564044322335940742),(801,3318043),(802,7895913608963064643670),(803,75264561467985289653657664),(804,11745312907),(805,1540283),(806,14429667470),(807,80273610948675),(808,9335174031210213744855),(809,7084387477404552478753),(810,1035908187906162790),(811,1089951383434608754),(812,1089989317860900978),(813,1080966173405634672),(814,133605428011155),(815,1040449723100708998),(816,11745280145),(817,1080944184179867760),(818,623997044361407779714067169424),(819,9187568545176607203530),(820,1090003063702249584),(821,139104060383445),(822,1116972981198831736),(823,9150666047630171045977),(824,1053922586415644778),(825,8855121781696299016225),(828,133055269691511),(829,1116998270503174278),(835,5132048865247069985325532231336082),(843,684627416971264024),(844,118210050777151),(858,76473561092630749182853276),(871,74961887021007882399752251),(873,1099011915244781735),(874,9335169527061703000269),(876,837749804301860922),(877,132504104698025),(879,73148314112429463764107469),(881,138554573062273),(882,133603012092042),(883,136905574113449),(884,1008886590141939808),(886,75264635291046463315312792),(887,74962330049162661013184601),(888,9335079424827686338699),(889,463919145969926223),(890,1089988771125354635),(891,116009685147786),(892,842270998598467723),(893,1026931779137937547),(894,1135006073687965820),(895,12483674158),(901,1053965466362183739),(952,864786796167815192),(967,1053965470590263392),(978,1035948875004362886),(990,133605160050886),(991,8264925050529462878257),(992,10134568984),(993,508960089509019718),(994,64878166204483),(995,125359158403281),(996,5132063721132225748185070303608976),(997,4722659247634904252433),(998,1089973374069727248),(999,38689795484596856347164689),(1000,1139536612692541596),(1002,1695883),(1003,576527830633734206),(1004,15772385419),(1005,136904567431383),(1006,129207381934287),(1007,8855279413732853203056),(1008,1026940026280878283),(1009,14497276051),(1010,34155733365231638236487712),(1011,8855301932278463569979),(1012,1204366),(1013,11946606631),(1015,972895731106586825),(1016,9335169527060629233837),(1017,136354878636151),(1018,1085492869623152855),(1019,8966153550553152667782),(1020,102266258858047),(1021,1094477525801844870),(1022,1013430876934627531),(1023,8486470650642293743750),(1024,118211527385238),(1025,1080980472493310064),(1026,4464621008332886638617),(1027,4868253719796054703968757376999456),(1028,139104596893867),(1029,4722929468561154310176),(1030,995401079087431744),(1031,125359426863258),(1032,1121523864993988761),(1033,1139547611231568050),(1034,851266649557827642),(1035,16980386000),(1036,123709018415257),(1037,118210050629785),(1038,626472924366164552817562976456),(1039,1261721),(1040,963850593868234838),(1041,12550545547),(1042,761192459732680840),(1043,4722659249834732945440),(1044,136904298733721),(1045,16174817449),(1046,132506252411081),(1047,6973445756352400326703),(1048,1008911882130563130),(1049,138553499058305),(1050,1134987379708313724),(1051,864771402066083904),(1052,8855279413732316332144),(1053,9298028310144627409052),(1054,12953518253),(1055,113809789468807),(1056,1139536065151566031),(1057,846779544618745990),(1058,1139536065151606984),(1059,1085492869623062681),(1060,139102986444973),(1061,12550791307),(1062,139102114128026),(1063,73148498426724169733521542),(1064,1139514620849135674),(1065,15369437304),(1066,15772303499),(1067,5132048864038181086215699833528475),(1068,1013423729169449105),(1069,8707921672961711906989),(1070,138555110064257),(1071,7822338331537795268742),(1072,102816284008587),(1073,118761685377159),(1074,623996742129952889802278699058),(1075,16980418780),(1076,1139534415347220690),(1077,1135043459901522039),(1078,1094501717473976455),(1079,106113140949128),(1080,8486475169637231820954),(1081,1080966725309087856),(1082,1139536064883097800),(1083,8265069192107898028065),(1084,1117015867252465760),(1085,101164868780166),(1086,13892796555),(1087,123709555384477),(1088,1008911879848984609),(1089,1532051),(1090,463918595744325646),(1091,963869287847886934),(1092,68727396507707),(1093,16980418748),(1094,1117010367815278650),(1095,10537345171),(1096,12550611091),(1097,1139547611231617208),(1098,103366643761291),(1099,12953542837),(1100,133606032556210),(1101,16309330098),(1102,846779546229497995),(1103,12550586510),(1104,4464621029226963279897),(1105,864771402401169472),(1106,8892357587952935305373),(1107,78624410157102),(1108,82473171107974),(1109,96217603424395),(1110,102816082477195),(1111,1117025761380720704),(1112,1089988770453708864),(1113,1139547611231699122),(1114,11208409222),(1115,508960090112655377),(1116,139103322128538),(1117,138555109671041),(1118,9335174030110500782264),(1119,1139547611231748312),(1120,136355549544577),(1121,138555109933185),(1122,136355549806721),(1123,136354475802753),(1124,3947959051882494025745),(1125,9187568552321284808818),(1126,139104395731117),(1127,954867036932235413),(1128,123708011389064),(1129,15101264085),(1130,120960373612683),(1131,1134992872366907451),(1132,1080992568866095151),(1133,8486340029205837258813),(1134,8929061886975671803965),(1135,1089984372004577358),(1136,783706608773414958),(1137,1121530462131003561),(1138,927821796849270862),(1139,8634085096041432768608),(1140,1080963428250927248),(1141,8965946380572113043576),(1142,4722803382616336891921),(1143,1035923583082487942),(1144,133056343752823),(1145,67705232969259177191153689),(1146,16711983288),(1147,102816686481555),(1148,133056612311163),(1149,136905372663977),(1150,1117019164310954048),(1151,10537320590),(1152,4611978786491785805853),(1153,4722911482202070384665),(1154,12617998514),(1155,1053957775351300234),(1156,123709555286161),(1157,11476877451),(1158,14429937811),(1159,70376932425787),(1160,9187577558973267247304),(1161,1026938926702100680),(1162,6604483882421530288226),(1164,138554572800129),(1165,1135037413930401964),(1167,1035925782508257414),(1168,102816753819802),(1169,134704335896755),(1170,1761427),(1171,136903694753961),(1172,12550815914),(1173,3578961118364319481885),(1174,1117024664419229808),(1175,1261715),(1176,147),(1177,136902151102633),(1178,1286286),(1179,72542449087919866625704048),(1180,1089992070465708237),(1181,123155705282656),(1182,1089999765570019392),(1183,9298167931629888307354),(1184,1026919682631098536),(1185,127005942235274),(1186,864776349868408896),(1187,12953395345),(1188,14765670587),(1189,1080969475363045439),(1190,1089988771796639898),(1191,1089973374606598168),(1192,13892763783),(1193,698140964698685464),(1194,1117027414004408500),(1195,9187505487634125914247),(1196,38688024583653332080656413),(1197,4722659249284775673885),(1198,1121521666105204940),(1199,1139544862318485724),(1200,14429601937),(1201,1286279),(1202,131954281291873),(1203,139103523545288),(1204,1117024662808698958),(1205,1085492869623152852),(1206,9150593965844059193473),(1207,120960373448851),(1208,9335079445721964552407),(1209,139104060407989),(1210,76473708765686722736128212),(1211,128107534688406),(1212,1103514963975757970),(1213,8265069192108703334433),(1214,8892357563211104788625),(1215,126455515340934),(1216,1360019),(1217,72542633411202530060918817),(1218,1532054),(1219,76473708765687265444692080),(1220,4722875425365692899360),(1221,113809252540462),(1222,1094500068206264470),(1223,5792962266562240233496),(1224,8633918497494601515146),(1225,968376734759108743),(1226,1139544860908855483),(1227,1080959577744744497),(1228,842269349062525062),(1229,76473745663680668939722921),(1230,9039481123398356762680),(1231,76473745663674068514472104),(1232,8412728726839155613899),(1233,133603280773259),(1234,563014832325402686),(1235,129207717478605),(1236,7084252354570109820987),(1237,601702334265841999153923293240),(1238,436899747295928352),(1239,118211594215559),(1240,8412710711340798935190),(1241,8634044596633558212746),(1242,15369650290),(1243,1103507267595632840),(1244,1026944424662982860),(1245,68727597850686),(1246,371420699810197729753899991054),(1247,968389382498336903),(1248,1121521666642092236),(1249,9335169527061367455961),(1250,37783433413511580656353362),(1251,563017031751745598),(1252,7969961798434873278543),(1253,1116998273120706712),(1254,1139543762403958971),(1255,1090000867967975594),(1256,125359426871496),(1257,563003285104230429),(1258,70376462540859),(1259,563003285641371677),(1260,12953493680),(1261,563014832191529022),(1262,576523981403512894),(1263,62871522186868501603516555),(1264,97866602373255),(1265,1026919683100868776),(1266,118210050506886),(1267,1085492869623087313),(1268,36876591452328371157786706),(1269,9298280542513307254996),(1270,1761434),(1271,10335953035),(1272,133603213492374),(1273,1117016417008984216),(1274,544988887132012576),(1275,1026944424864284875),(1276,38688024583653881836445721),(1277,549504033309073470),(1278,133603213525146),(1279,9335151509361906786461),(1280,21270122666335881140438523609698410510),(1281,4722929486155286315037),(1282,133605160050838),(1283,139103993176218),(1284,69820188958170200666505248),(1285,73148646153821141134172334),(1286,38690090632502035968401433),(1287,4722659249284238778385),(1288,76473229078266168074403995),(1289,4538335941879778246681),(1290,139104597319868),(1291,136905573990569),(1292,118211594494102),(1293,133605831098555),(1294,123709823754385),(1295,138553834602625),(1296,1121520016703504534),(1297,1053963273178300620),(1298,9335174027361922941128),(1299,950324398467506246),(1300,623992508823048942300705447950),(1301,563012083009732682),(1302,76169927559050308291518479),(1303,1135020368680984654),(1304,1085492869623161048),(1305,127005942309007),(1306,644071377401937999),(1307,13892763793),(1308,134156727894203),(1309,86321730297995),(1310,1080992017096761512),(1311,76171514204273961841918163),(1312,1089999766509543502),(1313,6973445782741283364896),(1314,1089987118367817842),(1315,95667913965614),(1316,1089951383904444530),(1317,73148276741502573050716192),(1318,1035925232752582790),(1319,139101174431901),(1320,36573806464478319221088278),(1321,15101264029),(1322,92919873872022),(1323,9187505493131885412552),(1324,1089994819713777692),(1326,544997684231815238),(1327,136903694655654),(1328,1121502422772441265),(1329,3578961118364319547417),(1330,1253518),(1332,136905506963637),(1333,8634067137725399154892),(1334,4722659247634904195089),(1335,13624361099),(1336,1094473127419191359),(1337,118761685926023),(1338,1139547610225058000),(1339,1026931779137937562),(1341,76171514204269013099806900),(1343,8486475169637500305608),(1344,1116991675178483832),(1345,1053958323832209555),(1347,1121520017039089872),(1348,1035929081311772840),(1349,9187505493132019638479),(1351,562985691509047338),(1355,129207381934285),(1357,130307229155533),(1358,1139544862318362829),(1360,1139516821147631786),(1361,1121523863249158325),(1362,1089973376754548902),(1365,1139540462862344379),(1366,9298276039463033012434),(1367,544999334170386520),(1368,139104060448956),(1369,1080992019110232231),(1370,623997044361407791257462669479),(1373,1053944577587634200),(1374,1135040161366761595),(1375,4169428084752130891850),(1377,4353900032388126924879),(1378,8966153550553823977646),(1379,133605764030665),(1380,129207851778258),(1381,12416393279),(1383,1139544312227045589),(1385,1089970077414260850),(1386,9150454359204419666040),(1387,614090803336724210853124178064),(1389,1040450275608510671),(1391,10403102859),(1392,1228939),(1395,4464404833902377828377),(1398,136905573990593),(1399,4722803380417381130272),(1402,126457998590099),(1404,73148646126798443791212718),(1405,2914864813214439620625),(1406,4612122903329330561056),(1408,120960037904523),(1412,73148646153821141134328012),(1414,38690090632502035968426009),(1415,1058448728716075162),(1416,133603213639846),(1417,7084252339176946802713),(1418,120956816359563),(1419,106114483200145),(1420,8117522241875204046988),(1423,123708816728209),(1424,8929093430319905046642),(1425,810743601982406702),(1426,12349489299),(1427,16308961427),(1429,4722803379867624931353),(1430,1058448728715903115),(1433,1026944424931295389),(1434,1085488470569894092),(1436,127008023134343),(1437,1121529912979284173),(1439,9335174031210012442829),(1440,122105197422654854925770786),(1442,95667646185518),(1443,139102516641946),(1444,623997044361353740367232049351),(1445,139100771664029),(1450,10268860558),(1455,436899747295928345),(1456,1163399),(1457,14765605011),(1459,8855306451275415355536),(1460,132504104689837),(1461,13355892871),(1463,9335151511563212128460),(1465,1121528813669064924),(1466,106115221594269),(1467,103366643761299),(1468,66498447057536491931697290),(1470,9335169527061367455956),(1471,12953551001),(1472,8117544759873340907660),(1476,1121521666105114777),(1477,118761685926041),(1478,486447590205251631),(1479,132504104698001),(1480,1117010364996706320),(1481,1139536064144801946),(1482,136902151209136),(1483,752135225852944398),(1485,1139544311555596466),(1486,115462278144147),(1487,118761685434439),(1488,851282595832750218),(1491,76171514204269013838307544),(1492,1187975),(1494,129207381745803),(1496,1089973375546343570),(1497,133056410632327),(1501,1135043461982617789),(1503,14765605051),(1504,1139516821147566234),(1507,9298280542513911234761),(1508,102815478497427),(1509,1026940026146586778),(1510,4501487493026295537711),(1511,8265082710607321956496),(1512,139104932921525),(1513,1139539913106481325),(1514,1139547609687875765),(1515,1139539913509281979),(1516,9298023808193931870364),(1517,8855450582408893153424),(1518,16980386008),(1520,842266600015085719),(1521,134706416558269),(1523,136904768684201),(1524,136904701575337),(1525,1013427025824710702),(1526,98416425255046),(1527,4353949574183386660902),(1529,481918149437308975),(1530,139104597278893),(1531,8486470663288824971407),(1533,7600923328665922953231),(1534,8486470663288824971398),(1536,1974499),(1537,133605831139506),(1538,133605831139509),(1539,4612194960923368357905),(1541,127005942472854),(1542,123159194714208),(1543,73148498426724169733521551),(1544,1695879),(1546,1135039063399309484),(1547,508942495175229454),(1548,124806650757288),(1549,42041744289247810449149895093815206023),(1550,1085492869623152793),(1551,16980197533),(1552,10134569046),(1555,84671925928022),(1557,6161694439867939160111),(1558,12349390986),(1559,1089992620221554834),(1561,1139531665762648237),(1562,9335174022963675209935),(1564,9187505493132221030607),(1566,10537255051),(1567,73147908135406415270502539),(1568,1139547611231699131),(1570,1013428676367556761),(1572,508960090113040416),(1573,129207717437594),(1574,12550643862),(1575,1121530463204548777),(1577,134156727894231),(1578,12617998506),(1581,8412584591307564245127),(1582,68915892971992665942253714),(1583,579413066993516285054074077322),(1585,11745280135),(1586,11745304711),(1587,1253523),(1588,103366643818669),(1590,9335169527061367193780),(1591,864790096045736000),(1594,864787345521631296),(1596,1026923531391565992),(1597,10067493003),(1598,1080981022584717456),(1599,864793943195304000),(1600,102816283992218),(1601,102816753819818),(1604,96217603424391),(1605,833262149740863630),(1606,9335151508261589835914),(1607,75264598406562216347639958),(1608,1008891537675518010),(1609,837754752641056826),(1612,594269251760900024081905549337),(1613,14429675654),(1615,133605092409483),(1616,9298280515572386455729),(1618,1761414),(1620,11476852874),(1621,9298280542510689689769),(1623,968389380350853254),(1624,1139544861244334261),(1625,14429692051),(1626,1013422628717961364),(1627,73450730012249808406995078),(1629,118209245298823),(1630,118210050777259),(1631,118207299010694),(1632,118209446797447),(1633,12550586507),(1634,118210050777223),(1635,7084360467906450227263),(1636,8744783635362990448843),(1637,118207299068047),(1639,118210855911559),(1641,1026919682631073959),(1642,14429921343),(1643,12617998475),(1644,1139547611231781052),(1647,9334921798841802260630),(1649,136902151110825),(1650,8855401009271242760281),(1651,1026944424327389329),(1653,9187577558973266985127),(1654,129207381500043),(1656,1139516821147680944),(1657,1139547610761617589),(1659,436899747228819481),(1660,8892357587952868196564),(1661,4538335941879778517017),(1662,120960373448861),(1663,1139544860908757149),(1664,1117024664621359272),(1665,8412526040113757872262),(1666,1121502422638133421),(1667,136902151127206),(1670,869297544769167533),(1672,74959009283906837427200087),(1674,136904768684225),(1676,1117015863091470423),(1677,12953444521),(1678,1117015867252736089),(1680,752166015937077318),(1681,7896134288640320413774),(1684,8929151952371149840465),(1685,869298094524981415),(1686,8597218685024632193230),(1688,8929233021562488823895),(1689,1094503367748239538),(1690,1139516820946280621),(1691,626471413208890032881357258924),(1692,35667112144808293027143702),(1693,35667554911710304667295782),(1694,1121522216330772632),(1695,125359426347162),(1696,1026944424528707788),(1697,564568667813847565138505597096),(1698,436884901942657053),(1699,1026944424931434711),(1700,626468994619191868047584755868),(1701,1008925627905581208),(1702,562985691509030944),(1703,10268844167),(1706,4464548950739855573017),(1707,770151273629868046),(1709,508942495779250208),(1712,1080994218401956011),(1713,8929061897423448850567),(1714,12349202567),(1716,139101174407344),(1717,106115490029744),(1718,9187577552375861838017),(1719,1286291),(1722,9039994569494434594958),(1723,73148498426729669305155752),(1724,16711688368),(1726,9187577558970179903655),(1727,16308813971),(1729,950362888018804883),(1730,9187577558970179903638),(1731,4722875442959758254112),(1732,1121502422705234089),(1733,133605160050823),(1734,8929260061855977750674),(1735,995407130697097386),(1737,8855225365589321138288),(1738,120959836577949),(1739,1286297),(1742,1507475),(1744,4612194984015327404061),(1746,6862873421734660751393),(1747,7084333430913241235519),(1749,133603280773290),(1750,6936818042713054355603),(1751,133603213639815),(1752,8412557571908487667847),(1753,9335169510015715664027),(1756,842270998262898835),(1757,626472622208523650349258932401),(1759,127005942497455),(1760,8523422685585539956886),(1763,623997044361407791257462661287),(1764,118209849376903),(1767,136904432885932),(1768,1139513522210095258),(1769,1053941280395296874),(1770,846779546028318867),(1773,927840490828922958),(1774,549472143847800858),(1775,481917598943272974),(1776,73148276782031671162241056),(1777,4243237584543737667631),(1778,1121497474366013608),(1779,139104932995265),(1780,1139547611231748280),(1785,128655343706227),(1787,1008905284121591904),(1788,702645114417979425),(1789,810742502202146832),(1790,1035926881885814886),(1791,16980123829),(1792,133606300901577),(1793,133605092892873),(1794,549472143847866394),(1795,57126467852216594332057647),(1797,8855504605810728960144),(1798,1103505066894467201),(1799,101166815043722),(1801,136904298659993),(1803,16711983320),(1804,8302030247994227081244),(1806,134156727763131),(1807,9150688561780017922200),(1808,124806113878154),(1809,106115489964177),(1810,12617998493),(1811,6973445756352803045424),(1812,833228057832972320),(1813,11745312913),(1814,10537279627),(1815,4722659249834733010976),(1818,1026944424595398801),(1819,1026944420635943057),(1820,7896075762190894997590),(1822,1121529912375124149),(1823,136902151151773),(1827,1121528813870317752),(1829,9335169527060830625945),(1832,1139547611231649980),(1835,1026944424863801489),(1836,1053959973032124502),(1838,9335174027911947329752),(1840,9335016377732847435862),(1841,4612194960923368480800),(1842,9335043388333347782801),(1843,1085492869623161041),(1844,1121521666642125017),(1845,1286159),(1846,1286294),(1849,1135039059975954544),(1850,132506252443793),(1851,7896075755594160406614),(1852,1139547609419653304),(1853,1139536065151566024),(1854,1089998668676251814),(1859,8892294512816187121750),(1860,977343248056573984),(1861,76473745663674069051441309),(1862,76473745668180420343922876),(1863,76473745650164369412497576),(1864,139104530219189),(1865,1139544312159985845),(1866,1117025762320244814),(1868,1228815),(1869,675598771937476655),(1870,995357646566055968),(1871,136904701452441),(1873,139104127639709),(1874,810742502202245148),(1875,4169401060405050613789),(1877,4722659249833994739744),(1878,1080962878159519856),(1880,864793391291850816),(1881,1026919682966642856),(1882,8633913994994351669371),(1883,133056611958907),(1884,1089999767046414422),(1885,138554170097787),(1887,1053955574985613390),(1889,9150639005135377129515),(1891,1117021362931589240),(1892,9335151511563211907253),(1893,1053968769125146726),(1894,8486470663288825249942),(1896,8855491099955487432747),(1900,9297996781647895527547),(1901,138554706968699),(1902,1117010369157455950),(1904,106115422855313),(1912,7895891089862395871265),(1914,139101174341777),(1917,9298122867041077305433),(1920,1135033564296872055),(1921,8486186877131357364311),(1922,1117010365802012700),(1924,1117024663345487984),(1925,1089975026156241062),(1926,869295894763380881),(1928,1089988770051088470),(1929,5132066197314019215469570044534936),(1932,1080992565912625264),(1940,1117019163908300858),(1941,9150593986187239162008),(1942,15705333927),(1945,136355684073591),(1947,1116971880411979792),(1948,9298280542513307066518),(1949,8929151952371149709393),(1954,73148498539327906729279638),(1955,130306893521050),(1956,1053948428227616942),(1957,72544072590572630381633702),(1961,1117024656970113136),(1962,1080990362393010288),(1963,1090003066655006832),(1964,1089997567486255182),(1965,1040450275608486038),(1968,4501487472134567878682),(1972,623997044361407791257596919988),(1973,8486353555403184652456),(1975,1035937327380496551),(1978,9297969755651815989363),(1980,76473745632148873069166776),(1981,1053968771004162154)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2539082 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ec47880d504b5 0x9cc32384ed0776 0x184c3a280010022 0xeee31080890f12) (w 0xeec309800b0e89 0x13b62a787b08777 0x1d1400080110776 0x2243c486210c26)) (q (w 0x156406a88f08777 0x8cc11f8cea8c8f 0x191c12b825b0a9e 0x1bc236ec0090ab2) (w 0x1b746e387d38222 0x156412b854f0f32 0x1b76323825b02f6 0x1b740aa81c3195d))) (q (q (w 0x96c2ac88f10302 0x257420746478c8e 0x93412581e50f32 0x298a33cc6790c8e) (w 0x27c33c84b511ba 0x1e2431082330152 0x2b4c12f83bb0112 0x9e4357827704da)) (q (w 0x126412e44b58c8e 0x191c13b826d15a6 0x23c42ad84688933 0x12640c1818102aa) (w 0xaa45314499896a 0x784037868e896b 0x1ec417a81ed03f2 0xb3c6ea854f0cae)))) (q (q (q (w 0x188430984990342 0x9dc1368ad304be 0x191c13c86af0292 0x12661dd80890f12) (w 0xde412788010785 0x14400c81eb039a 0x7b40fc868f00d2 0x184c2a787b105ea)) (q (w 0x1abc0a4825f0c42 0xeec044878904f2 0x9b456984990346 0x1564478864704ee) (w 0x97c31084b50ab6 0x1e2432382790d5e 0x2402028c3bb0112 0x2243c481490c42))) (q (q (w 0x156c79d40698776 0x7f400c40838106 0x1e241ce80830d1e 0x2b4c2ac88f10112) (w 0x66323827704da 0x7ac05981c1024d 0x1044205824f07a2 0x40402a81a30012)) (q (w 0xccc1888b488107 0x40402583630106 0x128c250841508c6 0x1e240a486130f32) (w 0x15400183bb0112 0x156447880690d9a 0x1abc02887b90346 0x9b4569825f04f2))))) (q (q (q (q (w 0x1dc00c864704ee 0x12e0fc87b08033 0x1a3a02ac22b1b59 0x195c037854f0096) (w 0x1cbc15481a100aa 0x240440582f10d9a 0x97c310861305ea 0x52413b826d15a6)) (q (w 0x1e2432382790d5e 0x1443dc83bb0112 0x188425a40198032 0x97c1dd80890f12) (w 0x12e32382790d5e 0x202c0f681e10e5d 0x97c310861305ea 0x191c13c86af0292))) (q (q (w 0x1ee41dd80890f12 0x66025801900a2 0x1ee400c81a10845 0x2b4c12f861300a2) (w 0x1abc0a4827704da 0x2243c4864704f2 0x156479940198776 0x30435740198032)) (q (w 0x2243c481490097 0x155c3b440518776 0x1e2430984a30742 0x23c402880558112) (w 0x22406a877b1a62 0x35447883b10182 0x19341cc887080a3 0x224156877a80d3)))) (q (q (q (w 0x2914207406f882a 0x144037808388fa 0x1534438406f882a 0x10442078f45021a) (w 0x1bc4788f33178e 0x105402880190bda 0x333c378884280df 0x14f4167860d08a6)) (q (w 0x3dbc7a2825d18f2 0x3ccc47d8411081e 0x14400c879911e2 0x1bc3dc81a38a96) (w 0x275c366406f882a 0x1b3407b8068839b 0x10442078f4513ae 0x152c4788f33178e))) (q (q (w 0x2243c481a30f72 0x1bc02880190776 0x279403c865680d3 0x23c40288019031a) (w 0x1457a8bfc8347 0x3e450186cc83c3 0x1e243098c0f026e 0x15340f0806f0112)) (q (w 0x7f600c805111e2 0x3594347825f0f95 0x1c541dd86131996 0x264c0e6424f8032) (w 0xeec0448789049e 0x29145fe406f80de 0x15340f081fd00de 0x1be47880510032)))))) (q (q (q (q (q (w 0x644278cc30cad 0x93c44f41cd80a2 0x7f647881cd00a2 0x114c54e85d11ae9) (w 0x303c5d88137135e 0x14400c81cd03fa 0x1a43cc8f3312ba 0x1a603787b911e2)) (q (w 0x23c4034854d03c1 0x1a62a580510032 0x1ec2037cf3b0945 0xeea02ac06900aa) (w 0x1ec400c87150b7e 0x20a0e6c05500d2 0x20e02a841500a2 0x9e426b8adf103d))) (q (q (w 0x224041877b1a62 0x7343db805500a2 0x103c0d18f4480ab 0x14420a83250822) (w 0x20e02a88f10032 0x10441918e29076d 0x14400c87150776 0x23c479980690f62)) (q (w 0xd6c03841a380aa 0x22dc1ce868f1936 0x2243c486130946 0x15447880690f62) (w 0x2574030864d0106 0x3ccc47887990346 0x188430989bd00aa 0x1ec409280510776)))) (q (q (q (w 0x1c600c871500d2 0x17741a08ab304b5 0x1c541dd8e290822 0x1544788f330f62) (w 0x6600c805100d2 0xe8400c84150945 0x1a43d880710ed2 0x6604487890c26)) (q (w 0x207c0798d4f0cad 0x1b3434780559476 0x5240a1814b0d5e 0x1e241dd80510032) (w 0x14631280198112 0x2e405f8e2d0cad 0x1a3c0a3804a80d3 0x2e432b404b9c5a))) (q (q (w 0x292449a4071817e 0x1c435781470d1e 0x1c2025c0cb0096 0x504357868f0ada) (w 0x12e02586cd027a 0x2b4a041c20f15a5 0x4c2044c28104f6 0x41c52441258096)) (q (w 0x3e436681410d1e 0x12e0258125026a 0x4d409880f31491 0x2dd40418300824b) (w 0xbdc08f4083962e 0x47404a4087810e 0x1cba08ec3c11cea 0x47416287b11112))))) (q (q (q (q (w 0xb6c56987b9032e 0x26c04382ff13b2 0x2c5c00c812b1492 0x18bc31240838106) (w 0x4940418934810f 0x3b6a041c04b0f12 0xc343c4409b99fa 0x24cc569411d8096)) (q (w 0x2b5a092c5931c7e 0x195a095c3450ab6 0x1dc03d837b072e 0x4ac32c89b9084e) (w 0x20c0258789024a 0x1e6408e87c70abe 0xdec07c8b18824b 0x12c3c489b9084e))) (q (q (w 0x4ae3cc811d0f8e 0xfdc58a80f916f1 0x1e244f9844b0347 0xd143cc87c70096) (w 0x4ae0958083023a 0x377c0d889cf0f55 0x2cc3978cb505ae 0x5dc58c80f301ee)) (q (w 0x2a2c1b7837906f6 0x1e2471f89c10872 0x1e6408e87c70096 0x1a3c092871503ee) (w 0x68a08ec12b0106 0x1e643fa896b13e6 0x1e2408e87b11196 0x642041c0830096)))) (q (q (q (w 0x47610883010a92 0x12c3c484750105 0x12c23a87888107 0x4ae68a800a824b) (w 0x1e2404181250951 0x234c67340838096 0x20c36681390d1e 0x1e6402587890d5e)) (q (w 0x49421c800a824b 0x12c3c4879919ce 0x20c36681390d1e 0x39a400541258d5e) (w 0x1e6409284ad0956 0x1ee2092c04b0f12 0x18bc31487b70522 0x49402587890f32))) (q (q (w 0x20c36681390d1e 0x18142b841258d5e 0x4761808199023a 0x47456981c70b4d) (w 0xf0473a8b8f13b2 0x1a3c09287b1042a 0x1abc04186cd0272 0x2d2041c04b0f12)) (q (w 0x20c02587890702 0x12c3c48799108e 0x21c3db40b58106 0x6405a87b1050a) (w 0x2c8476d80831596 0x392092c2d902ca 0x1eaa08cc4a90232 0x643dc89db08ae))))))) (q (q (q (q (q (q (w 0xd0c3e3852f0f62 0x1e6404581190862 0xa14565816502d6 0x1e2409a80830262) (w 0x18520c8c0b50096 0x1e6409281911032 0x496041804b0f12 0x1e243cc8e4b1579)) (q (w 0x1c431280830096 0x1edc31781250186 0x20c00c8acb050a 0x2d641e80b50f62) (w 0x20a061c1091659 0x22c07641258182 0x22e25484ad188a 0x91c07180150a49))) (q (q (w 0x233c07140ed95a6 0x10ec07681670326 0x4d4098808b0882 0x22418082fd024a) (w 0x20c0258789016a 0x2261de89d08107 0x1a3a045c379139d 0x1b34220813f1212)) (q (w 0x1e243cc8489108a 0x2d604187450096 0x12c3c4813f14b1 0x38e34780830e8a) (w 0x38a02ac06900a9 0x170c0eb40698ada 0x1c543fc81f505de 0x198408280a900c2)))) (q (q (q (w 0x1c432b81350262 0xaf46a7862d00d2 0x1ee407180550d9a 0x1560418745016a) (w 0xfc52484d70849 0x97c40f80c1026a 0x38c02a87b11a9e 0x81c2e3871480d3)) (q (w 0xdfc034850b03da 0x110c1a182bd06fa 0xf0471b84ad0d9a 0x38c02a87b10702) (w 0x1e6405a87b90c5a 0x20c3a2804b0f12 0x1e243cc8e5680ab 0x2e02034c0550096))) (q (q (w 0x1a3c09f86cd06f6 0x12a43cc834300d2 0x1d14025878900aa 0x12c3c484ab0106) (w 0x4fc36680f900aa 0x20c3a280690d1e 0x1a60538a4880ab 0xba439781790e29)) (q (w 0x15c48d4071804e 0xd341a580950ae2 0x22942a484891666 0x2d658f83c11cea) (w 0x122473a89fb0f61 0x12c3c480710032 0x4ec36681450d1e 0x20c3a280550d5e))))) (q (q (q (q (w 0x1ee4316862481c7 0x1b34038801901c6 0x1abc0a2868f0276 0x1c6041874500aa) (w 0x154357813b14b1 0x12c3c480830e8a 0x26c07c827081c7 0x339c1f5807101db)) (q (w 0x1b3471a80e30956 0x1abc0a2813b0d1e 0x1e24041874500aa 0x1e2202ac7990096) (w 0xfac07640719892 0x313403481328107 0x1844037406981ee 0x1e241a18b1880df))) (q (q (w 0xd74034837500de 0xb4404d845f06c2 0x105402a87991c4a 0x32f41f0406f81ee) (w 0x2d2c15081b5015a 0x1bc26182d104e2 0x3892037c0f70106 0x10d2037c06f059a)) (q (w 0x1c204dc7990142 0x1da42a487b10956 0x3adc60f83610fc2 0x1543cc806f1db6) (w 0xf82037c083082a 0xb4467e81031b06 0xa9411e809a80e3 0xfac01e8049024e)))) (q (q (q (w 0xb445808cfd1b2a 0x33b42618eb701fe 0xba44fd403d80de 0xce1a6803280df) (w 0xc6c29a88570c19 0x259c22c845f07a2 0x356c3d840838f32 0x1cbc4ca87448137)) (q (w 0x128a071c02705d2 0x12e02583a10c6e 0x14cc076c9491d6d 0xfcc025876907d6) (w 0x38c00c8625082a 0x12e31b83f507e6 0x1abc154826705dd 0x10e421d860b0f6e))) (q (q (w 0x18dc0fa804b0f12 0x12e1fa83f301c6 0x18cc00c80ed0c49 0x38c1f584390f6e) (w 0xfd402587b112be 0xfac07640ff87e6 0xfcc02587b112be 0x1e2431c862507ea)) (q (w 0xfd400c80e301fe 0xaf44c4404b87e6 0x3b6414801281c7 0x8da07fc4731495) (w 0x2b2c06088f7115a 0x4964f0891e8207 0xfb2093c22b1b71 0xe220bcc22b0536)))))) (q (q (q (q (q (w 0x8ac0aa4191874a 0x68e12d82570302 0x240a0d8c47505c9 0x112c54d41cd8b1e) (w 0x7f602186f483ef 0x32c41b83fd187d 0x1c6c0688c7f13fa 0x158c2534207804e)) (q (w 0x91e1f58607047b 0x34463f82070265 0x1bd2103c0270e36 0x242c103424f8ae6) (w 0x32c0688c7f106e 0x562103c0270e36 0x6f4153822b187e 0xe2a13dc10d022a))) (q (q (w 0x9dc12b429186a6 0x4341038130855b 0x81e29680270e36 0xb360e081c70129) (w 0xb9630986110ae9 0x199a186c54d1231 0x22ec2b583238ae6 0xc964198919143e)) (q (w 0x28b40f98a0b1451 0x153c0088e750d26 0x10e42b585730c2e 0xc9421f83710e92) (w 0x22ec2178919143e 0x15cc22b830d1066 0x22ec4e0842f0ad6 0xc364198919143e)))) (q (q (q (w 0x39d4516854f0e01 0x18b450f843f13a2 0x20cc45d8919061a 0x15ac1488322864b) (w 0xc9450f8919145e 0x20cc45d842f04b2 0x24642a5830d0c5a 0x287c21789c10856)) (q (w 0x22ec48c856b0ae6 0x12b441942919066 0x287c48c8e670522 0x20cc14884a91066) (w 0x31bc31c8df68523 0x1e1c31b873a861b 0xebc20c432392ca 0xa4419188c11c2e))) (q (q (w 0x210419143258a9a 0xc942a682910632 0x5a40b6830c864b 0xb3c186433382de) (w 0xd6e1488cf30c12 0x18e439f43718a06 0x18e43a043758f06 0x18e43c4437d8f0a)) (q (w 0x1844289846d0962 0x20c41be819f06ea 0xe6616782a2872f 0xec63c486390e89) (w 0xede460843f0645 0xeee540863318dd 0x11cc21c8867082d 0xa4419288c10646))))) (q (q (q (q (w 0x9b418643258a9a 0x1cf418d43c384ee 0xb921fbc8030c6e 0x18e43ae42e58962) (w 0xe5a20bc3250e6e 0x12437a43978516 0x17fc5844419836a 0xf0c2eb44238b32)) (q (w 0x14f421183c3918e 0x152446383250522 0x313c1ad44238646 0x106462a435b918e) (w 0xc8c2a7854902ca 0x1094634830c884b 0xd6c2cc8b090c06 0x231c192829119e6))) (q (q (w 0x109621183230a92 0x3364215c1c10785 0x109441883970b32 0xd2c21984230ae2) (w 0x231c148830f0622 0x153c00885490a96 0xf0a1cbc6170646 0x259c3038bf50ac2)) (q (w 0xf0e19983230522 0xf0c2cc8de30761 0xdd446382911062 0x442a4837d0a96) (w 0xe5c30b83230a9e 0x108e08689908787 0x152419989671602 0x245414883230a9e)))) (q (q (q (w 0x166418d83b10962 0x184c308858f0b46 0xdd419988c70522 0xc8c2a4837d0a96) (w 0xd6a212c3c3072e 0xd6e19185690aca 0xc8c46383710ae1 0xc6c1f98a6a86e3)) (q (w 0x10941ad83710a76 0xc9414883970786 0xd6e19185490666 0x17341a588750c0d) (w 0xc8c19988c70ae2 0xa441ad85290cd6 0xa44215860886e3 0x139a1cbc3230ad2))) (q (q (w 0x17441d884b1122a 0xdc41cb858f0b32 0xdd41be835b0a52 0x18442a585490a9e) (w 0xc8c46382910c26 0xdc61f58b3486b7 0xc8c19283bf0772 0xe5e199835b0f8e)) (q (w 0xdf41e6858f13d1 0x18442a484590c0e 0xf141bc8bcf0c26 0xc941e5811b0762) (w 0xee646382910646 0x15246ee819f06f9 0x20c419186110552 0x152c1dc83748787)))))))) (q (q (q (q (q (q (q (w 0xccc3e38323072e 0x2cd21adc35b068a 0xd6c1da84a5064a 0xf164f3835a872f) (w 0xe5a1e5c8670521 0x12941e583c507d6 0x11cc584439786b6 0x5a40b683ba878b)) (q (w 0x121436a43bb82de 0xe5e1cb84aa8797 0xd6a212c1f30d21 0xd6c1488473072e) (w 0x10ae67384aa872f 0xfdc242842f0dbd 0xe5c1db88c10872 0x2cfa21ac29106b6))) (q (q (w 0x230421c83f7090a 0xa441ad8397076e 0x18dc3b3435b886a 0x12a21cbc3250e6e) (w 0x2f7414843b78912 0xc8e19183f786b6 0x39ea21ac5550021 0x1694658443b9212)) (q (w 0x115e4168e7a8897 0x1164253836f1669 0xc9414888c708e6 0xf0c306446d86b6) (w 0xc942a48a230a76 0x44148845d01de 0xf0e30b89490a9e 0x126622a8a6f06cd)))) (q (q (q (w 0x42c0b080d11b19 0xc3424c8461020e 0x153c2ea85a511f6 0x11ec192854b0a92) (w 0xf0c4b38501117e 0x1266148835b0666 0xa4470682950bbd 0xfdc24c44b586b6)) (q (w 0x142e19183cd08da 0x315402481a9120d 0x144e0868461059e 0x144c186c8fb0619) (w 0xc9425a850b0a27 0xccc1e189670a02 0xf34236835b07ee 0x140472e82910646))) (q (q (w 0xfdc19983c312ce 0xd6c14883cd08da 0xc9428943f78646 0x1264463829106b6) (w 0xccc4b38501096a 0xa4419188c70786 0xf0c4b385011cba 0x231c191835b0522)) (q (w 0x163c17243c38666 0xdf42a585d506ea 0x231c1ad88bf0762 0x11aa172c2910a62) (w 0xf441d884b11586 0x13ec18d836b06ea 0xdf417284f10a02 0xc8c309853b0a62))))) (q (q (q (q (w 0xa4419988c707ee 0x27a41be42e58786 0x2a742a483b10b1e 0x28944b3836b06ea) (w 0x184c308850109f6 0xdae1488333118e 0x7041ba83b90ae1 0x11ec29f860d0a96)) (q (w 0x10421bac291061e 0x152419e8b0901aa 0xc9430681c10ae2 0x2894188835b117e) (w 0xccc463829106ea 0xdf630185d4867b 0xf8432680d50249 0x22fc2a5854f15ea))) (q (q (w 0x248c14888c706b6 0xcf4229837d0c12 0xccc1ba8a250622 0xc3414888c706b6) (w 0xf0c172836b096a 0x231c1ad832307ee 0xd6c19e830c824b 0xfdc1e1836b096a)) (q (w 0xc3646382e50646 0x23ec37883e702b1 0x2a0c57c86030542 0x22fc2a4854f0baa) (w 0x434186896708ee 0xf0c172836b024a 0xfdc191835b0522 0x159a092c333118e)))) (q (q (q (w 0x494148835b08e6 0xeec22b42e58646 0xa441ad832305ca 0x39742b84125824a) (w 0x6ce20c81b285cb 0x105c192876108ad 0xa441ad8125072e 0x1b0a148c625024b)) (q (w 0x49439d872312b2 0x1e242f38784861b 0x37e419d873a8647 0xb3c717871e864b) (w 0x1afc09d805b0552 0x97c13c89ff0d42 0x14f42ea85d90a02 0x16e47d83a71bb6))) (q (q (w 0x12340f8817503a5 0x67c5c6851506da 0x17a43124175804e 0x173c54441d3804e) (w 0xefc2bb82e50436 0x12c45368681041a 0x18343b085490eca 0xb3c2a787050a7a)) (q (w 0x3d643b481d30e3e 0x16c2c785a30b32 0x23ec1d38ddb0ec6 0xb962a48a40841b) (w 0x83602d8599041a 0x21143ae842116bd 0x14f43a5860d08c6 0x98437082630c7e)))))) (q (q (q (q (q (w 0xe9c6ed81b90ebe 0x168c18d836911f6 0x97c2ee85010ec2 0x152c39b805b041a) (w 0x1c12131c54d024a 0xb3c38f81750a9e 0x15243b284b104c6 0x17b4106826105ca)) (q (w 0x6e43b186e10abe 0x1cdc02d85990ed2 0x23ec1d38ddb024a 0x2a220bac54b0a9a) (w 0x1d94258854f122a 0x1a8413c82e50a92 0x163c47d876302ea 0x16c2cc87691eb2))) (q (q (w 0x1534092854b0e6e 0x20241678c5480b7 0x166411481991bb6 0x290475f8893117e) (w 0x114429341758972 0x376c29b880917ea 0x16642c1826d0332 0x376a0dcc893117e)) (q (w 0x1d845128cf3067e 0x1da42f4871f17ae 0x149a106c1750372 0x6a45e982cf1b1e) (w 0x1da42f4871f041a 0x376a106c1750372 0x259c47185d91906 0x8a629b87610bfe)))) (q (q (q (w 0x168c6ed833f0635 0x1d84114860b17aa 0x17a438f853717ae 0x376a114c1b90ed2) (w 0x8a430082cb142e 0x6e43b485e90e3e 0x146c0ba820d0a6e 0x373a106c175041a)) (q (w 0x389c66c42298a6e 0x4940fa822904c3 0x97c25d861d0e6e 0x97c30e826084c7) (w 0x11fc4bd82f484c3 0x30641208e510896 0x1cdc09282610a6e 0x9860cc825f0c3a))) (q (q (w 0x30640e380730121 0x1a041148cd9052a 0x1c1413081ed03f2 0x24441a7834704c6) (w 0x224c45f85990332 0x1cdc0ba820d0976 0x6e202dc05b0ece 0x2f546ed4091896e)) (q (w 0x13fc27e896717ea 0x290475f88bf0b32 0x3a342ea41758ec2 0x31520ccc5a50596) (w 0x17a438f82cf0352 0x16c0ba80910ed2 0x6e45f48dda8373 0x1da42f4871f0332))))) (q (q (q (q (w 0x1d8402d81750122 0x2462dc862480b7 0x30ca0bac6290ed9 0x1dcc0444199859e) (w 0x1df431380128113 0x8543bf830104e6 0x39d2009c14f040a 0x4f43b783c1023a)) (q (w 0x221c36082810d46 0x2e3c4ec8301058a 0x47600982151dc2 0x4ec3b780b50d81) (w 0x47439c87730292 0x353c4118820816b 0x1a8c00981b99122 0x389205ac0b5038f))) (q (q (w 0x4c05a8e870592 0x1b0409d81c68027 0x4e08e87390026 0x9cc6ce856d1041) (w 0x1dfc314800b1752 0x4e0098779040a 0x2244b740b5912e 0x17c4108095014e)) (q (w 0x4cc09889ef00da 0x1dbc67189f3032e 0xbfc16286c1027a 0x83c18082810d46) (w 0x4c77080b5110e 0x2084036808c8113 0x224084810500be 0x1a8c09e876f13e6)))) (q (q (q (w 0xb1414081970d82 0x83c67182ff0602 0x4c77080b5110e 0x4ec0dc86a28027) (w 0x17e0098739029e 0x53c4f78c211899 0x3dc02f86c10026 0x4c0a7805f0d82)) (q (w 0x1b0409786448027 0x1dbc77886830282 0xfc40f405f8026 0x1b04447805f1042) (w 0x1dbc77886830282 0x45c5bf405f8026 0x4c409a801510de 0x1ce4360805f017e))) (q (q (w 0x1dbc0a581411de2 0x53a02fc0130d06 0x4c400a80f711a2 0x22602f80bf026a) (w 0x2fc09a801511a1 0x224360813f0e72 0x22602f80130d06 0x2c443862f1ced)) (q (w 0x8d4137808d8efa 0x1ce41fc82ff05fa 0x1a8c09c86c1028a 0x2d600986830112) (w 0x2d471c826f1ac9 0x1ce43608c21026a 0x22435181450272 0x22600986830006))))))) (q (q (q (q (q (q (w 0x17742528c7d1631 0xe403c800b090e 0x20843148c3d007e 0x1b0416d8d6f0efe) (w 0x1dcc46886a30272 0x22402f80130d06 0x6540c9882b0ef2 0x3b201cc26f0602)) (q (w 0x1a8c018882910ba 0x38e473086c10272 0x17c00986830072 0x9bc134808c8073) (w 0xe417f82fd046a 0x386406e8b148073 0x2244098882114a6 0x4fc35186c101f6))) (q (q (w 0xe40a78739028a 0x4c341805f0112 0xe623189ac8027 0xa601480c51049) (w 0x167202fc2411545 0x18a4312408984fa 0x2d65c48892811b 0x2114062c4411211)) (q (w 0xa5c7a340dd9cae 0xc6c4e88a6a81db 0x3ee4b889c281ef 0x280a08ec027138d) (w 0x10fc42e412f8c56 0x12b43cb847313a2 0x20f409241938956 0x1e1c1ce8192832f)))) (q (q (q (w 0x6e621684948327 0x6040d68b770fbd 0x71c0d58838838f 0x3ab20e3c181035a) (w 0x5ec0e382cb059e 0x3ab41208936838f 0x21ca102c18102f6 0x26943da420d8302)) (q (w 0x4da10acf570f62 0x27f410a869904f6 0xb0c0de8743041a 0x71c0c18181040a) (w 0x71c0c081ac838f 0x81405487de840b 0x71c0d0829f0302 0x31e444e8838841b))) (q (q (w 0x71c0bd8797041a 0x364a0e3c181040a 0x6f40f582059792 0x22b40e38ead0382) (w 0x814645420d8482 0x4c2102c8ad038e 0x96c10682050532 0x198a102cc55038e)) (q (w 0x22b4115829b1912 0x71e0e3820504ba 0x1be2102cdbb10c9 0x32c068866310e6) (w 0x71c126820d838e 0x8543248c2c842b 0x83414b81c704a2 0x6c10281ea841b))))) (q (q (q (q (w 0x15642aa889517da 0x36ac10d822304a2 0x8160e3820d053e 0x8140e381ab1951) (w 0x83653d85dc840b 0x8a610a8e0f038d 0x1bc455a82491af9 0x1e5c128817b053a)) (q (w 0x27f41028215038e 0x6ac2ac800310e6 0x2f8c2fd42618452 0x3ab40ca85d712f2) (w 0x88c2ad82a30382 0x98412a855503d6 0x354439807713fa 0xc1028215038e))) (q (q (w 0x71e11481ab0012 0x7ae0b0815f042d 0x8160e486050a89 0x9cc11a8ca10601) (w 0xc2c2888752842b 0x16d400c4217860e 0x9861a585088453 0x2622131c4731db5)) (q (w 0x2a0c483427b91ba 0x3ada14dc009021e 0x11e418d8a0700e2 0x1a45bc40718f32) (w 0xd7418d83f1157a 0x3b6c67e84c314ee 0x1a6038879908f2 0x1172038c41b1891)))) (q (q (q (w 0x48a14ec7990916 0x1bbc624412385a2 0x1ec43b48519144a 0x48c75b895f06c2) (w 0x21fc3c483f100aa 0xfbc60f8315007a 0x1e64245829d00d2 0x9c41f3891280d3)) (q (w 0x11fc01e879901f2 0xf675b8c1f06ba 0x195c07e83db04e1 0xc444a6403d807a) (w 0x3e401e827100d2 0x11fc28c845e807b 0x181a034c0f91d6e 0x1a407c827107de))) (q (q (w 0x3e4503406988fe 0x1c9c75b80690636 0x3a2034c03d0bd2 0x20441f080a70142) (w 0xc3c0178b89050e 0x1c9c5be85070622 0x194c4c4402f8622 0x10fc2a485f70e5a)) (q (w 0x18442aa801117ce 0x2df42838eb70c3a 0x205416d82a90622 0x3e4138802f0bda) (w 0xf42f4806910a2 0xbe23f860d08fe 0xba01ec1491891 0x128a017ceb71d46)))))) (q (q (q (q (q (w 0xd2c2d540698836 0x8b410685090622 0x52425140a18446 0x3f6473878281d3) (w 0x1aba091c455139d 0x6214ec6b30bc2 0x2c7c2de429f8b6e 0x30d442042c59666)) (q (w 0x22e1b7808a8593 0x81a172c0d10075 0x33943c3433385d2 0x1d140378714867b) (w 0x30fc099433f8f62 0x8ac11680d50212 0x4445e042e585ca 0x1ed40fa874886b7))) (q (q (w 0xdae21c8e7886d3 0xdb631d84d10f0d 0x27600181110139 0x8321bac2bd0ced) (w 0x371a1bec2770a06 0x9dc1be825b1b82 0xb94111822d13c6 0x1ca42f287a686fb)) (q (w 0x6244cd8aa4872f 0x3f607e85768763 0xee60c589211281 0xeee13c84430bb9) (w 0x291a101c2030601 0x15cc14643c3804e 0x32c4c5813287e3 0xf0e38283c30262)))) (q (q (q (w 0xfc11a82970db1 0x9cc1f280271aca 0x2c1398257026a 0x139442c43f78c2e) (w 0x25c02f88ef11d2 0x11c41d816702a2 0x1c7c36c82c901ea 0x324411a830114c2)) (q (w 0x9c1f283f701a2 0x2c13985bb10a6 0x21f436c40478c2e 0xb1c10a42c98e3e) (w 0x32c1648215846a 0x185c005802701a2 0x40238131008e 0x11e1e183330c2e))) (q (q (w 0x11a164c9c10bb9 0x227c38f43e58ab6 0x23921fbc3e5004e 0x1c7c1fb807b1106) (w 0xfde023802707ca 0x73c1fb88a7113d 0x9c1f2871f008e 0x9c425871e87ef)) (q (w 0xfdc06880cb11ca 0x31e2023c3e5008e 0x96c12b8d0d02f6 0x1d6c2dc808c87cb) (w 0x1d9c3b18bfd0eda 0xfec69a80530ab6 0x5ec0c0823f1246 0x96c12b8d851816))))) (q (q (q (q (w 0x2c13985bb008e 0x9cc0fd830080a7 0x77c6b541fb8016 0x5ec6be8ddb0492) (w 0x7ee0fd800b04e6 0x8fc2eb834b1479 0x23d40ff8c5d14be 0x2c68380a504e6)) (q (w 0x2c13981fb0602 0x1dba029c55b00a6 0x293418041fb8b72 0x8400582730aae) (w 0xc040e08d0283ff 0x23ac78543f7928e 0xc041078209046a 0x105e68382730b76))) (q (q (w 0x1c8c1548bf31819 0x108620b800a8833 0x341c10d80010831 0x118c61c44198016) (w 0x2fcc3d7444b8bf2 0x3aec20c844b0e66 0x154c2eb8de90b1e 0x249c1548f0b032a)) (q (w 0x108411a830116ce 0x23d40ff8d070436 0x7fe008800b04e6 0x62420cc1c107f5) (w 0x8d411d85bb0602 0x2c139825704b6 0x37fc1fd41ff83fe 0x2d9a1fdc9471dea)))) (q (q (q (w 0x1062210c3010312 0x8d418089470476 0x48220cc2730b76 0x121c1bd8e0501de) (w 0x1db41718b330bca 0x10e421f89c10166 0x654493822f1bd2 0x10841548f0b0382)) (q (w 0x9cc47a823516ce 0x7fc3ae88290e3e 0x11c02980110002 0x35e4474821b0016) (w 0x341a059c0530016 0x2c13980b30842 0x11c450e40b380a6 0x7046ed82491ada))) (q (q (w 0x2cc11a8301128e 0x4400081ff0eba 0x2c13988f500a6 0xfdc11a4053808e) (w 0x18a43b680b39bfe 0x48613988f50ece 0x80c180855709cd 0x23d405941ff84e6)) (q (w 0x7fc09040b384e6 0x9cc68382570042 0x18bc540412180a6 0x37fc77a81ff9d5a) (w 0x2e52101c85d128e 0x482171c2d90412 0x48602982030832 0x9bc090817b0841))))))))) (q (q (q (q (q (q (q (q (w 0x10660ca830087ef 0x59c1fb8aa51bd2 0x5d43b343f784de 0x5d41d7848682eb) (w 0x1b8c493883b0872 0x5a40b3805307ee 0xebc40b43f784de 0x21743ee8b6e8897)) (q (w 0xc541fa83f307d6 0x217446288410896 0x14c1fb896902d2 0x37fc1988eac87ef) (w 0x2a02225c85d118a 0x37fc225862f0662 0xfdc029885d118a 0x112e2ad8b668663))) (q (q (w 0x9cc1fb812116cd 0x169476444558662 0x11ae1398d351bb6 0xfdc22a85550ab6) (w 0xd2c55944558662 0x89c71e80891a0e 0x115422581748113 0x4841fb833104e6)) (q (w 0x54417e405380a6 0x189c37e412184d2 0x14a0baca8102a3 0x230c00543318a9a) (w 0x23346ff896c87ef 0x376a225cde71056 0x14c41588cd1bfe 0x189c3b544558662)))) (q (q (q (w 0x82c6ed446d8016 0x20ac11a8301012e 0x11543b6846d04e6 0x139a029c33100a6) (w 0x88c1348f490aa2 0x362423543319ad2 0x156c3ae86350016 0x14c16381c70aaa)) (q (w 0x163c2f380fc88ab 0xeb411487890436 0x2b1427387830f0a 0x2e543ae85570aa6) (w 0xb1c005800104e6 0x11c22a801100a6 0x2aac7bc839a81fb 0x23bc0e280351aca))) (q (q (w 0x96c66f81891ede 0xd62ab84e705ca 0x2e54139888b0eba 0x1d9a114c053058e) (w 0x2e541148635006a 0x115407e88c504e6 0xd602982c71116 0xc0c5628cab0141)) (q (w 0x7ea07ec273172a 0x4ac50d808d080e 0xab412a818f156a 0x3f41618df706fa) (w 0x155c7a487830972 0x1e1c1fb827311ea 0x1e342a987850bc6 0x1d7437180110002))))) (q (q (q (q (w 0x1b8c02380110002 0x340a046c053006a 0x9540bd818103b2 0x234686837d01fb) (w 0xd41fb827311ea 0xb9407e403580a6 0x9cc47a8d0d07ca 0x2c2ad8968811b)) (q (w 0x2ac2046c053011a 0x1ff422c40fd837e 0x2f046d984730fe2 0xb1c07e8aa11b56) (w 0x80c112826f03fe 0x36ea07ec00b10ba 0x155c6788ac50f92 0x80c112896901fa))) (q (q (w 0x2c42e82c7011a 0x2aca01ac053006a 0xb9412d408d89ca 0x4ae1398d0701fb) (w 0xd602982150069 0x2b520dfc21500a5 0x5d40f482c102a2 0x112c2f98dda82a3)) (q (w 0x20ac5b481511bfe 0x6fc01a80530016 0xf740678412806b 0x1f044a840538656) (w 0x546001867f028e 0x6fe09381bd05cd 0xee40eccc191131 0x62c11689fd037a)))) (q (q (q (w 0xb9c0ab41e98482 0x388450d41fb9b56 0x2409380a7037e 0x9740f48170824f) (w 0x1fda0dfc22d04ae 0x6fc2c884bd09d2 0x8b4002812704ba 0x6fe08681be824f)) (q (w 0x7a60ab890b13f9 0x20143b5422593fa 0x34408682248453 0x227a112c1bf024e) (w 0x1aaa173c2e500fa 0x22a2181c13b103e 0x25dc1f38be70de2 0x1832195c31b12ba))) (q (q (w 0xdf623d845f06e6 0xcae11582e50655 0x152c4c380bb0645 0x28546b080030abe) (w 0x18442d48c6d191a 0x2d1c15082230546 0xc8e0b884c306fa 0x45400182e702f1)) (q (w 0x2d1c1be83230656 0x5c415084c311f2 0x11ec49c41158546 0x2dbc1f7894882f3) (w 0x3adc1fe84c302f2 0x288c1f78b0882f3 0x4341f642e78daa 0xcae4dc8cf88647)))))) (q (q (q (q (q (w 0x332c34781f31379 0x184406a864d00c2 0x8f21bec0550c3a 0xf1417386070096) (w 0x2ec1af878908e6 0xdf41f680030dea 0x187400886110f6e 0x153c2a6829b0a96)) (q (w 0x43408a82c7127a 0x1e9211eceb70986 0x252457c864d1aca 0x9dc02585d717c6) (w 0x2b4c11e850311f6 0xb1c16582cf127a 0x130c75b810d022a 0x152c30e854f0022))) (q (q (w 0x44432b404b8a9a 0xcae239832a847b 0x1ec1f68c1b0ab9 0xc068813700fa) (w 0x4ca03ec10d000a 0xc4403e437d80f6 0x12c75b88f90986 0xcb606b832c80fb)) (q (w 0x5e619681791d71 0x16a45be80ed0c15 0x3304111831512ce 0x9dc0cc8ad281db) (w 0x33040d1822301da 0x1f44b3800301ae 0xc8c75b84c311f2 0x156c75b80050006)))) (q (q (q (w 0x288c1e8868681db 0x259c002804b0636 0x156c26188f900fa 0x3d2c12d40ed81da) (w 0x157423e8185065e 0x12c259832301ae 0x3b475b80050006 0x3b4086884c81db)) (q (w 0x3b20ccceb70986 0x259c0cc831b02f2 0x12c47c84c300fa 0x3b61f4865680fb) (w 0x1245b784c1054d 0x11cc22e845f1602 0x290c08a41798222 0x12c3d880550c22))) (q (q (w 0x1f40e780ed0222 0x8f20ccc4c31d6e 0x73c076410f821e 0x3b675b807d0986) (w 0x117c23980010f11 0x1d145e080ed0092 0x43c26186110332 0x3fa076ceb700fa)) (q (w 0x3fe02a87b108c6 0x117c0218c8b01f9 0x5ec2ad8a4101fe 0x130c0d586f1054e) (w 0x1f4087804b11f2 0x3adc30e80ed0022 0xf5c15685a881ff 0xb3c6e88ad3014e))))) (q (q (q (q (w 0x195c22e80ad0542 0x130c03e810f01fe 0xe5430340ad9d6e 0x12c26180ad16de) (w 0x3fc32b8eb708ca 0x2244698404b80fa 0x195c02a87ab1bc2 0x3ae4261847308c6)) (q (w 0x3adc03e80ff0096 0x3b4008810f1366 0x3fc32b8eb70c3a 0x168c0ed404b80fa) (w 0x3f412a407d8622 0x3b600483e8815b 0x17ec580895d12f1 0x2f8c076887b013a))) (q (q (w 0x36c40c785dd0bae 0x23e413b80ad02f6 0x12c2f382cf1ba6 0x3f675b84c30596) (w 0xf1422e82e7048d 0xd7c088847302f2 0x28243d440ff8dea 0x3fc3c280bb0a96)) (q (w 0x1eb4154861d0c22 0x1b24181800301fa 0x44402585e705a2 0x3adc26182c7127a) (w 0x2ec06a8dc081ff 0x1eb416788f90c22 0x12c2f3800301fa 0xcaa087ceb70986)))) (q (q (q (w 0x5e422e83cb07a2 0x3fc087878508e6 0x12c2f388f90986 0x43e75b811101fa) (w 0x15343c28557015d 0xc087809d08e6 0x3f402585e70c22 0x2762618eb701da)) (q (w 0x57c2cb8a0d0751 0xaa430e8611013a 0xb3c6e982c7127a 0x1eb416886c90596) (w 0x3b402585e701fa 0xea204ec4c31d6e 0x43418140ed95ce 0xb4436482c7127a))) (q (q (w 0x3adc02585e70986 0x3adc14680fe821f 0x9d44fc83a881ff 0x1874308809d04be) (w 0x374c163893d0552 0xb4436482cb059e 0x12c2f38eb70986 0x18743088b0c813b)) (q (w 0x1eb4163893d0552 0x130c75b810f01fa 0x29520ccc04b0bce 0x5ec0cc86ab0192) (w 0x179c1678dd3013a 0x3adc26182cb0096 0x165c47b815e813b 0x374c13a809d01fe))))))) (q (q (q (q (q (q (w 0xb2c02585e7059e 0x43c0768eb70986 0xb1c49e82a90c3a 0x3f43d68eb70986) (w 0xdf2025c04b0bce 0x43475b409d821a 0x12c08a8eb68193 0x9dc056404b8192)) (q (w 0x4344fe40c982fa 0x3f64d181fa81db 0x2502076c0ed0095 0x32c0f440ff83b2) (w 0x3b406880fd0532 0x3b602581bf0096 0x982087c41b0989 0x37a46f3818f09c6))) (q (q (w 0x2c1398d071126 0x12c79688b2822b 0x1d020c7c0ed1d76 0x1b4a0ccc71b0bd6) (w 0x99c06a814f039a 0x184475d81150332 0x3b1c12b80c11576 0x3b40258255031e)) (q (w 0x12e40e685848347 0x63c76382670346 0x354060814f1576 0x4540cc825504ae) (w 0x3b4308804b1d76 0xa247968b9a8347 0x12c75d81150316 0x16ec0d180ed0c22)))) (q (q (q (w 0xf344d541bf81b2 0x68c12f86190802 0x6fc12e80d5029e 0x18440258ebb022a) (w 0x61445a41bf81da 0x62c1448b9b0972 0x3b475d811504ba 0x62e0d186110096)) (q (w 0x2dc06a8085037d 0x16ec07680d90316 0x106c385815c810b 0x2f7450285bb029e) (w 0x30475d804b082a 0x5764ce858481b3 0x30412e825f09d2 0x62c25c815c8317))) (q (q (w 0x18640428abb01b2 0x18440258ebb022a 0x2160d1825f01da 0x36630e8a130619) (w 0x22fc0a784150801 0x13741e683d9016e 0x63c25c858704ba 0x21476388b30b32)) (q (w 0x12c30c8611022a 0x1a2a042c0ed1d76 0x12ba076c67d0bd6 0x1b2208acd4f0ada) (w 0x4520aec6b90bd6 0x3b409e8abb18ce 0xa0417c41158282 0x37c094418b841e))))) (q (q (q (q (w 0x8240e58f0d012a 0x182c2d0818b1d6a 0x11fc02582db0c1a 0x2f41b340df9d76) (w 0x7aa027c059009e 0x804109806d00ce 0xac0278095011e 0x307c73280b11d6a)) (q (w 0x12c32e80df01f2 0x3aec08a815d08fe 0x17406d81308057 0xb6c527884901f2) (w 0xac076814b0332 0x3aec08a815d08fe 0x13e1e180108057 0x49202cc5990b05))) (q (q (w 0xc54240405d8406 0x2c600287fe812b 0x1f0206fc4710719 0x14234412992a6) (w 0x63e31b89888317 0x1f20d1c44b0249 0x18c405d407d8632 0x6fe18b856e8177)) (q (w 0x17ea0c6c0050319 0x43411841cb91aa 0x38e31b80e2839b 0x2e9a0ecc215082d) (w 0x294402341db9c2e 0x7ae1ae8a1083d3 0x25fa0fdc6350945 0x16e42014201800a)))) (q (q (q (w 0x82631c89888407 0x17ba107c62f0b91 0xe9450042138212 0x8c617489bc8447) (w 0x8f6176812505e5 0x96c277802317cd 0x13fc0bf855704ee 0x2ee2dd80ba8047)) (q (w 0x3a3a059c0b303b1 0x10bc0dc424784da 0x78606781e08373 0x12e2111c0630445) (w 0x17ac392428189fe 0x17ac38e428d8f26 0x332422f42998ea6 0x231207dc47301f6))) (q (q (w 0x68e1fb800b0346 0x15c2150cf6b1075 0x12b41a582a105ee 0x14ac0d1854b040a) (w 0x5d2150c00b10ba 0xbf417f82690416 0x14ac150817590ba 0xc6c733847504d3)) (q (w 0x189c238846f0f3a 0x68c005847310ba 0x5d636d81748543 0x68c239800b10ba) (w 0x8442828570855b 0x81416186fd0597 0x399c1508f49055a 0x11bc313879d0636)))))) (q (q (q (q (q (w 0x2c239885d08e2 0x81416542a18346 0xc6c733817515aa 0xa84238846f0f36) (w 0x68c005847310ba 0x1e6c18d8e6704d2 0x11c423a846f0542 0x68c005847310ba)) (q (w 0x2c239885d0a9e 0x11cc42e85490346 0x3da0bac1a30016 0x12a401a83830a92) (w 0x21744b583150c3e 0x68c3cd81750016 0xd41c180f6840b 0x1fd401889f30952))) (q (q (w 0x187c10286270f3a 0x68c005885d02ea 0xc6005885d0a92 0x219c4b583b506e1) (w 0x130412a40f7902e 0x9bc68d86070842 0x31f40ff837910d2 0x187c07b805d078e)) (q (w 0x205c42484a91bfe 0xc400580350706 0xec2005c1750346 0xc60b3800b04e6) (w 0x9cc27f8de90099 0x9cc6f2404d8016 0x134018405d8016 0xc046ff805d0063)))) (q (q (q (w 0x5d60e28ab081ef 0x3da046c3410119 0x10aa07bc00b04e6 0x1a32047c08f06fe) (w 0x185c0eb41a380c6 0x7fc030808e83ff 0xcc0088b671a86 0x35b46be80210872)) (q (w 0x9240b9825715da 0x20a40b381210476 0x7b407b86e31076 0x85411a8301032e) (w 0x9cc2dd88530226 0x1b2a010c6170016 0xfe4019c6d10c52 0x65c0c480f700ba))) (q (q (w 0x2c13982150602 0x382c66c408f8042 0x34d41718aa505f6 0x9cc0b5816505b2) (w 0x3dc0ffc00b0256 0x2c102c12b01ef 0x59c2ac824684d3 0x3dc371426f8016)) (q (w 0x3de005808f0256 0x816005808f0409 0x1a4c3bf82bf0f4d 0x5343d042a18c52) (w 0xa8434681930ef2 0x44217857d0046 0x65468d89270bae 0x125c6838617006a))))) (q (q (q (q (w 0xfe455281d90602 0x3dc01082050066 0x2c139808f0256 0x23c0cb805c811f) (w 0x84102803307f2 0x277a010c00b04e6 0x135c6a189c106fe 0x20a42dd88530856)) (q (w 0x2bb421c805f0696 0xc040e0805d0492 0x2d9c005823504e6 0x4841248ceb1afa) (w 0x9cc18081c100ba 0x1e82019c00b046a 0x1e7a047c7790406 0x1a2419489c1134e))) (q (q (w 0x9cc2dd88530406 0x3de01a800b082a 0xca44e089a70eed 0x16ec42980f70d06) (w 0x248c68d86ff128e 0x175c2be8023011e 0x2dc6558d07032a 0x9cc180818904b6)) (q (w 0xcc4938415085e 0x3de01a800b042a 0x19f439482bf0e41 0x15f4011808f01ee) (w 0x341c12d85d7016e 0x65437f8415085e 0x346c49381891956 0x8541808033128e)))) (q (q (q (w 0x8e0058273006a 0x172019c5511d75 0x2c6828b950582 0x3de6bc800a811f) (w 0x91c02e8d351aed 0x2c13984df0062 0x16940ba805c8243 0x2b41638ceb0312)) (q (w 0x8c13980f70242 0x854005414d8016 0x6140598b6682eb 0xc40a6800b04e6) (w 0x862059c02302ea 0x2cc68381ff07f6 0xc400582730b76 0x172059c02302ea))) (q (q (w 0x2cc0c9cd3504de 0x2c13981750062 0x13402e40b38046 0x2e546b48cf105b2) (w 0x9cc011814d0166 0x1efc57d40238016 0x9cc0c9404d8d0a 0xc607b80310016)) (q (w 0x15441348c2b0f09 0x1bfc0008723004e 0x8c01081210062 0xd6a018c0f703da) (w 0x214c0ef83311d66 0x9cc05681890b76 0x2ce018800b01ee 0x2cc374800111c1)))))))) (q (q (q (q (q (w 0x3acc5bb8021030a 0x214c01181df0662 0x9cc05681890b76 0xc416380f70016) (w 0x2cc091855c8167 0x2f046d581c51556 0x77c1988eb300ba 0xc405682c70312)) (q (w 0x214c01a838301ee 0xc600582730b76 0x1c8c3b785b91111 0x147c5ce40b38826) (w 0x70c1aa82570972 0x5f455a86e9045e 0x2c139803102ce 0x248c05941218046))) (q (q (w 0x2a247b782510142 0x2c1398ceb0242 0x43c1878d0f0e 0x84011803100d6) (w 0x2860058273185a 0x2ce00582731859 0x104c3b7829f1111 0x8ac79c8723011a)) (q (w 0x1e343c38251045e 0x8c010806b0002 0x2c13981c30062 0x2cc0c286e9164a) (w 0x9cc03580010142 0xc401180210016 0x175a050c555011b 0x5c11f8a5f04c2)))) (q (q (q (w 0x156401882731ed2 0x2c0958d07011a 0x316c62f8b94802f 0x16ec4298d650142) (w 0x5c044812b04e6 0x21ec005808d0ab2 0x9cc683825b014a 0x343441d40178016)) (q (w 0x9cc044805d0b8a 0x5c0bd80310016 0x34aa044c08d0ab2 0x22455a8ceb0492) (w 0xc400b808d0ab2 0x33aa00bc00b04e6 0x95c12d8bfd1246 0x9cc01a838301aa))) (q (q (w 0x22600b80030016 0x84000864900d5 0x5c08580310046 0x9c2f28090811b) (w 0x1e3439187830ede 0xc40118021011a 0x179439140898112 0x5d4044408d8f1a)) (q (w 0x2860ec800a8113 0x2843df855109e9 0xe0c03580010f0e 0xc40118021006a) (w 0x1564005812b0112 0x5cc02640a18112 0x1c8c0138787006a 0x2840c1806b0002))))) (q (q (q (q (w 0x8c01080310112 0x42b680168003 0x23c5308cd68003 0x2c04480a102fe) (w 0x8d2000c001002e 0x82c108805d012e 0x6000800b01ee 0x2e34488c90ec5)) (q (w 0x1cc200bc6530e45 0x1a4a010c69b04ce 0x8e33e867f15fa 0x39440c381c913c5) (w 0x326434e40319166 0xd639d873f0e8e 0x61a026c3f50b59 0x1a1202ece510392))) (q (q (w 0x35343c640238046 0x1d9c11486a080d7 0x23e1d083888113 0x235c35c82bd0e65) (w 0x2862d08cfe812f 0x2ce22f8c2f08c1 0x35bc4518c3d106d 0xd8c37d40f78706)) (q (w 0x48e08589448243 0x50435d815101ed 0xb8207bc73b0cfe 0x4ae12085cb0506) (w 0x5bc0b4816d0b95 0xd7423d80c6829b 0xd7404140c7862a 0x15444ae84330976)))) (q (q (q (w 0x5462a4804a8107 0x3a2063c0c70095 0x2e242fb894f0742 0x43a280c71382) (w 0x184404181510f62 0x10540a68edb0096 0x6f401782e08107 0x273c3068973008a)) (q (w 0xd7429a847b140e 0x3122063cedb0096 0x2e2420a8497002e 0x20c2f48001018e) (w 0x17dc2a4872d029a 0x12c00080c71382 0x20e04185e9029a 0x12c23f8ced005d))) (q (w 0x2e844e7402f9db6 0x31e1ae85350c1a 0x12c041855311bd 0x1142aa80c68107) (w 0x14d44e7847b140e 0x116025835d1db6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,193),(3,1026919682631073927),(5,569514683064129314324029595695),(6,1026919682631073939),(7,657604719695413264),(8,11677450286),(9,14362001441),(11,8265006138415116664865),(12,16241320050),(16,9150422813657874776121),(17,623989486730117550786159575056),(19,516155),(20,92919001415815),(21,70729835130744121479405601),(23,133053390495867),(24,626472924476817994562544238760),(25,138553968771195),(26,614090803521236679886690058296),(28,995348849868939296),(29,102816350814342),(30,4169401058206027358233),(34,133054665801851),(35,639039),(37,16242262139),(38,1135043461982658740),(39,11677581358),(40,1089941486756053054),(41,1094501717474140307),(42,16241279009),(44,1139547611231699154),(45,76473745542064784752468046),(46,1139547611231649965),(47,136904768463029),(50,118210050850963),(52,4722911471756710117408),(53,76170591209447962200899616),(55,549504033309073455),(56,4464621025927757422624),(62,139104932765884),(65,1121529362686361723),(66,15704932475),(67,549505682912452670),(68,614090802635468642497459511328),(69,1090000316467355818),(70,1135030263882932320),(71,508960089508986894),(72,576527829425643582),(73,9150512881256066572303),(74,9335147007963584798933),(75,1135009371148263485),(77,73148867037286541061120032),(78,12550791303),(80,1139544311152943261),(86,12550865062),(87,9150666050923337351265),(88,1035946124345983123),(89,1089988771125084306),(90,76473745663674070125183129),(93,126452830773345),(94,13892796561),(97,129205167079563),(98,123708548259985),(100,136901748400263),(108,37222278565182392821467849491166265369),(110,1139536065151049873),(111,15101173899),(112,837754202348372026),(113,4612194960922563051549),(118,1053944577050763280),(123,8265073695707525283873),(125,626472622208469602207874605210),(126,1094478076094636166),(127,8965928365623847772328),(129,102816082501695),(135,4464643554371925893176),(138,8633913963653236006941),(140,68010047157495888950247560),(141,76473745663681218024734920),(142,563017031751745595),(144,1026934527917006987),(145,105563519238208),(146,1572993),(147,16308986003),(148,85222284820504),(149,616567286549913093074104582267),(150,84672462856327),(151,563003285641101341),(166,133056276414587),(167,117660630597718),(169,6494033123002691993736),(170,91819019944070),(171,94018043199622),(172,98416089710726),(173,124804368777350),(174,1053944577856069660),(175,92918531571846),(176,95117554827398),(177,99515601338502),(184,133603280773274),(187,8929151952371149299727),(188,76473708756678423768162443),(195,1139547611231781084),(197,126458267287699),(198,1035930730310582419),(199,508942496047685664),(200,508950193299922958),(204,1053947878404218944),(205,3947959048583220944913),(209,8855085735304879267855),(214,846779546028163206),(216,76170628665955890754912428),(217,8929278091647650201771),(218,1053937981860438154),(219,1053944578930204810),(220,9335110970919289037015),(221,1761343),(223,1139544861915750605),(225,14161477779),(227,131953946124400),(229,128657626120331),(230,1090000316802752651),(232,1013427026764472460),(233,70376663965755),(237,9298280542513307295960),(238,14429863999),(240,1035946125621051539),(242,1089987120783999126),(244,4464575984432314523670),(245,9335110971468037849243),(247,139102986346675),(251,614089896642359503180113969304),(253,508960090113048608),(254,1089988770118361227),(256,15436464275),(257,463919145969901590),(259,12885426239),(260,4169401045560368422944),(262,9298280542513306992820),(263,4464643552723128221752),(265,1089974476467167366),(267,128651048616003),(271,623996737628375285744263356448),(272,76170813065839330475040839),(273,316949526463983671418852597777),(274,1990843),(280,45339440894791830909222926),(281,1089973376486105234),(283,101166815002762),(286,292768064666468384),(291,9335174029561080225960),(295,963881383482187891),(297,102816686661779),(300,8486466157489234174016),(305,1089994819714367611),(306,355820107844632593),(312,139102315061402),(317,4908803684931148248983389033848864),(320,1121524965713928361),(326,128655343706213),(328,105561304514622),(329,9187564041576979865757),(330,139104060121269),(332,128655343706179),(333,1053955575053140115),(334,1135040157205880856),(341,136355683942519),(345,9298023790046486437952),(346,133605428486346),(347,1761295),(354,9187505493130878361745),(356,9187523509180333392056),(358,936852637952909448),(361,1135020364050055227),(362,2914864813214439653393),(370,12550824087),(373,1040449725516660883),(399,1040450275608486035),(402,8265006121922442952737),(403,1121523315238314134),(404,4169446089253156413457),(409,12885418031),(410,13892821131),(411,16980418785),(412,1026923530787553437),(413,1008889889078911009),(414,8855446079355061403737),(415,73148867388627239809499250),(417,1026944424662892697),(420,864776900026572833),(424,1080990368768385136),(426,16309305491),(427,117655663566870),(428,12550643854),(436,9298239982621621100591),(437,1139547610023633080),(438,1080987069696835665),(442,5756032738067560767504),(446,11745312903),(448,132506252288153),(450,43985767317574),(451,111605799575566),(452,43985767284750),(453,43435675926542),(455,1135039055748030576),(456,702645114417717281),(457,14429593735),(459,1135033562417815654),(460,1139513521673158810),(467,139104932790453),(469,73450656270314461604733078),(471,1026944424327389391),(473,123709555335313),(475,139103322177693),(476,68915671633577930871070874),(477,136904768757913),(479,1085492868750647441),(484,1035945572509343772),(487,626472622208501129055070486728),(497,4243233078744013488178),(502,73148646126795141430788234),(504,963884132261257331),(511,531473140380483654),(514,531472590289027094),(516,1080969473349263407),(524,128106058154153),(529,1053945129088696458),(530,9150233644881339097135),(538,15771090990),(541,1139536065151565969),(548,118207634554904),(550,1433739),(551,74961665925842512922214550),(555,1139543212178546904),(557,1135043453794582643),(562,120960708993171),(563,123314123386407213708361757),(572,125359158263965),(574,127008090284167),(579,1121521666642018461),(584,3800466176182080364561),(585,508960090381475872),(589,576514084792107088),(590,1163403),(591,576514084792107040),(592,576514084792041504),(593,576514084523606048),(599,8633913976300372017275),(604,15705358563),(606,1859759),(608,136355885244595),(611,1121529913046376658),(619,15503655050),(630,133052651946096),(635,601709891971126391395910795464),(636,806203161198420015),(644,1080992019110232232),(646,1117024664621293736),(656,101166815076498),(668,74961665921321318558793817),(673,1080994218401956012),(675,4353895520541424107599),(694,1187979),(708,1761464),(712,133605830647955),(714,14832787606),(717,1121528813669064925),(719,9297843626821280489496),(741,8929061900173704495227),(745,131957033476281),(762,1089997566144110694),(763,1089994267609227360),(766,9335174029561080512725),(781,6862891440529069260833),(783,15101296841),(785,1049465170840576134),(786,70376932425790),(798,1121521666642116753),(799,15089887040847405711394),(800,9187564044322335940742),(801,3318043),(804,11745312907),(805,1540283),(806,14429667470),(807,80273610948675),(808,9335174031210213744855),(810,1035908187906162790),(811,1089951383434608754),(813,1080966173405634672),(815,1040449723100708998),(816,11745280145),(817,1080944184179867760),(818,623997044361407779714067169424),(820,1090003063702249584),(822,1116972981198831736),(823,9150666047630171045977),(824,1053922586415644778),(825,8855121781696299016225),(829,1116998270503174278),(843,684627416971264024),(844,118210050777151),(858,76473561092630749182853276),(871,74961887021007882399752251),(873,1099011915244781735),(874,9335169527061703000269),(876,837749804301860922),(882,133603012092042),(883,136905574113449),(884,1008886590141939808),(886,75264635291046463315312792),(887,74962330049162661013184601),(889,463919145969926223),(891,116009685147786),(894,1135006073687965820),(895,12483674158),(952,864786796167815192),(967,1053965470590263392),(990,133605160050886),(991,8264925050529462878257),(992,10134568984),(993,508960089509019718),(994,64878166204483),(997,4722659247634904252433),(998,1089973374069727248),(999,38689795484596856347164689),(1000,1139536612692541596),(1001,1139536062601035915),(1002,1695883),(1003,576527830633734206),(1004,15772385419),(1005,136904567431383),(1009,14497276051),(1010,34155733365231638236487712),(1011,8855301932278463569979),(1012,1204366),(1013,11946606631),(1015,972895731106586825),(1017,136354878636151),(1018,1085492869623152855),(1020,102266258858047),(1021,1094477525801844870),(1024,118211527385238),(1026,4464621008332886638617),(1027,4868253719796054703968757376999456),(1028,139104596893867),(1030,995401079087431744),(1031,125359426863258),(1033,1139547611231568050),(1035,16980386000),(1037,118210050629785),(1038,626472924366164552817562976456),(1039,1261721),(1040,963850593868234838),(1043,4722659249834732945440),(1046,132506252411081),(1047,6973445756352400326703),(1050,1134987379708313724),(1051,864771402066083904),(1053,9298028310144627409052),(1055,113809789468807),(1058,1139536065151606984),(1063,73148498426724169733521542),(1064,1139514620849135674),(1065,15369437304),(1066,15772303499),(1069,8707921672961711906989),(1071,7822338331537795268742),(1072,102816284008587),(1073,118761685377159),(1075,16980418780),(1077,1135043459901522039),(1078,1094501717473976455),(1080,8486475169637231820954),(1083,8265069192107898028065),(1084,1117015867252465760),(1085,101164868780166),(1088,1008911879848984609),(1089,1532051),(1090,463918595744325646),(1091,963869287847886934),(1093,16980418748),(1094,1117010367815278650),(1097,1139547611231617208),(1101,16309330098),(1103,12550586510),(1104,4464621029226963279897),(1105,864771402401169472),(1108,82473171107974),(1109,96217603424395),(1110,102816082477195),(1111,1117025761380720704),(1112,1089988770453708864),(1113,1139547611231699122),(1116,139103322128538),(1118,9335174030110500782264),(1119,1139547611231748312),(1132,1080992568866095151),(1133,8486340029205837258813),(1135,1089984372004577358),(1136,783706608773414958),(1138,927821796849270862),(1142,4722803382616336891921),(1143,1035923583082487942),(1144,133056343752823),(1145,67705232969259177191153689),(1150,1117019164310954048),(1151,10537320590),(1154,12617998514),(1156,123709555286161),(1157,11476877451),(1158,14429937811),(1159,70376932425787),(1167,1035925782508257414),(1168,102816753819802),(1170,1761427),(1172,12550815914),(1173,3578961118364319481885),(1174,1117024664419229808),(1175,1261715),(1176,147),(1178,1286286),(1181,123155705282656),(1183,9298167931629888307354),(1184,1026919682631098536),(1185,127005942235274),(1189,1080969475363045439),(1194,1117027414004408500),(1195,9187505487634125914247),(1197,4722659249284775673885),(1198,1121521666105204940),(1200,14429601937),(1201,1286279),(1203,139103523545288),(1208,9335079445721964552407),(1210,76473708765686722736128212),(1212,1103514963975757970),(1214,8892357563211104788625),(1216,1360019),(1217,72542633411202530060918817),(1218,1532054),(1222,1094500068206264470),(1223,5792962266562240233496),(1224,8633918497494601515146),(1227,1080959577744744497),(1228,842269349062525062),(1231,76473745663674068514472104),(1232,8412728726839155613899),(1233,133603280773259),(1235,129207717478605),(1236,7084252354570109820987),(1239,118211594215559),(1240,8412710711340798935190),(1242,15369650290),(1243,1103507267595632840),(1244,1026944424662982860),(1245,68727597850686),(1247,968389382498336903),(1248,1121521666642092236),(1250,37783433413511580656353362),(1251,563017031751745598),(1252,7969961798434873278543),(1253,1116998273120706712),(1254,1139543762403958971),(1255,1090000867967975594),(1256,125359426871496),(1257,563003285104230429),(1258,70376462540859),(1259,563003285641371677),(1261,563014832191529022),(1262,576523981403512894),(1265,1026919683100868776),(1267,1085492869623087313),(1269,9298280542513307254996),(1270,1761434),(1271,10335953035),(1272,133603213492374),(1274,544988887132012576),(1275,1026944424864284875),(1278,133603213525146),(1279,9335151509361906786461),(1282,133605160050838),(1287,4722659249284238778385),(1289,4538335941879778246681),(1291,136905573990569),(1292,118211594494102),(1293,133605831098555),(1294,123709823754385),(1296,1121520016703504534),(1298,9335174027361922941128),(1299,950324398467506246),(1301,563012083009732682),(1304,1085492869623161048),(1305,127005942309007),(1306,644071377401937999),(1307,13892763793),(1308,134156727894203),(1311,76171514204273961841918163),(1323,9187505493131885412552),(1326,544997684231815238),(1330,1253518),(1332,136905506963637),(1335,13624361099),(1336,1094473127419191359),(1337,118761685926023),(1338,1139547610225058000),(1343,8486475169637500305608),(1345,1053958323832209555),(1347,1121520017039089872),(1349,9187505493132019638479),(1351,562985691509047338),(1355,129207381934285),(1358,1139544862318362829),(1365,1139540462862344379),(1366,9298276039463033012434),(1367,544999334170386520),(1373,1053944577587634200),(1375,4169428084752130891850),(1379,133605764030665),(1380,129207851778258),(1381,12416393279),(1383,1139544312227045589),(1389,1040450275608510671),(1392,1228939),(1399,4722803380417381130272),(1402,126457998590099),(1406,4612122903329330561056),(1412,73148646153821141134328012),(1415,1058448728716075162),(1416,133603213639846),(1417,7084252339176946802713),(1419,106114483200145),(1420,8117522241875204046988),(1423,123708816728209),(1425,810743601982406702),(1427,16308961427),(1429,4722803379867624931353),(1434,1085488470569894092),(1436,127008023134343),(1437,1121529912979284173),(1440,122105197422654854925770786),(1442,95667646185518),(1450,10268860558),(1456,1163399),(1457,14765605011),(1461,13355892871),(1463,9335151511563212128460),(1465,1121528813669064924),(1476,1121521666105114777),(1477,118761685926041),(1480,1117010364996706320),(1481,1139536064144801946),(1483,752135225852944398),(1487,118761685434439),(1492,1187975),(1494,129207381745803),(1496,1089973375546343570),(1497,133056410632327),(1501,1135043461982617789),(1503,14765605051),(1507,9298280542513911234761),(1509,1026940026146586778),(1510,4501487493026295537711),(1512,139104932921525),(1516,9298023808193931870364),(1517,8855450582408893153424),(1518,16980386008),(1520,842266600015085719),(1525,1013427025824710702),(1526,98416425255046),(1527,4353949574183386660902),(1529,481918149437308975),(1530,139104597278893),(1531,8486470663288824971407),(1533,7600923328665922953231),(1534,8486470663288824971398),(1536,1974499),(1537,133605831139506),(1538,133605831139509),(1539,4612194960923368357905),(1541,127005942472854),(1543,73148498426724169733521551),(1544,1695879),(1546,1135039063399309484),(1547,508942495175229454),(1550,1085492869623152793),(1552,10134569046),(1555,84671925928022),(1558,12349390986),(1568,1139547611231699131),(1572,508960090113040416),(1573,129207717437594),(1577,134156727894231),(1578,12617998506),(1585,11745280135),(1586,11745304711),(1587,1253523),(1591,864790096045736000),(1594,864787345521631296),(1596,1026923531391565992),(1597,10067493003),(1598,1080981022584717456),(1599,864793943195304000),(1600,102816283992218),(1605,833262149740863630),(1607,75264598406562216347639958),(1608,1008891537675518010),(1609,837754752641056826),(1613,14429675654),(1615,133605092409483),(1618,1761414),(1620,11476852874),(1625,14429692051),(1627,73450730012249808406995078),(1629,118209245298823),(1631,118207299010694),(1632,118209446797447),(1634,118210050777223),(1635,7084360467906450227263),(1637,118207299068047),(1641,1026919682631073959),(1642,14429921343),(1644,1139547611231781052),(1651,1026944424327389329),(1659,436899747228819481),(1660,8892357587952868196564),(1661,4538335941879778517017),(1664,1117024664621359272),(1672,74959009283906837427200087),(1676,1117015863091470423),(1678,1117015867252736089),(1680,752166015937077318),(1681,7896134288640320413774),(1684,8929151952371149840465),(1686,8597218685024632193230),(1689,1094503367748239538),(1691,626471413208890032881357258924),(1692,35667112144808293027143702),(1693,35667554911710304667295782),(1694,1121522216330772632),(1695,125359426347162),(1696,1026944424528707788),(1698,436884901942657053),(1699,1026944424931434711),(1700,626468994619191868047584755868),(1701,1008925627905581208),(1702,562985691509030944),(1703,10268844167),(1706,4464548950739855573017),(1707,770151273629868046),(1709,508942495779250208),(1713,8929061897423448850567),(1714,12349202567),(1719,1286291),(1722,9039994569494434594958),(1723,73148498426729669305155752),(1727,16308813971),(1730,9187577558970179903638),(1731,4722875442959758254112),(1733,133605160050823),(1739,1286297),(1742,1507475),(1744,4612194984015327404061),(1746,6862873421734660751393),(1747,7084333430913241235519),(1751,133603213639815),(1752,8412557571908487667847),(1759,127005942497455),(1760,8523422685585539956886),(1764,118209849376903),(1775,481917598943272974),(1779,139104932995265),(1780,1139547611231748280),(1785,128655343706227),(1789,810742502202146832),(1790,1035926881885814886),(1792,133606300901577),(1793,133605092892873),(1795,57126467852216594332057647),(1801,136904298659993),(1803,16711983320),(1806,134156727763131),(1807,9150688561780017922200),(1809,106115489964177),(1812,833228057832972320),(1813,11745312913),(1814,10537279627),(1822,1121529912375124149),(1827,1121528813870317752),(1829,9335169527060830625945),(1832,1139547611231649980),(1836,1053959973032124502),(1841,4612194960923368480800),(1845,1286159),(1846,1286294),(1849,1135039059975954544),(1854,1089998668676251814),(1860,977343248056573984),(1861,76473745663674069051441309),(1864,139104530219189),(1865,1139544312159985845),(1866,1117025762320244814),(1868,1228815),(1869,675598771937476655),(1870,995357646566055968),(1871,136904701452441),(1874,810742502202245148),(1875,4169401060405050613789),(1877,4722659249833994739744),(1880,864793391291850816),(1881,1026919682966642856),(1882,8633913994994351669371),(1885,138554170097787),(1887,1053955574985613390),(1889,9150639005135377129515),(1891,1117021362931589240),(1893,1053968769125146726),(1894,8486470663288825249942),(1896,8855491099955487432747),(1900,9297996781647895527547),(1901,138554706968699),(1902,1117010369157455950),(1917,9298122867041077305433),(1920,1135033564296872055),(1921,8486186877131357364311),(1922,1117010365802012700),(1924,1117024663345487984),(1928,1089988770051088470),(1929,5132066197314019215469570044534936),(1932,1080992565912625264),(1940,1117019163908300858),(1941,9150593986187239162008),(1945,136355684073591),(1947,1116971880411979792),(1961,1117024656970113136),(1962,1080990362393010288),(1965,1040450275608486038),(1968,4501487472134567878682),(1978,9297969755651815989363),(1981,1053968771004162154)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2539082 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31e04183a71db5 0x3a604182630951 0x4ac2e5841905c1 0xc6c512807d0a6e) (w 0x1140a68edb0096 0x3c420a8c0c7005e 0xd4c228840b157e 0x20c4048bf5139e)) (q (w 0x5d676d804b0a6e 0x173c02585551aed 0x154c2e588df02ea 0x13f41a085070bea) (w 0x12c07485f702a2 0x1c6a074c669018e 0x1d120a8c6b91d4e 0x5420bac05504f6))) (q (q (w 0xbc30881750bd2 0x3b6c23985f708c6 0x237c33482ff02a3 0x694008814d1d66) (w 0x14dc0de860d0c3a 0x3b6c02580c70b96 0x1d120bac04b0aa6 0x18320bec71b0bd2)) (q (w 0x187430881511c0e 0x1554008817d1db6 0x237c334861d0002 0x14dc0ba89cf06c2) (w 0x12c76d80c70b96 0x3a404185dd04be 0x237c0a88010818f 0x187430685530aaa)))) (q (q (q (w 0x12a0a8cedb0096 0x1f9400841758aaa 0x1f320bac61d02ea 0x17dc25383bd0f9e) (w 0x5d630e861102ea 0xbc02a85e90c35 0x20c0ba86688327 0x4ac03e831b04be)) (q (w 0x11476d802f02ca 0xa0c0be8193029a 0x54203ec0c7050e 0x19a404185d50bfe) (w 0x594095828301d2 0x1f476d802f018e 0x152404180e90bba 0x33ec72c407d8096))) (q (q (w 0x10cc0cc878f1576 0x11cc45f8549088a 0x1404231807d1bce 0x31e2f287488107) (w 0x3aec30e80630869 0x4ae2a48eba81d3 0x40a740838106 0x259c2648c52829f)) (q (w 0x11fc3e8896682a3 0x20e041812b1bce 0x222c429828505c1 0x5440b7816d1a7a) (w 0x16ec239847f12ce 0x3a4c28441518b32 0x1f20bac16700be 0x9b44cf415182a2))))) (q (q (q (q (w 0x1f42cc8893142e 0x260c24d417d8626 0x9dc4cf4193893e 0x10cc1a586ed17a2) (w 0x166429b817d088a 0x11cc0a8831300fa 0x53c1ec89b082fb 0xc4c231824d1426)) (q (w 0x4540a8830f010a 0x5f4239878f02ba 0x1bb208ac07d19b2 0x11cc2cc8de91c02) (w 0x5f40a88abb022a 0x2d208ac07d19b2 0xc4c187811504f2 0x45623f807d02a2))) (q (q (w 0xa0c0bec47f05c1 0x181414a807d133e 0x10fc12f80d8832b 0xc9206cc433029e) (w 0xbc434e4197859a 0xb7c16c819701b2 0xd1421f834d032a 0x118c30e8611088a)) (q (w 0x97c15481510626 0x124c02d40d9822a 0x1d0c40681990aa6 0x184417885ed08c6) (w 0x4fc342405b8c3a 0x6561a486c30e76 0x20c239805b059a 0xd3c1a3825f0552)))) (q (q (q (w 0x267c16c82df117e 0xa542cc80d9142e 0x1f40a883130c0a 0xd2c449405b822a) (w 0x54402d8de901b3 0x179434d405b80fa 0x215461641158d66 0xf3475d84d902e6)) (q (w 0xe5c2788619080a 0x38040a785530442 0x54603e8ebb09fa 0x54405b8d2104b5) (w 0x8841cb84f10c32 0x38040a78ebb0aa6 0x54602d807d09fa 0x45400b8149018d))) (q (q (w 0x1d0c1d08736802f 0x53c21987bc832f 0x1f418e85510442 0xb4c38f41a59d76) (w 0x23404787b4838b 0x1794047872c83b3 0x123c735808d03b2 0x694188830f0106)) (q (w 0xb242a9805b038a 0x3aec187831302a2 0x154c75d408f80b6 0x35120ecc05b02a3) (w 0x20ea0efc74906d2 0x77c24d84151c7a 0x187430885550022 0x39cc1d08ebb00fa)))))) (q (q (q (q (q (w 0x1e7423c85e50da2 0x20c04784630bca 0x16c0ec81c5011a 0x2342498e7283bf) (w 0x15b40b141ff838a 0x19f441d8c671a9e 0x4f40a0871b022a 0x11e435c81ff0286)) (q (w 0x2340ec81df0e4e 0x23c02d808308c6 0x77e14281148283 0x124c0a1813d0e92) (w 0x2340a08553038a 0x118c23c89d10da2 0x1e740418e731d76 0x1a4a0ffc05b0bca))) (q (q (w 0x1bf40a382d71c46 0x9f41428283022a 0x36e06d8e6c828f 0x7d406d882f023d) (w 0x3e402b8e2b0022 0xa1c13f86930dfa 0x51c3a480170296 0x97c739861d0c22)) (q (w 0x17947398493011a 0x20c231848f011a 0x7fc0478311061e 0xca047c05b038a) (w 0x2b1c0a7414780b6 0x1a4c07483a5110a 0x20c739807d1212 0x23c21f81c50bca)))) (q (q (q (w 0x16c0a3839703fe 0x8843de814e811f 0x154c0474147863a 0x712047c05b1d76) (w 0x39cc23181d90926 0x76602d808d0106 0x50c09e81df0e35 0x369458b8ed8827b)) (q (w 0x1ae413e82850506 0x19c0a941df827a 0x2fc05c81c10db2 0x36c02b80e5023e) (w 0x9fc33e8ed9005a 0x5c0a58445050e 0x11e407c81df0e36 0x1c9c0ec813d0d72))) (q (q (w 0x50402d808d011e 0x7140d28190805b 0x71407489090cfa 0x3aec484867d0aa6) (w 0x11c44e080831ce6 0x1c9c02d802d13a2 0x361c739402d811e 0x5a40b68ed880b7)) (q (w 0x154c110408382de 0x11641e683ff1d76 0x53c20a802d0c32 0x2e241ae8551086e) (w 0xe5a047cebb0106 0x269c1e686190a8e 0x154c0e284151382 0x3aec2a88ebb0106))))) (q (q (q (q (w 0xf5456484c68173 0x23c1fe80b9088e 0x2e603e802d1d76 0x16a05fc3a11ce5) (w 0x184400080170a92 0x10fc04681c5082a 0x2e475d808f0aa6 0x19f42f28692802f)) (q (w 0xad41ae895c80b7 0xb403e8017029e 0x163200bc0831d76 0x11745f680a302b6) (w 0xf645398365081e 0x147c75d408f856a 0x23409580be8147 0xb41c2839d094e))) (q (q (w 0xd840e28353002e 0x2e618d81a51d76 0x1f404180a3098e 0x28e75d836106ba) (w 0x20c05183d50171 0x3aec1b0835d00fa 0x186451384588147 0x53c046841d0146)) (q (w 0xb475d8017011e 0x64205cc11500fa 0x39cc02d81c501d2 0xf5467c8ce7075e) (w 0x20c05c84a708b2 0x28c03e802d002e 0x15442a981468173 0x1f475d80170172)))) (q (q (q (w 0x2fe0b18ed88173 0x16c1b680e91109 0x53c2a484a91a9e 0x2e475d8017011e) (w 0x5440e2807d005a 0x2fa00bc033072e 0x2d8c00b815f02c2 0x117c085802d0146)) (q (w 0x21ea00bc0a3005a 0xb8409081170052 0xac62480011d7e 0xde478c845f16c6) (w 0xa1c08d878f06e6 0x111421e84431712 0x285c20a81871ca2 0x17404281ef13c6))) (q (q (w 0x5c2cc802d10ce 0x205c789402980fa 0x13fc40e84b906f2 0x61c6f4834b0a06) (w 0x7bc4f18a170ca2 0xb4433805d010a 0xa403e80170b32 0x2140f789e304ee)) (q (w 0xb4433807d00ba 0x145c7894029802e 0x2e244ae89c104ee 0x14d42cc8867142e) (w 0x1f400b81870052 0x3640ba402b805a 0xac4cf824100be 0x394443380290a62))))))) (q (q (q (q (q (q (w 0xb400b805d030e 0x13cc107401780fa 0x106c6c5814e8053 0x3144e8402b882a) (w 0x121c1de82c4805b 0x17e02586248067 0x12241db861f136d 0xf740298d3280fb)) (q (w 0x90c0724053845e 0x1b1442240a381d6 0x13f442240b98912 0x3162cc8a16817f) (w 0x36635f82af0e6d 0x36e680850d0959 0x2f1a072c005196d 0xd0c5ee40e98ae6))) (q (q (w 0x385c120899e81d7 0x3167288893018a 0x1a5435281430d39 0x46e09d86c2822f) (w 0x1747288c4105c1 0x24439f411f9d22 0x24639c8207024a 0x312063c0c70e35)) (q (w 0x270437640c580ba 0x4862cc80b51126 0x4fc354802d0d11 0x1e9c07187910276) (w 0xb623a86c708e6 0x2704016882d0f41 0xb63c8847113a2 0x1a609280690e8d)))) (q (q (q (w 0x1a92071c41b13e9 0x146b1412b900a 0x5a40b68eb4827b 0x51e06b89be8283) (w 0x8940a8c5530095 0x89c26086b482a7 0x4042a980851d76 0x5c000845908be)) (q (w 0x2ea0afc36302a6 0x3b1c239878f0aae 0x54c00b8c111d76 0x12bc2a9804b02be) (w 0x154c0258085045e 0x4a20a9cc1102a6 0x377c3d641298292 0x1a2c0fc874082bf))) (q (q (w 0x58e21784ac82c3 0xc4421483d314fd 0x6963f78a7e82eb 0x20d43318e63106d) (w 0x76678187828383 0x4cc324807b0db1 0x7be03d8b6083bf 0x34da0efc92f03bd)) (q (w 0x339c03e81d100ae 0x15e24484ab163e 0x1f6025812500a1 0x1a643d188850ef5) (w 0x1da4694807d0ab2 0x4dc030807f00e6 0xcfc58788611952 0xa9c2af861d0032))))) (q (q (q (q (w 0x1ce00080270e5e 0x1f603d80770cad 0x8ac03e82e5113d 0x9c39783330e2a) (w 0x1cba039c00100e6 0x13b40398027021a 0x1c54000833280e7 0x146028807380e6)) (q (w 0x307203ecc670cad 0x2dca0e8c38113a2 0x54431241ff8b36 0x409280730032) (w 0x146092805082a3 0x43a281250f95 0x2e5c05642058e2a 0x189438a8073002e))) (q (q (w 0x81412f82670f6e 0x1cc00c815102ee 0x51438a81f3024a 0x43a286af0d1e) (w 0x1c542a4809a82a3 0x26e000874500aa 0x36745d4856d0cad 0x26e0a8809b04be)) (q (w 0x404d804b00a1 0x353c2b6807c80a3 0x5dc118407d80a2 0x14409280c102a6) (w 0x1d1434781f300aa 0x6431287150002 0x403e812500e6 0x15613c825680a3)))) (q (q (q (w 0x156412d81810175 0x1442aa805e80fb 0x1cc00c8001024a 0x14600082908033) (w 0x17e0008c7f13d9 0x1ce00085590e01 0x2aba04dc47308bd 0x1a820a8c3cf0b3e)) (q (w 0x268415a41778aa6 0x1a8421686a7108a 0x1acc2f189c6840b 0x16c43558047040a) (w 0x81621786b10d52 0x1ac42d88047010d 0x12c2a686ad085e 0x155c35086a9040a))) (q (q (w 0x13da043c1770d42 0x21c1c186a7085a 0x1a9c0a8801882ef 0x10b420a81770d62) (w 0x54621786a9084e 0x15440a885490d59 0x1564000877082a3 0x11244c680fa82ef)) (q (w 0x5442a58179021a 0x27c20bcc42f0d4e 0x2eec70e86d3080e 0x8b409386971346) (w 0x1acc4dd801910da 0x10bc358842702f2 0x326c5e5412782ee 0x16bc00c83d91672)))))) (q (q (q (q (q (w 0x10b4353842f0d62 0x49c55d81770c4a 0x152c356412782a2 0x10bc35881270c5e) (w 0x2141168aba824f 0x16c4312817782a2 0x10bc35886ad0c5e 0x15720bcc1270d52)) (q (w 0x9c34d82058d32 0x544043838302f2 0xe0c1024179824e 0x18940938151010e) (w 0x1ac4356862f0b62 0x1aa40bc804b085e 0x1a6a043c151024e 0x5e40258087121e))) (q (q (w 0x16c40a886ad0c5e 0x10bc35881270d52 0x5e642286d4810f 0x54455d811d0d35) (w 0x1ac409386a90b62 0x1fd208ec6b3085e 0x21c216811d108a 0x1dc4312411d8d4e)) (q (w 0x2aac0bb8125040b 0x211429d81790a9e 0x1aa42d889b9085a 0x21c21786b1024e) (w 0x81208ec11d0d4e 0x1aac2f186a90b62 0x153c35886b30c4e 0x21c09381778002)))) (q (q (q (w 0x21e217811d02a2 0x69208ec54902ed 0x1a9c5438cf907a2 0x1a9c518811d010e) (w 0x4762a5854d010e 0x21c08e86a708ad 0x20418f80b0823b 0x22fa093c8631152)) (q (w 0x274205fc0c5017e 0x3544e441519c06 0xfc33a86a1074a 0x21c24e806700f2) (w 0x4c203cc11d0d5a 0x4d208ec0790892 0x1a5a0bbc0790892 0x5dc431840f0156))) (q (q (w 0x21c03c8449023a 0xddc239866480f3 0x2ea46b7898e810f 0x45e17681170676) (w 0x7da08ecc030031 0xb520bbc543061e 0x1a143c3875d0f7e 0x25c43fa41798022)) (q (w 0x409241f788ae 0x81639381fe824b 0x62105c58d0031 0x1fec025420f9026) (w 0x8460048005010a 0x6210ac1fd07d9 0x45c34e40e581ca 0x68e0d18766822f))))) (q (q (q (q (w 0x620e9c12503a5 0x15cc119421987b2 0x89e11380188453 0x62119c5850031) (w 0x162c00c42358b0e 0x9062be8018847f 0x62121c5810031 0x49417a42618af6)) (q (w 0x9a609282ee84c7 0x127a137c1250945 0x166400c4273824a 0x9f61ea801884f7) (w 0x6213fc57307c1 0xf7400c428387be 0xa1e2bf8018850b 0x62148c1250941))) (q (q (w 0x8bc00c422d845a 0xa5609282f0845f 0x22c214fc125104d 0x15cc45742a18ae6) (w 0xaf62b98978855b 0x27aa15fc57312a9 0x286c00c42c18ae6 0xb1655680188587)) (q (w 0x2bba163ca710031 0x61c00c42cb824a 0xb364f88018830f 0x62167c57312e9) (w 0x25400c42d1959e 0xb4e59d8018812b 0x243a16acb270031 0x4945f542d7824a)))) (q (q (q (w 0xb6e2b98b0885b3 0x6216fc5731765 0x15cc4e642e18ca2 0xb9e09289d485c7) (w 0x62174c573109d 0x15cc5d842ed980a 0xbc6620801885df 0x303a179c125141d)) (q (w 0x15cc0ed42f58ae6 0xbde647801883b7 0x6217cc12513b9 0x314c00c42fb9166) (w 0xbfe6d7801885fb 0x62180ca390031 0x15cc6ba43039622 0xc4670e8018861b))) (q (q (w 0x6218ecde90031 0x15cc4e7431f931a 0xc962b98e4a8647 0x62195ce510031) (w 0x29a400c432d9d16 0xcee09287ca8663 0x3aaa155c5730555 0x15cc478433f824a)) (q (w 0xd0e09287d68683 0x35da1a2c5731e65 0x15cc74a43478ae6 0x88e09282228693) (w 0x621a5c6d30031 0x15cc76d434d8dca 0xd6e27b8018869f 0x621afcf130031)))))))) (q (q (q (q (q (q (q (w 0x15cc0fe4361993e 0xd8e2b985f683fb 0x62057c125015d 0x15cc0f2435586aa) (w 0xd9e1d5801883cb 0x1bba109c5730425 0x164400c43718ae6 0xdde09288ec86e7)) (q (w 0x6215ac2b50031 0x15cc0e643799346 0xdfe2b98a3e839b 0x621c0c5731cf9) (w 0x15cc0d9438d93fa 0xe562b983ec8367 0x62118c1250461 0x22fc00c405980b2))) (q (q (w 0x2d605a80188737 0x2caa1d4c12512b5 0x5c400c43ab824a 0x896112801882e3) (w 0x62106c5730419 0x15cc07d40ff81fe 0x3f607e801881f7 0x12a045c5730115)) (q (w 0x15cc14e404b8ae6 0xeb644d8018853b 0x2ca1d8c4c70031 0x15cc02240b38ae6) (w 0x17602e8018808b 0x62092c1250325 0x23c00c4193933e 0x2860508018811f)))) (q (q (q (w 0xba018c0310031 0xac00c402f8ae6 0x14e02980188057 0x620a6c5730299) (w 0x15cc09e41218242 0x3160628018827b 0x621daca050031 0x5d400c411f823e)) (q (w 0xede6bf801882eb 0x620a8c1510031 0x15cc0434019817e 0x2fe2b98214810f) (w 0x39a10ac7e70e59 0x27e052824b013e 0x8a2052c4e30bb9 0x14204fc3a7013e))) (q (q (w 0x16d416b40e78b5e 0xb543c180170e46 0x1ba40658c0b04a6 0x842114c07b00ee) (w 0x5c1158105161e 0xe9e2da80508423 0x16e42da80e50edd 0x8ac64043bd8f06)) (q (w 0xf0e00287231922 0x1fc06585590779 0x341e182d70fd2 0x1fa4114827704da) (w 0x652006c7810422 0x4d4098807501e6 0x33144868cbe80ff 0x1cda079c10d0c92))))) (q (q (q (q (w 0x22ac0aa421186ee 0x59c12342299976 0xdde2a089fe848f 0x2c62187c30f1e55) (w 0x34fa1bdc31b06f6 0x5c02843bd81f2 0x2e605c860e8787 0x46a108c2110cfd)) (q (w 0x2c4c39d411b8292 0x1b1208dc1170236 0x3a921e2c6a70276 0xf2e6378dfb027e) (w 0x4344f683870165 0x7400d8061059a 0x228c036867f074a 0x17c127838c859b))) (q (q (w 0x20dc021804118fe 0x174415f42cd859a 0x1ba40a58836857f 0x348c3ae400f801e) (w 0xf3e133833a870f 0x13a1e9c0630461 0x11cc167403d807a 0x1c2416c855102ee)) (q (w 0x9dc38b841f007a 0x1c4c383870d0e02 0x4456587710a96 0x6146d3403d8002) (w 0x24845a2810504ba 0xf45918c790fa6 0xf6000870d0022 0x2d143e9817f0159)))) (q (q (q (w 0x1564386803d1b82 0x41ac8bd8807b 0xa6c62a8929017e 0x43402783830366) (w 0xf62a8803d0ab2 0x1d22027c1071925 0x6b205fc0971352 0x27604e82db0362)) (q (w 0x217a082ce2d10bd 0x33dc35341078ada 0x1e0416d810308c6 0x11c1c18319062e) (w 0xc042aa8699110e 0x13240138727099e 0x40e0b7816902da 0xc5c19b810d0139))) (q (q (w 0xc0402383830632 0x13242aa8699099e 0x331c08180270e4e 0x5b40b7816918de) (w 0x35bc0828dfa813b 0xc4c0b783c5028a 0xc6418b816d02d2 0x2e43ce41038d4e)) (q (w 0xc4c15482b1055e 0x14205cc4cd099e 0x15643c84145813a 0x6b612f826882ef) (w 0x7cc2b883c11bf5 0x5b40b4816f03da 0x7d43cb84cd0996 0x6ce2188b8a8363)))))) (q (q (q (q (q (w 0x2743ed80e70f35 0x133c17e83371eea 0x5b40b4816f0992 0x221c2db814483db) (w 0xc0419b8f7503da 0x5a40b784c9099e 0x27411e426982da 0x5b463787270172)) (q (w 0x2e60b4826902de 0x37f4167c5b900a1 0x2e40d880110ab2 0x221c13483371db2) (w 0x5bc0b48c6f03da 0x41a05cc09d02da 0x5bc1e589311752 0xc5c0b681690626))) (q (q (w 0x217a083c0b90632 0xc5c189893112c6 0x40a0d8c1070632 0x31bc0018101103e) (w 0x5bc0b681690172 0x20a05cc1b1020e 0x133c2648f750602 0x20e0b6816f02d2)) (q (w 0xaa4428892b0d89 0x5bc0b48c6f1116 0x2e43c0809d02da 0xa2c2aa801103ea) (w 0x5b40b7816918de 0x20e0418797013a 0x1d842a885471bf9 0x221c29c83cd02a6)))) (q (q (q (w 0x5c0a682fd136a 0x5a426784c90106 0x186405c816d02de 0x5bc18081408107) (w 0x132404184cf0096 0x4062a4804a8107 0x404081c4c90601 0x219c0be84cf0106)) (q (w 0x41e0b6816f1116 0x1bf42f185490f29 0x5bc0b48083020e 0x133c081408382da) (w 0x27417c87948207 0x40c2a4854b1bfa 0x40e0b7816d02d2 0xeb2083c0830289))) (q (q (w 0x5a463782b109f2 0xd1a0a0c16d02de 0x5b404e8c6f035a 0x2a3a0a2c16f02d2) (w 0xac40a283ad0436 0x5b40b7816918de 0x2740088727033e 0x5060a08726828b)) (q (w 0x24fc321811301e1 0x3bc1a980371682 0x3d8428a8099043a 0x5140a084b117e6) (w 0x152c3ca8dfd033e 0xac42a780110a92 0xc5c37e81030e4e 0x5a463786eb097e))))) (q (q (q (q (w 0x2e404e816d02de 0x5f443340378106 0x2660b6816f1116 0x1c9a01bc28b006e) (w 0x4f201bc0370206 0x16d40bb40ef81ae 0x16e417e877281e3 0x5a426784c91bfa)) (q (w 0x41c078816d02de 0x2ea408241038ab2 0x52c3628dfb1ade 0x40c0088e630286) (w 0xc4c39380990dfa 0x5a46378319062e 0x1e0404e816d02de 0x26601b87970172))) (q (q (w 0x50c353881b0d89 0x5bc0b48c6f0292 0x26405c878102da 0x133c71485da8207) (w 0x5bc0b48c6f0996 0x3a2401b879702da 0x1e442ab87610206 0x16dc2da879b0ee6)) (q (w 0x133c26483010b5e 0x1e5c04c80b90f02 0xde04e8011006e 0x132401b80f10601) (w 0x2740288099099e 0x89201bc0010106 0x4ac3c3408387e2 0x2762db84048133)))) (q (q (q (w 0x1cea05cc9970479 0x25c38d40f180d2 0x20c6104097817e 0x1d22041c0d5029e) (w 0x2fe35d873b13a6 0x11c2ab82cf0ca9 0x29c3ea81530706 0x952041c08301a2)) (q (w 0xdc18d40a784be 0x41601b88448207 0x259a083c037101d 0xdc1d7412b806e) (w 0x50601b89b8827b 0x27020a1c03713cd 0xdc4fb4145806e 0x1e01b8006829b))) (q (q (w 0x1fd20b4c03712b9 0xdc170416d806e 0x5de01b8a7482df 0x2e4a0bec0371515) (w 0xdc67c41ad806e 0x7b601b8db08363 0xc7a10ec0371b81 0xdc1924255806e)) (q (w 0xb3e01b832c84d3 0x250216cc037090d 0xdc1ad42db806e 0xbe601b836685c3) (w 0x25f2180c03712e1 0xdc4e84313806e 0xc6601b83be862f 0xce218dc0370875))))))) (q (q (q (q (q (q (w 0xdc3e9431f806e 0x2d601b80b4864b 0x372196c0371a81 0xdc52b40dd806e) (w 0xce601b8cd2866f 0x3ea1a3c0370771 0xdc4ab40fb806e 0x3ae01b80ea86a7)) (q (w 0xc20c9c0370325 0xdc1644031806e 0xce01b80328593 0x742090c0370241) (w 0xdc02b41d1806e 0x7fe01b81fe80af 0x2dca1acc0370c79 0xdc0fb435b806e))) (q (q (w 0x6601b801883ef 0xa4a0a8c03702a1 0xdc1bd4293806e 0xdee01b83bc86cf) (w 0x31201bc0371a8d 0x2b21c1c41508c6 0x5ae0b5826d03da 0x7b6184830b1389)) (q (w 0xc2c1838bcd0dfd 0xeb638e850f0532 0xebe56d80831eb5 0x29720f6c5e103d9) (w 0x1d541dcc30b060a 0x1d3c1ce8176877b 0xc1c18287c3070a 0xc1c18287c282ef)))) (q (q (q (w 0x11cc3e1874e870b 0x15e21cec307060a 0x1d521dfc3090616 0x11cc2a587591456) (w 0xf063a9830b060e 0xeb21e2c2af053d 0x42c22f8049071a 0xf062a887530782)) (q (w 0x108a145c28b0759 0x1d4c145871d045a 0xffa145c3c10aa2 0xa2a1e0c309060a) (w 0x153c1de428b8ab2 0x14a414c8216877b 0x1d64239818705e2 0x1d4c18583071456))) (q (q (w 0xef43ab828b0972 0xa2c3a8854f0eaa 0xee43a841878aaa 0x5c12f8302842f) (w 0xccc39a80511ab6 0xdec35e813b0002 0x1d5c38180010e6a 0x5cc1458187042e)) (q (w 0x13c41dd869f09b6 0xc2c3a8830509aa 0xa6614582170eae 0xbc610c80d51441) (w 0x1d5c14c85b90e9a 0xa2e1458751042e 0xa2c14cc5490ea9 0x14540ce89288517))))) (q (q (q (q (w 0xc1c1d6822d010a 0xa2c3a981870616 0x1d5c05b8054830f 0x107420d84050d3e) (w 0x8b418483050782 0x1d4c2ad83ac8517 0x8941c2874b0aa6 0xee63aa81870e9e)) (q (w 0x9542098b6b1935 0x1d421ddc21901aa 0xeb21dec5b90a96 0x15242a787530516) (w 0xee40c3874f077a 0xe2a0c3c3bb0e9a 0x8c2145c307060a 0x16dc1e041f383e6))) (q (q (w 0x15243a9438b830e 0xc24723875107c6 0x1d521d6c21b030e 0xc141d683b98f86) (w 0xefc0c343ad860e 0x54c1d6874a8777 0x9e402a821b0776 0x10743ab869f0182)) (q (w 0x16dc1c584150836 0x15241dc438b830e 0xc140a9804b0e96 0x1d521d6c187060e) (w 0xee21c2c3850a96 0xc1c182874b0a96 0xeb41dd85b50ea2 0x155c0c3874f0436)))) (q (q (q (w 0xeb41dd85b50ea2 0xc1e3a781870436 0x1d441d6c5b509b5 0x61c18583050aae) (w 0xee606a825d02e6 0x61c18583050759 0xeb41c28750875b 0x9740b983b90e96)) (q (w 0xe2c3a680d5060e 0xc1404e43078e9e 0x3543a681870612 0xa2c0308135016e) (w 0x1d2c0a98050813b 0x16dc0008333013a 0x39c3ab428b830e 0xa2c3a683af085e))) (q (q (w 0x61c04e874b02a6 0x1c0c0008333060e 0x1d5c21785d4813b 0x13c42a6875514ba) (w 0x54c2ba858f0f8a 0xc1c184830b060a 0x2743a881870b6a 0x136c06a87ea81cf)) (q (w 0xc2c18283bb0436 0x2743a881870b6a 0x17f41a9864e8517 0xe743ab8bad0372) (w 0x62c3a5855f042e 0xc1c171809d01ce 0x17a438e85e10eb2 0xa640c3828b0096)))))) (q (q (q (q (q (w 0x39e0c3828b0096 0x170427885d50ead 0x163c1ff87c5082a 0xc2418583050aea) (w 0x2743a881870b6a 0x404073c0e70e9a 0x5dc3ab4101830e 0x17843a58759042e)) (q (w 0x2740c380e702a6 0x1d3204ec1010eaa 0x17043aa83ff03ee 0x7b43ac87c514ba) (w 0xc2418583050aea 0x1d440c385af060e 0x156404e40e78eae 0xd5a073c0e70203))) (q (q (w 0x9742ea80b7085e 0x136c3e2817309e2 0xeec2ba821b0b1e 0xc1408087510b6a) (w 0xc1c0c383090616 0x155402540e781ce 0x2760c3809d01ce 0x35bc5d48e2d106d)) (q (w 0x326064800681cf 0xd3a080c1c70e59 0x25820bbc9ed021a 0xfcc22741879966) (w 0xa0418e41b9881e 0x28740a041c786be 0x23c4d3814083db 0x4ec1d4408f8432)))) (q (q (q (w 0xcbc10c84128277 0x4080894a83ef 0x7bc0274101804e 0x81c3fc802703be) (w 0x9241a540278002 0xe340bf81a701fe 0x4240b8822d0606 0x3fe01381c31286)) (q (w 0x42407f8a6f049d 0x3fe01381c31286 0x1c442318da10d6d 0x1c640e681cb063e) (w 0x8ac4a181a7064a 0xf40b280ff040e 0x5c60008333004e 0x95c5a281a71251))) (q (q (w 0x4199803d02e2 0xce20b8c559004e 0x4241248be1034e 0x36fc0bf88e101fa) (w 0xc0c16a82ff04ae 0x3fc0b88311045a 0x3f601380010666 0x3f407fc54b0201)) (q (w 0x1c446d080fe81fb 0x72435b84630646 0x10c109831f177e 0x614192864d0e32) (w 0x250c0b281a7021a 0x19410e825b058e 0x3f406a81dd01e6 0x9c00082070666))))) (q (q (q (q (w 0x9c0fe889e80cb 0x2fbc38840fd8376 0x188407e82510186 0x6ec3838321004e) (w 0x19400083330e1e 0x9a07ec173008e 0x369c6b280ff913e 0x419980fd168a)) (q (w 0xe3207ec027015a 0xbfc47081091216 0x3f401380010666 0x9a07ec0271106) (w 0x34ec1614101930a 0x1bdc61086550ce2 0x34412980470c42 0x3f458784b902e6))) (q (q (w 0x1940808251004e 0x94407e802710c2 0x11e013810d0202 0x11e02380ad004d) (w 0x9a032c16b0191 0x3f61be80c9821a 0x32c1268999054d 0x3f4064802701fe)) (q (w 0x11c66a83330e0e 0x24bc41040ff8002 0x3f406480ff00ee 0x11c66a83330e0e) (w 0xedc0ab40778002 0x3fe01381ab01fa 0x3240238921004d 0x9dc0f4866c8213)))) (q (q (q (w 0x2dc06587c10caa 0xf408482db026e 0x6840d580ff03ce 0x3354013833301fa) (w 0x1dc0648001008e 0x1de0648132807b 0x1dc0208b450201 0xf601e80010666)) (q (w 0xf4153824d0261 0xf602380270192 0xd1a020c929004d 0x92c0208905037a) (w 0x9c02380c9007a 0x1dd201ec051004f 0x38c3b5404183b2 0x2141168f18808f))) (q (q (w 0x33407240778096 0x1d0c10a82948193 0x73c48f40cd804e 0x9c32d805081fb) (w 0x1e1c19e812480a3 0x4061b683aa81ff 0x8c2029c55300a5 0x3b44132410980c2)) (q (w 0x12a4241813c824b 0x1214255413d895a 0x9c0eb4165865a 0x5c601381d482d7) (w 0x8f20b9c02704c5 0x9c14a41a7804e 0x6f60138d548377 0x276a008c0270021))))))))) (q (q (q (q (q (q (q (q (w 0x27423341c3804e 0x72e0138342813b 0x5e20e6c0270445 0x9c1d34179804e) (w 0x2e601380b883ab 0xafa013c0270785 0x407341d7848a 0x43e2d9810e81cf)) (q (w 0xde208fc001023d 0xa4c1ad41d98426 0x77e000867a83bb 0x5ca0f3c5b91a71) (w 0x16dc01e41e984be 0x81e1a8803c83df 0xf2109c3450079 0x86422e42178096))) (q (q (w 0x12e41218b388437 0x5ac2698388843b 0x88e15481ba82d7 0x79a115c25f0375) (w 0x14820f3c77f1df6 0x3bec09b827916aa 0x1dfc071826f0f76 0x1244442801100c2)) (q (w 0x1dfc1d180b7047b 0x79c060823c8493 0x79e1d1877f0492 0x39211ec5550021) (w 0x9fa029c0cb00a6 0x39b40ca40e597b6 0x92e2d7803c8493 0x1e2a127c5590021)))) (q (q (q (w 0x8e411a424b8496 0xc040f64235848a 0x56408e41ed8636 0x91621881188473) (w 0x1b40ca80d31cd9 0x91412442518002 0x4c400a806d0002 0x10c4128424581a6)) (q (w 0x5406982450146 0x1a240a587828147 0x28c09a414b8e7e 0xa5c32540a381a6) (w 0x61416f813104ba 0x34c0fb424581a6 0x165425441f7848a 0x12aa122c0d3081a))) (q (q (w 0x10240b8819d0116 0x504030803702da 0xd1410b80011102 0x22040088245085e) (w 0x4036807b003e 0x1aea045c1f70146 0x4e61c8867f0272 0x22e069808b0269)) (q (w 0x5b41e3836f0569 0x34c17c81511002 0x405183931102 0x12e416241518116) (w 0xdc047842f084e 0x5440b283b50432 0x7dc04583931102 0x329400080d30146))))) (q (q (q (q (w 0x2604275820a8117 0x34e50c81028147 0x2e7a0a8c26700e5 0x65c6248389082a) (w 0x596045873b0e6e 0x4aa0b6c1a10021 0x316062839b09fa 0x43a0d0c2ab0079)) (q (w 0xf413381bd0be2 0x11fc361410f8b66 0x91613e83b083ef 0x5ca09dc2670275) (w 0x153c00841f983f2 0x3c6078814e8493 0x1db2128c1990079 0x79c34942539cc6))) (q (q (w 0x95e2f0821283cf 0x7da131ceb10079 0x35c05d41f788e6 0x9f60fc867c81af) (w 0x1f5410c81470471 0x156c008414786aa 0x1f606b807c8473 0x35e10c8a1905c1)) (q (w 0xf340a7841b0de5 0x86e23f82710436 0x7ae0df826103d5 0x9c639885e50f75) (w 0xcfa0f5c1eb134d 0x7bc0a7427f8562 0xa0616e819283df 0x1a22145ce890189)))) (q (q (q (w 0x10cc074429384ca 0x1642aa84b881d3 0xa5617b8ecc80b3 0x9ec0b78d2d0ba9) (w 0x242418b416f8432 0x2fb410542978952 0x10fc18b40838106 0xf1a105c29706b2)) (q (w 0x8fa14cc4ab0c3e 0xdc4624423f8a3a 0x42c1b280b2856b 0xe0c14840098012) (w 0x70c39942bf9892 0x5ee0bd80108587 0x420c0c1810021 0x73c040407b80f6))) (q (q (w 0x6d60e781b48103 0x420d5c1ab0021 0x78c00841838306 0xb160e788ee83c7) (w 0x2a0a163c4bd0021 0x73c57a42d5839e 0xb860e782e885bb 0x42171c1cf05e9)) (q (w 0x319400842e998ea 0xbe6645801085eb 0x4217fccc10021 0x73c3204237846e) (w 0xc0e6c280108603 0x2c2182c6610021 0x73c10040b1839e 0x6360e7818c8403)))))) (q (q (q (q (q (w 0x42183c1cf0cbd 0x22b400843099156 0xc460e789908617 0x78218bce2b0021) (w 0x73c14d41e1839e 0x5e60e781788537 0x42093c1cf024d 0x73c05c42298452)) (q (w 0x3600680108173 0x42079c0f30021 0x1f400841cf98c6 0x16602c801080fb) (w 0x42077c0ef0021 0x22c0094011889a 0x319c6a786548027 0x4131431b8ada))) (q (q (w 0x9f613e872c84c7 0x186a063c001018d 0x1142f4802f01d6 0x1834130885a805f) (w 0x14d44d3835d03d6 0x8fa022c473037e 0x182c35a84590476 0x40c70f83eb05a2)) (q (w 0x12a430f804501d6 0x4239837b020e 0xb62081c08b008b 0x19f2083c13d02fa) (w 0x1ae4221813f0766 0xacc108413d8c36 0x1cda0bece6d060a 0x1d1c39d874300e2)))) (q (q (q (w 0xbe017834e80e3 0x4f20dfc2530ecd 0x41e000871b020e 0xcaa09ecc070d11) (w 0x7ae0c782a91d3a 0x84a108c0f9062d 0x72c3c5423b9be6 0x5c0ea41cb8f06)) (q (w 0x3f405482e083ab 0x84a054c0d50c9a 0x8bc07e421382a6 0x30411840fd8196) (w 0xf40a387f2847f 0x54c2a984b90426 0x1ba471686c2828f 0x32c03f41539102))) (q (q (w 0x51a03fcc110dd2 0x299408d41478aae 0x3dc03a80e70427 0x46c0608a3680eb) (w 0x9c0a340f7832a 0x8bc141820e84a7 0x56c0ac8232841f 0x9ec60887d5041e)) (q (w 0x9867318834841f 0xa02141c097031d 0x2d474f86e706ee 0x2d613c827b059e) (w 0x7d406a81090151 0x16d47aa83410e7e 0x304411c800104a6 0x42610781468153))))) (q (q (q (q (w 0x83e60887d50db1 0x410787d50381 0x2a40848c110472 0x8e40548c1101fa) (w 0x198a054c54d0aae 0xd0401e40fd84c2 0x28dc09480bc8213 0x35bc19a800f00fe)) (q (w 0x304407b80750226 0x1d613c8e12801f 0x41c00985b705ad 0x51c00b80a9001e) (w 0x20c12e400f8002 0x24c40ad815502b2 0x3e0078c110faa 0x140c080d105dd))) (q (q (w 0x1db203fc24f015e 0x8a2041c71f15fa 0x2a606a818b1936 0x3bc0078bfd03ca) (w 0x3de12780bd81aa 0x7ba083c0c10609 0x1fe03f801701ee 0x35417781830151)) (q (w 0x92a054c00f01de 0x7bc1b180a9001a 0x592006c07f06c6 0x35400780011d32) (w 0x7d415b823080ff 0x1fe06a800d00fe 0x2fc19480e70cfd 0xf6c0218cbe817f)))) (q (q (q (w 0x3be09581ad08be 0x438f80d9053d 0x414140d9801e 0x27c73682b281ef) (w 0x9e4060805504b6 0xa4420a841d0d3a 0x1cdc0cb8c4900e2 0x1fc0a7800f0002)) (q (w 0x2246a7836c80ab 0x53c007800d008e 0x11e057805500fe 0x16dc02382b50079) (w 0x382023c07f029e 0x37cc2f48009009e 0x16dc02382df007a 0x16dc013807f029e))) (q (q (w 0x8c2023c07f029e 0x3540308ccb0812 0x1cb47a981d2809f 0xb9c3d04055808e) (w 0x27e023807f8e5a 0x3bc204827f0f69 0x1d0c64d864d1996 0x386498872d0002)) (q (w 0x382077c1a30461 0x35404f82df064e 0x15602a8047001a 0x1540a785b700a1) (w 0xf4c3424047808e 0x1463c381f50eba 0x14202ac3c50d85 0x1c8c06a8055030e))))))) (q (q (q (q (q (q (w 0x439d81f5001e 0x7bc00680470f0e 0xd2006c04706c6 0x2bc03e825f05ea) (w 0xd600080730e8e 0xafc14880f90565 0x3c0cb8737001a 0x193401a80478002)) (q (w 0x1cc00780c905d2 0x5f201ac00d0002 0x1d1c34e82bf0182 0x53c137841b083a) (w 0x439b8197006a 0xbe201ac00d001e 0x1ce4e58289036e 0xbfc11b822705ea))) (q (q (w 0x2bc001807b047a 0x14e127800100a6 0xbdc11e821d05fd 0x1ee10c8ecd17fa) (w 0x3402980d5001e 0x41c076407d849e 0x3b1c4508abb03f2 0x97c11e803d1d96)) (q (w 0x1fcc0018005046e 0x93c03e8035015e 0x9dc2ca8030813f 0xc2064c27b0606) (w 0x30412681c70dda 0x16425c82330192 0xc611e827b048e 0x1a2202cc027013d)))) (q (q (q (w 0x274c60383c90422 0x3c0439487630742 0xd400780590b72 0x1f404f8031029e) (w 0x3b3201ac24f001a 0xac10c802904be 0x1d1c000873f001e 0x2bc06a800111fa)) (q (w 0x8647148ecc8053 0xd4006802901aa 0x3a241da4029801e 0x4007873701aa) (w 0xe454b402b801a 0xbdc06984150972 0x35410c83b51d9a 0x20a01cc00f02ea))) (q (q (w 0x61c01183d3001e 0xac0fa816f01ee 0x3400080d50052 0x1a2011c00f006a) (w 0xa60078001032e 0x106c6a7836d03f5 0x24a015c76b0112 0x9bc20d8d1d1a9e)) (q (w 0xe840fa80d10462 0xd405780290056 0xa6011814f001e 0x11c20e881f0d39) (w 0x3c000819704de 0xae0148023029e 0x3c3b185b90079 0x35343944047802e))))) (q (q (q (q (w 0x7ac01e85b91e02 0x5c01581f5008e 0x34011814f0052 0x2ce464d4023806a) (w 0xa606a821904aa 0x17405086e70325 0x364731876d04f6 0xae0fa800f0e3e)) (q (w 0x11e00680290045 0x4007819701e2 0x1d0414580be80b3 0x8c01a800d0aa2) (w 0x3c0cb87370e36 0x1ba02cc0590002 0x3b742a8800f1d7e 0x38c398405d801e))) (q (q (w 0x16402e83a1029e 0x1a601a8023008e 0x7d40718e9b0f59 0x1740a785510742) (w 0xd4011804700b2 0x3464624406980d2 0x8c02e80690182 0xd402c8047029e)) (q (w 0x118c1c3827280bb 0x1db406c802b016a 0x8c007871f1cc6 0x1640fa8047001a) (w 0x1a6a011c05d006a 0x25c1d580f9103e 0x7ac1d080010412 0x31247318efa8057)))) (q (q (q (w 0x8c01581eb0182 0x11c0a7805900ba 0x8c2011c00d006a 0xd402c81f51d32) (w 0x38b406640238046 0x1ab433180af02a2 0x38c1b681071752 0x43d98053029e)) (q (w 0x8c498800d001e 0xd606a807a8057 0xac00b800d040e 0xae1278023001e) (w 0x2ea4023c40901dd 0x34400780010e86 0x8c01580af00a7 0x1760338c7a80b3))) (q (q (w 0x38c1b680530cc6 0x53c3d9800f1262 0x3401580590052 0x38b41b640538046) (w 0x1ab413380e3019a 0x14c06880c10cc6 0x1ecc02c8029029e 0x24c40008743001a)) (q (w 0x1d0a029c00f0046 0x3401180010072 0x5c011820700a6 0x11c3a1403980a6) (w 0x8c015800f0002 0x1745d486628057 0xae01580231262 0x352c5b7846301fd)))))) (q (q (q (q (q (w 0x1d9c000827b018a 0xe401485510182 0xac006800f00a6 0x275c3da40478046) (w 0x43a186cb008e 0xa401580c1067a 0x38b4011800d0072 0x30433186ad0202)) (q (w 0xa40a7802b01a2 0x3c01189310072 0x8f43c74023801a 0x70c11e87848057) (w 0x53c01885b90f1a 0x3401581cb0f06 0x72c01a80230f0e 0x34011800f0056))) (q (q (w 0x353c49d881e8057 0x439d809900a2 0x8c3c5802b001e 0xc406080988063) (w 0x4011873b0f16 0x5bc03540318056 0x7d4006800f0e46 0x8c39d87870056)) (q (w 0xc2015c0310002 0xac0a74031804e 0x8c3c180310b72 0x152018c24f0057) (w 0x1e140cf8179030e 0xd63c381f50aa2 0x1544011878f0079 0xac018803510f2)))) (q (q (q (w 0x8c39180010e76 0x7dc195402b801e 0xaa415882af0f1a 0x7d4391800d067e) (w 0x8c39d87870062 0x98a006c02b0002 0x9a40104023868a 0x3412b827d0e66)) (q (w 0xd14011802b83a6 0x239468882028063 0x344065810b0caa 0xc1418b8107016e) (w 0x3c05e814f0062 0xd9a01ac1d50063 0x187c255881f062a 0xe623a80f90532))) (q (q (w 0x344065810b0ca9 0x2722023c305062e 0x288434480ab074a 0x10bc05480d5060a) (w 0xd43b180270682 0x1fc018800f001a 0x34b412682c88063 0x1ec10c82d3023a)) (q (w 0x47a01ac2c7085e 0xd4103405188e6 0xd8411a807280a7 0x6cc7668bf701ae) (w 0x3c000821901aa 0x411e825080ab 0x77a02cc0550fe6 0xc1418b80d10216))))) (q (q (q (q (w 0x3ac06f823680d3 0x9f4161825f0042 0xd5403480590e56 0x1543f9823d0972) (w 0xbca035c00d0062 0x17ac076815d02c2 0x77a039c001007a 0x1aa008c01112c6)) (q (w 0x44034805900e6 0x1fcc11e84b906aa 0x156006803100aa 0x1ab408580c10611) (w 0x33412f8267046e 0x1d0c49887b30022 0x4f202ac00100aa 0x3c0439f8729008e))) (q (q (w 0xdec0a780510b72 0xb1c0078001006a 0x15400b8053004e 0xc6018800f001a) (w 0x4201ac0d1039d 0x69454340119ade 0x15b45d48836808f 0x203404740519262)) (q (w 0x17a42f2819904b2 0x19fc5fd81cd0322 0x1d0c39b873f00a2 0x125c00780010e36) (w 0x3f406e880680a3 0x15b45d4866d0db2 0xc402880011262 0xc4028802b001a)))) (q (q (q (w 0x2ea40ef402b801a 0x8fa029c9310ada 0x9f433e802100c6 0xc4204800f0e3e) (w 0x23c02240218002 0x3c0df847311b2 0x14401580530042 0x202015c00d0062)) (q (w 0x24d44b1845f0086 0x305a022c47501f2 0xa3c157867700c6 0xac018803d031e) (w 0x14c02280510042 0x86007800d0062 0x11401082150171 0x34000805100a6))) (q (q (w 0x860138031001e 0x7d43f981e90b11 0x447e8031125a 0x236c0c7402b8042) (w 0xd442dc873f00ab 0xcc1008961029e 0xac01080310002 0xe940b54033801a)) (q (w 0x1cdc39f867f17f6 0x4204800f0e86 0x16e4178814e80d3 0xcc01c406b8b6a) (w 0x1a402a800f001a 0x84015806b0066 0x1ac3d08031001a 0x8600680210056)))))))) (q (q (q (q (q (q (q (w 0x70c395402b849e 0x15440cc40318e66 0xce0108001007a 0x15640f8a3314c9) (w 0xce015806f0065 0x82034c5511be5 0xf4c33e40738aa2 0x1ee0fa800f0e3e)) (q (w 0x1ad4143814d08b1 0x11cc02982270072 0x1cc75d8085012a 0x34000803300d2) (w 0x1ab2019c021001e 0x19c3658a650276 0x1cc03b40699c5a 0xce0138033007a))) (q (q (w 0x1d1c2d98029029d 0x840198001055a 0x16bc10f873080ef 0x3b0c1328f3680fb) (w 0xaac03e855103da 0x1f600785af0692 0x8bc14280a30825 0x35403d807f92c2)) (q (w 0x35403f407b911a 0xabc02b8f0480ff 0x398c0c7886b0552 0x1dc03e807b00fe) (w 0x3401080330056 0xbcc345405780e6 0x66c33b407f8d92 0x36403f818f055e)))) (q (q (q (w 0x90c277407f83ea 0x7459c85d304ba 0xc1c2c48863003e 0x35403f8d6f026a) (w 0x18c0af407f8042 0x53c76e8b910b66 0x1ec039805700fe 0x3c03b81f500fa)) (q (w 0xac0198021001a 0x3d4c0148f0880af 0xa6019802100ae 0x10bc0b180870951) (w 0xaa4195809680af 0x404b81050002 0x3c14b805680e7 0xcc2db814f085e))) (q (q (w 0xa2019c00d0052 0x1d0202bc00d0416 0x1c6c39b867f0652 0x15440c7800f0002) (w 0xdec00c809700ef 0xcc0068029049e 0x6602b80010042 0x6421f807300ed)) (q (w 0xa4010837b049e 0x3602b8033001a 0x1d0c01085510249 0x1a3400787670002) (w 0x36015800d00ae 0x84a00cc93b062d 0x8040ef80671c5a 0x45d480af0032))))) (q (q (q (q (w 0x28d45324019801a 0x21dc440814b06da 0x34009800f0002 0xbc01e40198032) (w 0x6404587f30046 0xdcc0ef4021801a 0xe44060881f15c2 0x12e411d801100b2)) (q (w 0x640068035047a 0x40c006401180a6 0x71411081908047 0x2994030803d00b6) (w 0x22c3f98013001e 0xae02283908053 0x3c01080230052 0x440288053001a))) (q (q (w 0x3c00888d90032 0x6649881de8023 0x40ca8d971101 0x2fd2010c053001a) (w 0x110427781050482 0xc2011c11901b6 0x2232014cebb05ae 0x8c01485b302be)) (q (w 0x54003825d0aa2 0x9ac16f8185003e 0x18401f808104ea 0x30440f8a6500aa) (w 0x102400780130116 0x340088021049e 0x4e2003c00100a6 0x3c000869d008a)))) (q (q (q (w 0x93c003802b001a 0x3c00880530042 0x1a43314007801a 0x1ecc39687431752) (w 0x1b2a008c0011262 0x1a34060813f1cda 0x43a180110ce6 0x21ea003c007001a)) (q (w 0x207c5328d9d007e 0x5240a9401184f2 0x44c6b780e7002b 0x2ea400881170236) (w 0xd3426b82e28023 0x9e40608a65046e 0x22046b7881f01ea 0x860008011032a))) (q (q (w 0x8e00680070416 0x1c00780210072 0x4e434e4029801a 0x1d4014802b8722) (w 0x400380210046 0x14040ed4007801a 0x50c0d8833708e6 0x36217800707a2)) (q (w 0x3c006802d008d 0x16d4000873f085e 0x8e1248006801b 0x17463380bb0cd9) (w 0x1a014c0c11a9e 0x62016c23b0a92 0x1a00cc0c100ba 0x7ca016c02d0a96)))))) (q (q (q (q (q (w 0x207c440402f80c6 0x44b1812306f6 0x5408b403181ce 0x44c4b180f9103e) (w 0x2ea471688f2802b 0x62019c881022e 0x6608d81951752 0xb82015c1d10055)) (q (w 0x35bc00380d50a96 0x195420e82028073 0x7ba01fc8e50d2e 0x8c0168039002e) (w 0x34417188fe8073 0x8c6b7803905be 0x118416e80b28073 0x11e0eb830c808b))) (q (q (w 0x1e9a028c0270059 0x5a40238a9d025e 0x19342088453082a 0xbbc1718025135e) (w 0x784363878305c2 0x1441a085b501aa 0x8c01c8007001e 0x341a04025805a)) (q (w 0x8c016802500a2 0x340ff8020801b 0x1c2a58007005a 0x1e3c10d8eca801b) (w 0x152401e8ebf1d8e 0x3e40068007001e 0xb606a8254804b 0x2ec0878ba903cd)))) (q (q (q (w 0x9c40468115072e 0x9401e80c7038a 0x34016814f001e 0x1fca012c0f9103e) (w 0x3407c8025005a 0x6e41878b34804b 0xed410c8bf714ca 0x34007800701aa)) (q (w 0xe7c04e8a12805b 0x1b5c0f8863f01c6 0xaec15c82af02e6 0xa455d8267037a) (w 0x2ec068802f01da 0x3afc763828d0f1e 0x9242a4815d0332 0x9400780070002))) (q (q (w 0xa601e802d029e 0x35410c822b1d99 0x23f479487f30d9e 0x3c00080250052) (w 0xf3c7634025801a 0xf40768abb0332 0x14c0e882490a92 0xa600380250002)) (q (w 0x13429d89cb1a91 0xbb401b81411d9a 0x7441da821905fa 0x12e4007800106f6) (w 0x354003800d0a92 0x152c01280290fe6 0x540184025800e 0x6401289310002))))) (q (q (q (q (w 0xaa00ac0250002 0x400a837b00a6 0xa5200ac025000e 0x5200cc0d50432) (w 0x53c2dc8025804e 0x152c600873f0032 0x54003800f0002 0x2dc01f4027801a)) (q (w 0x207c5d48e2d0262 0x1d8c1aa80f90526 0x14f40c940298f06 0x48428082770ae2) (w 0xbec23d812b0626 0x91418c8331023e 0xc6c020812e8057 0x994344802b1e02))) (q (q (w 0x1e0c0cf80290792 0x3dec2dc87290ec6 0x300400c814f004a 0x152400782490a96) (w 0x540108007001a 0x541028021804e 0x2c7bd4025800e 0x94013803d00d6)) (q (w 0x82c2a58c010032 0x8c0108549002e 0x340078007002a 0x1a005c1a9000f) (w 0x444003400d835e 0x560868006801f 0x1a00bc2a3000d 0xa9c0034019854a)))) (q (q (q (w 0x8e11680068043 0x1a012c16d000d 0xb5400340278356 0xae44f80068053) (w 0x1a016cc55000d 0x2c4003402f83fa 0xde0c680068063 0x1a01cc30b000d)) (q (w 0x30c003403f8622 0x11e19280068083 0x1a026c29b000d 0x894003405188ca) (w 0x156056800680a7 0x1a02bc2e5000d 0x24a4003405980be 0x1760ec800680b7))) (q (q (w 0x1a02fc127000d 0xb34003406781e6 0xee01d800680d3 0x1a032c065000d) (w 0x8c04240078732 0x5ec02a40238096 0x9b402a406b84ee 0x1ac01281e305b6)) (q (w 0xf411e8022804b 0x46a011c0670fe6 0x32a401540338066 0xea012c027004a) (w 0x9402d80570072 0x32a409b4025806a 0x8e0128022804f 0x8a012c5b7042d))))))) (q (q (q (q (w 0x341914023849e 0x72460a402b86ca 0x3c006802b002e 0x5fc02a40358fb2) (w 0x181400b403984ee 0x343ec800f0056 0x1e0058006801b 0x105412f80a500a9)) (q (w 0xbaa005cc491ab6 0x1dba007c0cf0052 0x3d4c01e400b8016 0x61419783808053) (w 0x19e29d85708057 0xc0416281670419 0xec01f406b80aa 0x22a201fc0230faa))) (q (q (w 0x8c610812d006e 0x6c0404037802a 0x154401b81330262 0x8c0258015001a) (w 0x1de40058738806f 0x174c4a1400b8eb6 0x3c65f802b08fa 0x154401c80470016)) (q (w 0x544f6400f8046 0x3e01b800f0212 0x9600785510049 0x82015cd5700b5) (w 0x34022803b0a46 0xde01188d90046 0x5401b800700c9 0x3c1fe802511b2)))) (q (q (w 0x24c402740078046 0x3c0b28742801f 0x9606a864d00c2 0x8c401bc0690e85) (w 0xb2c40f8efa808b 0x5dc3b6878d0742 0x1c01e85e1071e 0x19340078058800f)) (w 0x69c154805c80cb 0xa843bc882103ea 0x17649885b700ca 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,193),(3,5050914270235569739848218038919200),(4,129206978699379),(5,41377089719106388836911158958527733792),(6,139103992635507),(7,72543482141599193488547872),(8,1121519465403654177),(9,704545),(10,155),(11,12617859226),(12,103366039781530),(16,11946770586),(17,46),(18,594278926635908749967160107040),(19,94018580103306),(20,1117024657171439728),(21,801676471021461518),(22,1540266),(23,117657341878387),(24,126458266804271),(25,8265006119723016396833),(26,1135039063264419955),(27,1080969473484251200),(28,16711999657),(29,12013617286),(30,999542),(31,128656753246342),(32,15772041355),(34,4868253719191591816632156960325646),(35,16979918987),(37,15704481907),(38,128656686080047),(39,594276205703994146739227844640),(40,14765711507),(41,114),(42,1507494),(43,1466519),(44,14429503552),(45,1458346),(46,594269252978524756633234825248),(47,65289927034760789081800751),(51,9335137996364538552496),(53,623997044324469241821646446639),(55,549504033309073455),(56,614090803299794686204520693792),(60,123709487775768),(64,7600707155339020124207),(72,1035945574925287488),(77,139103322063002),(83,11946737721),(89,963881381267652723),(114,594279228830492691171216851059),(116,9298280541962410467443),(125,76473708689115082837409907),(150,84672462856327),(160,123709622509772),(161,132506252378321),(162,136904298930380),(170,91819019944070),(171,94018043199622),(184,26391433527310),(187,138552894513267),(199,508942496047685664),(208,136353804140659),(218,1053936882281431087),(221,35738154893344),(225,68727396507755),(237,9298280537015010918515),(238,136905372737693),(267,15704440947),(273,103908211359776),(280,5534315982480078012430),(311,53332220182560),(334,1134990677236408344),(336,963875881360449600),(341,136353804116083),(347,1761295),(350,1103499570611110003),(352,9298280537014675341427),(413,292764765259038737),(416,126458199466099),(436,9298239982621621100591),(437,1139547610023633080),(438,1080987069696835665),(442,5756032738067560767504),(447,76171514199764863649734771),(448,1044962120431878259),(458,70730056581745549841088627),(487,4464404825654161514513),(516,1080969473349263407),(530,9150233644881339097135),(557,1135043453794582643),(574,127008090284167),(745,131957033476281),(785,1049465170840576134),(806,14429667470),(817,1080944184179867760),(823,9150666047630171045977),(1002,1695883),(1004,15772385419),(1009,14497276051),(1039,1261721),(1051,864771402066083904),(1055,113809789468807),(1073,118761685377159),(1080,8486475169637231820954),(1088,1008911879848984609),(1108,82473171107974),(1116,139103322128538),(1118,9335174030110500782264),(1132,1080992568866095151),(1170,1761427),(1175,1261715),(1176,147),(1185,127005942235274),(1253,1116998273120706712),(1270,1761434),(1271,10335953035),(1296,1121520016703504534),(1347,1121520017039089872),(1516,9298023808193931870364),(1526,98416425255046),(1544,1695879),(1555,84671925928022),(1573,129207717437594),(1598,1080981022584717456),(1620,11476852874),(1631,118207299010694),(1637,118207299068047),(1764,118209849376903),(1846,1286294)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2539082 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0xe042e9847d0015 0x6144a18c27003e 0x8c02e8003000a 0x1932005c0070b6e) (w 0xd0439f8031009e 0x8c00385b50016 0x154c01f4007802a 0x540038c110017)) (q (w 0x7e02b8040800f 0xc63a485e10121 0x4c406080111101 0x1c2003c007002a) (w 0x1c02c87390016 0x3401d802a8023 0x12c0118177056e 0x16c03080268083))) (q (q (w 0x104004803b0056 0x198a013c04b0046 0x7d41b48931001a 0x8c2f0804b004e) (w 0x94155806e801b 0x4400680070046 0x44003800d0052 0x3e007864c801b)) (q (w 0xb2005c00b0019 0x63c0b882a9033a 0x34409b8061001b 0x4dc01b812d0812) (w 0x19ba008c00501a2 0x443c3826f001e 0x4dc096836d006e 0x2c00280d1107e)))) (q (q (q (w 0x1e00a80070046 0x24bc40f8033006d 0x1e00380150266 0x15c02d400b8a92) (w 0x2cc0178049026e 0x8c02689ed072a 0x6d400b400b8016 0x2c2a68006801f)) (q (w 0xbc1ca4007802a 0x4003400b809a 0x460368132800f 0x5e02887d9197d) (w 0x1f8c2a480351151 0x50400b847301aa 0x4c200bc0071896 0x9601d80211952))) (q (q (w 0x92004c0170012 0x31f4543401793de 0x9621781db0582 0xcec0dd83750d25) (w 0x22a4021809a804f 0xa6326892501aa 0x9601284e10c45 0x941bf80e910e1)) (q (w 0x3542178a210822 0x1092012c64d1996 0x94013823104ce 0x39b40308ccb0052) (w 0x3543268059124a 0x88c00c402580f2 0x55c0aa8837014e 0x19c0a240198076))))) (q (q (q (q (w 0x22f428181890286 0x9dc46c805506d6 0x682014c0230072 0x11c014802b8096) (w 0x70c3a14029800e 0xb63a482a10e82 0x1de434180630019 0xb401e85b70eb6)) (q (w 0xc2006c04b0812 0x152c035825f004e 0x8c003800d03ba 0x12c01281a0801b) (w 0x644f78029001a 0x8c0038009004a 0x26004803f125e 0x22e2006c42f10c5))) (q (q (w 0xaf445c401981ca 0x6429884730c0e 0x152420480448033 0x34005813700c2) (w 0x4dc41f8011000a 0x312c0a0400b81a2 0x4dc003802300be 0x1d241e78692801b)) (q (w 0xf42f0845b053a 0xc00682ab0032 0x34441f8011000a 0x8c00380090016) (w 0x272c5ec800e800b 0x17c6e4825d01f6 0x7473680110006 0x1401580d1026e)))) (q (q (w 0x1c01180090016 0x6c00b4003903e 0x202002c1310266 0x4cc00d8023003e) (w 0x82002c0050262 0x6c3ea8bed1952 0x85c0998131000a 0x400180130b6e)) (q (w 0x53002a 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h79 h80 h91 h95 h97 h109 h111 h123 h125 h128 h184
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u55 := (R u119 Z2806 119)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2539082 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1214,(R Z2193 u171 171),Z3221⟩,⟨Z349,Z1437,Z2367,Z3906⟩,⟨(R u109 Z653 109),(R (R (R Z1657 u80 80) u95 95) u128 128),Z2690,Z4019⟩,⟨(R u91 Z960 91),(R u98 Z1950 98),Z2958,Z4134⟩⟩,⟨⟨(R u65 Z128 65),(R Z1259 u27 27),Z2236,(R u63 Z3243 63)⟩,⟨(R u65 Z441 65),(R (R Z1496 u95 95) u125 125),(R Z2459 u176 176),Z3928⟩,⟨(R Z719 u80 80),Z1763,(R u119 Z2739 119),Z4054⟩,⟨Z1051,Z2019,Z2998,Z4154⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1325 82),Z2267,Z3388⟩,⟨(R u91 (R u79 Z544 79) 91),Z1527,(R u34 (R u18 Z2551 18) 34),Z3950⟩,⟨Z792,(R u98 Z1828 98),Z2799,Z4074⟩,⟨(R u82 Z1113 82),Z2057,Z3085,(R u82 Z1113 82)⟩⟩,⟨⟨Z300,Z1406,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3706⟩,⟨Z607,Z1547,(R u119 Z2626 119),Z3993⟩,⟨(R u82 Z902 82),(R u109 Z1892 109),(R u119 Z2886 119),Z4107⟩,⟨(R u119 Z1165 119),(R Z2114 u97 97),(R u63 Z3125 63),(R u119 Z1165 119)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1222,Z2205,(R (R Z3225 u125 125) u128 128)⟩,⟨Z385,Z1446,Z2371,Z3912⟩,⟨(R u79 Z658 79),(R u34 (R u1 Z1668 1) 34),Z2696,Z4025⟩,⟨(R u82 Z997 82),(R (R Z1983 u55 55) u167 167),(R Z2962 u123 123),Z4138⟩⟩,⟨⟨Z175,Z1268,Z2252,(R u63 Z3266 63)⟩,⟨(R u65 Z449 65),Z1500,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3934⟩,⟨(R Z723 u80 80),Z1781,Z2753,Z4059⟩,⟨Z1058,Z2031,Z3015,Z4158⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1332 82),Z2272,Z3496⟩,⟨(R u91 Z548 91),Z1532,(R u98 (R u82 Z2577 82) 98),Z3956⟩,⟨Z796,(R u98 Z1838 98),(R u127 (R u119 Z2834 119) 127),Z4078⟩,⟨(R u82 Z1120 82),Z2061,(R Z3096 u188 188),(R u82 Z1120 82)⟩⟩,⟨⟨Z329,(R u91 Z1421 91),Z2343,Z3800⟩,⟨Z615,(R u63 Z1562 63),(R u119 Z2633 119),Z4000⟩,⟨(R u82 Z909 82),Z1905,(R u119 Z2892 119),Z4111⟩,⟨(R u119 Z1174 119),(R u34 Z2131 34),(R u63 Z3137 63),(R u119 Z1174 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1226,(R (R Z2221 u111 111) u123 123),(R u63 Z3232 63)⟩,⟨Z402,(R Z1469 u157 157),(R u63 Z2388 63),Z3916⟩,⟨(R u109 Z664 109),(R u98 Z1736 98),(R (R Z2721 u55 55) u181 181),Z4029⟩,⟨(R u82 Z1007 82),(R u119 Z1990 119),Z2966,Z4142⟩⟩,⟨⟨(R Z190 u66 66),Z1280,Z2256,(R u63 Z3270 63)⟩,⟨Z497,Z1504,Z2499,Z3938⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R Z1794 u97 97),Z2781,Z4063⟩,⟨Z1070,Z2045,(R u63 Z3023 63),Z4162⟩⟩,⟨⟨Z276,(R u91 Z1381 91),(R u109 Z2307 109),Z3632⟩,⟨(R u91 (R u79 Z555 79) 91),Z1536,Z2594,Z3960⟩,⟨(R u18 (R u1 Z838 1) 18),Z1850,(R u127 (R u119 Z2843 119) 127),Z4091⟩,⟨Z1140,(R u109 Z2091 109),Z3113,Z1140⟩⟩,⟨⟨Z333,(R u91 Z1426 91),(R u109 Z2357 109),Z3854⟩,⟨(R (R Z640 u15 15) u45 45),(R Z1629 u160 160),Z2647,Z4006⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1936 98),(R Z2911 u128 128),Z4116⟩,⟨Z1187,(R u98 Z2152 98),Z3184,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1231,Z2228,(R u63 Z3237 63)⟩,⟨(R u1 Z423 1),Z1481,Z2446,Z3922⟩,⟨Z704,(R u98 Z1742 98),(R u119 Z2729 119),Z4033⟩,⟨(R u82 Z1011 82),(R u119 Z2003 119),Z2992,Z4148⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1316 82),Z2261,(R u63 Z3274 63)⟩,⟨(R u79 Z539 79),Z1512,(R Z2537 u97 97),Z3945⟩,⟨Z788,(R u34 Z1802 34),Z2789,Z4068⟩,⟨Z1076,Z2053,(R u63 Z3035 63),Z4166⟩⟩,⟨⟨Z288,(R (R u91 Z1391 91) u123 123),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3641⟩,⟨Z565,Z1541,(R (R Z2619 u55 55) u179 179),Z3986⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1877 u45 45),(R u127 (R u119 Z2850 119) 127),Z4101⟩,⟨Z1156,(R u109 Z2102 109),(R (R Z3120 u123 123) u128 128),Z1156⟩⟩,⟨⟨(R u79 Z341 79),(R u91 Z1430 91),(R u109 Z2362 109),Z3899⟩,⟨(R u109 (R u79 Z648 79) 109),(R (R Z1653 u80 80) u95 95),Z2673,Z4014⟩,⟨(R Z941 u27 27),(R u98 Z1943 98),(R Z2938 u185 185),Z4120⟩,⟨Z1202,(R u98 Z2160 98),(R Z3200 u190 190),Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1216,(R Z2195 u171 171),Z3222⟩,⟨Z353,Z1438,Z2368,Z3907⟩,⟨(R u109 Z654 109),(R (R Z1658 u80 80) u128 128),Z2691,Z4020⟩,⟨(R u91 Z961 91),Z1958,(R (R Z2959 u123 123) u125 125),Z4135⟩⟩,⟨⟨(R u65 Z129 65),(R u91 Z1262 91),Z2241,(R u63 Z3246 63)⟩,⟨(R u65 Z443 65),(R (R Z1497 u95 95) u125 125),(R Z2460 u176 176),Z3929⟩,⟨(R Z720 u80 80),Z1777,(R u119 Z2742 119),Z4056⟩,⟨Z1052,Z2020,Z3003,Z4155⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1328 82),Z2268,Z3447⟩,⟨(R u79 Z545 79),Z1528,(R u34 (R u18 Z2557 18) 34),Z3952⟩,⟨Z793,(R u98 Z1829 98),Z2802,Z4075⟩,⟨(R u82 Z1114 82),Z2058,(R Z3092 u188 188),(R u82 Z1114 82)⟩⟩,⟨⟨Z310,Z1411,Z2329,Z3756⟩,⟨(R Z612 u80 80),Z1551,(R u119 Z2627 119),Z3994⟩,⟨(R u82 Z903 82),(R u109 Z1893 109),(R u119 Z2888 119),Z4108⟩,⟨Z1167,(R u34 Z2122 34),(R u63 Z3126 63),Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1223,(R (R Z2217 u111 111) u123 123),(R (R Z3226 u125 125) u128 128)⟩,⟨Z386,Z1447,Z2374,Z3913⟩,⟨(R u109 (R u79 Z659 79) 109),(R u34 (R u1 Z1669 1) 34),Z2697,Z4026⟩,⟨(R u82 Z998 82),(R (R Z1984 u55 55) u167 167),(R Z2963 u125 125),Z4139⟩⟩,⟨⟨Z184,(R u91 Z1273 91),Z2253,(R u63 Z3267 63)⟩,⟨(R u65 Z450 65),Z1501,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3935⟩,⟨(R u79 Z761 79),Z1789,Z2755,Z4060⟩,⟨Z1063,Z2039,Z3016,Z4159⟩⟩,⟨⟨Z244,(R u91 Z1369 91),Z2273,Z3498⟩,⟨(R u91 (R u79 Z550 79) 91),Z1533,(R u98 (R u82 Z2583 82) 98),Z3957⟩,⟨Z797,(R u98 Z1839 98),(R u127 (R u119 Z2837 119) 127),Z4079⟩,⟨(R u82 Z1121 82),Z2062,(R Z3097 u188 188),(R u82 Z1121 82)⟩⟩,⟨⟨Z330,(R u91 Z1423 91),Z2344,Z3817⟩,⟨(R Z616 u80 80),(R u63 Z1568 63),Z2636,Z4002⟩,⟨(R u82 Z910 82),(R u34 Z1910 34),(R u119 Z2895 119),Z4112⟩,⟨(R Z1176 u95 95),(R u98 Z2145 98),(R u63 Z3139 63),(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1227,(R (R Z2222 u111 111) u123 123),(R u63 Z3233 63)⟩,⟨(R Z403 u80 80),(R Z1470 u157 157),(R u63 Z2390 63),Z3917⟩,⟨Z671,(R u98 Z1737 98),(R (R Z2722 u55 55) u181 181),Z4030⟩,⟨(R u82 Z1008 82),(R u119 Z1994 119),Z2977,Z4143⟩⟩,⟨⟨(R Z191 u66 66),Z1286,Z2257,(R u63 Z3271 63)⟩,⟨(R Z509 u66 66),Z1507,Z2512,Z3939⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R Z1795 u97 97),Z2782,Z4064⟩,⟨Z1071,Z2046,(R u63 Z3024 63),Z4163⟩⟩,⟨⟨Z277,(R (R u91 Z1388 91) u95 95),(R u109 Z2309 109),Z3635⟩,⟨(R u79 Z556 79),Z1538,Z2614,Z3981⟩,⟨(R u18 (R u1 Z840 1) 18),Z1852,(R u127 (R u119 Z2846 119) 127),Z4093⟩,⟨(R (R Z1151 u55 55) u151 151),Z2093,Z3117,(R (R Z1151 u55 55) u151 151)⟩⟩,⟨⟨(R u79 Z334 79),(R u91 Z1427 91),(R u109 Z2358 109),Z3866⟩,⟨(R u79 Z645 79),(R Z1630 u160 160),Z2652,Z4008⟩,⟨Z917,(R u98 Z1937 98),Z2912,Z4117⟩,⟨Z1190,(R u98 Z2154 98),Z3194,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1235,Z2229,(R u63 Z3239 63)⟩,⟨(R u65 Z434 65),Z1490,(R Z2456 u176 176),Z3924⟩,⟨Z716,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u119 Z2730 119),Z4050⟩,⟨(R u82 Z1012 82),(R Z2006 u111 111),Z2994,Z4150⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1319 82),Z2262,Z3317⟩,⟨(R u91 Z541 91),Z1514,(R Z2538 u97 97),Z3946⟩,⟨Z789,(R u34 Z1810 34),Z2793,Z4070⟩,⟨(R u82 Z1103 82),Z2054,Z3071,Z4167⟩⟩,⟨⟨Z293,(R (R (R u91 Z1392 91) u95 95) u123 123),(R (R u109 Z2324 109) u111 111),Z3661⟩,⟨Z594,Z1542,(R (R Z2620 u55 55) u179 179),Z3987⟩,⟨(R u82 (R u65 Z866 65) 82),(R u109 Z1880 109),(R u127 (R u119 Z2852 119) 127),Z4103⟩,⟨(R u119 Z1159 119),(R u109 Z2103 109),(R Z3121 u123 123),(R u119 Z1159 119)⟩⟩,⟨⟨(R u79 Z343 79),Z1432,(R u109 Z2363 109),Z3900⟩,⟨Z650,(R (R Z1654 u95 95) u128 128),Z2678,Z4015⟩,⟨(R u91 Z948 91),(R u98 Z1944 98),Z2946,Z4121⟩,⟨Z1210,(R u98 Z2161 98),(R Z3201 u190 190),Z1210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1217,(R Z2196 u171 171),Z3223⟩,⟨(R Z377 u136 136),Z1439,Z2369,Z3909⟩,⟨(R u79 Z656 79),(R u34 (R u1 Z1663 1) 34),Z2692,Z4022⟩,⟨(R u91 Z963 91),(R (R Z1979 u55 55) u167 167),(R (R Z2960 u123 123) u125 125),Z4136⟩⟩,⟨⟨(R u65 Z130 65),(R u91 Z1264 91),Z2242,(R (R u63 (R Z3247 u55 55) 63) u191 191)⟩,⟨(R u65 Z446 65),(R Z1498 u125 125),Z2472,Z3931⟩,⟨(R Z721 u80 80),Z1779,Z2745,Z4057⟩,⟨Z1053,Z2021,Z3004,Z4156⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1329 82),Z2269,Z3488⟩,⟨(R u91 Z546 91),Z1529,(R u34 (R u18 Z2560 18) 34),Z3954⟩,⟨Z794,(R u98 Z1836 98),Z2804,Z4076⟩,⟨(R u82 Z1115 82),Z2059,(R Z3093 u188 188),(R u82 Z1115 82)⟩⟩,⟨⟨(R Z321 u15 15),Z1412,Z2341,Z3765⟩,⟨(R Z613 u80 80),Z1552,Z2630,Z3995⟩,⟨(R u82 Z906 82),(R u109 Z1898 109),(R u119 Z2889 119),Z4109⟩,⟨(R u119 Z1168 119),(R u34 Z2125 34),(R u63 Z3128 63),(R u119 Z1168 119)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1224,(R Z2218 u111 111),(R (R Z3227 u125 125) u128 128)⟩,⟨(R Z400 u80 80),Z1449,Z2375,Z3914⟩,⟨(R u109 (R u79 Z660 79) 109),(R u34 (R Z1729 u2 2) 34),Z2699,Z4027⟩,⟨(R u82 Z999 82),(R u119 Z1987 119),(R (R Z2964 u123 123) u125 125),Z4140⟩⟩,⟨⟨Z185,(R u91 Z1274 91),Z2254,(R u63 Z3268 63)⟩,⟨(R u65 Z452 65),Z1502,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3936⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1790,Z2767,Z4061⟩,⟨Z1064,Z2040,Z3017,Z4160⟩⟩,⟨⟨Z262,(R u91 Z1370 91),Z2274,Z3553⟩,⟨(R u79 Z551 79),Z1534,(R u98 (R u82 Z2586 82) 98),Z3958⟩,⟨Z830,(R u98 Z1840 98),(R u127 (R u119 Z2840 119) 127),Z4081⟩,⟨Z1126,Z2064,Z3111,Z1126⟩⟩,⟨⟨(R u79 Z331 79),(R u91 Z1424 91),Z2345,Z3823⟩,⟨(R Z617 u80 80),Z1606,(R u119 Z2639 119),Z4004⟩,⟨(R u82 Z912 82),(R u34 Z1911 34),Z2897,Z4113⟩,⟨Z1182,(R u98 Z2148 98),Z3177,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1228,Z2223,(R u63 Z3235 63)⟩,⟨(R Z405 u80 80),(R Z1471 u157 157),(R u63 Z2399 63),Z3918⟩,⟨Z691,(R u98 Z1739 98),(R (R Z2726 u55 55) u181 181),Z4031⟩,⟨(R u82 Z1009 82),Z1997,Z2978,Z4144⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1290 18),Z2258,(R u63 Z3272 63)⟩,⟨(R Z510 u66 66),Z1509,Z2513,Z3942⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R Z1798 u97 97),Z2787,Z4065⟩,⟨Z1072,Z2051,(R u63 Z3029 63),Z4164⟩⟩,⟨⟨Z281,(R (R (R u91 Z1389 91) u95 95) u123 123),(R u109 Z2311 109),Z3637⟩,⟨(R u91 (R u79 Z557 79) 91),Z1539,(R (R Z2615 u55 55) u179 179),Z3982⟩,⟨(R u82 (R u65 Z859 65) 82),Z1855,(R u127 (R u119 Z2847 119) 127),Z4095⟩,⟨(R (R Z1153 u55 55) u151 151),(R u109 Z2096 109),(R (R Z3118 u123 123) u128 128),(R (R Z1153 u55 55) u151 151)⟩⟩,⟨⟨(R u79 Z335 79),(R u91 Z1428 91),(R u109 Z2359 109),Z3895⟩,⟨(R u79 Z646 79),(R Z1631 u160 160),Z2664,Z4010⟩,⟨Z924,(R u98 Z1938 98),(R Z2933 u185 185),Z4118⟩,⟨Z1191,(R u98 Z2157 98),(R Z3198 u190 190),Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1242,Z2230,(R u63 Z3240 63)⟩,⟨(R u65 Z437 65),(R Z1494 u95 95),(R Z2457 u176 176),Z3925⟩,⟨Z717,Z1746,Z2732,Z4051⟩,⟨Z1023,Z2011,Z2995,Z4152⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1322 82),Z2265,Z3327⟩,⟨Z542,Z1516,(R Z2539 u97 97),Z3947⟩,⟨Z790,(R u98 Z1826 98),Z2794,Z4072⟩,⟨(R u82 Z1107 82),Z2055,Z3075,(R u82 Z1107 82)⟩⟩,⟨⟨(R Z296 u66 66),(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3665⟩,⟨Z595,Z1545,(R u119 Z2621 119),Z3988⟩,⟨(R u18 (R Z900 u2 2) 18),(R u109 Z1886 109),(R u119 Z2855 119),Z4105⟩,⟨Z1161,Z2106,(R (R Z3122 u123 123) u128 128),Z1161⟩⟩,⟨⟨(R u79 Z344 79),Z1433,(R u109 Z2364 109),Z3902⟩,⟨(R u109 Z651 109),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2681,Z4016⟩,⟨(R u91 Z951 91),(R u98 Z1948 98),Z2947,Z4122⟩,⟨Z1211,Z2170,(R Z3203 u190 190),Z1211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1218,Z2200,(R (R Z3224 u125 125) u128 128)⟩,⟨Z382,Z1440,Z2370,Z3911⟩,⟨(R u109 (R u79 Z657 79) 109),(R u34 (R u1 Z1666 1) 34),Z2693,Z4023⟩,⟨Z966,(R (R Z1982 u55 55) u167 167),(R (R Z2961 u123 123) u125 125),Z4137⟩⟩,⟨⟨Z139,(R u91 Z1265 91),Z2250,(R u63 Z3265 63)⟩,⟨(R u65 Z447 65),(R (R Z1499 u95 95) u125 125),(R (R Z2482 u111 111) u128 128),Z3933⟩,⟨Z722,Z1780,(R Z2751 u125 125),Z4058⟩,⟨Z1057,Z2025,Z3013,Z4157⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1331 82),Z2271,Z3495⟩,⟨Z547,Z1530,(R u34 (R u18 Z2561 18) 34),Z3955⟩,⟨Z795,(R u98 Z1837 98),Z2805,Z4077⟩,⟨(R u82 Z1119 82),Z2060,(R Z3094 u188 188),(R u82 Z1119 82)⟩⟩,⟨⟨(R u79 Z328 79),Z1413,Z2342,Z3773⟩,⟨(R Z614 u80 80),(R u63 Z1557 63),(R u119 Z2632 119),Z3996⟩,⟨(R u82 Z907 82),(R Z1901 u97 97),(R u119 Z2891 119),Z4110⟩,⟨(R u119 Z1171 119),(R u34 Z2128 34),(R u63 Z3135 63),(R u119 Z1171 119)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1225,(R (R Z2219 u111 111) u123 123),(R Z3229 u128 128)⟩,⟨(R Z401 u80 80),Z1456,Z2381,Z3915⟩,⟨(R u109 Z663 109),(R u98 Z1735 98),Z2700,Z4028⟩,⟨(R u82 Z1000 82),Z1988,Z2965,Z4141⟩⟩,⟨⟨Z187,(R u91 Z1277 91),Z2255,(R u63 Z3269 63)⟩,⟨Z455,Z1503,Z2488,Z3937⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1792,Z2779,Z4062⟩,⟨Z1069,Z2042,(R u63 Z3019 63),Z4161⟩⟩,⟨⟨Z275,(R u91 Z1375 91),Z2275,Z3613⟩,⟨(R u91 Z554 91),Z1535,(R u98 (R u82 Z2587 82) 98),Z3959⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1841 98),(R u127 (R u119 Z2841 119) 127),Z4085⟩,⟨Z1129,(R Z2089 u45 45),Z3112,Z1129⟩⟩,⟨⟨Z332,(R u91 Z1425 91),(R u109 Z2356 109),Z3848⟩,⟨Z618,(R Z1628 u160 160),(R Z2644 u123 123),Z4005⟩,⟨(R u82 Z914 82),(R u98 Z1932 98),Z2901,Z4115⟩,⟨Z1184,(R u98 Z2151 98),Z3183,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1230,Z2224,(R u63 Z3236 63)⟩,⟨(R u1 Z421 1),Z1479,Z2435,Z3921⟩,⟨Z703,(R u98 Z1740 98),(R u119 Z2727 119),Z4032⟩,⟨(R u82 Z1010 82),(R u119 Z2000 119),Z2989,Z4146⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1306 18),Z2259,(R u63 Z3273 63)⟩,⟨Z512,Z1510,Z2525,Z3943⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1799,Z2788,Z4067⟩,⟨Z1074,Z2052,(R u63 Z3030 63),Z4165⟩⟩,⟨⟨Z287,(R (R (R u91 Z1390 91) u95 95) u123 123),(R u109 Z2320 109),Z3639⟩,⟨(R u91 Z558 91),Z1540,(R (R Z2616 u55 55) u179 179),Z3985⟩,⟨(R u82 (R u65 Z862 65) 82),Z1868,(R u127 (R u119 Z2849 119) 127),Z4099⟩,⟨(R (R Z1154 u55 55) u151 151),(R u109 Z2097 109),(R (R Z3119 u123 123) u128 128),(R (R Z1154 u55 55) u151 151)⟩⟩,⟨⟨(R u79 Z340 79),(R u91 Z1429 91),(R u109 Z2361 109),Z3896⟩,⟨(R u79 Z647 79),Z1643,Z2665,Z4012⟩,⟨Z936,(R u98 Z1942 98),(R Z2934 u185 185),Z4119⟩,⟨Z1192,(R u98 Z2158 98),(R Z3199 u190 190),Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1254,Z2233,(R u63 Z3242 63)⟩,⟨(R u65 Z440 65),(R (R Z1495 u95 95) u125 125),(R Z2458 u176 176),Z3926⟩,⟨(R Z718 u80 80),Z1751,(R u119 Z2738 119),Z4053⟩,⟨Z1038,Z2016,Z2997,Z4153⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1323 82),Z2266,Z3328⟩,⟨(R u79 Z543 79),Z1519,Z2541,Z3949⟩,⟨Z791,(R u98 Z1827 98),Z2795,Z4073⟩,⟨(R u82 Z1109 82),Z2056,Z3081,(R u82 Z1109 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1394,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3703⟩,⟨Z605,Z1546,Z2623,Z3991⟩,⟨(R u82 Z901 82),(R u109 Z1887 109),Z2859,Z4106⟩,⟨(R u119 Z1162 119),(R u109 Z2109 109),(R Z3123 u128 128),(R u119 Z1162 119)⟩⟩,⟨⟨(R u79 Z346 79),Z1436,(R u109 Z2365 109),Z3903⟩,⟨Z652,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2682,Z4018⟩,⟨(R u91 Z952 91),(R u98 Z1949 98),Z2948,Z4123⟩,⟨Z1213,(R Z2191 u171 171),Z3220,Z1213⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
