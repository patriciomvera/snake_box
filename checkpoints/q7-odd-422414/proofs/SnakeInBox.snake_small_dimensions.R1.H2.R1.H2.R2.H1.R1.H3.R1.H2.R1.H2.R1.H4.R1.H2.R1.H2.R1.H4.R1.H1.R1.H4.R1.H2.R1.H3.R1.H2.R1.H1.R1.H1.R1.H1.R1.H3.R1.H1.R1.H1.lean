import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2398858 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 3408225) (lf 141838208024582) (lf 141838208024582)) (lf 1400875) (lf 58829979639883) (lf 59930565173291)) (node (node (lf 25840603750407) (lf 85771570872336) (lf 25840603750407) (lf 25840603750407)) (lf 97318524493969) (lf 101553901283135817486237712) (lf 16443662515)) (node (node (lf 100615985488019) (lf 1785946) (lf 100615985488019) (lf 100615985488019)) (lf 101167352135830) (lf 12617996332616565440534) (lf 16980549821)) (node (lf 2214846493) (lf 106115557171377) (lf 1135028616763703452) (lf 3457327))) (node (node (node (lf 11208417415) (lf 3342697) (lf 11208417415) (lf 11208417415)) (lf 7315234859) (lf 5436448843) (lf 68727060930667)) (node (node (lf 936845490254913676) (lf 95667980976156) (lf 936845490254913676) (lf 936845490254913676)) (lf 63225610018867) (lf 63228026200147) (lf 13724918087124272185396)) (node (node (lf 10330573028833030733832) (lf 117661569302606) (lf 10330573028833030733832) (lf 10330573028833030733832)) (lf 8120639541) (lf 8120901719) (lf 1056881)) (node (lf 106113677910161) (lf 1630279) (lf 12987084340327049003040) (lf 3350935))) (node (node (node (lf 5033517067) (lf 3506545) (lf 5033517067) (lf 5033517067)) (lf 8707709976289488486540) (lf 14832738445) (lf 139104127393965)) (node (node (lf 10403111059) (lf 113260301500446) (lf 10403111059) (lf 10403111059)) (lf 3825639445) (lf 1089990970954121427) (lf 66527500640313)) (node (node (lf 120407194820755) (lf 128657491050586) (lf 120407194820755) (lf 120407194820755)) (lf 35738221977629) (lf 50033349713947) (lf 3383707)) (node (lf 56628540203047) (lf 127008023109831) (lf 1612345848116068390) (lf 3260743))) (node (node (node (lf 112711552966797) (lf 3506553) (lf 112711552966797) (lf 112711552966797)) (lf 35737416622121) (lf 13960339654) (lf 132506789224625)) (node (node (lf 116560313360530) (lf 136351119769646) (lf 116560313360530) (lf 116560313360530)) (lf 34638441930803) (lf 14832804051) (lf 2072795)) (node (node (lf 8117414157133615939724) (lf 138554572243056) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1135011022027194524) (lf 6241869853) (lf 3522845)) (node (lf 1384489) (lf 99135754527527676485877768) (lf 66528037642281) (lf 3342675)))) (node (node (node (node (lf 9799024774) (lf 3514795) (lf 9799024774) (lf 9799024774)) (lf 1342130966025822218) (lf 12175328513094859710474) (lf 1630362445917274154)) (node (node (lf 81605370651179753903570950) (lf 1179664) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 132503030849681) (lf 114912858284177) (lf 16309313715)) (node (node (lf 118208171532423) (lf 1982578) (lf 118208171532423) (lf 118208171532423)) (lf 1515577) (lf 118211661586583) (lf 1139544861982818492)) (node (lf 2214846481) (lf 869298094524989600) (lf 778319) (lf 3162419))) (node (node (node (lf 2751602697) (lf 3457387) (lf 2751602697) (lf 2751602697)) (lf 7315365933) (lf 7315529805) (lf 59930564993069)) (node (node (lf 1812111379) (lf 113260167282716) (lf 1812111379) (lf 1812111379)) (lf 1378164161628233746) (lf 63227757748243) (lf 136905641320661)) (node (node (lf 50029859676187) (lf 131955220676686) (lf 50029859676187) (lf 50029859676187)) (lf 8120639529) (lf 729161) (lf 3187075)) (node (lf 105563922088080) (lf 56630687948871) (lf 1859683) (lf 3473729))) (node (node (node (lf 11476885643) (lf 3424627) (lf 11476885643) (lf 11476885643)) (lf 11142049619144025096206) (lf 44535523139655) (lf 1135039063399170220)) (node (node (lf 14161240211) (lf 128653464518686) (lf 14161240211) (lf 14161240211)) (lf 7852171285) (lf 1089990970954113170) (lf 13872528070709319761976)) (node (node (lf 1286173) (lf 138553095848026) (lf 1286173) (lf 1286173)) (lf 68723839311901) (lf 12765570287405265141786) (lf 3457297)) (node (lf 100617059377319) (lf 963883583378350214) (lf 127008828350631) (lf 3195211))) (node (node (node (lf 918828892453707914) (lf 3391869) (lf 918828892453707914) (lf 918828892453707914)) (lf 35737416605713) (lf 62127843434573) (lf 132506722107568)) (node (node (lf 3691241495) (lf 113261912113206) (lf 3691241495) (lf 3691241495)) (lf 30239992635415) (lf 16443449557) (lf 138554707362010)) (node (lf 17044242358287) (lf 4228309039) (lf 6241820701) (lf 3490079)) (node (lf 3288670217) (lf 13490512009) (lf 136905372803303) (lf 3473751)))) (node (node (node (node (lf 1543626759) (lf 3408231) (lf 1543626759) (lf 1543626759)) (lf 129204361715851) (lf 113813212455051) (lf 15906726059)) (node (node (lf 44533509529617) (lf 119856431841296) (lf 44533509529617) (lf 44533509529617)) (lf 106114751733905) (lf 1080978823360118984) (lf 2007157)) (node (node (lf 963857191810515078) (lf 117660629778496) (lf 963857191810515078) (lf 963857191810515078)) (lf 35737953558569) (lf 118211594469526) (lf 210015311609918)) (node (lf 270365) (lf 106115221553312) (lf 6376087583) (lf 3359031))) (node (node (node (lf 109962438189190) (lf 3244397) (lf 109962438189190) (lf 109962438189190)) (lf 11611234445) (lf 14027432139) (lf 13429788191944845393964)) (node (node (lf 5570224147) (lf 128653330300956) (lf 5570224147) (lf 5570224147)) (lf 100067639189650) (lf 12470512453668838203410) (lf 139104933028021)) (node (node (lf 50029859659787) (lf 119861129461846) (lf 50029859659787) (lf 50029859659787)) (lf 136902151184567) (lf 136903762043081) (lf 3285391)) (node (lf 160532187676712) (lf 12027664488512367419398) (lf 133606435250403) (lf 3178821))) (node (node (node (lf 1155085) (lf 3309941) (lf 1155085) (lf 1155085)) (lf 97318524510375) (lf 12322848423588720623686) (lf 62129454063665)) (node (node (lf 1946329107) (lf 138549069316126) (lf 1946329107) (lf 1946329107)) (lf 16443154611) (lf 7852433491) (lf 136904835801273)) (node (node (lf 85837127663781805736280084) (lf 136354877866086) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115557138589) (lf 120410684874907) (lf 3277077)) (node (lf 127005875314855) (lf 5436416071) (lf 127008761233574) (lf 3440975))) (node (node (node (lf 17043571204103) (lf 3539325) (lf 17043571204103) (lf 17043571204103)) (lf 62126769446953) (lf 5436465169) (lf 64329148424243)) (node (node (lf 5838921751) (lf 128655075131446) (lf 5838921751) (lf 5838921751)) (lf 11437233557518980268054) (lf 16443416725) (lf 68727329235005)) (node (lf 86441664369572064459407374) (lf 1581121) (lf 105181121517887267174711324) (lf 3227941)) (node (lf 12416524455) (lf 15638143177) (lf 136904835915945) (lf 3391835)))) (node (node (node (node (lf 4764917767) (lf 3539303) (lf 4764917767) (lf 4764917767)) (lf 128654538793098) (lf 129206509461643) (lf 129207851638955)) (node (node (lf 114910844559501) (lf 133050571571216) (lf 114910844559501) (lf 114910844559501)) (lf 7084346957107568115856) (lf 1080978823225868432) (lf 68727329415253)) (node (node (lf 5972877333) (lf 131954281152576) (lf 5972877333) (lf 5972877333)) (lf 66524279136297) (lf 5973401673) (lf 8658067521)) (node (lf 532513) (lf 1679561) (lf 6241853521) (lf 3506487))) (node (node (node (lf 2885804043) (lf 3375473) (lf 2885804043) (lf 2885804043)) (lf 15906250925) (lf 14832771277) (lf 132507057873069)) (node (node (lf 10134659219) (lf 138548935098396) (lf 10134659219) (lf 10134659219)) (lf 3825639475) (lf 133604958691475) (lf 1135041812513849524)) (node (node (lf 87421711769739) (lf 133055269191766) (lf 87421711769739) (lf 87421711769739)) (lf 864792845495992488) (lf 136354006204616) (lf 3449251)) (node (lf 12081004712) (lf 127007486189767) (lf 1892455) (lf 3293509))) (node (node (node (lf 95117487743115) (lf 3408249) (lf 95117487743115) (lf 95117487743115)) (lf 11812593830) (lf 114912858300615) (lf 13577380161131920359472)) (node (node (lf 99516339626131) (lf 119858445107246) (lf 99516339626131) (lf 99516339626131)) (lf 16443220149) (lf 7852499029) (lf 1121530463204868280)) (node (node (lf 103914654638221) (lf 136355146301546) (lf 103914654638221) (lf 103914654638221)) (lf 139101174472861) (lf 1810525) (lf 3522841)) (node (lf 127005875298439) (lf 7047094345) (lf 62129454243881) (lf 3244369))) (node (node (node (lf 43432789811215) (lf 3441023) (lf 43432789811215) (lf 43432789811215)) (lf 106114751783085) (lf 7583965257) (lf 1666395641519685682)) (node (node (lf 30238650327047) (lf 138550679928886) (lf 30238650327047) (lf 30238650327047)) (lf 101717107957911) (lf 47834326425623) (lf 14020102025498824769596)) (node (lf 10738720918) (lf 96718788228421268288241696) (lf 139103053717661) (lf 3211559)) (node (lf 15637815465) (lf 1663051) (lf 1117020816129196200) (lf 3539291))))) (node (node (node (node (node (lf 1138823) (lf 3440993) (lf 1138823) (lf 1138823)) (lf 58827026571307) (lf 50033081278475) (lf 59930564976683)) (node (node (lf 43432789794823) (lf 86871082516496) (lf 43432789794823) (lf 43432789794823)) (lf 132503030849705) (lf 132505178595533) (lf 134706483716307)) (node (node (lf 118208171532435) (lf 1884262) (lf 118208171532435) (lf 118208171532435)) (lf 828762948696850582) (lf 119311441748167) (lf 16980484317)) (node (lf 4362346527) (lf 106115557171361) (lf 1135028616763637916) (lf 3506479))) (node (node (node (lf 13355901063) (lf 3359083) (lf 13355901063) (lf 13355901063)) (lf 4094042157) (lf 6241755211) (lf 62129722712141)) (node (node (lf 936845490254913672) (lf 100066027552796) (lf 936845490254913672) (lf 936845490254913672)) (lf 63225475784723) (lf 63227623530515) (lf 13724936101522781667380)) (node (node (lf 1269787) (lf 119860592590926) (lf 1269787) (lf 1269787)) (lf 4362543145) (lf 8120901717) (lf 8657969217)) (node (lf 106113677893777) (lf 56630151028807) (lf 12987084340327048937504) (lf 3375425))) (node (node (node (lf 10403029131) (lf 3539313) (lf 10403029131) (lf 10403029131)) (lf 1433647) (lf 15906480269) (lf 1135039063399415980)) (node (node (lf 12013723795) (lf 117658348077086) (lf 12013723795) (lf 12013723795)) (lf 7852204085) (lf 981902380739747986) (lf 13872528070710125199448)) (node (node (lf 120407194820747) (lf 131956025983066) (lf 120407194820747) (lf 120407194820747)) (lf 68723839311925) (lf 12765570287955625001034) (lf 3227913)) (node (lf 56628003266567) (lf 118211393151111) (lf 1612345298024710182) (lf 3342663))) (node (node (node (lf 774704907479523466) (lf 3187075) (lf 774704907479523466) (lf 774704907479523466)) (lf 35737416622097) (lf 13893189830) (lf 132506990739664)) (node (node (lf 1237015) (lf 138550143057966) (lf 1237015) (lf 1237015)) (lf 31339772796967) (lf 16443416787) (lf 1990891)) (node (node (lf 8117414155484147122316) (lf 136355683172466) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 4362592311) (lf 68725718605909) (lf 3359007)) (node (lf 3288670247) (lf 14027399367) (lf 13282160193960348811304) (lf 3359063)))) (node (node (node (node (lf 1105927) (lf 3539297) (lf 1105927) (lf 1105927)) (lf 96218878664843) (lf 12175328519691929477130) (lf 1630361895557480490)) (node (node (lf 81605370723237347941498886) (lf 105562780467216) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 106114751766673) (lf 132505178595473) (lf 16309182643)) (node (node (lf 118209782210711) (lf 2031736) (lf 118209782210711) (lf 118209782210711)) (lf 35737953558581) (lf 118761685926086) (lf 1056863)) (node (lf 4362346527) (lf 106115490054320) (lf 778271) (lf 3277107))) (node (node (node (lf 4899086345) (lf 3506539) (lf 4899086345) (lf 4899086345)) (lf 7315234829) (lf 5436448781) (lf 68727060930637)) (node (node (lf 3422724115) (lf 117658213859356) (lf 3422724115) (lf 3422724115)) (lf 100617462112403) (lf 63228026183699) (lf 136905641320629)) (node (node (lf 50029725442067) (lf 133054732320846) (lf 50029725442067) (lf 50029725442067)) (lf 106115288719541) (lf 991321) (lf 3195139)) (node (lf 105563922071696) (lf 47834057990151) (lf 63229100089443) (lf 3506497))) (node (node (node (lf 13624369291) (lf 3506547) (lf 13624369291) (lf 13624369291)) (lf 11142112670088899674126) (lf 44535523139599) (lf 1974385)) (node (node (lf 14161436819) (lf 131951999451166) (lf 14161436819) (lf 14161436819)) (lf 12416622771) (lf 1744981) (lf 136905641238745)) (node (node (lf 33537051025429) (lf 128658296356966) (lf 33537051025429) (lf 33537051025429)) (lf 68723570810909) (lf 14832853203) (lf 3522833)) (node (lf 96218610196615) (lf 1035941177416278150) (lf 127558852821190) (lf 3342667))) (node (node (node (lf 918828892453732493) (lf 3416479) (lf 918828892453732493) (lf 918828892453732493)) (lf 62126769446957) (lf 5436465225) (lf 1085497268139327664)) (node (node (lf 5838725143) (lf 117659958689846) (lf 5838725143) (lf 5838725143)) (lf 34638307581975) (lf 14564368533) (lf 2072701)) (node (lf 86441664369572614550798358) (lf 4228309023) (lf 8389369933) (lf 3522847)) (node (lf 7046832169) (lf 14564335817) (lf 132506789404873) (lf 3490135)))) (node (node (node (node (lf 2617368583) (lf 3424615) (lf 2617368583) (lf 2617368583)) (lf 95669055742090) (lf 120410282221707) (lf 130307900137643)) (node (node (lf 82209907429036952849072140) (lf 126453501706256) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 132504104607913) (lf 941365585509941392) (lf 68727597867123)) (node (node (lf 963870386419851410) (lf 119859653066816) (lf 963870386419851410) (lf 963870386419851410)) (lf 4362543159) (lf 1777753) (lf 8658067577)) (node (lf 2214830097) (lf 869298094524989600) (lf 6376054863) (lf 3408183))) (node (node (node (lf 1138699) (lf 3309933) (lf 1138699) (lf 1138699)) (lf 15906218155) (lf 14832738507) (lf 13429788193594314162220)) (node (node (lf 3422773267) (lf 131951865233436) (lf 3422773267) (lf 3422773267)) (lf 133052988022930) (lf 120410953392339) (lf 136905641074869)) (node (node (lf 10404098780955983101962) (lf 126458199326806) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 136901614297257) (lf 119311374647496) (lf 3293443)) (node (lf 1417385) (lf 12027736546106405347334) (lf 15705358563) (lf 3195205))) (node (node (node (lf 15944059559947) (lf 3342709) (lf 15944059559947) (lf 15944059559947)) (lf 96768768688294) (lf 12322848423588720623630) (lf 13577380161132188991568)) (node (node (lf 3557007381) (lf 100067235512366) (lf 3557007381) (lf 3557007381)) (lf 12685090997) (lf 6241853525) (lf 136905574121688)) (node (node (lf 85837127663781805736280076) (lf 138553901154406) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 139101174472885) (lf 14698569883) (lf 3375385)) (node (lf 100617059360903) (lf 5973286983) (lf 1908841) (lf 3457359))) (node (node (node (lf 25839664226311) (lf 3359103) (lf 25839664226311) (lf 25839664226311)) (lf 62125695639569) (lf 62127843434513) (lf 63228563054643)) (node (node (lf 30238650327059) (lf 131953610063926) (lf 30238650327059) (lf 30238650327059)) (lf 11437260579666835849238) (lf 9003002018649834406036) (lf 68726792364093)) (node (lf 88521357615255) (lf 35738356260921) (lf 121510733455517) (lf 3260709)) (node (lf 11342766217) (lf 14564270217) (lf 136905372803273) (lf 3440987)))) (node (node (node (node (lf 4765048839) (lf 3178857) (lf 4765048839) (lf 4765048839)) (lf 1417261) (lf 1053955576194228362) (lf 15772246187)) (node (node (lf 114910844690577) (lf 136349106503696) (lf 114910844690577) (lf 114910844690577)) (lf 8855234388183685070992) (lf 1728595) (lf 68727329415221)) (node (node (lf 10330573015638220111880) (lf 133053792796736) (lf 10330573015638220111880) (lf 10330573015638220111880)) (lf 8120639543) (lf 8120901719) (lf 8658034801)) (node (lf 4362346513) (lf 1745097) (lf 6241787937) (lf 3522871))) (node (node (node (lf 5033287691) (lf 3408241) (lf 5033287691) (lf 5033287691)) (lf 12684992653) (lf 15906513101) (lf 139104396091597)) (node (node (lf 10403094675) (lf 100066161770526) (lf 10403094675) (lf 10403094675)) (lf 4094074931) (lf 133605361377491) (lf 1135043461982617780)) (node (node (lf 120407194837147) (lf 136353804124246) (lf 120407194837147) (lf 120407194837147)) (lf 1116994424628740264) (lf 1794139) (lf 3482023)) (node (lf 1368103) (lf 113812943986823) (lf 57731273252903) (lf 3342661))) (node (node (node (lf 112709673787531) (lf 3424633) (lf 112709673787531) (lf 112709673787531)) (lf 11745444006) (lf 114363102478534) (lf 132507057856721)) (node (node (lf 117110136348821) (lf 128654538260526) (lf 117110136348821) (lf 117110136348821)) (lf 16443154581) (lf 6241820693) (lf 136904768684216)) (node (node (lf 6936696433977169445004) (lf 138554169589866) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100905971869) (lf 6241869909) (lf 3244315)) (node (lf 819750800968704134) (lf 5436416009) (lf 66527500755017) (lf 3260753))) (node (node (node (lf 43433863553039) (lf 3473791) (lf 43433863553039) (lf 43433863553039)) (lf 97318524526737) (lf 5436416017) (lf 1666395090623021106)) (node (node (lf 47830836371463) (lf 1572928) (lf 47830836371463) (lf 47830836371463)) (lf 101717107859607) (lf 12617996333166656897094) (lf 14020102025498287898684)) (node (lf 10671571094) (lf 96718788228421268288176160) (lf 139103053652125) (lf 3162411)) (node (lf 12416524425) (lf 50033081294923) (lf 1117024664621220008) (lf 3244381))))) (node (node (node (node (node (lf 1204359) (lf 3473761) (lf 1204359) (lf 1204359)) (lf 58827026554891) (lf 58829174300683) (lf 1630362445917470794)) (node (node (lf 43433863667727) (lf 95667175669776) (lf 43433863667727) (lf 43433863667727)) (lf 106114751783057) (lf 114912858316945) (lf 134706483585203)) (node (node (lf 118209782145171) (lf 1917034) (lf 118209782145171) (lf 118209782145171)) (lf 101167352037526) (lf 119311441748119) (lf 16980484285)) (node (lf 270367) (lf 106115557105825) (lf 778331) (lf 3522863))) (node (node (node (lf 13356032135) (lf 3391851) (lf 13356032135) (lf 13356032135)) (lf 3288702989) (lf 7315497035) (lf 62129722712109)) (node (node (lf 7674638256168252833928) (lf 1277980) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 63225610002451) (lf 63228026216531) (lf 13724936103172250435636)) (node (node (lf 17044376608787) (lf 126457662455886) (lf 17044376608787) (lf 17044376608787)) (lf 66524816023593) (lf 729173) (lf 1056833)) (node (lf 88521290514576) (lf 43435608825863) (lf 12987084340326780502048) (lf 3408193))) (node (node (node (lf 11476770955) (lf 3359091) (lf 11476770955) (lf 11476770955)) (lf 26941189316623) (lf 8707854109071898132620) (lf 1080994218401956012)) (node (node (lf 14161207443) (lf 119857371365406) (lf 14161207443) (lf 14161207443)) (lf 4094074901) (lf 1089988771796639890) (lf 13872528070710125199416)) (node (node (lf 981870491076804746) (lf 133055537627226) (lf 981870491076804746) (lf 981870491076804746)) (lf 35738221912093) (lf 12765570287955625000986) (lf 3211535)) (node (lf 56628540137479) (lf 127007486173319) (lf 128108608643239) (lf 3424585))) (node (node (node (lf 918820095555379338) (lf 3219847) (lf 918820095555379338) (lf 918820095555379338)) (lf 62126769446959) (lf 1712209) (lf 132506990739632)) (node (node (lf 2080563219) (lf 1490998) (lf 2080563219) (lf 2080563219)) (lf 34638441930791) (lf 14295916693) (lf 1990875)) (node (node (lf 8117414157133615890572) (lf 138554706460786) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 4362592303) (lf 68725718605853) (lf 3440927)) (node (lf 3825541159) (lf 14564270279) (lf 13282196222757367775272) (lf 3408215)))) (node (node (node (node (lf 1006706695) (lf 3342691) (lf 1006706695) (lf 1006706695)) (lf 129204361732267) (lf 120410416455883) (lf 15906726115)) (node (node (lf 1187857) (lf 113259361976336) (lf 1187857) (lf 1187857)) (lf 132504104607917) (lf 132505178579089) (lf 133605898215603)) (node (node (lf 118209782145159) (lf 2064508) (lf 118209782145159) (lf 118209782145159)) (lf 3825655861) (lf 118761685926038) (lf 1056831)) (node (lf 2214830097) (lf 106115490054304) (lf 6376087639) (lf 3309875))) (node (node (node (lf 9740205152083120300038) (lf 3539307) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 11879686315) (lf 7315628109) (lf 68727060930605)) (node (node (lf 1812127763) (lf 119857237147676) (lf 1812127763) (lf 1812127763)) (lf 133602945179827) (lf 12470404365078758055954) (lf 134706483601589)) (node (node (lf 50029725442059) (lf 136353267253326) (lf 50029725442059) (lf 50029725442059)) (lf 136901614297269) (lf 8120901705) (lf 3227907)) (node (lf 434217) (lf 56630151012359) (lf 194620672491619) (lf 3522881))) (node (node (node (lf 13624500363) (lf 3539315) (lf 13624500363) (lf 13624500363)) (lf 11142112670088899641358) (lf 44535523106831) (lf 62129722695761)) (node (node (lf 7748434236364146507923) (lf 133051511095326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685058227) (lf 5973385299) (lf 136905641238713)) (node (node (lf 51129237069845) (lf 131956831289446) (lf 51129237069845) (lf 51129237069845)) (lf 68723570745373) (lf 121510733373595) (lf 3178773)) (node (lf 127005338443943) (lf 1035945575462789254) (lf 127558852821158) (lf 3359055))) (node (node (node (lf 25839664226315) (lf 3441021) (lf 25839664226315) (lf 25839664226315)) (lf 62125695672337) (lf 62127843434569) (lf 1990771)) (node (node (lf 3691175943) (lf 119858981978166) (lf 3691175943) (lf 3691175943)) (lf 11437260579666835947558) (lf 16443482325) (lf 68727329366109)) (node (lf 86441664369572614550798350) (lf 4228243487) (lf 6241755165) (lf 3178789)) (node (lf 7046897705) (lf 15638077641) (lf 132506789404841) (lf 3539287)))) (node (node (node (node (lf 4764852231) (lf 3457383) (lf 4764852231) (lf 4764852231)) (lf 128654538801323) (lf 129207314800843) (lf 15772442827)) (node (node (lf 82209907429036952849055752) (lf 128652524994576) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 132503030800529) (lf 1080978823360118928) (lf 66528306159701)) (node (node (lf 963870385950048390) (lf 126456722931776) (lf 963870385950048390) (lf 963870385950048390)) (lf 66524816023607) (lf 5973401685) (lf 8658067569)) (node (lf 4362346525) (lf 630857) (lf 6376054815) (lf 3424567))) (node (node (node (lf 5033271307) (lf 3342701) (lf 5033271307) (lf 5033271307)) (lf 12685025453) (lf 15906480331) (lf 139104396091627)) (node (node (lf 5570256915) (lf 133051376877596) (lf 5570256915) (lf 5570256915)) (lf 133053122240658) (lf 133605092925651) (lf 1135043461982863540)) (node (node (lf 10404368996933625331722) (lf 128657222615126) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 136902151184565) (lf 136354006221012) (lf 3326211)) (node (lf 1482921) (lf 12027736550504451858438) (lf 16242229475) (lf 3227973))) (node (node (node (lf 24740957921293) (lf 3252619) (lf 24740957921293) (lf 24740957921293)) (lf 96768768688294) (lf 12322848423588720590862) (lf 13577380161132188991536)) (node (node (lf 5704491029) (lf 1425454) (lf 5704491029) (lf 5704491029)) (lf 12416622741) (lf 7852466261) (lf 136905574121656)) (node (node (lf 103914654638235) (lf 131957099724906) (lf 103914654638235) (lf 103914654638235)) (lf 106115557073053) (lf 14698504347) (lf 3424537)) (node (lf 127005875364007) (lf 7047028807) (lf 66528037642343) (lf 3490127))) (node (node (node (lf 43431850270727) (lf 3383707) (lf 43431850270727) (lf 43431850270727)) (lf 62126769446929) (lf 7583965261) (lf 1666395641519816786)) (node (node (lf 47830836371475) (lf 133053121708086) (lf 47830836371475) (lf 47830836371475)) (lf 11437260579116744491030) (lf 1761367) (lf 14020102025498824900700)) (node (lf 87971601793174) (lf 35738222010417) (lf 121510733389981) (lf 3309861)) (node (lf 15637749927) (lf 15638012041) (lf 136905372803241) (lf 3473755)))) (node (node (node (node (lf 11208302727) (lf 3211625) (lf 11208302727) (lf 11208302727)) (lf 3288703019) (lf 1053962173263995018) (lf 1062978719843958954)) (node (node (lf 792721505079361672) (lf 138548129792016) (lf 792721505079361672) (lf 792721505079361672)) (lf 8855301943827363070096) (lf 50033618231379) (lf 68727597867093)) (node (node (lf 10330573028833030750228) (lf 136352327729216) (lf 10330573028833030750228) (lf 10330573028833030750228)) (lf 4362543157) (lf 729175) (lf 1056889)) (node (lf 88521357631633) (lf 1745101) (lf 12987084340327049003088) (lf 3277117))) (node (node (node (lf 2885902347) (lf 3457393) (lf 2885902347) (lf 2885902347)) (lf 15906349229) (lf 14027432077) (lf 139104396091565)) (node (node (lf 12013707411) (lf 1294366) (lf 12013707411) (lf 12013707411)) (lf 7852171315) (lf 120410953375891) (lf 2039929)) (node (node (lf 120407060603027) (lf 138552827412566) (lf 120407060603027) (lf 120407060603027)) (lf 1116998273120764072) (lf 51133398278171) (lf 3514795)) (node (lf 56628003282983) (lf 127008023060679) (lf 1612345848116297798) (lf 3162439))) (node (node (node (lf 95118293049483) (lf 3449251) (lf 95118293049483) (lf 95118293049483)) (lf 1450033) (lf 114363102478534) (lf 132507057856689)) (node (node (lf 98966516703378) (lf 131953073193006) (lf 98966516703378) (lf 98966516703378)) (lf 9002857885867424759956) (lf 7852433429) (lf 2072819)) (node (node (lf 8117288054694580748428) (lf 133057014022256) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139100905906333) (lf 6241869901) (lf 3326235)) (node (lf 1035923583082487942) (lf 7047159881) (lf 66527500754985) (lf 3162451))) (node (node (node (lf 25840603750411) (lf 3506559) (lf 25840603750411) (lf 25840603750411)) (lf 132503030849709) (lf 62127843385361) (lf 16443662563)) (node (node (lf 47832447049751) (lf 1687630) (lf 47832447049751) (lf 47832447049751)) (lf 100617327796375) (lf 12617996333166656897046) (lf 16980549869)) (node (lf 1318945) (lf 96718788228421268019740704) (lf 1135028616763703500) (lf 3309867)) (node (lf 15637881001) (lf 58829174317131) (lf 1925227) (lf 3318163))))) (node (node (node (node (node (lf 1204363) (lf 3490145) (lf 1204363) (lf 1204363)) (lf 1342097980676988938) (lf 58829979607051) (lf 1630362445917470762)) (node (node (lf 81604190059559036492267526) (lf 100065222246416) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 132504104607919) (lf 132505178595529) (lf 16309313747)) (node (node (lf 100615985488007) (lf 1966192) (lf 100615985488007) (lf 100615985488007)) (lf 100617260679318) (lf 119311441649815) (lf 139104664527037)) (node (lf 35736342749201) (lf 106115288670369) (lf 778327) (lf 3211569))) (node (node (node (lf 1140924423) (lf 3441003) (lf 1140924423) (lf 1140924423)) (lf 7315267629) (lf 6241787981) (lf 68726792478797)) (node (node (lf 1204243) (lf 105563585773596) (lf 1204243) (lf 1204243)) (lf 1378131176279400466) (lf 50033618214931) (lf 139104933028083)) (node (node (lf 17044376608779) (lf 128656685744206) (lf 17044376608779) (lf 17044376608779)) (lf 8120705081) (lf 8120901705) (lf 3162371)) (node (lf 105563922088092) (lf 56630687899719) (lf 12987084339227268874272) (lf 3440961))) (node (node (node (lf 13624254603) (lf 3391859) (lf 13624254603) (lf 13624254603)) (lf 11142112670088899674150) (lf 1695823) (lf 1135037413930401964)) (node (node (lf 12013756563) (lf 126454441230366) (lf 12013756563) (lf 12013756563)) (lf 7852236853) (lf 1089990970819895442) (lf 13872528070710125068344)) (node (node (lf 981871590588432522) (lf 136354072559706) (lf 981871590588432522) (lf 981871590588432522)) (lf 68723839311917) (lf 12765570287955624935450) (lf 3244303)) (node (lf 10847144912192706764806) (lf 127008023044231) (lf 128108608413863) (lf 3162443))) (node (node (node (lf 918828891648401546) (lf 3375485) (lf 918828891648401546) (lf 918828891648401546)) (lf 62125695688721) (lf 5436465229) (lf 132506990543024)) (node (node (lf 2080563207) (lf 105565330604086) (lf 2080563207) (lf 2080563207)) (lf 34638441930775) (lf 14832836821) (lf 1925339)) (node (node (lf 1302559) (lf 138555109113976) (lf 1302559) (lf 1302559)) (lf 4362592287) (lf 8389369941) (lf 3473695)) (node (lf 3825606697) (lf 15638012103) (lf 13282196226605859799080) (lf 3424599)))) (node (node (node (node (lf 2617319431) (lf 3359079) (lf 2617319431) (lf 2617319431)) (lf 129204227498123) (lf 129206509478091) (lf 15906726091)) (node (node (lf 44532435656719) (lf 117657408552976) (lf 44532435656719) (lf 44532435656719)) (lf 132503030833297) (lf 132505178546321) (lf 1099011914909499570)) (node (node (lf 819742003734659206) (lf 113262583201856) (lf 819742003734659206) (lf 819742003734659206)) (lf 66524279136309) (lf 118761685827734) (lf 778303)) (node (lf 4362346525) (lf 106115489988768) (lf 6376087631) (lf 3326259))) (node (node (node (lf 92368641532038) (lf 3178861) (lf 92368641532038) (lf 92368641532038)) (lf 12684992683) (lf 7315496973) (lf 13429734148749316948012)) (node (node (lf 3422740499) (lf 126454307012636) (lf 3422740499) (lf 3422740499)) (lf 133602945163411) (lf 12470512451469814947858) (lf 139104933028053)) (node (node (lf 50029859659795) (lf 138552290541646) (lf 50029859659795) (lf 50029859659795)) (lf 106115288719529) (lf 136903762043093) (lf 3260675)) (node (lf 434221) (lf 56630687883271) (lf 194621209362531) (lf 3547567))) (node (node (node (lf 909820593553113227) (lf 3277173) (lf 909820593553113227) (lf 909820593553113227)) (lf 11142112669538808283150) (lf 43435743043599) (lf 62129722695729)) (node (node (lf 1220629) (lf 136350046027806) (lf 1220629) (lf 1220629)) (lf 12148170901) (lf 6241820755) (lf 136905641107641)) (node (node (lf 33537050976269) (lf 133056342933606) (lf 33537050976269) (lf 33537050976269)) (lf 11658900734476825231388) (lf 14698569931) (lf 3227925)) (node (lf 100616656707719) (lf 1646665) (lf 127558852591782) (lf 3408207))) (node (node (node (lf 43431850270731) (lf 3506557) (lf 43431850270731) (lf 43431850270731)) (lf 35737416572945) (lf 7583965263) (lf 64329148555347)) (node (node (lf 5838659591) (lf 126456051843126) (lf 5838659591) (lf 5838659591)) (lf 11437260579666835947542) (lf 14832803989) (lf 68727329366077)) (node (lf 86441664369572614550765582) (lf 11732417495893667069982) (lf 8389369885) (lf 3195173)) (node (lf 11879653543) (lf 14027399305) (lf 136904835915977) (lf 3359067)))) (node (node (node (node (lf 2617434119) (lf 3506535) (lf 2617434119) (lf 2617434119)) (lf 128654404575370) (lf 120410416439435) (lf 15772442795)) (node (node (lf 114909770817677) (lf 131951059927056) (lf 114909770817677) (lf 114909770817677)) (lf 132504104607889) (lf 1080978823360086160) (lf 66528306159669)) (node (node (lf 963870386419851398) (lf 128655746220096) (lf 963870386419851398) (lf 963870386419851398)) (lf 3825655849) (lf 5973401685) (lf 1056893)) (node (lf 270353) (lf 178126521466952) (lf 6375989279) (lf 3473719))) (node (node (node (lf 1812062219) (lf 3285391) (lf 1812062219) (lf 1812062219)) (lf 11879686285) (lf 13758980237) (lf 132507057873101)) (node (node (lf 5570453523) (lf 136349911810076) (lf 5570453523) (lf 5570453523)) (lf 1482805) (lf 118211795902611) (lf 1117027414004367540)) (node (node (lf 87421711769747) (lf 131955757547606) (lf 87421711769747) (lf 87421711769747)) (lf 136902151184553) (lf 136354006221000) (lf 3350935)) (node (lf 1482925) (lf 118211393167559) (lf 16242262243) (lf 3260741))) (node (node (node (lf 86321394720907) (lf 3375481) (lf 86321394720907) (lf 86321394720907)) (lf 11812593834) (lf 12322848423038629232654) (lf 13577380161132188794928)) (node (node (lf 10182981059645553156114) (lf 105564793733166) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 16443187381) (lf 5973385237) (lf 136905573990584)) (node (node (lf 103914386186381) (lf 133056611369066) (lf 103914386186381) (lf 103914386186381)) (lf 139101174472877) (lf 990912328639266970) (lf 3490073)) (node (lf 127005338427527) (lf 5973352521) (lf 62129454243913) (lf 3539279))) (node (node (node (lf 25840603766799) (lf 3408255) (lf 25840603766799) (lf 25840603766799)) (lf 91880723694654925561987088) (lf 5436448785) (lf 1666395641519816754)) (node (node (lf 47832446984211) (lf 136351656640566) (lf 47832446984211) (lf 47832446984211)) (lf 101717107957927) (lf 48934106488855) (lf 14020102025498824900668)) (node (lf 10738720922) (lf 35738221944865) (lf 139103053766813) (lf 3326245)) (node (lf 12416589993) (lf 8560262142083443769480) (lf 1080992019110232232) (lf 3490139)))) (node (node (node (node (lf 13355786375) (lf 3309929) (lf 13355786375) (lf 13355786375)) (lf 4094009387) (lf 1679437) (lf 1941613)) (node (node (lf 936845489248239752) (lf 86871887822876) (lf 936845489248239752) (lf 936845489248239752)) (lf 1466419) (lf 63227757764691) (lf 68727597867061)) (node (node (lf 10330573028833030750216) (lf 138551351017536) (lf 10330573028833030750216) (lf 10330573028833030750216)) (lf 66524816023605) (lf 5973401673) (lf 8658034753)) (node (lf 106113677910173) (lf 14228750536) (lf 12986931216839938277408) (lf 3309887))) (node (node (node (lf 5033385995) (lf 3482023) (lf 5033385995) (lf 5033385995)) (lf 15906218125) (lf 15906611405) (lf 132507057627309)) (node (node (lf 14161191059) (lf 105563719991326) (lf 14161191059) (lf 14161191059)) (lf 4094107701) (lf 133605092909203) (lf 66528305946681)) (node (node (lf 120407060603019) (lf 126458467762266) (lf 120407060603019) (lf 120407060603019)) (lf 1548349) (lf 51133398212635) (lf 3547567)) (node (lf 56628540153895) (lf 118210990497927) (lf 1612345848116297766) (lf 3211591))) (node (node (node (lf 112711552868493) (lf 3473785) (lf 112711552868493) (lf 112711552868493)) (lf 35737416622125) (lf 13960339658) (lf 132507057660081)) (node (node (lf 116558702747794) (lf 133052584837166) (lf 116558702747794) (lf 116558702747794)) (lf 1499191) (lf 14564368595) (lf 2072811)) (node (node (lf 8117414157133615939732) (lf 136355548954736) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1135012671898681516) (lf 8389369947) (lf 3490077)) (node (lf 1035927981128999046) (lf 7047028745) (lf 66528037642313) (lf 3277139))) (node (node (node (lf 43432789794827) (lf 3539327) (lf 43432789794827) (lf 43432789794827)) (lf 106114751783081) (lf 7583965201) (lf 16443662547)) (node (node (lf 47832446984199) (lf 1753174) (lf 47832446984199) (lf 47832446984199)) (lf 101167352135846) (lf 12617996333166656798742) (lf 16980549853)) (node (lf 2214846493) (lf 96718788228420168508112928) (lf 995415378645057692) (lf 3440943)) (node (lf 15637749897) (lf 58829979623499) (lf 59930565173323) (lf 3375457))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25a6133827511ad 0x25a444282651115 0x25ae2c48450910b 0xfac1cf496d88de) (w 0x25c6232845e92df 0x25ce23183e308bd 0x203a4bac0770495 0x21d43b1497790ea)) (q (w 0x25e642e877e8ec7 0x257a4bdc8750f45 0x121422f497d8a56 0x1eb639f87ac92ff) (w 0x216a4c0c52b12a1 0x1b143d3898390ba 0x9d41be47a786fa 0x261e1f58538930b))) (q (q (w 0x234e1b2836311a5 0x216c4c4c85d1005 0x1b1c4c6c5a51317 0x62c2c585a4931f) (w 0x264e2ea86c29323 0x5bc4cac7630ffd 0x1d044398710932f 0x266e43a88569333)) (q (w 0x21ca4cec8750ffd 0x1c443ff899f90ea 0x215a4d1c5a51343 0x11fc44949a592ee) (w 0x1cec40a49a7929a 0x215a4d5c5c31353 0x26b6388899f933e 0x266c3c849af9326)))) (q (q (q (w 0x26c60fa85fa9337 0x11844d9c43112dd 0x26de43a8838936b 0x12241cf49b990e6) (w 0x1cf443049bb890a 0x1dae39f876a937b 0x18c43da88551061 0x7041234631872e)) (q (w 0x2706132837c937f 0x270e4a185611165 0x1cf44e2c87d0e21 0x20fc3b349c78ed2) (w 0xe8423049c98f02 0x273607183009397 0x273e23f81970b49 0x24c24e8c36311c9))) (q (q (w 0x118a4e9c5850b0e 0xd9446a49b5936a 0x242c28d89a293ab 0x14ac2d249d791fe) (w 0x1b0432c49d982fa 0x20e41be85a513b7 0x24fa4eec7a30ffe 0x1e224efc9310782)) (q (w 0x42c0bd478990c6 0x278e18a82ec93c3 0x27961f385c70bf1 0x279e241841108b5) (w 0x199235dc2d70d75 0xc24f4c6690876 0xfac287401d803a 0xef40ee49eb87c6))))) (q (q (q (q (w 0x26dc40749ed804a 0x17542e08653101f 0xe7a4f7c7130c42 0x27c61f183cb0906) (w 0xdac0c280e902dd 0x27d631a866293e7 0x1d3a4fbc5e90cc9 0x137c4d9474f90aa)) (q (w 0x27e60ea85cc9367 0x27ee486835911f5 0x27f6434886b1001 0x201a4ffc74110cd) (w 0x280e3d58a019012 0xe423e9c83f0fa5 0x20243ea4a058526 0x281e39c87948fab))) (q (q (w 0x1e92504c9950b45 0x223d2c86910d6 0x1fba505c13d027e 0x28363ff87ef90ea) (w 0x2402507c72511f5 0x1fbc4334a0b9416 0x284e09c80089423 0x8d41b04a15826e)) (q (w 0x1eea50bc38d0722 0x28663bb83970e6e 0x1c4250dc3c108b5 0x1cec3c0487990f2) (w 0x287e18482f2943b 0x1b1a510c8750f21 0x28843d149bd937a 0x1f9a512c2f31447)))) (q (q (q (w 0x13fc3b28a2790ba 0x1f8e43a87e29453 0x281c3b24a2b90ae 0x196439f8842945b) (w 0x1e0441f887a945f 0x28c612687818e22 0x1faa39fc73f0f09 0x289c3e849bd937a)) (q (w 0x28ce10582568fa3 0xd5c51ac279071d 0x28e60ea8306946f 0x28ee475851b11ed) (w 0x21a251ec7e30ffd 0x1cf43b44a3f90d6 0x1da60fa81b88e7b 0x1e2a520c2790371))) (q (q (w 0x1cc63b982a90e62 0x1dda521c7b1072d 0x1eec39bc1b10e6e 0x1b5a160c3970582) (w 0x9fc52047778d4e 0x1b6c35587689483 0x142423147698dae 0x291e501837a948b)) (q (w 0x235a524c58711fd 0xa1c1c548d786d2 0x29360a081749497 0x1f32527c1410011) (w 0x294e3ff8a5190ea 0x21ac3f84a5588aa 0x15143f2c7e50fe3 0x29661db846094af)))))) (q (q (q (q (q (w 0x1e5252dc6a70da5 0xa341c7497992f2 0xbfa52fc35714bb 0xdb445e4a61859a) (w 0x2902532c8d514c7 0x96a530c1d514c2 0xf340268a6783aa 0x21ca534c46108be)) (q (w 0x25ee388837b12f6 0x17542e04a6b8692 0x23342d588c894db 0x9344e4816e94df) (w 0xd740b14a7186da 0x12dc2864a738af6 0x19941f685f894eb 0x1a041594a778cce))) (q (q (w 0x9fc12c4a7985a2 0x202443e4a7b8392 0x29f64e3816e90fb 0x29fe390871d12bd) (w 0x2a061f583f10cd1 0x118c1f584310931 0x1cec41e4a8388c2 0x121c2f583f6950b)) (q (w 0x2a1e21d864887ef 0x2a261cd839d0931 0x1182411c8751045 0x6dc19d4a8b878a) (w 0x98c1be4a8d8366 0x212642e8848951f 0x118423184310839 0x21d643a88449523)))) (q (q (q (w 0x191a549c61f0cc9 0x19a43328a958876 0xa6254cc1fd152f 0x70449f429983ee) (w 0x21d441c4a9b91da 0x211c4358792953b 0x21164ff8844953f 0xd824ffc98b0b4d)) (q (w 0x215c3644aa185a6 0x1be439c886c9547 0x40c004485b90b6 0x1182553c109154b) (w 0x28fc42c4aa988ca 0x2ab643187269557 0x2abe0d880010eda 0x1b1a558c203040a))) (q (q (w 0x14ac3634ab38d2a 0x2ade34988ce956b 0x215a423c86b108d 0xbd255cc67710ea) (w 0x2a7e3878677153e 0x255bcab711a1 0xf32393c7290e4e 0x14ac2d3472987c6)) (q (w 0x20ee51f883a9577 0x19e255ec02308c1 0x266c3644abf8d26 0x1ca422f499b85e6) (w 0x8b410b472988c6 0x2b0e1b0838a9583 0x6cc0da8ac58526 0x2b2618988e4958f))))) (q (q (q (q (w 0x1be2565c487073d 0xc6c55a4acd8d26 0x27fe29589ff156b 0x170a567c0e302f5) (w 0x1cec3cb4ad18382 0x2b5620a846295a7 0x274c20a85871241 0xc541be4ad78b12)) (q (w 0x169c4c586c895b3 0x2b762ea8aa295b7 0x2b7e23f82670cb1 0x17543644ae18e16) (w 0x1f364db87cc95c7 0x20f641e873b0f51 0x1ada4dbc04902ed 0x20fc4144ae589d2))) (q (q (w 0x8bc11a825695cf 0x2bae0f7825695d3 0x2092569cad31029 0xcbc1c5482590d6) (w 0x2bbe243846095db 0x198a578c65f0c89 0x162447e4af38bd6 0x2bde30f860495eb)) (q (w 0x19a257cc5851201 0x16144a04afb84ba 0x1f7643187dc95fb 0x175456d4aff8f62) (w 0x218c3e34adb88fe 0x2c06349892e8f8f 0x2c0e33485d30d91 0x2616387870b1309)))) (q (q (q (w 0x237646e8263112d 0x2372582c24304ca 0x1c2c57148dd910a 0x2c1e31086fa95c7) (w 0x5ea584c31b1239 0xf941e54b0b8042 0x6aa586c5110a1a 0x154c0bd4b0f8276)) (q (w 0x2c4e31086569623 0xc02409c85d1025 0x118a58ac1dd03e2 0x942884b178782) (w 0x139c1cf4b198042 0x2c761db845a9637 0xa7258fc14102f5 0x26cc2874b21836e))) (q (q (w 0x16fc30086549367 0x7e42fc4601848e 0x1442591c6630cce 0x25e41234b258786) (w 0x6cc19e497985e6 0x2ca6270839e964f 0x1b4c36d82d70d71 0x143406481749657)) (q (w 0x2cbe29086c6965b 0x29142ab4b318d26 0x170456982f29667 0x174c34886d295a7) (w 0x1dfc40a8600966b 0x1d0439c873b1072 0xbcc3c887950f2e 0x1c3c385831b0baa))))))) (q (q (q (q (q (q (w 0x7f42fb46018382 0x170239cc6d30dae 0x1cee3858659101e 0x18223a0c21104b5) (w 0x28bc3c2479195ce 0x1e560f881dc8f0b 0x31c407cb15060d 0xe3a40ac10102ea)) (q (w 0x1ec2517c39105a6 0x1ec61cb8001155a 0x354068802b004e 0x3560c6811d023e) (w 0xe3c1c681f70675 0x286650c81b0955b 0x250c4a08601128d 0xf22300c8d9127e))) (q (q (w 0x291c2d04b1587ca 0x16041ce8582948f 0x160e23f85a48b03 0x143259bc8091081) (w 0x7f436b4b398976 0x288c1be4b3b8da6 0x1cc40d84a2385de 0x10e4220809e8e63)) (q (w 0x5ac4ca85a0967b 0x1654075816a967f 0x2d0e2e485b49683 0x1b1a5a2c2ab0601) (w 0x1a4c4cfc711133e 0x2d264d085a0968f 0x150c5a5c7f110ed 0x1c5c2af8b4d8e22)))) (q (q (q (w 0xca408f4b4f8b0a 0x100c3d84b518052 0xf8c2e74b5387f6 0x28b40b74b5587da) (w 0xd241bc4b5785de 0x10fc3234b598e32 0x142428384f296b7 0x2d7e34886c296bb)) (q (w 0x16725b0c2930cc9 0x2d8e237845314a6 0xc25b2c6210c09 0x7ec00fc01f07d2) (w 0xfa62f4866883f7 0x2d9e27f8a3d0b49 0x2da6253849d0f61 0x9745b5c5d30cd1))) (q (q (w 0x2db6193837d0d92 0x2dbe20081290a8d 0x19a4331823916b5 0x20a441f87f496e3) (w 0x20a6200860b0a86 0x734004820b0371 0x18fc1cf4b7383ae 0x131a5baca810cca)) (q (w 0x16925bbc6e70dc6 0x26343644b79932a 0x2dee2ea898d8a56 0x151a5bec3c10a21) (w 0x2bac12d4b7f8abe 0x2e06025845e95d7 0x2e0e2a28a0d0b41 0x102439a87a10f95))))) (q (q (q (q (w 0x2cdc4034b858002 0x175c23c8652966f 0x2e2609d8176970f 0x2e2e2d28a5308a1) (w 0x16825c6ca2d05dd 0x5aa3f3c7e71312 0x11bc329498996f2 0x3f4514816a96f3)) (q (w 0x17b42e64a2986d6 0x11ac2d24b8f83a2 0x2e4e4e3816a9723 0x2d225cac52b0b41) (w 0x7bc0ee4b978ab2 0x2e6e1ac838c9733 0x21f6388887d0fd5 0x21dc3884b9d89fe))) (q (q (w 0x2e862b78b48973f 0x21da5d1c55f1691 0x21a6388886910d6 0x1eec1cb486b8dea) (w 0x1e963d286fa8f77 0x1b2243bc65b0da5 0x26742ce4ba58636 0x20243f5487390e6)) (q (w 0x3f41b58b9c8fd7 0x2e7608a817a933b 0x2e9e40587ad16b1 0x21fc3cdc7af0f35) (w 0xc6c5d4c71105de 0x8c2864bab81e2 0x2cdc2ce4bad8a16 0x21ec3884baf8ca6)))) (q (q (q (w 0x202443786fa90f7 0xa4c1c54807900e 0x2eb41e5850a9763 0x2ed64ca816c9767) (w 0x2ede01280230609 0x195a5dcc3330db5 0x840ee4bbb88de 0x168a5dec2ff0602)) (q (w 0x3f40b54bbf941a 0x26e64dc87109783 0x1a8c3dc87fd10a1 0x17542de4bc3872e) (w 0x2f1e0fb8304978b 0x2f264018a2709f9 0x1b6a5e5c32f05fd 0x2f362f885cd03e2))) (q (q (w 0x17c45e7c1d10b99 0x1ed63da839697a3 0x2f4e329883b0de9 0x172c2e680250791) (w 0x2f5e1e285d097ab 0x26c62e589b10ba1 0x168a5ecc5e90da5 0x7d42fb4bdb8ffe)) (q (w 0x2f7e34886f497bb 0x2f8627f8a3d0b39 0x14325f1c5390a15 0x1ee41cb4be58a72) (w 0x2f9e4c586c28f73 0x168a439c8730e21 0x1e45f4c45314a6 0x2bfe57f839697d7)))))) (q (q (q (q (q (w 0x1fda52aca550b49 0x3f417747f79012 0x2e9e5d385a097db 0x15125f7c9a10b45) (w 0x21ca5a5c7111696 0xea42284bf188ca 0x25b61d4896c97e7 0x198a5fac3c10a15)) (q (w 0x6ec2df4bf78bd2 0x2fee03c8a7c97f3 0xdf25fec3a108a9 0xcc436b4bff8626) (w 0x760f9801c9803 0x264a0f9c37111b9 0x1c944c848dd8e36 0x264e2c589f29323))) (q (q (w 0xfda030c06114e5 0x1c7455a43f78772 0x29ce2c28b7e93e7 0x278a4e7c721139d) (w 0x1c842c149e386c6 0x2ad61b58bc08b07 0x2d8a530c38114c1 0x274c4ec4b638e42)) (q (w 0x276638e89fe93a7 0x2d9a4ffc36b16ad 0x1c945234b578b0e 0x2d9e2c48b8a948f) (w 0x2f825bfc5851745 0x162c4c44b8b8b0e 0x2e8e3908bae9313 0x29aa5c1c5851705)))) (q (q (q (w 0x1c745bd4a6b8e32 0x277638f89dc96f7 0x256dc72115b5 0x1cd400047338e66) (w 0x1cae39580008e6b 0x2396c72d0001 0x1db40d840018e5e 0x1db63b781b08e5f)) (q (w 0x6c23b7c7710361 0x1dd40d847718ee6 0xdbe3cf836e8363 0xe5a3b9c7b3072d) (w 0x1f141f043978f6e 0x1c4643f871087c3 0xf823aac85d0ea9 0x20fc3a443e190ba))) (q (q (w 0x1d5e40487568e93 0x1d2a3afc8090ebd 0x1ebc3ac474b8f5e 0x1d863d787608eb3) (w 0x1dea3bac8630f79 0x21943e4477b90c6 0x1cae432872a8f3f 0x1dca3b6c8650ed9)) (q (w 0x21543a1477390ca 0x1cb642a872c8e87 0x1ed23b7c8550edd 0x20dc3e047af90aa) (w 0x1ed641b87da8f67 0x1dc2000c8370001 0x20dc1cb4771906e 0x1cce3fe8732872f))))) (q (q (q (q (w 0x1d723dbc7fd0f71 0x1e843c7475d8f42 0x1cd63d087348f1f 0x2bc23d0c1f513c9) (w 0x165455a47b98876 0x1f062c48b628f7b 0x29a23e2c71d13a5 0x1c5c5bf47c98006)) (q (w 0x1ff62ca899c8fb7 0x116a404ca4913ad 0x5a422b48378742 0x289c3e985490a02) (w 0x2e7c43c887b0fe2 0x21562008bf2907f 0x19a23e7c7f10f9d 0x191c11c81b30bf2))) (q (q (w 0x2d32431cb2310bb 0xf5c50c48658802 0x176c2ee8a1890ff 0x14062880e933b) (w 0x275e4cc87a293a7 0xc024f2c9b90cad 0x1ccc3c64a698a0a 0x1b1c51584fc956b)) (q (w 0x2bc63f285489457 0x191a5a6c12302ed 0x2d8e33186690472 0x2dfe07d80f50e69) (w 0x2f625d7c3470e6d 0x4e40bb4bc18d52 0x2fce080800897c3 0xd541c74c03820e)))) (q (q (q (w 0x26e64dc8652980b 0xdea603c9d706f9 0x31426147a58f4a 0x302e00281449813) (w 0xc025a0c1291681 0x2dc2606c2af0202 0x9743d24c0f8bd2 0x17a433186690c3e)) (q (w 0x279631089e48f4b 0x1442608c1ef05fd 0xcfc1c74c13878e 0x115260bc25d182b) (w 0x2d4a60cc075075a 0x1f3c2a14c1b8956 0x204651f88108f9f 0x1be2508ca110a89))) (q (q (w 0x3c45154c1d90d2 0x150c3fb88169457 0x307e20083a90b7a 0x308619a83370371) (w 0x1bd2611c9d706f1 0x28fc2a186750bfe 0x30963e984568bff 0xc613c3cd08c1)) (q (w 0x30ae22f841d1853 0x13f2616c0e30a1d 0xc6c5154c2f81e2 0x216e42d86c69457) (w 0x30c634985650692 0x20ca619c6910ce9 0x20ce114862f0f6e 0x1db63b6881d0bc5)))))))) (q (q (q (q (q (q (q (w 0x13ec3028ae70fd1 0x129420083a90b56 0x30de4e584fe986b 0x6e261cc10702f1) (w 0xa341498c3b86a2 0x18b43158a18987b 0xe3411a829a987f 0x18843294c418722)) (q (w 0x1cd43e183b29887 0x311e2f48bd4988b 0x1b5a624c49b0a19 0x1962625c3090d22) (w 0x1b6a41ec37d107a 0x15942a24c4d8662 0x32c4e94c4f8252 0x58405d80e093a7))) (q (q (w 0xe8428840bb82ca 0x1814110863298a3 0x315657f84ae98a7 0x178a439c46f10e5) (w 0x15ec1cf4c5783da 0x1cdc41a4c598af2 0x31760cc837898b7 0x142a62fc6210de9)) (q (w 0x150c630c3a10936 0x142c06284c698c7 0x20c43174c658a1e 0x319e2f585ca8c5f) (w 0xa5c1c74c69877a 0x31b61de85ca98d7 0x31be1f383e30cc5 0x31c633383ed0cc9)))) (q (q (q (w 0x1a8a639c2970cd1 0x1a8e36186c90586 0x31d6213842308a1 0x1cd263bc4651645) (w 0x1154228803b0022 0x13fc05884b098f3 0x10d420d44b189f6 0x12c657f84b098f7)) (q (w 0x2bfe3618c570d8d 0x15c262bc1a3071d 0x12b22b8c7af0ff6 0x1fee33b8675016e) (w 0x31f60d182970721 0x1154228803b0815 0x304e0868c128817 0x143a63fc3e50a71))) (q (q (w 0x108c3024c818742 0xe5457f4423885a 0x320e39b8820872b 0x1be4642c9fd0b41) (w 0x317e3498c5e990f 0x32262e883e70b99 0x31ca5e4cbc90b41 0xf1c2874c8b8ba6)) (q (w 0x323e3d1837c991b 0x13ea648c0c70601 0x18ac3294c938752 0xe6c1f18c64992b) (w 0xe6c1de8c64992f 0xe642f58b629933 0x15d42b9839e9937 0x15d634886d48ae7))))) (q (q (q (q (w 0x28fc1bc86f90612 0x168c40588010f5a 0x32323d2c7a508ca 0x4242874c9d8212) (w 0x1e962f487a4993f 0x76a650c3310715 0x328e2e685cb004a 0xc1c18282cb0565)) (q (w 0x329e08381d9194b 0x32a625480f50a01 0xe7a655c5f3073d 0x172a656c5310a5e) (w 0x17bc6364caf8bde 0x172c1f28bd498db 0x32ce2768b2a9963 0x25ba65ac5e917b2))) (q (q (w 0x2caa4b7c4e70872 0x1b5265bc39b0be6 0x2caa65cc6b1065a 0x1f2a65dc39b07da) (w 0x102c03f80830e6a 0x1f2e1d48ca908aa 0x32f6397877b040d 0x32fe43c88490ce9)) (q (w 0x1702660c5d30b95 0x2cd43294cc38ba6 0x28fc4028a850dea 0xcb436b4b359002) (w 0x331e16c86b8998b 0x1b6a664c5f11771 0x18d42fa866503ee 0x17dc0da86b89997)))) (q (q (q (w 0x333e1ae81b8999b 0x128460d435b86b6 0x14442e383049837 0x1684506854699a3) (w 0x324e2528c9299a7 0x1aac662487d90fa 0x11bc3108ba2998b 0x326e1f58c9a99ab)) (q (w 0x14ca66bc6a90a66 0x310a66cc399073a 0x26a42de4c4388de 0x33762d88c6c99b7) (w 0x20da66fc003021d 0x6740bb483787f2 0x13ec41b854299c3 0x17da41bc7e30fde))) (q (q (w 0x18dc1cf4ce383f2 0x339e1e085ca99cb 0x1182674c6b30dad 0x1abc39c4ceb8786) (w 0x138c1cf4ced8736 0x290c3e3840899df 0x17d42f481dc8813 0x19ec15e86a48f8f)) (q (w 0x14746174cf18cea 0x11fc0c985a2985f 0x33d659b865699e7 0x13f427d80190765) (w 0xe6c1db8c6499ef 0x33ee0828b7c99f3 0x1efa4c5c98b0b41 0x9c439b4cfd8ee6)))))) (q (q (q (q (q (w 0x6fc2df4cff84d6 0x3f40b74d018bba 0x20de25288369a07 0x1952682c3f908bd) (w 0x1b541c585d304ba 0x34260d1838c9a0f 0x1a82685c3310719 0x2c6a686c7b710a2)) (q (w 0x13546864d0f8866 0xf9c22d4d11858e 0x345620c845e9a27 0x12fc68bc1050a19) (w 0x1bec68886f49a33 0x346e207897e9a23 0x286c68ec4350cc5 0x2b2a68fc4830bd2))) (q (q (w 0x17cc5b14acb8906 0x2c72690c39f090e 0x12fc2864b1d890e 0x34960fb86689a47) (w 0x5da693c3c108c1 0x34ae2318d298096 0x2d8a42ec43510b9 0x21745914d1d9a3a)) (q (w 0x34b60cf838e90bb 0x34be23083e716c5 0x34c624383990dc6 0xa9a4d6c9ad0d91) (w 0x1edc4284d338f16 0x34de28d85a49a6b 0x10342de85d316c5 0x34e6230845f0742)))) (q (q (q (w 0x173a69dc1d917ad 0x131a69ec1d9078a 0x14bc2634d3f89be 0x3240608b7c9a83) (w 0x172c1f889b09a87 0x2f9e5f385a49a8b 0x32ba6a3c7eb1095 0x11944d14caf8772)) (q (w 0x352e21d839e9a93 0x1694364865106f9 0x266450089830f46 0x19626a6c9c510f2) (w 0x11fc2c18d4f966e 0x354e25284fc9aa3 0x19626aac4a509f5 0x4040ba4d578baa))) (q (q (w 0x1a4c2528a2a9ab3 0x2b764cc8adc9ab7 0x1f962a187e50a01 0x11826aec29f05fd) (w 0x1e3c3dd4d5f87ca 0x1b5a6b0c2bd054e 0x1ac43844d638d62 0x27fe07489fe9acb)) (q (w 0x1f3e20087cf10a9 0x359e1cf843f0cc5 0x1b6a6b4c5e90b95 0x1b2c3314d6b866e) (w 0x35be30e86e89adb 0x16826b8c25d0715 0x35d62b78d73900e 0x1b546bbc4e90d71))))) (q (q (q (q (w 0x11fc67a85829af3 0x35ee14581b899eb 0x321a6bec2d90da9 0x64c6434d7f8ade) (w 0x353c2d24c878ade 0x360e0cb8cf49b03 0x19dc25182e1054d 0x20343c485ad0cea)) (q (w 0x16b661f87370e5e 0x361634f869d187d 0x16b26c3c43700cd 0xd341a585e10bbe) (w 0x1bd436386c311ba 0x1c3434986f918be 0x200451f87ff10ea 0x14e22d6c8031306))) (q (q (w 0xca43644d8989be 0x19626c5c70d0bc2 0x363638684790bbe 0x846c7c0c50011) (w 0x364e1e1850e9b23 0x3656397877b0411 0x89421584d70581 0x8960a9815103ce)) (q (w 0x291a160c56f174d 0x23da215c3490ade 0x2ff428744d7864e 0x2ff61428258974f) (w 0x365e23184850839 0x143c6ccc4df1369 0x2d226cdcb250786 0x122c22f4d9d8a56)))) (q (q (q (w 0xc7c1a183789b3f 0x4bc09887329b43 0x97c13081b09b47 0x369e2b08b829b4b) (w 0x95a6d4c5a90b95 0x198412c4dab8512 0x36be13e82569b5b 0x36c657581df04b5)) (q (w 0x295e6aa84a514ad 0x96a6d9c03b1709 0x2b0412d4db5804a 0xa2412c4db784b2) (w 0x36ee30886669b73 0x2a8a604c4df1811 0x28342a14aa38fc6 0x2bc46494dbd8b42))) (q (q (w 0x294c2294af1894a 0x14d41cd85369b7f 0x14de69a86a28a6b 0x65c2d283e11005) (w 0xa2c60243e18056 0x30161a8838c8d47 0x34d61b387251389 0x17026e0c3551875)) (q (w 0x26962ea86c9134a 0x7d40ef4dc3864e 0x371e0d083909b8b 0x4526e4c2350ccd) (w 0x1f6c47c4dcb800e 0x4a42c8816c9b9b 0x37461dc839e9b9f 0x227a6e9c4e30d6d))))))) (q (q (q (q (q (q (w 0x105c2314dd58326 0x32ce65986d29baf 0x33365958ccd0e71 0x37662858d910a1d) (w 0x22f26edc6e70b6d 0x9f453b4ddd8b16 0x198412b4ddf8366 0x1c2c3c2824c9bc3)) (q (w 0x40c58f47858e1e 0x288e1898a229bc7 0x143a512ca2506f9 0xf0c5928de59a7e) (w 0x37a606180089bcf 0x842318ad71b6d 0x377400181090046 0x77c0d9821695af))) (q (q (w 0x1246f5cdb71b62 0xcc40d54ded9b62 0x37c61c381aa9bdf 0x37ce12d80491b6d) (w 0x29324d9c9b308c1 0x12f45864a4d8206 0x37de10f8aae9beb 0x288e387870b1445)) (q (w 0x155a6fcc1d50609 0x2a2424c84c50872 0x16dc04d85cd0cc2 0x75437386e504b2) (w 0x118c22f83e3079a 0x4040838009082e 0x2bd40bd81770216 0x1c5ce8dfb9bba)))) (q (q (q (w 0x15cc0d54dfd9bba 0x155c21c8499050e 0x96404d8dfd0a12 0x117c1f1817b02ee) (w 0x377457a841708c6 0x242c4f789069bfb 0x19944818905121a 0x9443708b5b1966)) (q (w 0x37142ab82110416 0xf0428485071b62 0x11941d0817b0dca 0x6ec20b846308be) (w 0x5ec0038dfd022a 0x27be6fd8ddd15ea 0x27bc5248de30011 0x37740bd8ad71bba))) (q (q (w 0x154423149ef95ea 0x2b5c52483c3164a 0x27bc0a181410012 0x37ba4f7cddd15ea) (w 0x10dc0fd8539013e 0x10745608301073a 0xedc22c861b1bd6 0x16144f78900886f)) (q (w 0x13458b81de93df 0x2b5e12c825703e2 0x117c1e0804d1b61 0xc4c5124cb388c2) (w 0x17440fa81da944b 0x4240bc4deb8b96 0x2c9426f850e9bdf 0x1c3c4bc4dfb8786))))) (q (q (q (q (w 0xc1419582b292f3 0x40c0ba4dfd860e 0x38061f885ce9bff 0x1b52701c3c10ba1) (w 0xe842e14e058bee 0x38260a181769c0f 0x22705c3c11bd5 0x5dc0bc81430212)) (q (w 0x2be45248a4d949a 0x50c5274e0d9bba 0x7c415983009c1f 0x384665281dd036a) (w 0x384e6ee8e0f15f1 0x99444881a111f5 0x6f45574e1584ce 0x2cdc2d341bd8386))) (q (q (w 0x2340d541c39626 0x5cc6cd8e12811b 0x1b52709ce0d1bba 0x99c4444e1785a2) (w 0x9340398ab09c33 0x26d270dc70f048e 0x387e2838e1d8a5e 0x388637185b50c39)) (q (w 0x8241a5877b0e5d 0x144c36986910df2 0x174c2ec862d00da 0x2c4c32b824d0b4e) (w 0x28745008a3f15c2 0x1e5c3cc8793150a 0x1c3c385897905e6 0xec2104c1c108fe)))) (q (q (q (w 0x18ac039879399fa 0x174c5e987850e76 0x149436b86db0d22 0x11fc38585130a52) (w 0x1b43168d9480e7 0x2a14123824d0cae 0x70c40588050e7e 0xc5c18680730b4e)) (q (w 0x1c2c0e082090612 0x13d446a847f0e1e 0x99c46a406d888e 0x38340be89ef00da) (w 0x18b432b406d81c6 0x1ea43998a850362 0xa8415281c5037e 0xc4c512898511be))) (q (q (w 0x23ec4b486e51446 0x2284004819f0066 0x8260be870f0e16 0x210c039879b143d) (w 0x1b9c4588b130386 0x99c51288fb033e 0x11fc03682090382 0x5f44f7870f0e16)) (q (w 0x38c22384f51c1a 0x1b66ee81090206 0x2892039c1a11111 0x1cc47d820984ca) (w 0x5f4387870b0382 0x38344f7806d11aa 0x22036cddd01c6 0x15645998073882e)))))) (q (q (q (q (q (w 0x5ec084810300da 0x1b657c8ddd1c26 0xedc186c4390931 0x6842d3c46308be) (w 0x704599820911f6 0x24471862d882e 0x5f44f7870f0e16 0x40c071864b1c1a)) (q (w 0x3774709817b0212 0x18b4470478595f2 0x27bc387870b0012 0x38c3258e0d02fa) (w 0x384c0bd81090206 0x1e140368af91bba 0x1cc2d38b3280db 0x40c3258e0d0342))) (q (q (w 0x3774709817b0212 0x70410445a795f2 0x2b8a316c70f0e16 0x236c2958c5f1556) (w 0x2ccc2ac862d11be 0x1b9c00484170dca 0x1b42d388fb0626 0x40c0848af90f0a)) (q (w 0x3774385817b01c6 0x384c706817d13de 0x377470989e111ca 0x161437088ec80db) (w 0x1b46ee8e1313c2 0x18b6370806c8b4f 0x37742c28e150c01 0x16e43258e0d13de)))) (q (q (q (w 0x33b426346018bfa 0x1cfc70d47858a0a 0x176440c82a1054a 0x1a4439d85c3153e) (w 0x33e428587390742 0x16ac0e085b90c96 0x16e432589450f0a 0x3774081858501c6)) (q (w 0x1e1639f82468e77 0x1b42d389710e75 0x1e5e2c288908e77 0x33e41cf84110e75) (w 0x180470f8ced0dba 0x99c03685b90c96 0x82447d81a10f2e 0x5f42d380e30382))) (q (q (w 0x38346ee870b0e1e 0x1b7c57e42098c5a 0x1b6316806d0412 0x18b4036858511b1) (w 0x40c084800913de 0x384c6ee817b1bba 0x8260398b1680db 0x5ec6f181091206)) (q (w 0x1b67098ddd00da 0x2fd22d3c26517fd 0x1b457c46018d0e 0x2c5c4d98b7c80db) (w 0x140c4da462d8782 0xf042e7473b89be 0x1b603689068f2f 0x2aec18486d71215))))) (q (q (q (q (w 0x205c3cd8a0105e6 0x24142d585c31032 0x27c427689031212 0x38340be870f0e16) (w 0x1b423283a10ab2 0x40c084820901c6 0x141c3728ddd0dce 0x2be4599846308be)) (q (w 0x37744f088e51c26 0x704481406d9c26 0x1b447288d50f53 0x278408181090412) (w 0x384c57c8ddd13de 0x2be4081810900e6 0x3774709817b1bba 0xfc41f3850e80db))) (q (q (w 0x8cc11f804e8413 0x1b60368af4902f 0x286240cc5131901 0x296246cc6950d2e) (w 0xc6e548db93d6 0x2386601817a91bf 0x37a2471c4651a09 0x25a618282ff020e)) (q (w 0x17424b8caab0ded 0x1b452449798b6e 0xeee1dd8aee80db 0x17324c2c4871a5d) (w 0x7bc56149b38bd2 0x41c0ee81b50366 0x2daa4f7c30105fe 0xee470049f188ca)))) (q (q (q (w 0x287e2d58606943b 0x1072511ca8119c9 0xf9c1e644338866 0x292631086f6944b) (w 0x71e3958779038d 0x2aba3bcc3e50799 0x542029c05300aa 0x19da02ac12b01a2)) (q (w 0x17cc3314a9f8b56 0x1ec04288829557 0x230403b888c9577 0xea422a4abb9576) (w 0x2b8623986589587 0x239a3c0c781049d 0x29f2469c8d311ae 0x70451848d7810a))) (q (q (w 0x25845d088b295c7 0x2bd607e84fc95df 0x2be645f81891115 0x194a57ec56f0b41) (w 0x11bc2294b338e2a 0x2de63908b7896d7 0x1c342b08bbf0a8d 0x1ccc3be4bbf8e1e)) (q (w 0x8bc10b477d840e 0xda446a4bd384aa 0x317e500884a97ff 0x2412640c36b11c9) (w 0x320445e4ce58802 0x2ae655c86c49a5f 0x175438689710d89 0x11c45df49718c42))))))))) (q (q (q (q (q (q (q (q (w 0x9f412c4dcb8802 0x378e4c586c69bbb 0x2fa2700c1931b95 0x1c3c38684710802) (w 0x383664483c897d3 0x952709c5b10ba1 0x1fd270ac1f703e2 0x31c1834e1b9356)) (q (w 0x96c1068db69c3f 0x389631e8dde9c47 0x389e238847f1251 0x38a62af85611171) (w 0x22244528dcb1201 0x50c6e5c90511fa 0x5046e54e2b8246 0x372e71580090246))) (q (q (w 0x22244e7856f0b59 0x229448689071212 0x199437186df1216 0x23ec2e383310342) (w 0x864407822d0466 0x144409b870f0426 0x5e4064850d0a26 0x42c00480c7060e)) (q (w 0x10dc544845e9c57 0x7c41988a770a72 0x7541e5825102f2 0x8cc1f2810b060e) (w 0x10de08581790356 0x27c19e84851959 0x6dc11884370342 0x9440bc81fb03e2)))) (q (q (q (w 0x42c18381d50796 0x2dec48c423187ca 0x27c48e84650916 0x346c48a8069195a) (w 0x6e221bc17d0342 0x10dc0d584858656 0x9441e58231042e 0xc243878e2b03aa)) (q (w 0x14341f28141026e 0x5e4064851103f6 0x24063830703e2 0x1b8c48444378216) (w 0x1b7c4868c311c57 0x6e410b832d1216 0x275445289010462 0x4dc184870d086e))) (q (q (w 0x31c18381f10282 0x324288850d0a26 0x37c2118c10b0012 0x370c48384378512) (w 0x240c0dc832d1216 0x7c40dd81370e1a 0x7540bc83a10a26 0x144428680c7060e)) (q (w 0x2462618c10b0192 0xcb448e8437134a 0x1c3461889150372 0x7c40dd81370612) (w 0x14441d0850d0a26 0x31c18381d50192 0x10de0858179070e 0xe1c21b827b0355))))) (q (q (q (q (w 0x8c4004813704ae 0x33d221bc10b02f2 0x2696387870d04ce 0x30c646a8889120e) (w 0x19412086690c3e 0x14e41ce81b90926 0xcac1c381a10706 0x23ec6a185c70662)) (q (w 0x5f421b89d5101e 0xc1c0f8813702f2 0x14341f28513018e 0x42c00480c90a22) (w 0x64445242318462 0x350e4ea88fa886f 0x6e26d3c70d1b4d 0x27c485827b065a))) (q (q (w 0x5f46d381ab0a56 0x7ec1e583e3114a 0x10c09c81230a1e 0x2c3424d81f102f2) (w 0x24040858d4303aa 0x369a6f8c2310286 0x22944808df10a26 0x4e40918b0d0936)) (q (w 0x8c40bc817d0286 0x37c66a181d50216 0x2e0412b809b0355 0x4e40248d431be2) (w 0x37c6085823102f2 0x124c6d783c1101d 0x1241ce8a890372 0x38be3718dca9c5b)))) (q (q (q (w 0x2404485852b1b4d 0x5e40be8123114a 0x14ac45b4da78216 0x38ce29589469c63) (w 0x50c09c849b1b4d 0x369e1188df10662 0x42c0ea845f1619 0x38d43348c309c6b)) (q (w 0x38b40dc82410c3e 0x144c1f287a10a72 0xe0c6d3850d0a22 0xcc419583870342) (w 0x1240f882f71be2 0x5e40be80430096 0x38ba618c10b0462 0x329409c817902fa))) (q (q (w 0x350c0d080071862 0x369e085823102f2 0xffc34e869f1339 0x151c36386c9121a) (w 0x241c3f789830c7a 0x168456d87ff1006 0x14ac2b0821b0482 0x222448581b9120a)) (q (w 0x1c3445289011206 0x2c5c37183090e1e 0xe1c0d083831b4e 0x48c6a18331065e) (w 0x10c09c804b0092 0x32940bc817d0286 0xc1c1658231000e 0x30c412d810b1862)))))) (q (q (q (q (q (w 0x17e2118c2310092 0x11c452a4c318412 0x1ba252ac70f0e1a 0x2dea20dc41b0aae) (w 0x8c44f04da788fe 0xc1c34685d08463 0x329c0ec8c13078e 0xc1a6f8c0050216)) (q (w 0x350c19e81d30596 0x2dd626f8b74867b 0xc0128b191bb2 0xe8403d8a549c5b) (w 0x1a2c592851111fa 0xc1c6fe8ddd11aa 0x14ac6d389071c5a 0xe1c0d081b91112))) (q (q (w 0x1c3c618833d0656 0x242c002810b0612 0x5f41188df11206 0x7c412c8d42867b) (w 0xcf46f8c32f03ee 0x37f60cb8da6867b 0x5e2716c3550371 0x6e219ec10b067a)) (q (w 0x350c0e98e2f9c46 0x37c419e8331065a 0x23ea118c2310006 0xe1c12c433d93a2) (w 0x8c419e81791be3 0x94c10580090212 0xcd419b81b904f2 0x388a71ac231067a)))) (q (q (q (w 0x2fa44444e37800e 0x22925f4c8fd120a 0x38dc71a4e398ac2 0xcf419a83370372) (w 0x154c0a24e358462 0x240108b1902f6 0x18b41068dca9c6f 0x6e40ef825702f6)) (q (w 0x38da71dc0050206 0x38ec0dc82570416 0xcdc19a817d0342 0xcf41c38e35033e) (w 0x9e45194e378462 0x40c01081b90012 0xcdc71a8e3702f2 0x38d6118833d066a))) (q (q (w 0x38d471bcbff11c9 0x184410b4e358462 0x7c40ef8a770006 0x240c6d3890704b2) (w 0x242c54683090e1e 0x27626d3c8e517fe 0x158434988fd08e2 0x24044868909162e)) (q (w 0x1b9c36f86e30c36 0x18a45574e3b91ca 0xff406880270c12 0x35408e8b51023e) (w 0x202c3ff87591046 0x23f407184710b4a 0xcc0248ad702f6 0x229471d8905042e))))) (q (q (q (q (w 0xadc169838f033e 0x9640f881d70676 0x1c3c38682011b4e 0x2ffc546833d0612) (w 0x242c295823111ca 0x23945ff82571c6a 0x2acc50c43fd8462 0x241448486230c4a)) (q (w 0x361448686df0dba 0x260c6c689f31b16 0x33d44028803150a 0xcec48382b7139e) (w 0xff412e81f7050e 0xcf4184870f0e1a 0x14ac11888e517fe 0x16ba1fece351216))) (q (q (w 0x11422d7c737101a 0x4dc6ff46298802 0xff60cb83fc901b 0x95a56bc4bf1619) (w 0x4240048d8d8092 0xa140bc81770206 0x2ffc1fe88890342 0x8c6118833d11ca)) (q (w 0x150c1d08c250fe9 0x11c42b789d887fb 0x30960e9830693b3 0x11126d3c1d304b5) (w 0x18844d24dff8b02 0x38ee6f4817a9c6b 0xe641ce84c717c9 0x22b42b789489c7b)))) (q (q (q (w 0x2c0449548ad9c52 0x1a5c4ce89529603 0x1a4c44c4e298d26 0x1c346f14e3f913a) (w 0x139c2bf4e418e1e 0x1c3c3868d5a9c87 0x1f9c6a94d5b8a42 0x39162d588ee8fcf)) (q (w 0x2f26387870d1791 0x19a52ac3a914a9 0x391e0ad815f0882 0xe42724c02102f1) (w 0x14ac6c14e4b866e 0x393601082589b07 0x393e141827d0371 0x1b5c728c3f117b9))) (q (q (w 0x2f7436d4e538daa 0x394c35c84e90736 0xafc213887e9cab 0x1bd4329822303ce) (w 0x79e38a86550dee 0x125624a8399092d 0x168a24bc39d0925 0x7c412c487f88de)) (q (w 0x175432a4e5783ee 0xa3c14a81b89cb3 0x13ec3e884509cb7 0x7c40f7839288a3) (w 0x1f462328bee8727 0x1ac438482d30da9 0x397e24581a49cbb 0xe7a730c4010a8d))))))) (q (q (q (q (q (q (w 0x397c3334e63891e 0x319400283ca9ccb 0x18844dc4e67898e 0xfc42fd49b98e2a) (w 0x2312734c6d103fa 0x64444f4e6b8abe 0x39be2f885cc9cdb 0x51a515c5211455)) (q (w 0xa450c4e718096 0x105422f40298056 0x1c5c38e89669433 0x2d044ca859e9ce7) (w 0x1474386870b0ac2 0x31641ae87088e17 0x2d0619882fe932b 0x6643928313180d))) (q (q (w 0x16ac4d5887a9ceb 0x39de25287e49357 0x376273cc5211215 0x17ea6ecc003004a) (w 0x8f453b4e7b87da 0x39fe19783909cfb 0x32c1594e8184fe 0x1a1616886851d07)) (q (w 0x37861f68de10bed 0x3a1628e852b1275 0xbfa743c51d1241 0x1a141804e8985a2) (w 0x211642286f69d17 0x3a3628583e71765 0xe2a408c8110b7d 0xaca747c27906ae)))) (q (q (q (w 0x3a4618282ff0186 0x29da749c6450e11 0x8bc11e825503aa 0xa340dc4e958366) (w 0x1b542748a229d2f 0x962511c6db152e 0x3a6e0fc8e9983ea 0x3a765128de108c1)) (q (w 0x25ca4c2c3991309 0x2a5a74fc399083a 0xf9c36d4ea18bea 0xea45ab43e78a16) (w 0x144c36d8e849d47 0x16ac70d85489d4b 0x220a70dc70f0802 0x23aa753c18b0336))) (q (q (w 0x8e43dc4ea981d6 0x30262828c088f73 0x2be26c3c0471b0d 0x1c545894af99d4e) (w 0x3a9e2438aaa9627 0x2c1a566c7131599 0x165457a4b078e2a 0x354e2c68d5295eb)) (q (w 0x3092755c20d1b5d 0x163c5b74c25821a 0x21562c7885496df 0x325a2c8c591189d) (w 0x163c6494c4f87d6 0x325e2ca8ca89927 0x3682654c3eb1abd 0x16546814d5f8e26))))) (q (q (q (q (w 0x34d62c58d349a07 0x317243fc72110fd 0x14c41f34c5d8e4a 0x329e0028ca687cf) (w 0x21f2621c7211885 0xc659487d8b1e 0x169e1b185a69967 0x10aa42dc70d10b5)) (q (w 0x5fc385442b832a 0x36860d98ea08e17 0x2d1a4d7c71b135d 0x163c4144b478e26) (w 0x21ce39088729053 0x2bc266ac58919a9 0x1c8467a4af18b1e 0x1f962c687e499eb))) (q (q (w 0xf82643c717190d 0x1c540e143e188f6 0x370e38f8dc28387 0x2762228c59308a1) (w 0x1c745f349d9831a 0x360e38e8d8297cf 0x38a273ac3631ce9 0x29fc4044e298d2a)) (q (w 0x29fe2c98c1e9013 0x2cd241fc597107d 0x1c7c5b64b358e2a 0x1f2e2cb87ca96db) (w 0x44e0898005022d 0x30ba08bc721170d 0x16346aa4b878b0e 0x30be2988cf8983f)))) (q (q (q (w 0x2daa67cc36b1a05 0x162443f4b6b8b12 0x169e39185a690ff 0x2192439c58910e5) (w 0x163452b48658b1e 0x1f3e2c987ce94af 0x39da1f0c52907c1 0x164c61a4d038b1a)) (q (w 0x35565758e9c986b 0x1e922c6c58d106d 0x8cc32247a58e4a 0x11c403d84549cef) (w 0x2ad22c3c5870752 0x3bc15e82a7007e 0x19d42a28543015a 0x16ac2528d530cf6))) (q (q (w 0x1d1c0454e9d8e1e 0x153420e408b8e5a 0x60445c454d8096 0x3ab60e98ca49d43) (w 0x26f2757c0e911c9 0x391a4decc1f0d26 0x1c1a880d9026e 0x391e36f88f881b3)) (q (w 0x3ac619a8d7d0719 0x302a759c5ab0b7d 0x186c5604c0b8006 0x3712560c25b009a) (w 0x6e275ac0250b8e 0x168275bc667047a 0x3ae6430856f1402 0x35d6387870d1ae9)))))) (q (q (q (q (q (w 0xcac75dc3530715 0x227275fc1b91d7b 0x22a2760c92f08e2 0x85a761c88108e2) (w 0x3b16309804d0466 0x952763c32b0715 0xcbc2424ec98c22 0x3b361cc86469d97)) (q (w 0x3b262328ec90ccd 0x9625a2c1011689 0xb341804ecf8376 0x3b2c0dc838b1da3) (w 0x2ba46508a769da7 0x75453d82570466 0x32c5864ed584b2 0x3b5e11883010012))) (q (q (w 0x3b66159800503b9 0x3b761668edb9d22 0x3b7e49783a912a5 0x143a770c7050cc9) (w 0x72453b4ee38796 0x3b342fc4ee583aa 0x1c3c3868d7e9d9b 0x200451f8b069aff)) (q (w 0x3ba609b8d589dcf 0xc1a775c1d51ca5 0x1a3a776c101055e 0xf32777c49b0b52) (w 0x1ca2778ca911d3e 0x3bac1824ef3809a 0x3bde30d841c9deb 0x16da77cc191114d)))) (q (q (q (w 0x32242fd4efb8c2e 0x2a8c27f45fb8b9a 0x1c3c38683a90baa 0x3bf63868ea29547) (w 0x2d140dc4eff88de 0x254c2ea89669e03 0x4046488d589e07 0x3c1e2b088909e0b)) (q (w 0x2312784ce0f13c1 0x362c2d748c58dce 0x200c41189830c0e 0x67c5cd45af8ffe) (w 0x362e64185e49737 0x3012785c1ef1d21 0x17a436a4c05833e 0x3c3e08380089e1b))) (q (q (w 0x3c464b481d30011 0xbfa669c56119a5 0xb441804f138556 0x37041c64f158daa) (w 0x3c662eb8c3e9e2f 0x258e4a785d512c5 0x290278dc27f0371 0x38342e84f1d8656)) (q (w 0x32460808c909c1b 0x3c7e00184190e51 0x3c446018c9102f5 0x3c8e080817a9e43) (w 0x24f2792c62119e9 0x14ca793c9390d26 0x10043054f299512 0x198c2218b629e57))))) (q (q (q (q (w 0x3cbe2388efc9e5b 0x1a3a431c46510c5 0x4e40d54f318d5a 0x1c3c3868cd29e67) (w 0x3cd6118830099a7 0x1b2279bc52b1c81 0x138c286498b9316 0xbfc0e481b89e73)) (q (w 0x3cee1c1835106aa 0x292c79ec2fb04b1 0x3cee06182871e76 0x240a79fc20d04a9) (w 0x96447e81d51dfa 0x3d060be84650916 0x3adc6ba83531219 0x72417d8a4b067e))) (q (q (w 0x3ade14386670c3e 0x9627a1c33f1495 0x22940d28f411d6e 0x5f4143851d1e76) (w 0x34bc071810511fe 0x3b2c1988e949d6f 0xa1c1c8838f1902 0x3cf61438f3c9e77)) (q (w 0xc27a0c2871da9 0x14bc60043f587ea 0x12342fc839f1e8b 0x2a5c1fa809f07da) (w 0x69412b8211008a 0x7540e48e4d0222 0xd441a9828704b2 0x9640e481b905b2)))) (q (q (q (w 0x292c1438e4d0012 0x22f479d8eb71e7a 0x393475b810f1e82 0x3ade45e8f3b050e) (w 0x1c3c38684711319 0x3adc1438ed2931b 0xa1c76a8d2f0392 0x3b547654eb79a5e)) (q (w 0xa1c75b82589da7 0x2bb61498aec9d6f 0x3b5624d81231705 0x3cee295856f1c81) (w 0x1bda75bceb714c9 0x1c3431085ab1022 0x3cf601181109023 0x17ea032c0650481))) (q (q (w 0x138c35c4f4183aa 0x2584349895c9e8f 0x19dc54e86549e93 0x2a7638685ab0baa) (w 0x1e727a5c21f1979 0x37c16e479d8ee2 0xcdc13f838a9e9b 0x3d462768ccc9e9f)) (q (w 0x344e2fb83ed1a25 0x11827a9c5d50d89 0x34c0294f55804a 0x14e0a9815101a2) (w 0x34609381250e69 0x33ca092c0e70e69 0x2c4a093c70f0e1a 0x2c4a41dcb071076)))))))) (q (q (q (q (q (q (q (w 0x2cdc5894cf3950a 0x1eea7abc47f0b46 0x141c0884f5999fe 0x2ae63868ab89eb7) (w 0x3d76387870d1729 0x143428883e51635 0x14ac23f898e9637 0x1b5a7afc70f0e1a)) (q (w 0x1b6a7b0c6af09ce 0x2b327b1c3ed07d6 0x129438785651422 0x2846239883a8e1f) (w 0x204634985d51021 0x29fa7b2c2671105 0x3b3454b4a7f894a 0x3d9e08283009d9b))) (q (q (w 0x117a7b4c1d505fd 0x21a45664f6b809a 0x17542df48698e26 0x27f45664a6f94de) (w 0x35e462649fd8b42 0x23027b7c5f51edb 0x35dc36d48c18752 0x17c47b9c6d51ee3)) (q (w 0x3c44cd4f75866e 0x37e24cdc31b0a42 0x211433b4f778216 0xcb419981b8908b) (w 0x27143ea84569ef3 0x3df619c86d69ef7 0x1ec2008dbf0b3d 0x117c03d88fc9b7f)))) (q (q (q (w 0x24aa7bfc24d1112 0x226422d859f08e2 0x16fc2e085ab0742 0x204c500890300da) (w 0xda47bf877f0f06 0x1ea4472477f91ca 0x144c0be89050efe 0x1f1c789477f91aa)) (q (w 0x6923d4c0050372 0x16ac53f492b92d2 0x240c48088fd11fe 0x24ac58c89051212) (w 0x131c004829708be 0x1b7412e877f0f52 0x174c2ac86e10dbe 0x316468785e90cc2))) (q (q (w 0xa347b086d50be6 0x1c2436b8bb1052e 0x1dfe525838b071a 0x3844299810b0349) (w 0x1ea415a8f4c8f53 0x1dfc00180070372 0x1b5c2f985e918b2 0x1b743848f610daa)) (q (w 0xe2c14b828d071a 0x1b523bfca4b1762 0x1dfe1c5877f0cba 0x6e23d4c5e91945) (w 0xa345d8877f0d62 0xd5c0dc477f8716 0x29fe3bf892b86a6 0x17d436a870716c1))))) (q (q (q (q (w 0x1b52383ca7f0efe 0x15846df46a78d4e 0x2294480888911fa 0x24fa3bfc06d120a) (w 0xda44724a7f8b56 0x343e38086d49763 0x6e26dfc40115e1 0xcd419b8f4d8c7a)) (q (w 0x30843834f618e0e 0x3e060ef82589eff 0x14746a98a3d0b3d 0x2ca45d6459f81e2) (w 0x24042cf88ff1f02 0xe3c0be890911ca 0x1b8446a85590872 0x17a436884650e12))) (q (q (w 0x199463886670d9a 0x1b438383370662 0x3dfc1ab86dd051a 0x8640324b299ec2) (w 0x24e43858bee80cb 0x86603688b5128a 0x23fc480806d0b3d 0x23a425287ce8e17)) (q (w 0x23c447688ef11d6 0x864466470b8e16 0x15fc2708bb30e16 0x2ec42ac81a30916) (w 0x8660be843908ca 0x2ec447281c115a5 0x15345ce470b9206 0x14322a6c4630a16)))) (q (q (q (w 0xe841e6870b01c6 0x19400180070a9a 0x13841218493034a 0x862032c4390afe) (w 0x1b444ca80650342 0x199c1c785d30bd2 0x1b8437f866518e2 0x1c1c19883090dbe)) (q (w 0x3dfc1ab86dd051a 0x1992032cb291ec2 0xd5c03287090d9a 0x1c1c7b08f7f051a) (w 0x86616b81b880cb 0x2d843328709051a 0x15fe38e8bee8a9b 0x1c1e036871d1b39))) (q (q (w 0x121446a890b1762 0x1f3e71c89008e17 0x1c2e3e784370e15 0x5940af804300cd) (w 0x233416a81b8919b 0xe1c14b82870e16 0x1c744d1470b83ee 0x2516295890a91d7)) (q (w 0x67c47f8e390b3d 0x24044d18d2f0462 0x1c74036817d11ca 0x167e4a2890b1212) (w 0x2b4e001821704ad 0x22922cfcecb0b3d 0x3ac47f4b298252 0x3a47544b9d917a)))))) (q (q (q (q (q (w 0xe3c232859e975b 0x18f431d870b0cd2 0x1b7437080650a9a 0xe061c08ee08a9b) (w 0x167e295871d0b39 0x19941468b610909 0x12161c0854d0e06 0x1c744e28a010b3d)) (q (w 0x1b446a8bb11216 0x198c1438465090a 0x15342ac87030cca 0xe2a1c0c0650702) (w 0xe32242c3811dc2 0x704538454d86a6 0x240c45e80e900ee 0x1e14388459f9112))) (q (q (w 0x23f4238877e8e17 0x1dfe45288890326 0x339c1d08c1f11fd 0x366c70847858b96) (w 0x240c74e88ff0216 0x1fbc43a877f0f0a 0x2ec43ff8b450fc6 0x1c1c2958f5d06d2)) (q (w 0x38e40dc88a50326 0x2414484890b1112 0x1b7c2db86e100ca 0xa3414b82930dba) (w 0x2e6c242828711aa 0xe0637089010702 0x6ec0de85cd1205 0x934098812f0406)))) (q (q (q (w 0x1cf439f816d0496 0x1dc0c489c50e22 0x6e445e871d056e 0x2404482890b1112) (w 0x1b446a83811d6e 0xa4c14b828d050e 0x1b742db848504ba 0x6f603286df0dc2)) (q (w 0x265a1c0c48b0cd1 0xbca5b0c87f010a 0x6841c74bb181fa 0x3aa627486ba9b3b) (w 0x29c2770c26506f5 0xd9c45e4f61810a 0x2c1444289189eff 0x2c1618a8c06910b))) (q (q (w 0xe3a603c285071d 0x6dc5934f818516 0x3e0e2ac8160964f 0x31727c2c5670f6d) (w 0xd0c5d74c5d864e 0x325623a8c94975f 0x1eea7c3ccff10a5 0x1a827c4c56b0ace)) (q (w 0x1bda161c2c31f0e 0x149c5c84f87975e 0x3e162b58f849723 0x2f5a7c5c66d1d21) (w 0x3a6c2fd4bd783ae 0x2eb44614f8d8b9a 0x3e3e05a8c549187 0x18c27bcc20d1ef1))))) (q (q (q (q (w 0x84412b4631885a 0x3e4e57386069f23 0x19da7cac55f0b45 0x1f0c1da4c5f98be) (w 0x7c04f47c38e6a 0x3e660e982589f2f 0x2d226c8c4171b21 0x105c22f4f9b9d0a)) (q (w 0x3e7e0c88d749f3b 0x39ba7d0c4cd095d 0x1dbc3174e6f839a 0x27dc1198a968c5f) (w 0x162c0c58c228edf 0x308e2e98a928b17 0x2fba7d1c12302f5 0x3e96455856f08e2))) (q (q (w 0x9627d3c0c10229 0xcd436b4fa9839a 0x11fc7ca4fab8d56 0x15bc5f74f958e2a) (w 0x3eb638a806d08fe 0x1c9a7d7c3351809 0xb2c5254fb181f2 0x8dc0ad4fb3859a)) (q (w 0x3d6623a8f589f6b 0x117a352c4d10d49 0x2fba186c973061a 0xf542f34fb788fe) (w 0xe7a7dcc5bf0b86 0x10fe3338a81087e 0x3ec27ddc2970701 0x149c2ce4fb181e6)))) (q (q (q (w 0x3efe2af86f89f7b 0x2b2a7e0ca8d1541 0x1a9433d4fc38d5e 0x1f439946a58cee) (w 0x18d43334fc58102 0x10fe273843e8c6b 0x199c334863f1955 0x398e2468e629957)) (q (w 0x3e1440f4fc79956 0x3f260ea8258903f 0x3f2e72982d11ca9 0x338a7e6c5ab0cf5) (w 0x1dde3bb86a707e2 0x1ac42fb83f10dad 0x7f45e74fcf9972 0x316e62d8632979f))) (q (q (w 0x123e2f5848f0cd1 0x3f460b284f10d6d 0x3ee241ac8350c65 0x3f5639b8fd39042) (w 0x3f5e16682d305fd 0x18227ecc1c91d21 0x288c3324d059a0a 0x22d434988b89447)) (q (w 0x3f762528abe9fb7 0x251a55acab50551 0x16927efc9670abe 0xfc2044fe1932e) (w 0x146c238892c9fc7 0x4d27f2c5a10b46 0x235209ac72d0eb6 0x6ec1228fe784b2))))))) (q (q (q (q (q (q (w 0x2cc55a424584ba 0x3fa6137837c956b 0x2e343de4feb8622 0x1e741a74b8d81fa) (w 0x25823cec2bb069f 0x20c09a4fed88fe 0x8d44fb4fef80fe 0x146c44d4ff1847a)) (q (w 0x34da7f2cfe50b42 0x34da7f9c8b71d86 0x3fcc2b789671d82 0x11bc44b4d379fca) (w 0x224a713ce27111a 0x4a459f4ff588e2 0x15bc2d68126967f 0x3fde23889228b5b))) (q (q (w 0x3fe62d085a50abe 0x1b5427383f10a65 0x157c60e4ffb8dae 0x17d414a8668983b) (w 0x9ec12b4ffd8916 0x135e18984d69fff 0x2242584c3131611 0x72412c500188e2)) (q (w 0x25ea140c2812007 0x7bc651500584ca 0x2cfe2b08b3ea00f 0x2e4c3f5853d09f9) (w 0x26aa804c9c51692 0x3fca805c1c10752 0x31ea7f2cfe50ac2 0x2eea63dc04d0c26)))) (q (q (q (w 0x1ec4454bbb84ca 0x2cdc5bc4ff3921e 0x353c43f4b3790fe 0x157c4a1500d88de) (w 0x157c448500f92c2 0x39ac4685011913a 0x22cc09489429cd7 0x15b42b487baa027)) (q (w 0x15b60e88e908ad3 0xdf40dd83090609 0x17a436d5015849a 0x406639e8dcea02f) (w 0x1bd437c84291065 0x1fc42108546a037 0x40762ae8b9f17de 0x51a80fcbaf1f11))) (q (q (w 0x1b5a0a3c003000a 0x7d474850218d5e 0x3f8e2108fe2a047 0x4ca802c7232009) (w 0x3ef23adc72d0eb6 0x306c2a24fbd88d6 0x146c3644c1b8a8e 0x24a2812c725062a)) (q (w 0x268a813c9270c42 0x2a5a814c51908d6 0x2502815c665047a 0x572816c95b0abe) (w 0x1b520aec35f0476 0x127c3d8502f8d56 0x40c60c088a6893f 0x2fda819c561114d))))) (q (q (q (q (w 0x15845b750358c76 0x40de11e866496df 0x2292116c22d0371 0x3aca5b7c90516de) (w 0x3e9449e50398382 0x161c4444fa5911e 0x241c7a9890aa077 0x28246e74f539206)) (q (w 0x6244404a098ac2 0xd4c0dc503d8302 0x5b47b288caa07f 0x3d9639f876b049a) (w 0x2222820cdcf1201 0x3a8446850438312 0x3e967d289209d43 0x41160da81b70535))) (q (q (w 0x375681e8dd51105 0x40f647e80851179 0x241a823cb1311a1 0x15bc5b04e199c32) (w 0x24a4133888c96c3 0x412e2378a08a093 0xe2a820d0411149 0x3ac804504d851a)) (q (w 0x1dc53e50098a3a 0x268a828c88f209f 0x2cfc45b505388fe 0x6147365055928e) (w 0xe2c14b81a49cdb 0x14ac4965057871a 0x416e5319040a0b3 0x268a825c0852095)))) (q (q (q (w 0x17840e3505d88de 0x2dec1338659049a 0x11c4295889a838f 0x417e2d085a320b2) (w 0x3672830c32d1ac5 0x389c4d150638516 0x6440cb8880a0cb 0x41a61ab9062a0cf)) (q (w 0x259a835c0771111 0x268482f506d8a56 0x22f481e9040a0df 0x41ce4568b48a0e3) (w 0x24ba83ac56f116d 0x3b0283bc8a90ade 0x41e62d285a10abe 0x41ee4b0856f1165))) (q (q (w 0x41f682f855f20d9 0x259a83fc51d1279 0x41f483c5075a0ea 0xa440d18e4aa0fb) (w 0x420e0d18390a103 0x11bc4be50858522 0x421e2d085a320b2 0x220a844c8ad1f35)) (q (w 0x2812845c197030a 0x70c4ac4a05865e 0x644454508d92be 0x42460cb9010a11f) (w 0x21cc849c1911165 0x3f5c7485095a11e 0x24a46fe8924a12f 0x38284cc92d111a)))))) (q (q (q (q (q (w 0x13be0ad816109de 0xe2262bc35518ad 0x30da84dc1a30516 0x3ac61bc879144e) (w 0x268c2328c36a13b 0xf6440f85e2986f 0x1ffc3618b510b4a 0x1d943b189830eaa)) (q (w 0x178e0c2807702de 0x30da3aac1a318d5 0x23f4075818514c6 0x6140758a6311ae) (w 0x2aec7138fe0903f 0x99c7924c3794c6 0x157c808902d1286 0xd646844f258dd6))) (q (q (w 0x298c46b88fc9a13 0x207e28e881e9fc3 0x109c4c184d90a6d 0x21e42ea89af08f2) (w 0x3f8229bc8eb1692 0x13a4286502d830a 0x14440128b0ca13f 0x21447e50a1860a)) (q (w 0x13a45d950a382de 0x24dc742905ca14b 0xa440d250a79242 0x6d41b0838d0716) (w 0x14c42fb50a98366 0x42ae1988c010daa 0x42b6405876b20e1 0xd541c5823702c5)))) (q (q (q (w 0x27c11d838aa15f 0x42bc0d2423b8516 0x22b48569086a163 0x38ca85aca632167) (w 0x1d8c3ff85a520fa 0x68c55d8e2702da 0x298c0b181650246 0x3b047fc8890a16f)) (q (w 0x1d8c3ff85a520f2 0x25247198ff8a173 0x41f682f907d2022 0x242a85dc57d02c5) (w 0x22b43b187ff172a 0x6145319071172b 0xd541c38fb4a0e3 0x412622a90489f6b))) (q (q (w 0x298c55d899720f9 0x9746e08388932f 0x265c0d188fd1ec2 0xc0417f80e30376) (w 0x389c824824c8713 0x426a824ca631576 0x71c846509b86aa 0x114c7928267007e)) (q (w 0x5b448689071112 0x1dac5288a85128a 0x201407280e70e7e 0x265c84c880b0ffe) (w 0x298c55d8e2720fa 0x29a460041c7830a 0x1a3a33fc67f0d16 0x35c2534c6d50b8a))))) (q (q (q (q (w 0x2aec0d28a7106aa 0x172a538c2431882 0x31326b8c50b0d96 0x19f46b885070b8e) (w 0x19fc1808b4114d2 0xbf428385d0a11b 0x42f62e38510a133 0x300436a909919a1)) (q (w 0x19fc84686890d02 0x23f4042905a99a3 0xe260c28389172a 0x31f40428b9502dd) (w 0x265c47e85fb211b 0x61453180e305fa 0xa3481b838aa133 0xd5402e90b6a17f))) (q (q (w 0x6e485f90b5216f 0x171c29c84eb09ce 0x14442868009077a 0x1a2c6099099060a) (w 0xe2415682af0d12 0x207c37288ff19a2 0x14242e84389830a 0x171c4f4509985f6)) (q (w 0xa3429c839f0a1e 0x68c05250c198d2 0x29441d090490516 0x1ffc4d8801d0e7e) (w 0x10e484383991016 0x430485b85590afa 0x6ec0ec800900ba 0x6e40709099060e)))) (q (q (q (w 0x12fc25a868720e2 0x61440f86e511fe 0x2961c483310656 0x2140b78c571729) (w 0x265c47e81b90516 0x1a3a62bc18514c6 0x172429c904989d2 0xc1c288850d077a)) (q (w 0x38c40f88ff014a 0xe24195833118ae 0x2ed483e40a58dca 0x58c0d181231576) (w 0x298c1aa805d071e 0x139c0dc828d20e2 0x143429c800909d6 0xbdc2fd8c891826))) (q (q (w 0x29415786890d16 0xcac1988c5701c6 0x207c37288ff0712 0x3f1c0d240a5830a) (w 0x14bc1c8838b06aa 0x6e460090ab051a 0xcc45de82ad0d02 0x29440f88ff0486)) (q (w 0x315c07190a08713 0x90c5de82ad0d16 0x29440f86e511fe 0x68c0e34bb58712) (w 0xd547da8a81071e 0x41c40dc80e10a72 0x37640a38b19096a 0xb7c183880f000a)))))))))) (q (q (q (q (q (q (w 0x29440f88ff0486 0xcac62b80e30612 0x1b943718389176a 0x8f40b190709827) (w 0x3ed61468a77047e 0xa2c05181a32169 0x6e47da81c70922 0x14e41ce84eb09ce)) (q (w 0x2c3400f83bf028e 0x304c34585110a1a 0xc241958c5701c6 0x1b8c0528389176a) (w 0x207c37288ff05be 0x42144cb40a5830a 0xc140718cd12152 0x1b520e3c32f03a2))) (q (q (w 0xc1485081f50d0a 0xa4c6d043898602 0x142c2898c37077f 0x1b8c33f83e70796) (w 0x42041c480e3021a 0xe260e3832f2152 0xf9e14890832151 0x1cfc33fce190499)) (q (w 0x298c55d907d1016 0xc0434590a0976b 0xe241f3899701c6 0x23fc052832f038e) (w 0x296372881f030a 0x16848088f251fd9 0x41ac0b741c78b4a 0x304e405876b0713)))) (q (q (q (w 0x8f47324c57838e 0xa34650839106aa 0xab40dc86812156 0x3c961218cd1177a) (w 0x6147dac94518ad 0x22b44a28b489fdb 0x42160dc909b20e3 0x19f456580db05b9)) (q (w 0xd441c5866119ce 0x3a5c716838aa133 0x2e541c44e97a132 0x261c3005099830a) (w 0x3a5c73d8a8919ce 0x2ef41e084612132 0x207c37288ff0486 0x42fa300c0a514c6))) (q (q (w 0x380c7f68d310bf2 0xab417e86890372 0x23fc79286e30c02 0x1b940528a63103e) (w 0x122c693460181c6 0x3fb661d838c9d2f 0x243284dd09b0346 0x26c42d4890516ca)) (q (w 0x1ffc1fc84891046 0x404c2d0846308c2 0x22b45ca816b128a 0x2ef41e08e972136) (w 0x2e5607181850486 0x18045ca82ad2109 0x23fc0c286e31e4a 0x298c40f86e5014a))))) (q (q (q (q (w 0x25f47ca889a8c03 0x2e56836852b1c66 0x2c92792c68b16f9 0xc1479281dd0d16) (w 0x35142874f258602 0x23fc3008f24a027 0x1806052881f0486 0x1744c4812302c5)) (q (w 0x13ac273846506aa 0x3a5c29c84612132 0x2fd42898e69143a 0x173c34380090372) (w 0xcac0c283c11c06 0x43430082fb0662 0x29407188ff020a 0x2876531881f0dca))) (q (q (w 0x2f8a792c4b51595 0x3c94347850b09d2 0x25144c44be388c2 0xa3453b88170246) (w 0x119422c81b90012 0x1a3c35d839d16c6 0x34c42fc8be30a12 0x434071832b030a)) (q (w 0xbe437185b3020a 0x10c485d4be38662 0x2402e84631ce2 0x2a240dc80e106aa) (w 0x39c653184612132 0x41c60c28a6320e1 0x1761aa805d02c5 0x2a240dc80091702)))) (q (q (q (w 0x1a3c35d84f109da 0x38c47f8e710a12 0x1a8e0d186a29ce3 0x41c473890858372) (w 0x41450e85b317c6 0x298c17c88ff021a 0xcc419586e5103e 0x287605286e30c02)) (q (w 0xf045f1cf2508c1 0xf0c5f14e7196fa 0x5b25f1c80f164a 0x202c091876b20d6) (w 0x116453b85a5102e 0x6e45b1828d08ca 0x144c0048539073a 0x1a2c288850d164a))) (q (q (w 0x30c47dd8be3055e 0x298c1218d311ce2 0x287405286e3030a 0x1804195833111fe) (w 0x1a1c4d84be3903e 0x236e5be83c111b6 0x298c4d08b95038d 0x14e20e3c6e5030a)) (q (w 0xc6fd8dd91d3e 0x41ca5cac307101e 0x144c738c1b90d46 0x3a7e531868b0a1a) (w 0xc40fd83f30a1d 0x71c74f8b9483f7 0x287447f8be311b6 0x207c0c282430dc6)))))) (q (q (q (w 0xcc419580a50dca 0x368454146018c02 0x2f2c0f787690a0e 0x236e371832f0366) (w 0x315c28986811801 0x38c37188db077e 0x144c60985a491b7 0x217423284590a16)) (q (w 0x24342af8900943b 0x1a2c50e804e972b 0x5540fa85ed1796 0xe441c58a9702b2) (w 0x42a453182931a62 0x1b8c10a832f07ce 0x247da82430366 0x23fc086810511b6))) (q (q (w 0x207c0c28a6301c6 0xf9c05286e30dca 0x394a052c601065e 0x55637183bf0d02) (w 0x7bc0aa8a97038d 0xc0418281d103ea 0x6cc37183e7014a 0x22052c601065e)) (q (w 0x23f20aac105021a 0xd4476341599ec2 0x310414d81a5038f 0x106458b43bf836e) (w 0x3d9c81686018012 0x90c5de881f11fe 0x141c62648db8662 0x50ec5e91ad2))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(14,13423141001),(15,13356040329),(20,3099395306545140080649),(41,5760432126539666088248067928236038),(42,85837127803408787548905491),(46,66498041301226114029617291),(48,9334975834338937225364),(50,139104932995265),(54,95),(57,986402131471908998),(69,23575750664013640577925126),(70,105563922071569),(82,5111768917316736658024259851247647),(93,66498742345067554189582476),(104,1841989291971141638),(106,693273021172001792512732831754),(108,477899565403894972799394144400),(137,117659959279767),(139,1657386792527913033),(146,1841989291568414730),(147,12987016785231180177425),(154,3320540048901900681222),(163,119857371897991),(170,118209782145162),(172,510059707713436738195516809238),(174,5111711971772919535653629929406612),(216,222104838832168),(222,139104396050625),(225,309519165923766793322409361440),(227,869295345544593565),(243,63145794036037720617211347521329856569),(249,1080959577744744497),(253,7932933209995214921862),(260,128107534688406),(268,134702590951592),(274,386576056749472643801173466243810168381466),(278,98967926169768),(280,118209916428351),(285,7674714830557936754824),(290,3288653839),(320,100617059377297),(332,7084382987553988771984),(352,2596457942690238840002795830247453),(353,297140974715081595626671513649),(390,1080985420496978064),(414,12886392895),(423,4575067278447493840924),(429,139100905865373),(439,14905257476571709947934),(448,1085495067438088337),(452,708145227269010778767552143382),(457,869298093518282912),(458,7627077366491404415415201427030093),(459,220457719136328),(477,132505044328583),(479,4868256205348905084384572444229776),(496,4722834908912837771281),(499,9298028309044108968081),(500,1121528813870252208),(506,128104380047494),(507,8892371093803075444872),(510,492728548786953075409384194062),(516,32039633624114613744893962),(517,6775141880085588885621298107613254),(525,5111766453829513031605182560157834),(529,1630361895557636173),(533,37782400247195524602920989),(537,1053963823470960778),(539,1277985),(543,1085489020795486384),(552,26599578134329822517215302),(578,1139543212446720176),(583,1085494517279621265),(586,131955422773392),(587,959381633421082768),(591,284752506234715910802440798214),(600,56826809247259901320677718976149127238),(619,136351656190009),(631,56826155070416369027793036),(666,16644776150),(667,21270163250965454835942608983642587168),(678,1139516820946329760),(692,224306613780509),(694,8929264564356697718953),(696,37480131907821365445066780),(697,121510733349021),(698,136904768422005),(703,4464535454785588412448),(704,138553297944732),(705,12987016786332369551377),(707,12322888959833657434129),(709,4722659250934311747615),(710,1022601344229814078840305811543),(712,12765709898993713274909),(719,569500175954235366139113103392),(723,11806425149669825175584),(726,309521584070648503351145373713),(727,3936246243150035838345025390918562580707770410),(753,95792390635012695467060150523840730150615731956531217),(765,9150666051479267508390),(767,4650209049288385189583074884517069763633700946),(768,8671010164368804561030),(788,100949253964441708053258310),(790,127008023109782),(791,33853944816841031007174696),(792,37480722275694266527842348),(794,1139543212648169648),(831,91282754466612317631332366),(834,16443400371),(849,106114483200145),(850,921139219441970303187357696050),(851,1139547611231748280),(861,1135043461982617785),(899,66526628003872),(901,38689094494803559316799526),(903,2535600816705940878209742134288410),(904,237503102304318),(915,213856219643910),(916,1035945575932575878),(917,216055242899462),(918,218254266155014),(919,213308745809960),(920,4206091864026900660242),(921,222652312666118),(922,224851335921670),(923,224853617901608),(924,9187577558973267247304),(925,119311441748175),(926,3514655),(927,3547439),(928,129204361674891),(929,3252489),(932,3481873),(933,3547409),(935,3252501),(938,1085473625686122641),(939,3514649),(940,3547417),(941,1106930760056754487302),(942,3350811),(943,3514653),(944,3547421),(945,3383583),(948,9187573042176412975271),(949,3547423),(950,33853797224871843798024232),(951,623997044324487282614945054891),(952,220455571390504),(953,216059672625224),(954,3187015),(955,76473745663680668939780273),(956,1035947225669755014),(957,3186987),(958,1697298636805591089158),(959,70730204155699238894501935),(960,38689094494803009225408526),(962,846821113092151445899904245848),(964,3186995),(967,3350835),(968,1914089222441615402),(969,25995004526041467670028294),(970,1035929630799093894),(971,1044962121573064870),(973,3547447),(974,4575067277897738027036),(975,3219787),(976,136355079839911),(978,41377110001486067146814062965293547552),(979,2596448045819606860651415803920416),(980,75264524642109965081100456),(982,3547457),(983,218258695880776),(984,3099395317538511470598),(985,3285319),(986,3285329),(987,222656742391880),(988,130307833077937),(989,224306009833544),(990,10551929453568162258970),(992,4169378540207890579470),(993,30830781564451929039388678),(994,12987489730268840796240),(995,9187564044322335940742),(996,64685206127272410331078795),(997,465561775549407417097021457150760446427167),(998,3023183),(999,14631010397),(1000,7711315535246117027872),(1001,3481935),(1002,3514703),(1005,562999987106463776),(1006,3187027),(1009,3383639),(1010,27808651550416138681237526),(1011,2596433183889600823457773567344662),(1013,3514711),(1015,3383643),(1016,3416411),(1019,3514715),(1021,916177787583101432530488442964),(1022,4722762847470307696671),(1027,13023977845517972111420),(1028,9150666042123619909664),(1030,968361891486474387),(1031,8486326530506415587462),(1032,2535600816706752625042968336105510),(1033,3449191),(1034,69519986919886462005698694),(1035,1067464173972308107),(1036,118207567044679),(1039,5829747639727407095839),(1041,3383659),(1042,3416427),(1044,32342381650910976496230442),(1049,33853944816845430664527933),(1050,15053101672080754704428),(1051,8377150211930636942867534420050007),(1053,37783101309053563100954672),(1054,2596428235151315392007591835336736),(1055,2596373760651725951946609912168479),(1058,316950433269082905973854011442),(1059,3416435),(1060,3449203),(1066,100949254004974105169363023),(1069,309521584107447415906389950520),(1070,623996742093032377856596467912),(1073,623996742093032377856328007761),(1074,38689574245281106435366974),(1076,37783396492988639789695036),(1077,38690238436163497690366014),(1081,508957341333971006),(1082,3383667),(1083,9187577559523492823249),(1084,230906032537662),(1085,233105055793214),(1086,316947410474810426097557692478),(1087,1585329197416046624),(1090,8855301942176215605295),(1110,138553096110173),(1120,7600770183740147687454),(1121,963870386419318807),(1122,129203220201502),(1126,544755279439118145865691332752),(1129,105565331505215),(1131,316941062728683106823458512918),(1132,36574323099411523991601192),(1133,22747239831251400976816954461073464136717274701846),(1134,13872496542763753201752),(1135,117659959222411),(1136,100615985512586),(1137,13892198475),(1141,4464535452586565156896),(1173,139101174472872),(1186,2031705),(1201,9150675058121249792105),(1204,828762947891486858),(1205,1504246261309063238),(1206,12322934004626561294410),(1207,14832836817),(1208,2535600817008984079946625629782072),(1209,13893189833),(1210,91276186993368266130579473),(1211,3383655),(1212,1089999768187879590),(1213,38689094508322055652769824),(1214,136355548889177),(1215,113813212446865),(1216,136354877718617),(1217,3449209),(1218,1135039612953682121),(1219,136354006204625),(1220,316939249376847164780711198742),(1221,316949223900446849186711142432),(1222,36573843321928873058500625),(1223,316949224343168704756180254752),(1224,1585315452715278367),(1225,157233854013454),(1226,9335151509361906786461),(1227,2810231491348485539539144417176481983925313558),(1228,227057741840446),(1229,38690090808156165465628710),(1230,36573880323514957748928556),(1231,38690090862203211029659704),(1232,194072393007166),(1233,4722789869618498879520),(1234,34156139297184600427855889),(1235,1080990364070625361),(1236,3481959),(1237,316947410622438425180156444710),(1238,38690090808160015501213752),(1239,36574286196931022201487422),(1240,9150666051479267770566),(1241,1121528813870399654),(1242,119311240388806),(1243,94018982895755),(1244,37783101309060161110409278),(1245,116562259992721),(1246,2596457950851484363689409118781496),(1247,91277699689437103546294314),(1248,792320314938127972791786790944),(1249,1080983767806247005),(1250,235304079048766),(1251,157788509290558),(1252,2482463),(1253,13960339527),(1254,101167352135703),(1255,1585329197550338065),(1256,12214345791),(1257,1035943925054292115),(1258,11677474879),(1259,176480206962750),(1260,37783396497483990596558865),(1261,911162559004888571988586995760),(1262,8356652372349618029015633177739296),(1263,8043712770668483002454),(1264,118209782210714),(1265,11437526296992653131814),(1266,316950433158366405036788400176),(1267,1085481323408703627),(1268,132506722082992),(1269,118211527385238),(1270,7933005284633293947047),(1271,5111736730875752244242743737704604),(1272,132502963167313),(1273,206716307144759),(1274,1139543212648366288),(1275,1121528814205984944),(1276,1044962122311065775),(1277,103914385932352),(1278,2596457950851484377202407091175456),(1279,28411823044005510519185422),(1280,3514721),(1281,2892097),(1282,1085473625350676640),(1283,3449143),(1284,2596381189500813620282307616415758),(1285,86322065752154),(1286,2892123),(1287,1572993),(1288,309519165923766788373264859153),(1289,716158662817759366),(1290,87421711769734),(1291,9298028309044847181980),(1292,129207314809039),(1293,1040449725382910154),(1294,616566985868164852087591985303),(1295,13355960682703672369194),(1296,3383607),(1297,76171514199765411257778348),(1298,1049465171377447046),(1299,3449175),(1300,232759326963731764560974307354),(1301,38690090862203210962714679),(1302,2547999),(1303,106115020226720),(1304,38689094494803559316766734),(1305,96768768712843),(1306,869298093920985248),(1307,1139516820342284448),(1308,1040432131183337622),(1309,1117010367546597430),(1310,2892119),(1311,3416445),(1312,106114953126063),(1313,213310893555784),(1314,968389932254576791),(1315,232760535926422353189601148960),(1316,114852675792886373922201660),(1317,1085473625686343855),(1318,120410952958111),(1319,986375739971551366),(1320,3383631),(1321,2892111),(1322,255042247670909146303851274254),(1323,34760011924706101771681818),(1324,118211460325577),(1325,1139547611231748312),(1326,1085473625686253728),(1327,1139543209829310624),(1328,8523265060698026549423),(1329,10603716655),(1330,11678236735),(1331,127005875364010),(1332,616567893005273936077256016039),(1333,37782400143611082966302749),(1334,13208413754460270542886),(1335,7261701871814302299406950306463774),(1336,179608140181074374192162853448500380682755995685085206),(1337,1558314196654440474),(1338,972895731307430035),(1339,9150670557827942449320),(1340,16443138194),(1341,106115154436265),(1342,38689094494794762149871630),(1343,8486484121854260568154),(1344,132505715417264),(1345,1080983221473689744),(1346,3481969),(1347,1135039063399211180),(1348,131955691233424),(1349,127007553347719),(1350,136351858475181),(1351,792320313167227027617648738321),(1352,1053962173465280650),(1353,132506721845357),(1354,1135037413930442924),(1355,9298244509318241452204),(1356,76171219020309195453202601),(1357,8486484158686758821927),(1358,20106926480521241346459497879342301232),(1359,13651113095330943262770),(1360,1135011022362738844),(1361,2454451367623817491130021256298518),(1362,968361341193633926),(1363,118208171532426),(1364,13893156945),(1365,1121528814205796553),(1366,9150454358654328406176),(1367,1918659564040838266886),(1368,32340684347767820887670790),(1369,113643749955256794804297784),(1370,4206091864025759563782),(1371,9298275992726473170974),(1372,299616552599050415966396022834),(1373,927828394320977935),(1374,114363102060679),(1375,13651153631026661179442),(1376,111612309921958),(1377,100949106390486919353589774),(1378,623994624701735413707848360092),(1379,9298244486775031799964),(1380,12214345785),(1381,132505379938511),(1382,14020088512500852293692),(1383,10671570967),(1384,13208332681418425950255),(1385,1053939081573400711),(1386,129207314800838),(1387,73450730012249808406995078),(1388,792320315233275877971072516128),(1389,299615645461909798531929210897),(1390,316949224232528776009641082936),(1391,13577380161131920089105),(1392,111225898279992691517685777),(1393,316943783365179566349508534286),(1394,1117027414004408500),(1395,3481963),(1396,12685009069),(1397,11745444009),(1398,1085473625686335657),(1399,5111761478491907765274907580547104),(1400,284757342233196325944452268058),(1401,1085497268072218825),(1402,12617969311018801094687),(1403,1630433364417462346),(1404,105563720646689),(1405,132506722107441),(1406,106390195055571873393016861),(1407,7627077366491404415415201427030088),(1408,9298248997517256466510),(1409,931003754997875986706373214264),(1410,316949223531381346828437291040),(1411,14020088508102268911676),(1412,136352327213111),(1413,91819892490375),(1414,8486470663288824971398),(1415,8080538683934596358288),(1416,120410684514454),(1417,13577366650333239574576),(1418,977398780709625990),(1419,127008023109834),(1420,118211594215559),(1421,995413729243398294),(1422,1085485721589465289),(1423,120407194779795),(1424,8855301946026721869968),(1425,9150670557827942711496),(1426,968389382498336903),(1427,136352328261805),(1428,85768014127131),(1429,9298280542513307254996),(1430,7969961801734012715155),(1431,13872528070710125060152),(1432,113643749973274493660618808),(1433,13577366650333306880080),(1434,874060931337305936670510252112),(1435,4169450606598893985824),(1436,1094495120471548054),(1437,136905573990569),(1438,995408229403074696),(1439,2596381189501108768187486969241622),(1440,1121502422369714342),(1441,133056142303399),(1442,828762948898119827),(1443,37783396492988639521259576),(1444,4722789871818059005984),(1445,38689094629935189986885658),(1446,10738720795),(1447,562999986703908926),(1448,84629271881429189285560337),(1449,27506161805062804009533446),(1450,127007620407462),(1451,38688873246482259215908886),(1452,96718677547956825762299933),(1453,1135037413930541228),(1454,73752592532275843088703636),(1455,13873054995715153789016),(1456,20771479579181129111076723880248975382),(1457,9298244509318241714380),(1458,13356005721448725102666),(1459,38688873214956512337248288),(1460,27506272503542194532073478),(1461,1504264403250921486),(1462,7626978365443625745080110658600992),(1463,12766200827087828934687),(1464,9298244509318241820880),(1465,8523206506205483950226),(1466,8892375597952726859949),(1467,129206845071506),(1468,1657386792527921231),(1469,36574175471425634928361504),(1470,1040449725517127830),(1471,1842020078430904330),(1472,114363102093451),(1473,38689020838453646253621274),(1474,32039412254177976394006534),(1475,188022327492663),(1476,120407261962397),(1477,38689020824942297481789462),(1478,215420307252143256309569151002),(1479,1085494518957400233),(1480,106390195037557474279890976),(1481,38689094494794762149904406),(1482,16913219677),(1483,8154037393014877831200),(1484,1035925232752582790),(1485,1139516820946149533),(1486,14362591255),(1487,228707009282110),(1488,38690238337073308623962141),(1489,34156139369259239916372048),(1490,13872528070709319761975),(1491,827009236169668756929677746190),(1492,38689094494807957900247062),(1493,38690090763120169191923762),(1494,117659958239255),(1495,1842040971433844776),(1496,93694961032856553415557151),(1497,8486475169637500305608),(1498,2810231495004106035709382489921154944705282080),(1499,109413756493959),(1500,1121523865061089449),(1501,111225898279994890541080623),(1502,8486331036855090659496),(1503,27506014208585616442236954),(1504,9187573055923462799573),(1505,37481017459623294560436276),(1506,13208413754460270772294),(1507,824256049930616982),(1508,27808540869951695685419030),(1509,869295345343209638),(1510,1121523315976634537),(1511,1040455771153162409),(1512,1121523315976364201),(1513,8633927503594411835530),(1514,8560329705974331457736),(1515,1040455772629491847),(1516,1121530463808970968),(1517,15200693629172195131424),(1518,1080992019110232231),(1519,14020628948305098670172),(1520,87971601817739),(1522,9150553451042149302422),(1523,36574286156393677350109216),(1524,579418203378344796481363640334),(1525,2596381189803045151770248386699281),(1526,93694961032856553415655455),(1527,4722789871817522135072),(1528,7711315535246117240894),(1529,824246153117778054),(1530,1040450275608510671),(1531,1121528814205984976),(1532,1612380482799722594),(1533,316941062728683098577054122001),(1534,106114617491601),(1535,11677458487),(1536,1121530462130938039),(1537,100615985488010),(1538,869295895300268189),(1539,869298093920878737),(1540,119861331779735),(1541,119857237680263),(1542,1094475876803010707),(1543,76171514199766513923891408),(1544,828762948696940713),(1546,106114684551229),(1547,106113609998385),(1548,100949106390483070995275783),(1549,7017998477485664975873325538689030),(1550,38690238436155800907399228),(1551,12618090910408166268998),(1552,136902151184556),(1553,132502963200105),(1554,968374537145409671),(1555,8486466158589753491590),(1556,8486466158589753491595),(1557,579425459663930110651060027592),(1558,118761685827607),(1559,9187568539678377894089),(1560,9150634525731381903510),(1561,1666466560019808338),(1562,284758853980834210783664201807),(1563,326705303069969669305939624565735218733078),(1564,100616052662407),(1565,869298643475431581),(1566,1085473625753395357),(1567,37783101318056363772248104),(1568,72542670448848202592682128),(1569,13577366650333239771215),(1570,30830486416546749686562822),(1571,75264524642109967228846280),(1572,118761685434451),(1573,136903694131257),(1574,1121523865061171383),(1575,1089990971021205705),(1576,118211594076231),(1577,7383693401798483610300883088785451),(1578,34457559077345613054541842),(1580,139103053611165),(1581,37480832969660159670714408),(1582,1441218405574623292),(1583,1589834447854518322),(1584,118761684885575),(1585,856719797112265680849350508615),(1586,8929206035155875692742),(1587,1085494518957547718),(1588,1085494518957662409),(1589,1085473625686147217),(1590,1121523315976626377),(1591,132506990485703),(1592,132506990485680),(1593,1085495067505336465),(1594,12322848430735546228806),(1595,9150670557827942645841),(1596,1012735900909727103666564030482),(1597,130305953980587),(1598,1085473625417687185),(1599,136354006204615),(1600,12214329375),(1601,198465338834984),(1602,14056995496602202996768),(1603,37783211930969009836761105),(1604,127008761258150),(1605,1085481872358776937),(1606,1040450275608019079),(1607,124524082079557739037982752),(1608,828762947421692051),(1609,103367400792108542938767439),(1610,13577380167729594302541),(1611,12618090908207934595091),(1612,8929264583050610270409),(1613,9298244509318174679241),(1614,1040450275608092807),(1615,972895730300870791),(1616,1121502422705299632),(1617,8560329705972183711912),(1618,1089971726278901906),(1619,1089998115698892935),(1620,14564319433),(1621,9187564032779745624237),(1622,136903762043084),(1623,1121523315976560841),(1624,8560329705974532849870),(1625,7933036814229268979851),(1626,76171514204273961841959128),(1627,9298280542513911234761),(1628,1139547610493149365),(1629,9298280542512233455817),(1630,1918668573440794230794),(1631,38689906390261073732845630),(1632,127008761233513),(1633,1612416766616059942),(1634,1121529912375042229),(1635,1135041812513849533),(1636,1121523315305275561),(1637,9335174030111171870889),(1638,623997044361407791259610415304),(1639,1139514621654532253),(1640,75264598429080213343633591),(1641,27506309356490795795062810),(1642,37783101309060160976257103),(1643,5111783788315457720723635441443030),(1644,14564376781),(1645,1914087023150121030),(1646,9187573052624927908041),(1647,819742003734659211),(1648,87421711761553),(1649,1080992019110232241),(1650,128648968003659),(1651,1044962122311327951),(1652,1121515068766748853),(1653,118211460325511),(1654,9335174029561080512725),(1655,134704336044232),(1656,921139219441970303187357958226),(1657,15680295474736128458800),(1658,34156139324219942154534929),(1659,6937391252185562137352696987500616),(1660,10551929453568162258958),(1661,8523364151436311453843),(1662,179775788908616),(1663,1842034374364004401),(1664,13208413748962376736809),(1665,34760011924705551143452694),(1666,13356379571894910541866),(1667,7464543302034975121872213387386988),(1668,1139516820946133137),(1669,1121502422705299616),(1670,36272091640008665385730100),(1671,1139547610493198520),(1672,63140926257734053179022696360545189960),(1673,8855486620551492485288),(1674,129206576603275),(1675,972895731106373779),(1676,1094493471136735379),(1677,129206509478033),(1678,9298244509318241714379),(1679,9187564043225576104141),(1680,76171514199766512648708300),(1681,1094493471136465043),(1682,1085495067505270953),(1683,127008023118031),(1684,111611168940171),(1685,932353985255563403),(1686,869298093987979421),(1687,12215107647),(1688,1135040712935071945),(1689,1801469541252227090),(1690,28723126303),(1691,58491143595836943550005854830896799776),(1692,7261726632733512537842250461012066),(1693,1040455772629557383),(1694,1044962121035997319),(1695,1089990971155439762),(1696,75264561477046371756957842),(1697,12886327359),(1698,9150666051479267909830),(1699,3039575),(1700,7711315535245848592416),(1701,130306356682952),(1702,2596448044912543664643410831540256),(1703,13023977838920633810992),(1704,316946806048807617726653923345),(1705,12618090910408166268950),(1706,70428415458710187276583046),(1707,111225898316026437949849648),(1708,824246703410593939),(1709,37783396492986990186717239),(1710,101167352037427),(1711,96718677800160054565314592),(1712,35364179619045444287881234),(1713,1139547609419415733),(1714,9335174027361385939125),(1715,8892375600151817486536),(1716,1121528813870399686),(1717,1121523865061171369),(1718,9187582063123053093072),(1719,76171255922827084934234282),(1720,75264672216062556972400838),(1721,316950432973840416405562294304),(1722,37782916756028488824389661),(1723,1135041812513890484),(1724,76171514204269013099806900),(1725,869293696008650897),(1726,1121523863249158325),(1727,37783211903933668177215517),(1728,316946806048807617728801538080),(1729,4464621031975540883473),(1730,37783396502006285545832488),(1731,111611974123661),(1732,136354006196424),(1733,36271648864101102147436584),(1734,96768768565387),(1735,116008611299462),(1736,8080624277619236724887),(1737,972895730904776839),(1738,3910943954999190028298),(1739,70730204169238078947467402),(1740,119311173279942),(1741,118211392749703),(1742,869298093987979409),(1743,132505044336785),(1744,9298280541963685331113),(1745,1824007878944710662),(1746,1819489987075645487),(1747,100617059385479),(1748,127558852591715),(1749,132502896590993),(1750,1085495617328111782),(1751,132502896615594),(1752,1035927981598785670),(1753,32039412254177976394047494),(1754,109413152407687),(1755,128654605861002),(1756,132502896558225),(1757,1085496716772638891),(1758,316941063208429079672444764192),(1759,284758551601751309691831050266),(1760,106115557032093),(1761,36574175471422335722463270),(1762,1049465169229701254),(1763,869295894964723857),(1764,1085497266528559277),(1765,4746593926611233867846538387513376),(1766,76169041660440417046806560),(1767,86441553689108172293513230),(1768,1040448076048335047),(1769,1117027414004359348),(1770,86871888756769),(1771,120410416398475),(1772,118761685573767),(1773,16242204891),(1774,132502896615590),(1775,9150670557827942441133),(1776,8597218681173656813736),(1777,316949224343168706955740381216),(1778,73148055835491134084399250),(1779,73148055835488931839885447),(1780,98416425255046),(1781,8523413684433464967302),(1782,8634112154477668819078),(1783,118208238706823),(1784,869296444653486241),(1785,128654605861019),(1786,69521315270132641979064454),(1787,18438037404183536125165574),(1788,1040432681274695830),(1789,968391031765778567),(1790,4464621029226761879569),(1791,623993114466906199243822956684),(1792,32342123337931752686698513),(1793,1040455773166624934),(1794,75264635363109004216041640),(1795,1612398074918617126),(1796,120407261962379),(1797,69823804979453883109982342),(1798,8523413693231168536710),(1799,120407194820742),(1800,73148498413213370851410054),(1801,1094503917571063974),(1802,101716571013289),(1803,1121523862913589427),(1804,131951059410991),(1805,19109822912278910582534009236425588762),(1806,1121515618656968902),(1807,824250001677009043),(1808,1062978720112394410),(1809,96218878623882),(1810,9335169526511208620205),(1811,131955220938833),(1812,623991297499098549949783703596),(1813,1925234),(1814,869298644012302493),(1815,810744151469768842),(1816,136349911556124),(1817,136354072313945),(1818,309519165923748765177789808657),(1819,12215238719),(1820,10469744731),(1821,806231754809622662),(1822,74962330022141614280065170),(1823,9298248963432396005392),(1824,36574286102347181608861728),(1825,995415378980602012),(1826,8486321992267675230262),(1827,129204831092790),(1828,91819959640199),(1829,1121502421899878560),(1830,96768768532615),(1831,132503232192687),(1832,1080992019110371495),(1833,9187577558973266985127),(1834,623997044361407791257462669479),(1835,12416573609),(1836,111225898316026438285582384),(1837,132503232192657),(1838,9335174027362191507637),(1839,8892272009660383608988),(1840,104576031423286146071388186),(1841,132505379938449),(1842,72846488427326089379168412),(1843,4908912642396202648349303235002568),(1844,131957033476281),(1845,1135026963468754974),(1846,10604478497),(1847,1121523315976298665),(1848,343040851234141872827767917862634543104032),(1849,16913465473),(1850,51681409032240),(1851,1080994218401956011),(1852,16643727447),(1853,1117024664621293736),(1854,74962293182682366792278184),(1855,869295345208991904),(1856,869295345141883040),(1857,133055068405939),(1858,16644751449),(1859,117661569327182),(1860,1103483076057931942),(1861,1103497919532032150),(1862,8597218685024632193230),(1863,1139516820946280621),(1864,1089972277175812262),(1865,626471413208890030131974209708),(1866,74962292998031483535220909),(1867,1085494518219399313),(1868,128104917229737),(1869,15637799081),(1870,4126108869350813421877416341170379249353744438),(1872,1134993977985957921),(1873,316943783143931241201653776406),(1874,127557711626329),(1875,1121528814205788361),(1876,1135043461982658745),(1877,132506923163821),(1878,8929048386624566739079),(1879,12214067223),(1880,1121523863517569184),(1881,13208386729564038815782),(1882,128106460790951),(1883,132504104452159),(1884,113945981428163305734930461),(1885,1139516820946329776),(1886,1139516820879220912),(1887,9334921796642242134184),(1888,1135020365459718225),(1889,927827294809628700),(1890,15906463915),(1891,869298094457921712),(1892,8892389086209204600913),(1893,106115288719532),(1894,5111781311226231937892171847663784),(1895,11812593703),(1896,851281496925184150),(1897,8892199939973194317999),(1898,63776556051845874872680480),(1899,4665486585323208845665267998572607),(1900,73148498399705322359160999),(1901,599232499037977971053705937064),(1902,599232499222449917039696265384),(1903,9298194954321929101383),(1904,792320314938127972792055226400),(1905,69521204589668203077222534),(1906,74962293209700666021634215),(1907,13023964328121953124412),(1908,824246703410618515),(1909,75264635363083714307678375),(1910,1094475325906346131),(1911,1099011911687364691),(1912,70730646931632093517660294),(1913,8486466158037581258886),(1914,75264635363083714307678358),(1915,981896882577301642),(1916,105563585773601),(1917,16242204843),(1918,255042247670913658701652164630),(1919,279805581965369832403850493974),(1920,6789226072426199376019),(1921,9298276032309361516649),(1922,828762947488833683),(1923,981863889845329936),(1924,986406528176349318),(1925,8929052894624254140585),(1926,1121530463808970936),(1927,824246153117843594),(1928,6789226074074862731402),(1929,828762948898177171),(1930,9187523484988258820246),(1931,869295894427861149),(1932,309519165997612324659009060904),(1933,869293696008708268),(1934,869296445190447279),(1935,1058472370632253579),(1936,828762948495466634),(1937,100615985512595),(1939,9298249001915302977622),(1940,8855414554161495736464),(1941,13355924648408021327914),(1942,9298244509318241714317),(1943,255042247670909146303851315217),(1944,8966135550450710519986),(1945,7084274891266051932299),(1946,7932924208294122405951),(1947,4464634533976249663520),(1948,1103500670391722134),(1949,37783396497475194570670109),(1950,963879732268687506),(1951,1058442681200779430),(1952,74962256293718160435437736),(1953,1085473625417834557),(1954,9187577545228230860983),(1955,1135041812513841332),(1956,9298249016208954138736),(1957,2250736989464842010634),(1958,1139543212782157992),(1959,1121502422705234089),(1960,5111783788315420822729688700616904),(1961,113648177709826065356980280),(1962,114363102191751),(1963,2596457948433337590067966704353297),(1964,34155253821948813988233265),(1965,8006783231187345358982),(1966,1585333595462426656),(1967,36574286196909029418336273),(1968,232756605441688001758707834902),(1969,136903225057464),(1970,589408939551916238715074419685468548579342),(1971,968375087236792467),(1972,1040432681274720431),(1973,114363102224523),(1974,623997044361371742119478616244),(1975,5111783787408689352836095596200105),(1976,76171514217785310546690228),(1977,9298280542513306992820),(1978,76171514204268461733347497),(1979,8523364137141049614495),(1980,9187536996336896696491),(1981,38689094571379048176926734),(1982,75264635255001721230229672),(1983,10603733055),(1984,869298093786661009),(1985,6936696433977169379421),(1986,222659493994568),(1987,1012749804811233951241069928488),(1988,224308761436232),(1989,828762948831068275),(1990,9150666051479267565734),(1991,34457559077345613054541851),(1992,129204428857483),(1993,1914089222441812010),(1994,106390084321064235808587793),(1995,7674741847757318922380),(1996,100617126535303),(1997,74961296599082992044326944),(1998,120410483581067),(1999,4612172455569883889693),(2000,12470512453119216607250),(2001,10671538203),(2002,41875022812958481059721096570331447328),(2003,963870386218524806),(2004,127005405601961),(2005,1121529912375124149),(2006,4612194959272288952337),(2007,1121502422235340957),(2008,1751930493697449994),(2009,1085473625216540847),(2011,38689795615217738617978897),(2012,891425031574052344718489354278),(2013,1085495067438227601),(2014,106390195037557475152355401),(2015,14020102025498824761404),(2016,9298276009773467353244),(2017,9335174032310597722319),(2018,1823983689688825871),(2019,9187564032777598115985),(2020,127005875372207),(2021,623997044361407791257462661287),(2022,13651108587333000773682),(2023,626472924366146514227314466984),(2024,5030644245472993602326812893094028),(2025,1010267275345448851108805279782),(2026,7261399777570449922909246547361830),(2027,103916131229862),(2028,8929052894624254124201),(2029,9298248970029465772060),(2030,111830250545370408986271794),(2031,1135043460169924701),(2032,510079053478241298186129104918),(2033,32039633637626512138633243),(2034,58491062362196453627813099030715228192),(2035,11812519982),(2036,792320313167227027617246085137),(2037,792320313167227027067490271249),(2038,7121271969352598683805),(2039,27203745666519785963405327),(2040,1121528813870096557),(2041,7600923328665922953231),(2042,1035907085978181711),(2043,981897974504890385),(2044,7139947984606919054667196987080721),(2045,1121530462466654392),(2046,1121528812259319953),(2047,96218878656657),(2048,981863889644429391),(2049,100617126535337),(2050,34155622684767196247613472),(2051,70126220951324129169359015),(2052,38689094625429389993836575),(2053,21269980674613375623865864887892107311),(2054,38689795660253736032665632),(2055,1135039062123348061),(2056,1135026962529230864),(2057,74962256293718162583109782),(2058,435611611727694491975387501541289779003406),(2059,1121528813870317752),(2060,129660651740331165289259022),(2061,63140926257732844179407098236942032968),(2062,38689094625423892435697690),(2063,4612104892779514535976),(2064,1139547609419653304),(2065,8929273571555952459945),(2066,13872496536164938293303),(2067,8855491110951476633678),(2068,38689094607410594176286752),(2069,9298244509318241558704),(2070,62265509457793127219978262),(2071,1121529913448792245),(2072,864776894657339423),(2073,864776896603971648),(2074,9335174030110903369933),(2075,1085495066230128813),(2076,108203104088588605979025455),(2077,12323073616215009779759),(2078,113260301246479),(2079,1139516821281800360),(2080,86446239585457752233992206),(2081,9663946783),(2082,1080963428250927248),(2083,911200037070355696843114283038),(2084,8966135552649935339698),(2085,21269940077604099968131356162317869085),(2086,1085473625686343853),(2087,316941062101426246076518809617),(2088,35559769871170488427655411122076639254),(2089,38689795615215539594723345),(2090,337596332612828941804164855476438935265302),(2091,8892199941622528721052),(2092,136353266999374),(2093,708167594758280229207079641102),(2094,38689795615215540735819808),(2095,871584748658430967627545018400),(2096,1139547609419407541),(2097,869298093786652817),(2098,594273483849931491017683877920),(2099,10470162465),(2100,1139516820207952017),(2102,138555109113945),(2103,614080524478497575416338300960),(2104,5111781304271993538207556452081695),(2105,623987672012961319271816216608),(2106,1135043456009175133),(2107,1135020366264770638),(2108,7140032164530180769847047917076512),(2109,1135039057962598493),(2110,7140032177226632345231824473800736),(2111,138552827412569),(2112,1121502421430018193),(2113,869295894964707473),(2114,869293695404581009),(2115,871584749913088787816691499040),(2116,5111781304274059573543811921985568),(2117,10604380193),(2118,1544941102841017154206083125952141276944003600709685862422),(2119,113260167282721),(2120,1135026962529230881),(2121,131951865233441),(2122,72543149938048244128399393),(2123,1089975026022015142),(2125,869295894427836561),(2126,515045622976673121036795363359),(2127,1103500120501665942),(2128,69521167673662056447795350),(2129,708163965619214805519760089110),(2130,74055192922060975312060616),(2131,5030631857609603232124334202404896),(2133,616567892894588970784754426024),(2134,874051561793417684244331094048),(2135,66498041350774506225090708),(2136,4462608013275502650943363647438992),(2137,2810231495004106035709382932643012714741227552),(2138,343045836792493412562180533769899012907040),(2140,5821675543921887119475790028931104),(2142,8597223188074167853206),(2143,1085495066498629805),(2144,41210956502043482504298924638609924246)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2398858,get4 s2398858 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2398858 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x90c1df8a710371 0x25545b088b094e3 0x26225b0c95b124e 0x11142ab84650246) (w 0x32b4209805b167a 0xb6460085130a0a 0x38c0db86431d8e 0x241c621890c8827)) (q (w 0x2140b78767150a 0x104c7b685d311fa 0x426c0ac825d16c2 0xc450e800914e2) (w 0x298c47f8f6718da 0x6ec1988243177a 0x2d0401086e90b6e 0x375c004415981c6))) (q (q (w 0x23fc7b383c10042 0x8446d86e902b2 0x6141218b41177a 0xcc407180a5103e) (w 0x26c0d18dfe82b3 0x185430683bf00b6 0x17447868009195a 0x104e3738c010662)) (q (w 0x118455d90b902dd 0x104c85582970cc2 0x23fc08685070dce 0x1b540718a630486) (w 0x104e60085130662 0x16943b3c4711111 0x1d8c3ff88fd11b7 0x19842308abb02de)))) (q (q (q (w 0x141c2e890ab052e 0x144c20985b711fe 0x32846858c010daa 0xbf415982cd05a2) (w 0x298c19881590186 0x38c052881f030a 0x265c84688fc82b3 0x420a209c18514c6)) (q (w 0x104c7b090b504ba 0x1b9c300899711fa 0x90c17f8bbd0376 0x56447f810d020a) (w 0x104e0c2881f01c6 0x18060c288d720b1 0x6144cbc9c70711 0x28744a28e70943b))) (q (q (w 0x298c209832b0dce 0x104e0ac80e3030a 0x40b250eca632145 0x178c5a44a7181c6) (w 0x24ec742888f1e4e 0x39922f1c185127a 0x196c1c583911b82 0xf0467384610cc2)) (q (w 0x38c40f8a630bc6 0x192c2dc80a50b6e 0x191c206845a967b 0x199c1c585c7047a) (w 0x2cf424582971f76 0x56405286e914e2 0x39ec2a78a1a967b 0xf046738d450a16))))) (q (q (q (q (w 0x2cf453886e911fe 0x207c12182ff177a 0x29420985b702b2 0x16e470185e28827) (w 0x2d1c44e45e38b6e 0x5bc03b88991136 0x14ac827889a9133 0x25144e38898967b)) (q (w 0x2266071818514c6 0x268c2328f9708b9 0xa2c004841700b2 0x251453181b91ce2) (w 0x23fc082810d205a 0x104c184832b1132 0x38c052881f030a 0xa5c4cb441382b2))) (q (q (w 0x2266071818514c6 0x41dc2d2846f20f5 0x1ffc8438601138f 0x6145318a1d0ec6) (w 0x117c20c800896c3 0xefc04d81a316c2 0x90c47f810d1132 0x3b1c0ac80e3103e)) (q (w 0xacc17e8fd7071a 0x104c17c80a50186 0x23f430088da9133 0x2aec0b787630ffe) (w 0x1806071818514c6 0x217446dc13f0aad 0x11841db85090012 0x16842d2855908ca)))) (q (q (q (w 0x4344d08b3d0186 0x18042f186e920a2 0x298c3259057052e 0xbe4071881f030a) (w 0xacc17e8fd71d8e 0x41c22f1c0a50186 0x434004902d1f3a 0xefc47f809b0346)) (q (w 0x3b1c1c688990bc6 0xbe417e82b31fae 0x38c0ac84130186 0x566052881f0486) (w 0xb3476e85e91ed9 0x350485044138662 0x198401288ff08c2 0x3c546008f0d1c22))) (q (q (w 0xa340dc82d10556 0x90c37384131942 0x104e1988301060a 0x14447fd84ed0d71) (w 0x31c05e80cb215e 0x3db40dc82b30b8e 0x3f2c62083bf034a 0x178e19883050602)) (q (w 0x23fc2978b770a21 0xaac78a8c010b8e 0xcc4180830505a2 0x32c28888fe8c03) (w 0x18047b682b30b8e 0xc0418284131f96 0x3c547b644138662 0x2aec51846018662)))))) (q (q (q (q (q (w 0x97414b866108c2 0x9415982cd1942 0x298c12187c7000a 0x26c22248998376) (w 0xb343218ca11a16 0xacc004805b036e 0x32c2a7854b195a 0xcc418085110a1e)) (q (w 0x7642e388ff0dd2 0x180444c8fcb0bc6 0xcc418083050826 0x37041c5405b8486) (w 0x1dac82d824d04ba 0x2aec83e880b0e7e 0x3792209c18514c6 0xaac47f8b7d0782))) (q (q (w 0x32c5be454b8602 0xc042a582b311fe 0x37ec565454b8dce 0x774012846111fe) (w 0x16c12184130a96 0xc140dd881f014a 0x14422a5c6e702b2 0x23fc85f80cb0f42)) (q (w 0xe2c16681b90566 0x29402d854b052e 0x5641808305103e 0x3b1c12e8a308a97) (w 0x6ec1808a63059a 0x6e22f1cabb060a 0x77428885c7217e 0xacc47f8005097a)))) (q (q (q (w 0x16c12184130bc6 0xc140dd8301103e 0x339a209c0a502b2 0x2420b8a1b0cc2) (w 0x366c0ee45e383b2 0xaac76388ff0bc6 0x178e2db8243059a 0x1425e8b7d03b9)) (q (w 0x1ba42f182b311fe 0x12f618083050486 0x77428885c70cc9 0xd8400280cb047a) (w 0xe2c16682b311fe 0x12f4209829718fa 0x90c18083050a96 0x104e40f80a502b2))) (q (q (w 0x124c2d286a32159 0x29dc3338b7d08ca 0xe740dc828d0c72 0x14341f285130a72) (w 0x329418380cb0a22 0xcac37388ff14c6 0x2940ac805b0826 0x124a25ec81f030a)) (q (w 0x31c43338241087a 0xa3431c83550402 0x1dac82d81b9049e 0x41f455d880b0e7e) (w 0x137c565454b94c6 0x2df41e084610a1e 0x2c646fd84c68bc7 0x152c2f181dd000a))))) (q (q (q (q (w 0x2722a5c1bb0486 0x83c31c82410706 0x16614b81b900b2 0x1e841cf84b70a21) (w 0x18e43338665091a 0x7ec02c80090372 0xa5c19581d9091e 0x83e31c81b880b3)) (q (w 0x152c14b805914ee 0x16c37388ff097a 0x61440f80a502b2 0x24e202cc4130656) (w 0x24f449d8e85168e 0x16dc701841a8483 0x1ba422c85568837 0x106c5868c310cd2))) (q (q (w 0x139c1ce81b9051a 0x144428683e50a72 0x1400380c70196 0x19a220dcca5060e) (w 0x12cc24985110b8e 0x6e414690c1073a 0x123e2db8c690bc6 0x171c2898d4918e5)) (q (w 0x430425985110a1a 0x123c2db8a630372 0x123e195841b0dd2 0x2c641468b750a1d) (w 0x77461881b9004a 0x164120841b091e 0x90c20983090656 0x2940ac805b14c6)))) (q (q (q (w 0x42d202cc185103e 0x11fc48344138d46 0x26842d085a52022 0x144c37390730d46) (w 0xc240dc82410a1a 0xc1418382ab0196 0x56402d8a63194a 0x1640c2881f014a)) (q (w 0x3a143ed89308483 0x68c859448f927a 0x298c1958ed1071a 0x6e4248823a8927) (w 0x7c4f68539073a 0xacc06585110a1a 0x104c0dc401f8602 0x1640dd8bb50926))) (q (q (w 0x207c052815900b6 0x261c50d423b830a 0x143c6a284df0c2a 0x123c11d8b7d0782) (w 0x56402d8a630dce 0x1640c2881f014a 0x3c9c4d7423b8482 0x24ec74289371266)) (q (w 0x25845a3895c8827 0x16942379076891f 0x40f412644938b42 0x271c2d044bd94c6) (w 0x97425e87831402 0xb341c6838b0346 0x90c19583bf0602 0x124c2479074897b))))))) (q (q (q (q (q (q (w 0x137c5bb44938b42 0x942098b190a1e 0x90411d81dd000a 0x56402d8a630486) (w 0x8ee02c881f014a 0x16c02c894520c9 0x61440f80a502b2 0x251425e424194c6)) (q (w 0x429c18281bb003e 0x56402d80590486 0x298c0c2881f014a 0x12f629590748827) (w 0x1a8c4d090870926 0x104c184832b0372 0x207c0ac805b14c6 0x90402c80a5030a))) (q (q (w 0x104e1e090128483 0x8ec47f85b70482 0x2940ac805b00b2 0xefc76c423b903e) (w 0x38fa120c301060a 0x123c4d1899f08fe 0x251412083091216 0x207c0ac805b14c6)) (q (w 0x90c02c80a5030a 0x15bc78142418476 0x260c4cf86c91fb6 0x237445743bf90f2) (w 0x15bc48644939fb6 0x21e44c189070926 0x68c4d0890b0b42 0x143c1668513071a)))) (q (q (q (w 0x77400280250566 0x90c0c28301060a 0x41d41df848e8927 0x26844a283bf8b42) (w 0xc2419581b90d46 0x23fc11d82410926 0x298c0ac805b00b2 0x166052881f030a)) (q (w 0x2fd464c8d911435 0x339c6a289b11cf6 0x2202dc5fb0782 0x5b20accca503b2) (w 0x1cf439f824f007a 0x8ee03e89c50e22 0x3842120c7db128d 0x15b2247cca51eaa))) (q (q (w 0x35243344493836a 0x298c74881f50a97 0xa4c05281b5030a 0x241a2b6c059065e) (w 0x271450088890b06 0x15b40c28a6307ce 0x14322b6c059065e 0x29f40718e1113a6)) (q (w 0x3a94626889b00ee 0x90c74881cf03ea 0x144c1978493036a 0x14ac1978a6307ce) (w 0x2940c280590ada 0x235c580899e80b3 0xf9e17d85fa814b 0x269c44b8e3f11b9))))) (q (q (q (q (w 0xcbc249456d9136 0xcbc0da8f6e8bc7 0x15bc77385a08c2b 0x1e0e4b28957116a) (w 0xf045fa84e318c9 0x24c61e0850e9133 0x1c224abc3572099 0x1ffc2d0855916be)) (q (w 0xe243b287631306 0x415c1c58d090cba 0x40fc0de85d314c6 0x178c03289571216) (w 0x271e032890a930f 0x261c4f6c309135a 0x174c36e8a6301c6 0x31643844987837a))) (q (q (w 0x3b1c16890570cba 0x255c18081b906a6 0x261c4f681bd0bd6 0x298c2f181bd0ba6) (w 0xa5c1c445eb8dba 0x30c15983531d8e 0x7d4334498781c6 0x90c5de82ff0526)) (q (w 0xb40d680d693db 0x12043ec87430e9e 0xf6c26d814d0152 0x27b4184811f023a) (w 0x29f403b8081130e 0x192c07188d71726 0x271439e8757084e 0x6f2016c46514c6)))) (q (q (q (w 0x3b1c16887090cba 0x7d4242414d86a6 0xacc00281dd0526 0x6b61808305029a) (w 0x6f44e385d31359 0x156401681ad0612 0x90c2f58b491346 0x61402c86dd14c6)) (q (w 0xb40328944805b 0x2cfc454402d80b2 0x6b64e1846f1246 0x121640581231ec9) (w 0x69455d85a500ba 0x24fa02eca631c4e 0x22da2f5c8af167e 0x24b44af89472096))) (q (q (w 0x143463f85108e87 0x241c6fe88888e9f 0x1624a3c90b1206 0x302481049878dba) (w 0xf044da49c7898e 0x271c5fa852f13db 0x271e37088ff020a 0x124c4e3805b11fd)) (q (w 0xf9a4e3c6df0b6e 0x16dc4e38331065e 0x16440f8a710dbe 0x16921f3c987005a) (w 0x1d8c3ff85a1035a 0x298c61b8a1d1a12 0x1a147a284c6835b 0xa2c0d249c78196)))))) (q (q (q (q (q (w 0x2f46508d0b00c2 0xacc0dc8701018e 0x32b42e38cb90daa 0x1b844e3850d0a22) (w 0x23fc18283010926 0x261c02c881f1437 0x41744904a3187ce 0x13843844921926e)) (q (w 0x131c0db83530c8a 0x32c34282b31c7a 0x6dc1a98e9294e3 0x31c8588c409603) (w 0x2c0415981b9003e 0xe7427484eb09ce 0x124c36f850d0e9e 0x29c200fc3050602))) (q (q (w 0xc04518801f0dc2 0x23fc1f389870486 0x207c01680590dbe 0x140c73485ca803f) (w 0xe3c04f805c9463 0xd5c384823f0472 0x124427284e10372 0x1760ac8e3d098e)) (q (w 0xe7c3208b970e11 0xd5c531805d096e 0x28c464c8dd30372 0x7ec0dd86e10656) (w 0x16dc19885fb03b2 0x58a02ec32f0dbe 0x69455d85a5090a 0x8e41c7809f1c4e)))) (q (q (q (w 0x139c2488709047e 0xf94572839d09d6 0x17428685110e9e 0x7640fd81b906ae) (w 0x16dc53185fb0376 0xcbc198832b0dbe 0x207c0c288ff003e 0xf9c02c8987005a)) (q (w 0x17620988fe803f 0x56636f85b71436 0x7c0ac833100b9 0x261c2db881f07ce) (w 0x7e01680590dbe 0x319412e8f611d0d 0x38c0dd85c71942 0x1b8450d8e910e02))) (q (q (w 0x313436b86b10d5e 0x1760c289450a26 0x17602e83311289 0x1b8436b889911fd) (w 0x7ec02d8e8483f7 0x1b7c2db849302b2 0x16c20941598a26 0x564198832f1d0a)) (q (w 0x1b7c2db801f00ba 0x261c0168059103e 0xc044e390a0803f 0x17637081ad01c6) (w 0x38c1808a712141 0x17436f86e11fc2 0x2142ea892480bb 0x1d0c82d89c3135a))))) (q (q (q (q (w 0x2d2439e8e270d46 0x6e437089c51346 0xc241958331065e 0x176531892100ba) (w 0x7745de80050565 0x1b5c3588e9103ea 0x1f545d34159989a 0x235c23789c501c6)) (q (w 0x25f47429059010a 0xcc40ac41ad8a26 0x90c02e8513035a 0x16440f818514c6) (w 0x17600f8987005a 0x2ef485586b10565 0x7bc3808ca0835b 0x6d40fdce911ca6))) (q (q (w 0x29f20d6c105035a 0x1eec39a80e70102 0x11e44848679099e 0x2d2411d88471386) (w 0x32841ac8b9f1346 0x29c0ee86e103de 0x1a1420f82b3164a 0x394c65686910d62)) (q (w 0xc04182829f0376 0x6140ac88ff035a 0x34445241ad8486 0x11e44d784d90f76) (w 0x20482a89c30bd6 0x265c5c98a7d1a12 0x3464d18b49084e 0x7bc1c583590f9d)))) (q (q (q (w 0xc145388b2503ba 0x1b8406880e30602 0x90c36f88ff1692 0x2512068c185035a) (w 0x90c068851302b2 0x2b9479c86b681a3 0x6b60d1815e82b3 0x41544e18add0bd5)) (q (w 0xd640d6423b9692 0x265c09180cf0476 0x27143ab8b93023a 0x6b60c28b490ab2) (w 0x31c05e81630f9d 0x6e4002823f101e 0x24ac2ac8709091e 0x1b840d680e302b2))) (q (q (w 0x23fc4d18b4908ca 0xcac1848243030a 0x25140688331065e 0x7c02e80d10662) (w 0x16440f8a63130e 0xcc4668401f805a 0xa4c2f68a96805b 0x7c45e40598366)) (q (w 0x1a4419f8d06803f 0x2a1451f86f5160e 0x2c5202ec8051002 0x1b52068c0230a0e) (w 0x8e414d41598d02 0x8ee0948900835b 0x17a462643e7914a 0x411416c8ca0890b)))))))) (q (q (q (q (q (q (q (w 0x41d47db889a8923 0x395474845eb92be 0x1d0e2ea8ade8cf3 0x2ef240fc02503b9) (w 0x188472c48999db6 0x225644e8895112e 0x25744aa8f49153d 0x252c3498a489243)) (q (w 0x261e4a68953129e 0x35424cbc47f1625 0x18844354a1b84ce 0x7440fc85cc9463) (w 0x1ffc69b8fa49493 0x11fc83d4a719332 0x215c5a489a30ada 0x3eb449e4a9f9332))) (q (q (w 0x146c44789371156 0xe3256fc6bd153e 0x2c060cf8c051c5a 0x2c563718059003e) (w 0x1214786802d19ad 0xab40dc402d8dc6 0x2cf60858301164b 0xc1485f868b2179)) (q (w 0x2cfe0858b3d0602 0x1b9458a90672111 0x7c3718059167e 0x9c5584b15805a) (w 0x16a4067860b0236 0xfe4356868f09e6 0xe844f38463073e 0x13fc004849b094e)))) (q (q (q (w 0x38c0838bc916a2 0x303415b82ad0602 0x208c3f1880b0eb2 0x1ab60cb8f5d0ffe) (w 0x126c34589cd1791 0x1a443338acb09e6 0x174c1c586c3047a 0x3740dc90bf051a)) (q (w 0x16043bf8d310d5a 0x3d7440189831602 0x23fc48581970abe 0x243444489051202) (w 0x2cfc7428535162a 0x30343728059005a 0x6e2016c6e3003e 0xe441aa868b8526))) (q (q (w 0x1ab60cf8c05071a 0x1b9433388ad0fa1 0x6e41468ca1047a 0x1ab44f782ad20ce) (w 0x1f4600f802d0486 0x2736001814511c1 0x428418284bb03ba 0x12ee5388c0d0216)) (q (w 0x17e484490bf1679 0x1f4425d8d310dca 0xb435690670486 0x6cc56244bb803e) (w 0xe9c0198b688fa3 0x2f2427f8009075e 0x5121d3c0e3020e 0xc140ee817b0006))))) (q (q (q (q (w 0x1f8c65688ff074e 0x35d43ff84830c4e 0x119428985a30efe 0x1a0433389011802) (w 0x15bc48189050dca 0x8f419f88a5121a 0x30340dc828d0716 0x1ab44f782ad0fa2)) (q (w 0x29dc00f82430dc6 0x6e4146838b047a 0x27bc15687d10976 0x90c01686ad20ce) (w 0x18346b4402d803e 0x14cc7b183e515e6 0x3c3430084e90216 0x42221d3c4850bd2))) (q (q (w 0x7c1d383e58dce 0x137c0658b768977 0x1ab61e08b7d0a1e 0x12ec085830120de) (w 0x178c58088ad20ce 0x7c01683a70dce 0x18bc41083948977 0xc841a686f50e6e)) (q (w 0x35fc51f89830652 0x1a4c40088031e76 0x242448589451eba 0xe9c25d890d114a) (w 0x1b9c5809067115a 0x7c2dc864b0bfa 0x14ca1cac02d0bc6 0x326c30084e90a0e)))) (q (q (q (w 0x12142f48f0d1ad2 0x1cc22f43a78b6e 0x155c206839e890b 0x1ad405e80cb09e6) (w 0x5040808b450602 0xfdc2328559090a 0x14d453889a31692 0x419c653802f1d0a)) (q (w 0x7c2f186e91602 0xbe0168395074e 0xba05ece0f02f5 0x7c3748ca71e12) (w 0x46a017c02d072a 0x2540a7817b01c6 0x2bfc015847b1c1e 0x1cdc1c5882104ba))) (q (q (w 0xd343a587591306 0x200c1948321067e 0x3d7479d8d7f1016 0x242c4a2856f0d26) (w 0x243444488a51212 0x2c0483383a7005e 0x329c2f183950dd2 0xb4325801f0b72)) (q (w 0x271c24790a08057 0x20dc47e402f8216 0x242448088ff0b0e 0x294401788891206) (w 0x144c33085a10ffe 0x22b41c58c010daa 0x30141668a7920ce 0x185444c8bbd168a)))))) (q (q (q (q (q (w 0xac016801f0486 0xa4c44c402f8dce 0x2560cf8c050722 0x22640ee8b451399) (w 0x3f7208dc10b060a 0x240448588ff10ea 0x16843ff890d1212 0xa7c563811b1d0a)) (q (w 0x25483389ef115a 0x7c12186e7005e 0x3b0a017c02b005a 0x121208dcec10ade) (w 0x268a0a7c48f020e 0x4282190cb490236 0x2952194c10b1622 0x240c47f88fd00f6))) (q (q (w 0x53c19483211112 0x1b5428986610dd2 0xe2c1688b451802 0x27bc5638899059a) (w 0xca600f8243012a 0x419c19084bd20bd 0x268a190c9990ffe 0x53c2328bef097a)) (q (w 0x53e83383210dd2 0x15bc3498c5f1eb9 0x2294484890b0b56 0x53c48689051206) (w 0xa7c44c8b450652 0x25483389ef158e 0xbc016801f0486 0x1a24524402b8056)))) (q (q (q (w 0x31040e883911796 0x7c0cf82430056 0xbe3108d82805b 0x22ca04ac51d126d) (w 0x24d20a7c88108fe 0x15bc7ab41d18a3a 0x2414452890704ce 0x419c194c90d1112)) (q (w 0xb601586e3005a 0x266441c8743120d 0x241c0cb8e34872b 0x242c1ca890d120a) (w 0x1b8c0ac89031112 0x2f2c182810b1d4a 0xe4462081f903de 0xac016801f033e))) (q (q (w 0x147447f402d8486 0x268c5d0814e82b3 0x22748298960872b 0x22aa1fbc395074f) (w 0x99c017448f8a3a 0x222448289071216 0x1b8c194402f921a 0xb6015802d20ce)) (q (w 0x3102109c9b70425 0x67c60283911e16 0xb4015801f0486 0x18044e390bc8653) (w 0x12ee0858301060a 0x7c25d815920e5 0x12ee194802d20ce 0x42c18086ad0641))))) (q (q (q (q (w 0x1b9c25d8329003e 0x1b9c45684bb1f36 0xe2a25dc32920ce 0x19e44f79045059a) (w 0x2a7c29585ea897b 0x90c25d84bd897a 0x419c016802b003e 0x124436a44bb8652)) (q (w 0x25142d645879eda 0x19642e985871216 0x99c0938805150a 0x2424483856f08fe) (w 0x90c4868889114a 0x220450d88b28bd7 0x227450d89608c03 0x562300c6011742))) (q (q (w 0x1ae42e384e31ae2 0x144c36b84911d22 0x90c2c385d30c02 0x17ac25d85b720ce) (w 0x1246016802b0652 0x23aa1cad0670729 0x22744b3896108fe 0x1ba21cad067072a)) (q (w 0x12441ca8e851e12 0x17ac25d801f194e 0x12f4015802d0652 0xb419490670bd6) (w 0xae00f82430056 0x2f846068f0f02f1 0x17bc299402d8342 0x331436a8a6909be)))) (q (q (q (w 0x22b44394329855a 0x5145f88b80872b 0x424c1ca908f02ee 0xe564568e852112) (w 0x229448286211f3d 0x1b941ca890d120e 0x1b8c08583291d0a 0x3f5c16c89ef0602)) (q (w 0xa2c14b8361055a 0x90c1c68391067e 0xac0168c0d0342 0x7644b4402d803e) (w 0x2f8400443298012 0x6847748c390923 0x12f600f802b0977 0x19247048d291add))) (q (q (w 0x1714299839d0012 0x1b5c36a810b0bde 0x3f5c16c8ed113de 0xa5c1b08213059a) (w 0x30e468583910516 0x22da109c1a11e0a 0x64445c88b510d2 0x161e4568e851692)) (q (w 0x23fc452870f1201 0x161c48689091216 0x2470481770246 0xa2c1b08ed10216) (w 0x30e41c68391067e 0x12f410981a11e0a 0x90c00f802b005a 0xb608581788057))))))) (q (q (q (q (q (q (w 0x22109d0951691 0x7c0cf84bd9dd2 0x17160cf8be08b0f 0x17142c3819f1871) (w 0x13cc1cf4587803e 0x27a4334868716aa 0x1b1c2e986910b9a 0x200c4c1890b0d92)) (q (w 0x1b9445685810b42 0xe1c2c390670612 0xac19885351d0a 0x1bec0a58cd28b8f) (w 0x24043ac8a3f023a 0x202c400890d114a 0x187c40b85a107f2 0x29dc45690890372))) (q (q (w 0xcac18485c70dca 0xe1c2c39067065e 0x52e01583311d0a 0xac19886e3005d) (w 0x3745f9814b005f 0x42c08082fb02e6 0x161c195801f01c6 0xf7c3d8414b8056)) (q (w 0x48410283ff01de 0x33c3038605023a 0x12e434784f30b52 0x1a7405382af1596) (w 0x243400489010efe 0x199430f890511fe 0x1b1c2e986910cd2 0x208c4c1890b0d92)))) (q (q (q (w 0x202c3ff88030eb2 0x419c74285350b42 0x4122090c581115a 0xc1c288874f0b92) (w 0x2415784bf1a32 0xcc418486e50242 0x52c01583870b0e 0xabc00441218dc6)) (q (w 0x90c09081dd060e 0xbc0a5802b065e 0x5ec76a84f28243 0x19a4480877f1596) (w 0x1b2436385d30d22 0x168440189831216 0x7c37288ad0b02 0x52c1c390670612))) (q (q (w 0x161c090800701ba 0x14d474286e30656 0x242a06ec02b0662 0x1b9445681218e0e) (w 0xcc400f80dd0462 0xbc015858720ce 0x5ec372814481bb 0x37408380050006)) (q (w 0xe3a06ec587003e 0x6e40a5c28d206e 0x242c36485d303bb 0x3a142d088031306) (w 0x7c372802d115a 0xcbc198832b0612 0x374015858720ce 0x1b24485402f805e))))) (q (q (q (q (w 0x167406ec8031306 0x8f42e9866708ca 0x421455088ad0296 0xa5c63583091d0a) (w 0xcc419586e5005a 0xbc0d0802b065e 0xfbc0184535803e 0x5e204ec09d0142)) (q (w 0x6841f7cc3917e6 0x35d22c3c01f005e 0x418c0c88621067e 0x243448388a5120a) (w 0x161c00383950372 0x1b940d0832b1d0a 0x1b8c00f802f0976 0xac198832f0a6a))) (q (q (w 0x7c01781a1005a 0x10c6bd809c805f 0x2c0a1cac00902ee 0x268c42b907508ca) (w 0x3cea25dc9991692 0x242448588a50d26 0x3a1425d4535921a 0x7c0cf8535070e)) (q (w 0xc24198802f02fa 0x329c05e45878056 0x3742d140bd8216 0x11942e98945115a) (w 0x6e431c86670cca 0xc242c380bd0dd2 0x5f419783310656 0xbc0cf802b070e)))) (q (q (q (w 0x25141fb40bd803e 0x67c29a80bd01bb 0xcc4017817d003e 0x376205ec02b0612) (w 0xc843ca8b190e76 0xcbc19582430836 0x14d405e85870216 0x7c0cf830902fa)) (q (w 0x83c0158331005e 0xe1c197832b14ee 0x3740158331017a 0x7c0be819f0a6a) (w 0xbc01583310612 0x3761aa8a5c817b 0xc86197832b0372 0x3a140dc828d0975))) (q (q (w 0x419c29a832f0656 0xac1848331005e 0xb401583210837 0x124225dc01f017a) (w 0x14d41fb44919dd2 0x3a1425d849120ce 0xc2400f8ca7005a 0x2f4017802b0662)) (q (w 0xac05e8320805f 0xbc01689470836 0xcc4184801f017a 0x10dc29a402f8056) (w 0x6840808178817b 0x30e41ca801f005e 0xcac197802f0342 0xfd2017c02b003e)))))) (q (q (q (q (q (w 0x1b7469841ff83fe 0xe560858f348643 0x2b0a1fac2431109 0x163c31443f78b26) (w 0x12ee0ce8be08837 0x36229ac32d1e29 0x6d47ba40d9836e 0x171e39189c08b0f)) (q (w 0x2e422e4c7151929 0x1c6c72c45eb8b12 0x18062c28f948bdf 0x3faa30ac365151d) (w 0x1c747de462986c6 0x1ab60858ed68c93 0x3d7a35ac1971319 0xdac5c646b9832e))) (q (q (w 0x16562ca8a288e1f 0x263a3a1c36915c5 0x1c846a8474f8e3a 0x205e1b18b048f2b) (w 0x30722c5c7250b15 0x1c5c16048378e2e 0x165e2cb88d68583 0x402a3f3c5850fcd)) (q (w 0x161450445938b26 0x22e62c78f7a910b 0x14a46bca191a71 0x67c5c44053831a) (w 0x3660cf80d8831b 0x171a4c6c36b1761 0x1c742f545c786ca 0x16262c486488bd7)))) (q (q (q (w 0x3efa324c36b17d9 0x163c730498f8e2e 0x27061f58cba936f 0x2eea4e3c7212019) (w 0x1c4c4de49cd8e46 0x205e38f8816937b 0x162a4f2c71513c9 0xa3c7e3458b86ce)) (q (w 0x16162c2883693cf 0x165a160c1950581 0xda42c9459786da 0x20de0c088848b27) (w 0x114a2c7c58f1835 0xe6c24b488588e2 0x257c490894c892f 0x15b623f856c9243))) (q (q (w 0x6e24f4ca8908c1 0x11fc78349ef8466 0x2d244d189c3029e 0x24042c6877e829f) (w 0x16843ff88ff1212 0x24243c289008b1b 0x1ffc24a8e7b0fc6 0x1f3c2db85a10b1a)) (q (w 0x411474881ef1132 0x1f3c2c6477f8486 0x1b843bf81bd0cc2 0x3a140d0819f02fa) (w 0x1636017838b003e 0x1dfe4838cf51111 0x163601786df0b19 0x99c3c2c5d50f29))))) (q (q (q (q (w 0x241c481890b1112 0x28260dc84931387 0x1f8c3f788751d39 0x24043e78f5d0ffe) (w 0x23fc48189091216 0x2d22514ce85120a 0x3a1416f8a290f9e 0x282437085b7171e)) (q (w 0x3a142c6835306ae 0x5f400f819f0342 0xd5c1a981b9005e 0xba2c6c02f0b1a) (w 0x178446c4a298dbe 0x1ae410d86230bbe 0x6e413389a50f2a 0x241c484890b1112))) (q (q (w 0x1b840a745df920a 0x262a35cc5df0bc3 0x1b840de87cf0ba6 0xcbc19586b91216) (w 0xbc514858d0612 0x3a140d0819f02fa 0xa44504458d803e 0xe341ab83530722)) (q (w 0xd4c0dc802f0b1a 0xbc2c6838d06ae 0x2e6c14890668d73 0x3a1435c81b90722) (w 0x7c1c6835306ae 0x1c2235cc58d005e 0xa6c0d682371fa2 0x1b840a78359071e)))) (q (q (q (w 0x90c2ef8b490ab2 0x6b683481b8829f 0x22220a7ce85029e 0x12ec004429b832e) (w 0x53c0d6829a8bbf 0x1ae4184832f0656 0x1b7c2c6802f003e 0xd4c345414f805e)) (q (w 0x6b61c689570722 0x6b2345c32f0371 0xbc2c6814f1d96 0xbc2c6814f14be) (w 0x6d424981fa829f 0x9220d6c0650662 0x23f403d84530c06 0x1b6c3578533195e))) (q (q (w 0x174c39f8a510daa 0x11fc50d880b0ffe 0x241c444877f0b06 0x1942db81a1120a) (w 0xe2c12e8e910376 0x6b444c81b906ae 0x53c198801f0486 0x3b1a0d6c159005e)) (q (w 0x6b20fdc353208a 0x90c0d081fb0dbe 0xbc0a78065003e 0x3a440f781b8835b) (w 0x342c1c8835306ae 0x5f40d642498662 0x53e017814f0492 0x223481483a90961))))))))) (q (q (q (q (q (q (q (q (w 0x268c213888f1126 0x6b64e287eb1692 0x1532124c2911cfd 0x1b740a744b18656) (w 0x5f44e1414f805e 0x38ea2a6c01f0342 0x16361598007018e 0x329c2c683950bc1)) (q (w 0x7ec0cf817d0a9a 0x7c017814f0342 0xbc36e89450486 0x6d419790228a9b) (w 0x3a0c85045e19862 0x17840de46038602 0x7c085854d0dba 0x143a2f0c02f029e))) (q (q (w 0x5343d08e3d1c86 0x255c1828f010372 0x1b840cf810b0602 0x5360de86dd0bc6) (w 0x1e842878d890a21 0x534195858d060e 0x1b740de8ca70412 0x42c017854d0bc2)) (q (w 0x16320a6c01f029e 0xcc418082b3000a 0x68403281fb0216 0xbc121814d0dba) (w 0x53c016801f029e 0x211c2ff401f803e 0x1b9c480402f8fe2 0x53e46088c6829b)))) (q (q (q (w 0x22920fdc3a911f9 0x155a2a6c9010aca 0x5fc459456589be 0x11cc1fb458d9196) (w 0x6d47ec88d48bc3 0x21122ffc32f003e 0x18842d581bb1aba 0x241a35cc8110d26)) (q (w 0x1dfc482890d0c42 0x5f41428e8504ba 0x254c349894e8eff 0x390471f8f4915b6) (w 0x3c0c34989629023 0x200c3a789830d92 0x4044807858308fe 0x1dfc1c548119022))) (q (q (w 0x251a3bfc01f11aa 0xc2405e48458612 0x26643ff83be9167 0x5f442281a31166) (w 0x3d043bf8e850612 0x7c46a85ff0b6e 0x240c3c28888877f 0x15b44a1477f920e)) (q (w 0xe9c4d188570abe 0x3a140be89991692 0x5f4742877e874f 0xa14485838b04ba) (w 0x1b9c408456d8716 0x1e140d180bc8f0b 0xe9a3c2c30902fa 0x68c1f243a78dce))))) (q (q (q (q (w 0x3a140be8785074e 0x7c46a83bf0ada 0x185c53343e59216 0xf940ea85fb0adb) (w 0x17fc00f88d5077e 0xf960008d32877f 0x215c3f18d530299 0x2e74290869311ba)) (q (w 0x243448489071206 0x22923c2c90b11fe 0x242448388890b5a 0x18846ba45ad921a) (w 0x243448388a50a36 0x2432408c90511fe 0x2bbc4d787830d26 0x266443389871d0a))) (q (q (w 0xcfc6e0817d1022 0x266428e8d748f07 0x41d445b86fb10ce 0x18846e0896702fa) (w 0x24ec4b3895f12b2 0x35fa3c1c33f0f06 0x2424452851b0d26 0x211619f88ff121a)) (q (w 0x21141d381a10f09 0x67c3c243a782fa 0xe9e3c1890b074e 0xe9c3c1c1d5212d) (w 0xe0c2ff801f11aa 0x174c2a543a7877e 0x8cc12b43bf935a 0x17fe53b81b90a97)))) (q (q (q (w 0x235452582870656 0x1e1600f83a715da 0x21160ea828704b1 0x7c3c288b391aa) (w 0x3b3453b4785874e 0x24347cf88a49183 0x259c83a8d7291b3 0x219c7ed86f691bb)) (q (w 0x187c46c89991742 0x187c46e890d02fa 0xe1419f817d14ee 0x1e141c18ac71d0a) (w 0x3f640dc43a7874e 0x1e0c1d3835106aa 0x1e141c1801f11aa 0x16b48338ade8707))) (q (q (w 0xe9e74282851216 0x6e4530832b0719 0xe9c2d6c27904fe 0xe3c5748360874f) (w 0x3fb21d3c3a7145e 0x9e413f83a71e3a 0xe441aa868a8f07 0xe9c3c18a2f071e)) (q (w 0xe9e1c1801f11aa 0xa1c345ca2f0371 0x23523c1ca0511aa 0x1e0c146838f1d2a) (w 0xe0e00f8383074e 0x23541d3c2850efd 0x5f412e801f1d0a 0x1a2417f477f9216)))))) (q (q (q (q (q (w 0x9fc3bf8f4103aa 0x7c1c188d5070e 0x1b2475c88a48eff 0x240c4a385d50346) (w 0x242c0be890d120e 0x269c0d188ae8f07 0x226a3c2c9a31742 0x2d242c190750346)) (q (w 0xc24742878291bb 0x6e249dc77f0716 0xd441aa894fa006 0x5f4485833f1022) (w 0x7c46a86e30efe 0x2292408c93b0706 0x5f449dc90d1742 0x223c84e888292c7))) (q (q (w 0x1f6c2c181ad08ca 0x67c4cc87ff1346 0x14dc34e89630346 0x6b6742817d135e) (w 0x25843ed86e51285 0x1e144a9453782fa 0x6b446e478582fa 0x19b474285370f0a)) (q (w 0x20444cc87ff02fa 0x23543bf8fc90706 0xa1460a41ad803e 0x11fc51f8889160e) (w 0x157c2d08ba31002 0x241431086e51202 0x28bc71645378dc6 0xa141248d9d114a)))) (q (q (q (w 0x61414d8191117a 0x235448185d50a6e 0x241c486890b035a 0x14de00f83831d0a) (w 0x3f223bfc22f0371 0x235429b85ad8b5a 0x28d20d6c1ad003e 0x39f4460453786aa)) (q (w 0x1e161438a4b158e 0x1e14195832f0bfd 0x3a6446045ff850e 0x5f41df4811952e) (w 0xc2448682411d0a 0x67c5258eb71d0a 0x17fc06e835502fa 0x235437282871022))) (q (q (w 0xe0c0d686e3003e 0xe0e4c5890a8483 0x6b400f88b30481 0x1e141aa8810835b) (w 0x1b8c46a82871496 0x25dc5fc82fe8483 0x23521dfc839053e 0x6c3c94785803e)) (q (w 0x29bc46348838b7e 0xe8461648b39196 0x3a440f7889891bb 0x2a741df85ee92c7) (w 0x1a4c2d585d50c42 0x242448389051206 0x188448243bf921a 0x266441c89030bde))))) (q (q (q (q (w 0x4c34a87929317 0x2f142df862308fa 0x2b8432c8a7d0cee 0x234444e85ab0bde) (w 0x25944ad89531e06 0x13d4071810b1316 0x21e440989991072 0x2e7c423892102fa)) (q (w 0x409c2328f9c88fb 0x17542f78ae10cb2 0x266441c8903112a 0x254c7818eb28c47) (w 0x188c34ac96512b6 0x6ec0e980090dd2 0xaac490847d194a 0xa1412e81ad053e))) (q (q (w 0x204c5cf88471482 0x262c34a447d90f2 0x11f417f81bb120e 0xefc43c88130f0a) (w 0x1194242447d84ba 0x17bc5708659204e 0x16ac4ad44858baa 0x175424285bf12ca)) (q (w 0x6ec44a86e9120e 0x3f5c4c38c251ece 0x11f41c6833f059a 0x21e441c88671026) (w 0x97452083bf1332 0x242c0d68785050a 0x241435c8902877f 0x170223ec909120e)))) (q (q (q (w 0x6ec17e80cb18a2 0xb361668e910566 0x11341e8869d0f25 0x2c1c4dc86f7084e) (w 0x29f448280150c42 0x42c0dd88b30b82 0xb3418082ff01c6 0x266443384f50baa)) (q (w 0xcfc23e88791026 0x26644338987120e 0x2434485833f08fa 0x6b41c8838b02fa) (w 0x8c453242cd877e 0x11f63498908877f 0x241c2ea86c5121a 0xefc4cc88571206))) (q (q (w 0x12161668309035a 0x17bc0f180411979 0x2a142df86050c0e 0x217c15d89771046) (w 0x86c7a98ab910ae 0x175431085ab12e2 0x241448181b90d26 0x1064868909120e)) (q (w 0x266442b847d0d89 0x90c02085d5121a 0xc24195832f090a 0x242c4818907059a) (w 0x78e29588d88083 0xb3637d86e50a99 0x400c0dc835503c5 0x1884520838b067e))))))) (q (q (q (q (q (q (w 0x78e3c2890d120a 0x9741428d831111 0x1fbc2c8447d8c42 0xb3434788670936) (w 0xcfc1a882d9114a 0x240445e847d0716 0x78c15686e5072a 0x241431080410b66)) (q (w 0x78e0d68785121a 0x11f619f88ad160d 0x68c242c47f2021 0x2c1c2ea89b908fa) (w 0xe441c586e5067e 0x241431085ef04ba 0x266441c8867121a 0x241c481804103c6))) (q (q (w 0xcac520878483c7 0x25143c1447d83c6 0xd5416645918612 0x1042c8838f067e) (w 0xcac0dc862108fa 0x1b22020c1e3065e 0x10443689830a56 0x24142ea81e30612)) (q (w 0x242c4838903121a 0x11fc6a786008083 0x78e12e82851112 0xcfc43489451afd) (w 0x1b9c48081e30716 0x1a4c015856f11aa 0x5f4015c5d51212 0x240c48388a50082)))) (q (q (q (w 0x22f40bf802a83c7 0x240c45281e3005a 0x1b8c02081ad120e 0x1644015c90d0082) (w 0xcfc2a68acc83c7 0xefc13c838f0dce 0x215c42c8999147e 0x24240dc86931ea6)) (q (w 0xcac02081ad0612 0x24340f1802b065e 0x78e25a8bb28057 0xae02086e30055) (w 0x1754295847f17cd 0x242448188890d26 0xefe0da8fd8859b 0x11f61aa82790715))) (q (q (w 0xb320f3cc3f03cd 0x258a166c17d0346 0xe441aa83511e36 0xb3601582cd071a) (w 0xac2c8d085128d 0xb34197832b0612 0x104371890d120e 0x7d402d402b9216)) (q (w 0x1066738e030826 0x1e147a0856d0b6d 0x17ea02dc02b0bc6 0xbfc7e4868904fe) (w 0x9fc7e442cd83aa 0xb346f885ac8827 0xac3c281d500b6 0x16e2898c488057))))) (q (q (q (q (w 0xb360da832f0fa1 0x229444480771b9d 0x184412b456d9202 0xa1c1668a770bfe) (w 0x377a166c02b0f0a 0x152e14388110a96 0x6e22d6c32f077d 0xb342a58639038e)) (q (w 0x1e1414385ad14ee 0x427c34741c78056 0x19a44f5839f096a 0x96417d82f71862) (w 0x20441978ddf0c7e 0x71c37182410b66 0x1e141438243035a 0x12fc67d41ad8056))) (q (q (w 0xa1c7e481ac838f 0x22f2015c02b0f0a 0x30445de41ad8ada 0x12c474081b88483) (w 0x9741d342cd946e 0xe0c37087ce85ef 0x6e474783090b22 0x3af448589030baa)) (q (w 0x16b4015890b05ee 0x1b74483817d0f0a 0xac3c282cd0056 0x3aca166c90b0a56) (w 0x6ec6db42f78376 0xe9e3708900865f 0x12c636e85ad0371 0x1e141438e251d7a)))) (q (q (q (w 0x3e02166c02b059a 0x16b47a0454b86ae 0x1b7c3c286dd0b6e 0x1e12015c02b059a) (w 0xae166802b108a 0x3d9a166c1890b05 0x11bc1fb456d855e 0x6140cc88be8b23)) (q (w 0x27c02b81a68bf7 0x65c44540578146 0x12ec0ce84bc8147 0x12f60cc88fa834f) (w 0x2a1a2ffc19d1ab1 0x95c710845f0472 0x25ea311c2110832 0x3e247c28baf1b4a))) (q (q (w 0x32144c746959692 0x32c65246b98abe 0x4dc3e74783860e 0x300c10b817b1432) (w 0x96c13d804d0012 0xe846e181bb04b2 0x11bc47e846108be 0x251c1c18b7b08ca)) (q (w 0x22f448185d5064e 0xac47d8d4306ce 0x241c0158945097a 0x1e163368e108707) (w 0x144c28d850d11fd 0x211609c8ef88fa3 0x17ba42cd031117d 0x33fc39b897b0452)))))) (q (q (q (q (q (w 0xc9418f84d90f76 0x266441c8add135e 0x2d2423a84791206 0xac47d894511d6) (w 0x40cc48943838706 0x227a434cb490bdf 0x216642c81950316 0xac0be81770bf5)) (q (w 0x211244fc383112b 0x5e2422c5fb0332 0x5f400488b38182 0xe0c44f8845908a) (w 0xe0c01585fb0056 0xf8c1e54383920e 0x2d2402d8544913f 0x2e4c07189c50fee))) (q (q (w 0x1a3c36e8ea880b7 0xe0e1c1890a91b3 0x119445489cb183d 0x2714475887d0fd6) (w 0x22ac45a83650a36 0x22862b088a1115e 0x22ae1b289d70c29 0x131c1cd84df1dc5)) (q (w 0x1ae241806a916b 0x245a490c4a51f99 0x251e48a891b1356 0x1b0c19285db0d29) (w 0x260c3498b471abe 0x258e4cc87a310f2 0x241430f8f4b143d 0x9a436f866306fe)))) (q (q (q (w 0x174c2ee899d08ca 0x1b243e288890d2e 0x215c25d890d0d8e 0xc9c3d68ae70ffe) (w 0x156c3e7855d0abe 0x2f243f687e90fc6 0x5ec25280e309fa 0x27840bb88ff1d0a)) (q (w 0x24241218367117a 0xac6a188fb1206 0x1f6c48647c58066 0x260c5b688fa92e3) (w 0x11944cc87a310f2 0xe0c015898791d6 0x1f161c187c5128a 0x2c324c5c6df1219))) (q (q (w 0x1f6c4c548b5916a 0xc947f449a5928a 0x270e0d4815e934f 0x24324d0c9a120f1) (w 0x350c4ebc7db0dba 0x27ae3e289450056 0x9646ee82830371 0x1a4434782ad05fa)) (q (w 0x2f241938f370936 0x5ec47f8e8501c6 0x23ec1b388bd13c2 0xac486855f0e0e) (w 0xe0c4f586dd0b66 0x1f163e286e30f8a 0x35824f5c2832005 0x307c33d8cbf07a2))))) (q (q (q (q (w 0x21244e287eb094a 0x11945b64a0590f2 0x215c3ff87a30b4a 0xdcc7204a099332) (w 0x1a4c2af86b906e7 0x1ae647d8909121a 0x286e1b38f231179 0x241405385ab1409)) (q (w 0x281648180091212 0x38a439b83250d91 0x286c5044a1f8d2e 0xe0c015800911f6) (w 0x286e57d837c9413 0x24044a287c51411 0x24e44b1893c8f8b 0x2342499c4fd1266))) (q (q (w 0x31744cf80a50de2 0x26643d18b49064e 0x1424085845b01c6 0x274c70880e31266) (w 0x1fac46a85570936 0x11945a48559138a 0xf3c34a40a59346 0x174c4d6885d064a)) (q (w 0x2944868d5f1a3a 0xe0c47d89a308ca 0x1f1437389990f46 0x25140158d4311aa) (w 0x1a4c1b989fc814b 0x16f423081fa86e7 0x347447f85d3144a 0x126c14f8557072a)))) (q (q (q (w 0x25dc43a86750cee 0x1b1c3a7885708ca 0xdcc2d58559064e 0x243448288bd0d26) (w 0x23ec1b389031212 0x187c7c341fb8dce 0x174c1ec86631f12 0x1a4c5a386c3064a)) (q (w 0x266442b846510ce 0xdce4d18b491212 0x1ca422f84b31595 0x7ec1b988fa8d2b) (w 0xdce01583830f8a 0x1eec408821b143d 0x24bc760846b0512 0x126c65f84d90d2a))) (q (q (w 0x254c4ad85ab0aae 0x109c2ac899910ae 0x1b0c50f88348d2b 0x181430585d30442) (w 0x109c34a83f91a3a 0x16ac42b882508ca 0x26645cf8b491346 0xdcc4a9896512b6)) (q (w 0x23ec32586e703f6 0xac1c187c5014a 0x7ee2d58902814b 0x3842052c9450149) (w 0x1b843e2437393a6 0x38c79740a5814a 0x1b9405246959112 0x2b2c22d40a58f8a)))))))) (q (q (q (q (q (w 0x1ae635c89008de3 0x229a3e2cf7f11f5 0x24ea408c91f0ade 0x20d60a1813f0f8a) (w 0x24ea499ca4f0f89 0x20d44998009027a 0x29401586e9128a 0x4f44d28900827b)) (q (w 0x1b9c295802b0d72 0x25dc703413d827a 0x372c0dd87ff08c6 0x36ac12d85ab0b42) (w 0x240c48489050f9e 0x1ae6024804b1a86 0x22846d5845f1fc9 0x12c1c188ff1202))) (q (q (w 0x20d605281450092 0x20d40858b811169 0x2d244d187ff08ca 0x51435c88691332) (w 0x284c0158383014a 0x261c1c146b9814a 0x1ae601586b90f8a 0x1ae241ac1ab02f1)) (q (w 0x3fdc44846b98a56 0x85c6d581aa90d3 0x1c40783ef1c4a 0xe0c09b80c1018e) (w 0xac05286b9027a 0x109c2ad8a0487df 0x244a450cb491346 0x215c23288a116da)))) (q (q (q (w 0xb7c4cc89a30f46 0x1f1406487d1000e 0x29435c80c107de 0x228601588ff0706) (w 0x6ec3d08a1b128d 0xe847b383070612 0x26644d187a308ca 0x1f143e880c70706)) (q (w 0x304288802b07de 0x29435c80c91142 0x1ae60d488cc87df 0xfbe09e86df07dd) (w 0xfba3d0c04b0e51 0x240209ec13d0dc2 0x146c1f7cd4313ae 0x1e846e547d191fe))) (q (q (w 0x2409c80491b56 0x1e844d048a18f8a 0x228400480491b56 0xe6c1ce88629143) (w 0x1a4418486bb0e9e 0x304064868f0602 0x1f4436e88a1018e 0xac48088ff0a36)) (q (w 0x16cc09e80a50706 0x4f401583ee8d77 0xab41ca43ef928a 0x25223e8c7c50372) (w 0x40444b88b811ff2 0x268c5a487ff08ca 0x36bc3e889451332 0x2402489eb1b56))))) (q (q (q (q (w 0xfbc36e86bb014a 0xfbe0158383027a 0x34643e8c8d91ecd 0x1aec1f780c70192) (w 0x1b942d9813d014a 0x29609e86e3027a 0x122c68a413d912a 0x1aee2d58f2a87df)) (q (w 0xac09e88450bf5 0x4f648580a5814a 0x3e7224fc4a9093d 0x74c6db48458916) (w 0x2c642a989e090c7 0x22860028de6912b 0x1a342e78e690605 0x50c0bd43039c06))) (q (q (w 0x290451981b88b9f 0x23661568f308d1b 0x124a499c1051be9 0x3c44614493979e) (w 0x24e67a887389187 0x348a021c04300c5 0xc20e40638206 0x24f654580089277)) (q (w 0xe424a3c349160d 0x34c014494983e2 0x327a014c11d023e 0x17a465840d38786) (w 0x17340f78da092c7 0x1c224b2c7a90bd2 0x9d4444497190ee 0x268620e8462930f)))) (q (w 0x26961c88fc1071d 0x22924ebc265120d 0x1b44cc418f831e 0x281658488e69333) (w 0x106a504c2370539 0x100452887ef18c6 0xa1380da 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(14,13423141001),(15,869295341987151919),(20,46524764912514075155380630838503981073),(21,1116998822741934174),(22,118209782218911),(23,69288605738238080202272175032671887442),(32,74962330121229603585056975),(33,774704908217745549),(41,703177749821736581388625387526),(42,85837127803408787548905491),(43,62871226962405427120267400),(44,9298244509318174482601),(45,4361035005848317570214034464301082),(46,58657236111901192632604603406260985948),(48,9334975834338937225364),(49,1094493471136538771),(50,139104932995265),(53,72845492303143909704466573),(54,95),(57,986402131471908998),(69,23575750664013640577925126),(70,105563922071569),(74,131955757547609),(78,6494010606653822566534),(81,105562780467233),(82,74961887142613322904313950),(93,66498742345067554189582476),(94,9298276038908578357304),(104,119310837670039),(105,972895730904850567),(106,693273021172001792512732831754),(108,7121258451406152687760),(110,1085473624679514269),(137,117659959279767),(139,1657386792527913033),(141,9298086840444423741521),(144,136345616367648),(146,1841989291568414730),(147,12987016785231180177425),(154,3320540048901900681222),(158,9150620989088540393566),(163,119857371897991),(165,1085495066498539680),(166,1925210),(167,8486430102296889712670),(170,118209782145162),(172,1753177),(174,5111711971772919535653629929406612),(198,120409476554909),(199,10469515297),(211,824246153520488582),(214,708167594758280282535406985248),(216,222104838832168),(222,139104396050625),(225,309519165923766793322409361440),(227,8966158069548157690003),(232,128657222615129),(238,8892375584756506886304),(241,73450730016758360065032392),(243,4237642504136466491769222900821201007961079848),(249,1080959577744744497),(253,126451555590243),(255,15637487750),(260,128107534688406),(263,1085497818096238760),(265,594273484292653348786981765182),(268,134702590951592),(274,386576056749472643801173466243810168381466),(278,98967926169768),(280,118209916428351),(285,119848848039963),(288,8486331036855090684078),(290,3288653839),(292,869295344739156113),(320,100617059377297),(332,7084382987553988771984),(333,1179681),(352,37782400247195524602986525),(353,297140974715081595626671513649),(358,12987016786332369543185),(379,13208620921142909927527),(385,330794342172799683370721218246018749218966),(390,1080985420496978064),(400,133606837706953),(404,8523224525001234464906),(407,128654605631527),(414,12886392895),(423,4575067278447493840924),(429,139100905865373),(439,14905257476571709947934),(441,73148498539319109830754438),(448,1085495067438088337),(449,74962256289190918019350622),(452,708145227269010778767552143382),(457,869298093518282912),(458,968374537145278527),(459,220457719136328),(467,2072666),(477,132505044328583),(479,1089972277175771305),(496,4722834908912837771281),(498,1992482575180009390086),(499,119857236664347),(500,1121528813870252208),(503,1085496716705276043),(506,1080969473349263407),(507,12322888959833724805134),(510,492728548786953075409384194062),(516,32039633624114613744893962),(517,6775141880085588885621298107613254),(521,1040437629077020841),(525,12322906976431257542726),(529,1630361895557636173),(533,37782400247195524602920989),(537,1053963823470960778),(539,1277985),(543,1085489020795486384),(552,26599578134329822517215302),(574,869295894897729693),(578,9298140877040802046033),(583,117658213883932),(584,824246703410618502),(585,1089998118584770729),(586,131955422773392),(587,117112015798416),(591,34759827421229969580310534),(600,9334921796642510594220),(605,87421711687819),(606,1572897),(619,136351656190009),(631,56826155070416369027793036),(666,1121523862846480534),(667,869290946961080477),(677,1139516820207960209),(678,119857237434461),(690,8117553800061904306330),(692,224306613780509),(694,1094492919300546707),(696,37480131907821365445066780),(697,121510733349021),(698,136904768422005),(703,4464535454785588412448),(704,138553297944732),(705,12987016786332369551377),(706,563013731203137596),(707,9298280542513239957673),(708,1585333595462557769),(709,35738154893343),(710,1080950782457413665),(711,856689267197407851383156326406),(712,12322934004626561294350),(713,316947410622438421332469669935),(714,26599578080272879938953242),(715,4722722293080878473238),(719,569500175954235366139113103392),(723,11806425149669825175584),(726,1089977224978096297),(727,3936246243150035838345025390918562580707770410),(738,106113543676043),(739,11806425149669892284448),(740,1657393389933232205),(743,120407194779787),(751,716158662213771398),(752,100949475365900790123339790),(753,1089998116370178217),(757,1585333594590093344),(759,981890282352779328),(765,12886196257),(767,6752224489640446550161),(768,12987070839973459787793),(769,599232500181779688614419398806),(778,96718788228417968880746513),(785,76171182131349388753494155),(788,96718788228417418722279441),(790,127008023109782),(791,33853944816841031007174696),(792,37480722275694266527842348),(794,1139543212648169648),(804,11437373169657520209951),(828,623997044361407791257462694068),(831,91282754466612317631332366),(834,16443400371),(837,869291496649851040),(838,869293695874433163),(842,373901416994116613455259099168),(849,106114483200145),(850,921139219441970303187357696050),(851,1139547611231748280),(854,569517405434962017292318195775),(858,4464580483633895637009),(860,4462635250374772020400477166534800),(861,109412029908202684592807978),(888,1085484072322023622),(899,66526628003872),(901,38689094494803559316799526),(903,26296202859679909463449626),(904,237503102304318),(915,213856219643910),(916,1035945575932575878),(917,216055242899462),(918,218254266155014),(919,213308745809960),(920,4206091864026900660242),(921,222652312666118),(922,224851335921670),(923,224853617901608),(924,9187577558973267247304),(925,119311441748175),(926,3514655),(927,3547439),(928,129204361674891),(929,38689426680315922522431502),(932,3481873),(933,3547409),(935,36574286111354382004453408),(938,1085473625686122641),(939,3514649),(940,3547417),(941,1106930760056754487302),(942,3350811),(943,3514653),(944,3547421),(945,3383583),(947,9664340047),(948,9187573042176412975271),(949,3547423),(950,33853797224871843798024232),(951,623997044324487282614945054891),(952,220455571390504),(953,216059672625224),(954,3187015),(955,76473745663680668939780273),(956,1035947225669755014),(957,3186987),(958,1697298636805591089158),(959,103915929821352),(960,38689094494803009225408526),(961,1089987120582672534),(962,69519986919880963575038067),(964,3186995),(967,3350835),(968,1914089222441615402),(969,25995004526041467670028294),(970,34155991750267352478122001),(971,1044962121573064870),(973,3547447),(974,4575067277897738027036),(975,3219787),(976,8486466158036507517062),(978,41377110001486067146814062965293547552),(979,2596448045819606860651415803920416),(980,75264524642109965081100456),(982,3547457),(983,218258695880776),(984,3099395317538511470598),(985,3285319),(986,3285329),(987,222656742391880),(988,130307833077937),(989,224306009833544),(990,10551929453568162258970),(992,4169378540207890579470),(993,30830781564451929039388678),(994,12886196287),(995,9187564044322335940742),(996,64685206127272410331078795),(997,465561775549407417097021457150760446427167),(998,3023183),(999,14631010397),(1000,5030639288877022623496438497558675),(1001,3481935),(1002,3514703),(1005,562999987106463776),(1006,3187027),(1009,3383639),(1010,27808651550416138681237526),(1011,316947410068982056475947171862),(1013,3514711),(1015,3383643),(1016,3416411),(1019,3514715),(1021,916177787583101432530488442964),(1022,4722762847470307696671),(1027,13023977845517972111420),(1028,9150666042123619909664),(1030,968361891486474387),(1031,8486326530506415587462),(1032,1135012669683376192),(1033,3449191),(1034,69519986919886462005698694),(1035,4464535439940503601184),(1036,118207567044679),(1039,1035937327380496551),(1041,3383659),(1042,3416427),(1044,32342381650910976496230442),(1049,33853944816845430664527933),(1050,864778550099755152),(1051,38688983895411605859704846),(1053,37783101309053563100954672),(1054,2596428235151315392007591835336736),(1055,2596373760651725951946609912168479),(1058,1085487920612253835),(1059,3416435),(1060,3449203),(1066,100949254004974105169363023),(1068,105563720744993),(1069,309521584107447415906389950520),(1070,623996742093032377856596467912),(1073,1053942929863819399),(1074,38689574245281106435366974),(1076,981897978128842833),(1077,38690238436163497690366014),(1081,508957341333971006),(1082,3383667),(1083,9187577559523492823249),(1084,230906032537662),(1085,233105055793214),(1086,316947410474810426097557692478),(1087,1585329197416046624),(1089,59485062437019035034756677438475403335),(1090,12322848423038628798478),(1098,8080642278821190688903),(1100,73148498417721920294600872),(1103,1035942827086372998),(1104,8929206034605582499975),(1109,38689094508318756245340177),(1110,138553096110173),(1113,87971601801363),(1114,599232500292500697545736077446),(1116,38688983890914605919617038),(1120,623996742093032377854448730280),(1121,963870386419064855),(1122,129203220201502),(1126,544755279439118145865691332752),(1129,105565331505215),(1131,886441239347285044675279118434),(1132,8966135550450710536373),(1133,8117553796212875042955),(1134,118761684787223),(1135,117659959222411),(1136,100615985512586),(1137,13892198475),(1141,4464535452586565156896),(1168,111829881547431942942285874),(1173,139101174472872),(1176,1040450275608486038),(1177,69521315270132644193656966),(1180,623997044361407791259945992392),(1181,1053962173263995015),(1182,1040445877024604298),(1186,2031705),(1187,114852565058373786924490781),(1188,869291496448516256),(1191,824257699667894444),(1195,1139543209829400749),(1201,75264524642109967430238414),(1202,623997044324487282064853745838),(1204,828762947891486858),(1205,1504246261309063238),(1206,12322934004626561294410),(1207,14832836817),(1208,626472924513770026206316077244),(1209,13893189833),(1210,91276186993368266130579473),(1211,3383655),(1212,1089999768187879590),(1213,38689094508322055652769824),(1214,136355548889177),(1215,113813212446865),(1216,136354877718617),(1217,3449209),(1218,1135039612953682121),(1219,79172421034033),(1220,316939249376847164780711198742),(1221,1925244),(1222,11437373169657520111647),(1223,1711436585662898236),(1224,1585315452715278367),(1225,157233854013454),(1226,9335151509361906786461),(1227,13577366650333239312401),(1228,27717009470),(1229,38690090808156165465628710),(1230,36573880323514957748928556),(1231,38690090862203211029659704),(1232,8634058125027982229642),(1233,4722789869618498879520),(1234,76171477090076993397194908),(1235,792320315233275877970132860945),(1236,3481959),(1237,316947410622438425180156444710),(1238,38690090808160015501213752),(1239,36574286196931022201487422),(1240,9150666051479267770566),(1241,1121528813870399654),(1242,119311240388806),(1243,12765628834750780792858),(1244,37783101309060161110409278),(1245,116562259992721),(1246,309521584070549424160954171448),(1247,91277699689437103546294314),(1248,1135044011537080521),(1249,544751652661596249933915259024),(1250,235304079048766),(1251,4169432585602442068000),(1252,2482463),(1253,13960339527),(1254,13577312604387052888111),(1255,1585329197550338065),(1256,12214345791),(1257,1035943925054292115),(1258,11677474879),(1259,131945757810735),(1260,37783396497483990596558865),(1261,911162559004888571988586995760),(1262,8356652372349618029015633177739296),(1263,8043712770668483002454),(1264,118209782210714),(1265,11437526296992653131814),(1266,37783101309054662612598832),(1267,1121528812594897041),(1268,1080981022450434192),(1269,132503433502889),(1270,1040450825364340943),(1271,130304208887976),(1272,132502963167313),(1273,206716307144759),(1274,1139543212648366288),(1275,1121528814205984944),(1276,1044962122311065775),(1277,103914385932352),(1278,2596457950851484377202407091175456),(1279,28411823044005510519185422),(1280,3514721),(1281,2892097),(1282,1116998272918487097),(1283,3449143),(1284,8855301943827094438029),(1285,86322065752154),(1286,2892123),(1287,1572993),(1288,309519165923766788373264859153),(1289,1022603762376565184480989020239),(1290,87421711769734),(1291,9298028309044847181980),(1292,129207314809039),(1294,708163967980542162142658551830),(1296,3383607),(1297,76171514199765411257778348),(1298,1049465171377447046),(1299,3449175),(1301,38690090862203210962714679),(1302,2547999),(1303,106115020226720),(1304,316950433269073898224575283262),(1305,96768768712843),(1307,1139516820342284448),(1308,1040432131183337622),(1309,1117010367546597430),(1310,2892119),(1311,3416445),(1312,106114953126063),(1313,213310893555784),(1314,968389932254576791),(1315,232760535926422353189601148960),(1317,1085473625686343855),(1318,120410952958111),(1320,3383631),(1321,2892111),(1323,34760011924706101771681818),(1324,118211460325577),(1325,1139547611231748312),(1327,1139543209829310624),(1329,10603716655),(1330,11678236735),(1331,127005875364010),(1333,37782400143611082966302749),(1334,13208413754460270542886),(1337,1558314196654440474),(1338,972895731307430035),(1339,9150670557827942449320),(1340,16443138194),(1341,106115154436265),(1342,38689094494794762149871630),(1343,8486484121854260568154),(1344,132505715417264),(1345,1080983221473689744),(1346,3481969),(1347,1135039063399211180),(1348,131955691233424),(1349,127007553347719),(1350,136351858475181),(1352,1053962173465280650),(1353,132506721845357),(1354,1135037413930442924),(1355,9298244509318241452204),(1356,76171219020309195453202601),(1357,8486484158686758821927),(1361,2454451367623817491130021256298518),(1362,968361341193633926),(1363,118208171532426),(1364,13893156945),(1365,1121528814205796553),(1366,9150454358654328406176),(1367,1918659564040838266886),(1368,32340684347767820887670790),(1369,113643749955256794804297784),(1370,4206091864025759563782),(1371,9298275992726473170974),(1373,927828394320977935),(1374,114363102060679),(1375,13651153631026661179442),(1376,111612309921958),(1379,9298244486775031799964),(1380,12214345785),(1381,132505379938511),(1383,10671570967),(1384,13208332681418425950255),(1385,1053939081573400711),(1386,129207314800838),(1387,73450730012249808406995078),(1388,792320315233275877971072516128),(1390,316949224232528776009641082936),(1392,111225898279992691517685777),(1394,1117027414004408500),(1395,3481963),(1396,12685009069),(1397,11745444009),(1400,284757342233196325944452268058),(1402,12617969311018801094687),(1403,1630433364417462346),(1404,105563720646689),(1406,106390195055571873393016861),(1411,14020088508102268911676),(1413,91819892490375),(1414,8486470663288824971398),(1415,8080538683934596358288),(1417,13577366650333239574576),(1419,127008023109834),(1421,995413729243398294),(1422,1085485721589465289),(1423,120407194779795),(1424,8855301946026721869968),(1425,9150670557827942711496),(1426,1094475326778867880),(1427,136352328261805),(1428,85768014127131),(1429,9298280542513307254996),(1430,7969961801734012715155),(1431,13872528070710125060152),(1432,113643749973274493660618808),(1433,13577366650333306880080),(1434,874060931337305936670510252112),(1435,4169450606598893985824),(1436,1094495120471548054),(1437,136905573990569),(1440,1121502422369714342),(1441,133056142303399),(1443,37783396492988639521259576),(1444,4722789871818059005984),(1445,38689094629935189986885658),(1446,10738720795),(1447,562999986703908926),(1449,27506161805062804009533446),(1450,127007620407462),(1451,38688873246482259215908886),(1452,96718677547956825762299933),(1453,1135037413930541228),(1454,73752592532275843088703636),(1457,9298244509318241714380),(1458,13356005721448725102666),(1459,38688873214956512337248288),(1461,1504264403250921486),(1462,7626978365443625745080110658600992),(1463,12766200827087828934687),(1464,9298244509318241820880),(1465,8523206506205483950226),(1468,1657386792527921231),(1469,36574175471425634928361504),(1470,1040449725517127830),(1471,1842020078430904330),(1472,114363102093451),(1473,38689020838453646253621274),(1474,32039412254177976394006534),(1475,188022327492663),(1476,120407261962397),(1477,38689020824942297481789462),(1481,38689094494794762149904406),(1482,16913219677),(1484,1035925232752582790),(1485,1139516820946149533),(1486,14362591255),(1487,228707009282110),(1488,38690238337073308623962141),(1490,13872528070709319761975),(1492,38689094494807957900247062),(1493,38690090763120169191923762),(1494,117659958239255),(1495,1842040971433844776),(1497,8486475169637500305608),(1499,109413756493959),(1500,1121523865061089449),(1502,8486331036855090659496),(1503,27506014208585616442236954),(1504,9187573055923462799573),(1505,37481017459623294560436276),(1507,824256049930616982),(1508,27808540869951695685419030),(1510,1121523315976634537),(1511,1040455771153162409),(1512,1121523315976364201),(1513,8633927503594411835530),(1514,8560329705974331457736),(1515,1040455772629491847),(1516,1121530463808970968),(1517,15200693629172195131424),(1518,1080992019110232231),(1519,14020628948305098670172),(1520,87971601817739),(1522,9150553451042149302422),(1524,579418203378344796481363640334),(1525,2596381189803045151770248386699281),(1527,4722789871817522135072),(1530,1040450275608510671),(1531,1121528814205984976),(1533,316941062728683098577054122001),(1534,106114617491601),(1535,11677458487),(1536,1121530462130938039),(1537,100615985488010),(1538,869295895300268189),(1539,869298093920878737),(1540,119861331779735),(1541,119857237680263),(1542,1094475876803010707),(1543,76171514199766513923891408),(1547,106113609998385),(1548,100949106390483070995275783),(1551,12618090910408166268998),(1552,136902151184556),(1553,132502963200105),(1554,968374537145409671),(1555,8486466158589753491590),(1556,8486466158589753491595),(1557,579425459663930110651060027592),(1559,9187568539678377894089),(1561,1666466560019808338),(1562,284758853980834210783664201807),(1564,100616052662407),(1565,869298643475431581),(1566,1085473625753395357),(1567,37783101318056363772248104),(1569,13577366650333239771215),(1570,30830486416546749686562822),(1571,75264524642109967228846280),(1573,136903694131257),(1574,1121523865061171383),(1575,1089990971021205705),(1577,7383693401798483610300883088785451),(1578,34457559077345613054541842),(1580,139103053611165),(1581,37480832969660159670714408),(1584,118761684885575),(1586,8929206035155875692742),(1587,1085494518957547718),(1588,1085494518957662409),(1589,1085473625686147217),(1590,1121523315976626377),(1591,132506990485703),(1592,132506990485680),(1594,12322848430735546228806),(1595,9150670557827942645841),(1596,1012735900909727103666564030482),(1597,130305953980587),(1598,1085473625417687185),(1600,12214329375),(1601,198465338834984),(1603,37783211930969009836761105),(1604,127008761258150),(1605,1085481872358776937),(1606,1040450275608019079),(1607,124524082079557739037982752),(1608,828762947421692051),(1609,103367400792108542938767439),(1611,12618090908207934595091),(1614,1040450275608092807),(1616,1121502422705299632),(1617,8560329705972183711912),(1618,1089971726278901906),(1619,1089998115698892935),(1620,14564319433),(1621,9187564032779745624237),(1622,136903762043084),(1623,1121523315976560841),(1625,7933036814229268979851),(1626,76171514204273961841959128),(1627,9298280542513911234761),(1628,1139547610493149365),(1630,1918668573440794230794),(1631,38689906390261073732845630),(1632,127008761233513),(1633,1612416766616059942),(1634,1121529912375042229),(1635,1135041812513849533),(1636,1121523315305275561),(1637,9335174030111171870889),(1638,623997044361407791259610415304),(1639,1139514621654532253),(1641,27506309356490795795062810),(1642,37783101309060160976257103),(1644,14564376781),(1645,1914087023150121030),(1646,9187573052624927908041),(1647,819742003734659211),(1648,87421711761553),(1649,1080992019110232241),(1650,128648968003659),(1651,1044962122311327951),(1652,1121515068766748853),(1653,118211460325511),(1654,9335174029561080512725),(1655,134704336044232),(1656,921139219441970303187357958226),(1657,15680295474736128458800),(1658,34156139324219942154534929),(1659,6937391252185562137352696987500616),(1660,10551929453568162258958),(1662,179775788908616),(1664,13208413748962376736809),(1665,34760011924705551143452694),(1666,13356379571894910541866),(1668,1139516820946133137),(1669,1121502422705299616),(1670,36272091640008665385730100),(1671,1139547610493198520),(1672,63140926257734053179022696360545189960),(1673,8855486620551492485288),(1674,129206576603275),(1675,972895731106373779),(1676,1094493471136735379),(1677,129206509478033),(1678,9298244509318241714379),(1679,9187564043225576104141),(1680,76171514199766512648708300),(1682,1085495067505270953),(1683,127008023118031),(1684,111611168940171),(1685,932353985255563403),(1686,869298093987979421),(1687,12215107647),(1690,28723126303),(1693,1040455772629557383),(1694,1044962121035997319),(1695,1089990971155439762),(1697,12886327359),(1698,9150666051479267909830),(1699,3039575),(1701,130306356682952),(1702,2596448044912543664643410831540256),(1703,13023977838920633810992),(1705,12618090910408166268950),(1706,70428415458710187276583046),(1707,111225898316026437949849648),(1709,37783396492986990186717239),(1711,96718677800160054565314592),(1713,1139547609419415733),(1714,9335174027361385939125),(1715,8892375600151817486536),(1717,1121523865061171369),(1718,9187582063123053093072),(1722,37782916756028488824389661),(1723,1135041812513890484),(1724,76171514204269013099806900),(1726,1121523863249158325),(1728,316946806048807617728801538080),(1729,4464621031975540883473),(1730,37783396502006285545832488),(1731,111611974123661),(1733,36271648864101102147436584),(1734,96768768565387),(1735,116008611299462),(1737,972895730904776839),(1738,3910943954999190028298),(1739,70730204169238078947467402),(1740,119311173279942),(1741,118211392749703),(1742,869298093987979409),(1743,132505044336785),(1744,9298280541963685331113),(1745,1824007878944710662),(1747,100617059385479),(1748,127558852591715),(1749,132502896590993),(1750,1085495617328111782),(1751,132502896615594),(1752,1035927981598785670),(1753,32039412254177976394047494),(1754,109413152407687),(1755,128654605861002),(1756,132502896558225),(1757,1085496716772638891),(1758,316941063208429079672444764192),(1759,284758551601751309691831050266),(1762,1049465169229701254),(1763,869295894964723857),(1764,1085497266528559277),(1765,4746593926611233867846538387513376),(1766,76169041660440417046806560),(1768,1040448076048335047),(1770,86871888756769),(1772,118761685573767),(1773,16242204891),(1776,8597218681173656813736),(1777,316949224343168706955740381216),(1780,98416425255046),(1781,8523413684433464967302),(1782,8634112154477668819078),(1783,118208238706823),(1785,128654605861019),(1787,18438037404183536125165574),(1788,1040432681274695830),(1790,4464621029226761879569),(1792,32342123337931752686698513),(1793,1040455773166624934),(1794,75264635363109004216041640),(1796,120407261962379),(1797,69823804979453883109982342),(1798,8523413693231168536710),(1799,120407194820742),(1800,73148498413213370851410054),(1801,1094503917571063974),(1802,101716571013289),(1803,1121523862913589427),(1804,131951059410991),(1805,19109822912278910582534009236425588762),(1806,1121515618656968902),(1807,824250001677009043),(1808,1062978720112394410),(1809,96218878623882),(1811,131955220938833),(1813,1925234),(1815,810744151469768842),(1816,136349911556124),(1817,136354072313945),(1819,12215238719),(1820,10469744731),(1823,9298248963432396005392),(1826,8486321992267675230262),(1827,129204831092790),(1828,91819959640199),(1829,1121502421899878560),(1830,96768768532615),(1831,132503232192687),(1832,1080992019110371495),(1833,9187577558973266985127),(1834,623997044361407791257462669479),(1835,12416573609),(1837,132503232192657),(1838,9335174027362191507637),(1839,8892272009660383608988),(1841,132505379938449),(1843,4908912642396202648349303235002568),(1844,131957033476281),(1845,1135026963468754974),(1846,10604478497),(1847,1121523315976298665),(1849,16913465473),(1850,51681409032240),(1851,1080994218401956011),(1852,16643727447),(1853,1117024664621293736),(1858,16644751449),(1860,1103483076057931942),(1861,1103497919532032150),(1862,8597218685024632193230),(1863,1139516820946280621),(1864,1089972277175812262),(1867,1085494518219399313),(1868,128104917229737),(1869,15637799081),(1872,1134993977985957921),(1873,316943783143931241201653776406),(1874,127557711626329),(1875,1121528814205788361),(1877,132506923163821),(1878,8929048386624566739079),(1879,12214067223),(1880,1121523863517569184),(1881,13208386729564038815782),(1882,128106460790951),(1883,132504104452159),(1885,1139516820946329776),(1886,1139516820879220912),(1887,9334921796642242134184),(1889,927827294809628700),(1890,15906463915),(1892,8892389086209204600913),(1895,11812593703),(1897,8892199939973194317999),(1903,9298194954321929101383),(1904,792320314938127972792055226400),(1906,74962293209700666021634215),(1909,75264635363083714307678375),(1910,1094475325906346131),(1911,1099011911687364691),(1912,70730646931632093517660294),(1913,8486466158037581258886),(1914,75264635363083714307678358),(1915,981896882577301642),(1916,105563585773601),(1917,16242204843),(1918,255042247670913658701652164630),(1919,279805581965369832403850493974),(1920,6789226072426199376019),(1922,828762947488833683),(1924,986406528176349318),(1926,1121530463808970936),(1928,6789226074074862731402),(1929,828762948898177171),(1931,869295894427861149),(1932,309519165997612324659009060904),(1933,869293696008708268),(1935,1058472370632253579),(1936,828762948495466634),(1937,100615985512595),(1940,8855414554161495736464),(1941,13355924648408021327914),(1942,9298244509318241714317),(1945,7084274891266051932299),(1950,963879732268687506),(1951,1058442681200779430),(1952,74962256293718160435437736),(1953,1085473625417834557),(1955,1135041812513841332),(1956,9298249016208954138736),(1957,2250736989464842010634),(1958,1139543212782157992),(1959,1121502422705234089),(1961,113648177709826065356980280),(1964,34155253821948813988233265),(1965,8006783231187345358982),(1969,136903225057464),(1971,968375087236792467),(1972,1040432681274720431),(1973,114363102224523),(1976,76171514217785310546690228),(1977,9298280542513306992820),(1979,8523364137141049614495),(1980,9187536996336896696491),(1982,75264635255001721230229672),(1985,6936696433977169379421),(1986,222659493994568),(1988,224308761436232),(1989,828762948831068275),(1990,9150666051479267565734),(1991,34457559077345613054541851),(1992,129204428857483),(1993,1914089222441812010),(1996,100617126535303),(1999,4612172455569883889693),(2000,12470512453119216607250),(2001,10671538203),(2003,963870386218524806),(2004,127005405601961),(2005,1121529912375124149),(2007,1121502422235340957),(2008,1751930493697449994),(2009,1085473625216540847),(2012,891425031574052344718489354278),(2013,1085495067438227601),(2017,9335174032310597722319),(2018,1823983689688825871),(2020,127005875372207),(2021,623997044361407791257462661287),(2023,626472924366146514227314466984),(2025,1010267275345448851108805279782),(2026,7261399777570449922909246547361830),(2027,103916131229862),(2031,1135043460169924701),(2033,32039633637626512138633243),(2035,11812519982),(2039,27203745666519785963405327),(2040,1121528813870096557),(2041,7600923328665922953231),(2042,1035907085978181711),(2045,1121530462466654392),(2046,1121528812259319953),(2047,96218878656657),(2048,981863889644429391),(2049,100617126535337),(2050,34155622684767196247613472),(2051,70126220951324129169359015),(2052,38689094625429389993836575),(2056,1135026962529230864),(2058,435611611727694491975387501541289779003406),(2059,1121528813870317752),(2060,129660651740331165289259022),(2061,63140926257732844179407098236942032968),(2062,38689094625423892435697690),(2063,4612104892779514535976),(2066,13872496536164938293303),(2069,9298244509318241558704),(2071,1121529913448792245),(2074,9335174030110903369933),(2076,108203104088588605979025455),(2077,12323073616215009779759),(2078,113260301246479),(2080,86446239585457752233992206),(2081,9663946783),(2083,911200037070355696843114283038),(2092,136353266999374),(2094,38689795615215540735819808),(2096,1139547609419407541),(2097,869298093786652817),(2099,10470162465),(2100,1139516820207952017),(2102,138555109113945),(2106,1135043456009175133),(2110,7140032177226632345231824473800736),(2111,138552827412569),(2112,1121502421430018193),(2114,869293695404581009),(2117,10604380193),(2120,1135026962529230881),(2123,1089975026022015142),(2128,69521167673662056447795350),(2130,74055192922060975312060616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2398858 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28bc54b81fd0371 0xa5c3518c7d0346 0x2f6a0fec6e30dba 0x2c1a50dc06d1426) (w 0x20e44338657182e 0x37bc0044a1f8c42 0x67451ac4bb1453 0x11c40cd8a1a9493)) (q (w 0x29260318a48949f 0x16c266812f18a9 0x19b427a88651692 0x1f14233846b00da) (w 0x292445e818b1436 0x23ec2c08a4f1112 0x240447e86e3120a 0x156436e890d0e2e))) (q (q (w 0x11c414d8a1a80b7 0x156402d81fd1112 0x241447e89010b02 0x1b7448687170dc6) (w 0x2c1c1bb88fa80b7 0x20e44338a1f1626 0x11bc50d8a1302fa 0x243438b805b120e)) (q (w 0x156448088fd120a 0x26da02dc6e30dba 0x14e2509c7ef169a 0x422a50dcc050da2) (w 0x7f636e858103fa 0x282524c199122d 0x1d6a527c2850346 0x11c44428c1900de)))) (q (q (q (w 0x4246f4406f80da 0x22240ce84bb02ea 0x16cc481868f00de 0x2d429c8c0f0d96) (w 0x29443f785470246 0x16846de87ff0936 0x100427385130ab2 0x24140b3890d0e32)) (q (w 0x1b8c36e8b710292 0x261a037c06d12de 0x284c23781c3033a 0x168403787ff120e) (w 0x16042be8399097a 0x16c27385130ab2 0x23f437189051202 0x1b7448688fb0e32))) (q (q (w 0x62c5a4406f80da 0x1c6402d85130ab2 0x22f436e890d11f6 0x1be036806f0f8a) (w 0xa340dc8a1b0b01 0x2dc421f83f103f2 0x25bc27386e30dba 0x1c545098a1e8317)) (q (w 0x241c2c0819f08de 0x243448085590316 0x62e37189050dba 0x1c5c4428a530b41) (w 0x10fc14b888900f2 0x2434289855903fa 0x2404200896f0dba 0x62c45e86e3120a))))) (q (q (q (q (w 0x1b402d88fd00de 0x235452788888387 0x11043e0903d00f2 0x70c48385810afa) (w 0x1004037818b117a 0x240447e890512de 0x156402d851309ce 0x15f202dc6e30dba)) (q (w 0x2f62037c3990736 0xa4c725418b8d56 0x1b40e087808387 0x199c2fa820e83fb) (w 0x38cc5a4420f8cd2 0x10fe2fa8bb88527 0x110618c81bf05e5 0x2fba29cc185119d))) (q (q (w 0x11bc4a1457d80da 0x1b414946cb9246 0x1c6616983388527 0x392a051c1990145) (w 0xd9477047818522 0x1b42388bea8f83 0x284e2918c54930f 0x1434287849b07f9)) (q (w 0x75c2e843fd80da 0x6244c343c7878e 0x9de3c38276930f 0x23ca3c3c87f120d) (w 0x1ce250dc94d0382 0x1b443c44ed89da 0x205e036881690f3 0x2d2a527c9990ffd)))) (q (q (q (w 0x10044c34a5580da 0x29760fb8776930f 0x378a530cc090601 0x1b40b54a6980da) (w 0x5be036816e82d7 0x169227dc06d09f5 0x1b42d045a580da 0x5b6036816c8b43)) (q (w 0x273a0b8c06d02e1 0x1b42a349cf80da 0x151603685448a8f 0x168a2a1c06d0a85) (w 0x1b42ce45a380da 0x13fe03684fe8b3b 0x13f2280c06d0a01 0x1b42a444fd80da))) (q (q (w 0x277603689dc8a93 0x1152229c06d08a5 0x1b422b445580da 0x29be0368a7c88af) (w 0x2d22535c06d14d5 0x1b45234a7180da 0x160e0368582948f 0x2dea53ec06d168d)) (q (w 0x1b45d44a8f80da 0x2a7e0368baa953b 0x1c424cfc06d133d 0x1b45cf471180da) (w 0x271603689c49543 0x102a43dc06d10f5 0x1b4515440b80da 0x2ae60368c789457)))))) (q (q (q (q (q (w 0x3062561c06d1725 0x1b463a4ac580da 0x1e9603687a4959b 0x33da56dc06d19e9) (w 0x1b46434adf80da 0xf8603683e095c7 0x10aa4d1c06d1345 0x1b44dc442b80da)) (q (w 0x26ae03689aa9373 0x1d3a576c06d197d 0x1b46fe474f80da 0x2bce0368d8295df) (w 0x26ba57dc06d1ce9 0x1b443549af80da 0x167e036859e90d7 0x23aa3cac06d0f29))) (q (q (w 0x1b42bf48eb80da 0x279603689e48aff 0x1c2a4bdc06d12f5 0x1b43a1470b80da) (w 0xb0603682c08e87 0x2fea57fc06d2039 0x1b48044b0180da 0x27fe03689fe9607)) (q (w 0x7a582c06d2009 0x1b456e401f80da 0x28c60368a3095bb 0xe22442c06d1109) (w 0x1b457e438980da 0x2c26036907c95fb 0x28724d6c06d1359 0x1b45d04a1d80da)))) (q (q (q (w 0x84e03682129623 0xaa017c06d005d 0x1b46c0402b80da 0x27f603689fc962b) (w 0x22aa052c06d0149 0x1b41c148ab80da 0x2c66036905c8707 0xb3259ec06d1a99)) (q (w 0x1b46de42cd80da 0x1b6036813c967f 0x3c342f4863d1ee1 0x40644e2413d93ee) (w 0x2d1e2fa8d6a968b 0x2d1a5a4c33519d1 0x6d42fa83371af2 0x1fac27f4b4b80ca))) (q (q (w 0x2eb446188ba969b 0x2986530868e9187 0x11822cfc59f11c9 0xa346554b51976e) (w 0x117c001843296bf 0x2ca40b54433984e 0xcc47458c009653 0x2da603c816e96c3)) (q (w 0x3d1a46ec8dd08a9 0x2dd65ec901705ae 0x2dde29285290f75 0x23525bdc2d70671) (w 0xdec3e0825d1f92 0xcb474486d6971b 0x2e461558f66971f 0x195a53ac10514e9))))) (q (q (q (q (w 0x1ffc41c85a3085a 0x4346c9442d88ea 0x1b5c2f98cee9727 0x21422a4b978db6) (w 0x119c2ae85a2973f 0x2e8e04c829c9743 0x17da5d3c5070db5 0x39439a42098412)) (q (w 0x2eae0fb83be9753 0x2eb61968e891e19 0x2ec600180070221 0x2d626780b50f61) (w 0x133e26d80a90f61 0xf400b81e51bed 0x5b4126824b015a 0xafc3b5873f02de))) (q (q (w 0x2b631e8dc8802f 0xfa2125c6af17b1 0x2c3226dcbf70472 0x27da5dac00513a6) (w 0x7b46c546398c72 0xdf400b837a9777 0x2a40b540178f5a 0x4052054c0e5023a)) (q (w 0x16725e2c7ad0e7e 0x134461f4a4f949e 0x2f6e500859c9797 0x293e38e851b149d) (w 0xaa5f1c76b0e21 0x28fc5504be7989a 0x2fb63d6871097d7 0xc2582c3651609)))) (q (q (q (w 0x294c22a43f387e6 0x2c0a5f7c46f0b4a 0x25d25f8c72114c6 0x99e0b38a6304ce) (w 0x11524bac4710b45 0x1ac0274a638f9a 0x1f8c27f406b88be 0x1f363e6845297e7)) (q (w 0x147457e8a3d09fd 0x294c4424afd8e1a 0x221638684710b46 0x12625fcc1d50ba1) (w 0x129452a4bfb8136 0x303e3f58c1e9813 0x592608c4a50a91 0x3aac0dc4c139e5a))) (q (q (w 0x104437f8444982b 0x305e7b582168dff 0x1b5c1698b3b0efd 0x85c0018ef29833) (w 0x18ec2f98c2a9837 0x18d433383e90cd2 0x1c2436f8432983b 0x17cc2f4865d0d9a)) (q (w 0x230c2804433983a 0x1de449d845e984f 0x152249dc461195a 0x135c5024c2b8956) (w 0x1bf637e86d2940b 0x1b4a616c0ef16a5 0x399c2604c319d1a 0x2aae31e8aaa8983))))))) (q (q (q (q (q (q (w 0x296c5e68ccb0b6d 0x1abc4f34bcd8bea 0x6e261bc63d132a 0x1ac447e8acb09b6) (w 0x31065ec824b179a 0x198a624c999191d 0x17d47a646fd8dfa 0x17d40dc4c4d8dfa)) (q (w 0x1abc7be4c518dfa 0x30a420889e1073e 0x312262acb8108be 0x315e507830915f2) (w 0x1bfe35786ff073d 0x97437f8c570dad 0x9f46a18237051e 0x31440048c550cce))) (q (q (w 0x1bf42f985f5189a 0x204c4e585bc8dff 0x245448d85ab10f2 0x283c6a186ff122e) (w 0x1b7c13e86fd0ba6 0x31343338c510dba 0x274c68b84328dff 0x2e6436e86e11d22)) (q (w 0x17d419c49cb8cce 0x1846ea859e93a7 0x143406480bf02f6 0x240c3a188e4817f) (w 0x2be403081ac8b3f 0x2fc08180c10172 0x1abc1cf8461144a 0x17cc37089d30dae)))) (q (q (q (w 0x234c46a89c50e7a 0xa3c13e86ff1396 0x97462880ad0dfa 0x1865078c4d0cce) (w 0x16f40e085ab11e9 0x2bec47740bf8b82 0x2fc478428f922a 0xe8414785c10382)) (q (w 0x235443c881308c2 0x174c50788d3017f 0x1b7c13e825d0dfa 0x313462886dd0cce) (w 0x1b842198240851f 0x199c675827d015a 0x184002828f0566 0x1bf46268c510dba))) (q (q (w 0x422c35c81ac80c3 0x2e0439e817b00ae 0x2d7425b8009138a 0x307423084f311aa) (w 0x283c370870304b2 0xcf416982d5036e 0x17cc31d839f0cba 0x1b5c19685f503be)) (q (w 0x1bf403081ff0d62 0x2fc6598db680af 0x15c33386df04ba 0x283c2198ceb03be) (w 0xcb419e85f50ba6 0x1ac436b82d30dc2 0x15e36e86fd00c2 0x1864848d031201))))) (q (q (q (q (w 0x15a056c4a50a01 0x283c2be40579882 0x1f142458af908ca 0x31643578970817f) (w 0x15a0d6c4871596 0x2ca448040bf817e 0x9065f6837883ff 0xb4c59d8ccf0f9d)) (q (w 0x3f0c4b886d70dc2 0x2fe02b80bf0ab2 0x6b42ac90670af9 0x1b5c59d871912e2) (w 0x122c2328a0f1f86 0x265441a41ad867a 0xa3e12c81b905f6 0x1f1c01280031341))) (q (q (w 0x140838ca48867 0x1ca453a800889e7 0x1e840bb46fd883a 0x38444ca810b0356) (w 0x13cc37e80070372 0xcb4369843f0866 0x122c565828f0dae 0x1b8436f8483090e)) (q (w 0x198443b843f0dba 0x6b436b832d0da6 0x310402b80bf1f86 0x20f20d6c8fd00af) (w 0xf8c2e5428f84ca 0x2a144ed443397aa 0x3ffa243c87b1892 0x1fac28046fd841a)))) (q (q (q (w 0x1c665f586f68dff 0x14023e3c2651891 0x5c62a48171089e 0x21ea41ac7d310f5) (w 0x157c2d047918f22 0x234e2f6866890ef 0x2cd247ac2d31af9 0xcd481749718a26)) (q (w 0x1b4c5bd86da9343 0x274e573887a9397 0x1c6631087150e31 0x117c230840d1ba1) (w 0x11fc2d149db9376 0x2cd605787309653 0x16925aec2bb0e61 0x9d44cb4b7b88de))) (q (q (w 0x1db60f5876c932f 0x1e9a171c2e31f71 0x199c331825d0ba6 0x267e18d899e8f4f) (w 0x255a5eac3150481 0x2fae0328957951a 0x5b23c8c4010f21 0x157c2be4be397c6)) (q (w 0x145428c87ba97db 0x310641a8854983b 0x31363d1885716d9 0x11a623684690f75) (w 0x8b2236c72117dd 0x28f46a94bef83ee 0x15f2628c51d0b4a 0x25ea62ac7170ade)))))) (q (q (q (q (q (w 0x2d344e24c5784ea 0x167262ec3a9169b 0x2aba529c85514a6 0x7a40068223058a) (w 0x47c1be80a9023a 0x1a4c43540a982de 0x16943a4880483d3 0x97462442c58126)) (q (w 0x2a605483788e93 0x2abe50787c51541 0x29da305c9d30c15 0x91a4e9c1b30c7a) (w 0xc6c44d424784ca 0x2e040248de094ef 0x3c7c60d8d5498bf 0x3c840018c5f13c2))) (q (q (w 0x317e0db81b5065a 0xc7b58dc51b59 0x117c30d821698c7 0x371412c866118e7) (w 0x155477b4c7598c6 0x96475a8b0b08c6 0x31d463984830cc2 0x3c46284c6398c6)) (q (w 0x1262639c9011212 0x1742d04c7587d6 0x17da02ec6210e42 0x1b540da8c7987e2) (w 0xdac45e4c7f8cf2 0x1f363e68656990b 0x2a3a643c94516f5 0x21422b4c8f88de)))) (q (q (q (w 0x326618982f2992b 0x326e23283a116ad 0x268a64fc46f13c9 0x6144634cb18332) (w 0x1fc63f88aae9977 0x2b265fc2651625 0xd9447d40ad8752 0x224c62e888e9997)) (q (w 0x283c66589c4911f 0x33462b0857c999f 0x247a66bc4e3098d 0x1b5a677c96104ca) (w 0x15f266bcd3f19ae 0x10642db4cf59cd6 0xf3267bce03162e 0x10f422e4cfb8a0e))) (q (q (w 0x29a638e8a6899ff 0x241c47e8eff11fd 0x157c4c34d079346 0x7bc52e8e909a2f) (w 0x348e38e890a94bb 0x33bc1328621122d 0x33be50786590ca6 0x279c35483391e19)) (q (w 0x2eea698c1b3036e 0x1aac7864d3387b2 0x29846624d37865a 0x298619682ad0d56) (w 0x75470680031c45 0x350614283909a73 0x405c2748a810a65 0x3c457e4a819e1a))))) (q (q (q (q (w 0x174c36d80bc95fb 0x170c2de850705ca 0x240c6f685ab02f6 0x8c41e083c312ee) (w 0x2bf42d188ff0ffe 0xb7c386817d0ade 0x117c23284630742 0x1b8448686e7120a)) (q (w 0xd8c47d818d114a 0x220c6c6e51212 0x5e40a181410046 0x636231818d02ee) (w 0x1246d88b170229 0x5e406080230012 0x2bf623182df02ee 0x3a946a4c0f109fd))) (q (q (w 0x36c475a8b7d11fe 0x3634024838704b6 0xd8c47d83a105be 0x14746a44d4d82e6) (w 0xc5c78c862e9aa3 0xbc41a5834d084a 0x19bc3398ae30dea 0xc5e38685c30b82)) (q (w 0x32b41a6841f0051 0x6fc0e280bd00a6 0x2424250831705ca 0xa64868513114a) (w 0x193c01a803b0589 0x120c37a8b85120e 0x1704656866f083e 0x3b417580bd0b86)))) (q (q (q (w 0x1b8c484802905ce 0x143428986df121a 0x1e6c3b087591112 0x200451f89771016) (w 0x2efc3f18d5111fe 0x1fbc2a2849b114a 0x119438685a30ffe 0x5140538ded0bfa)) (q (w 0x302c2a2849b1a9a 0x684480812302e6 0x23fc1e089030fde 0x168c3ff87e31aa2) (w 0x1c340cf818d0f9e 0x2bf40be845f08ca 0xb7c1d0836311f6 0xc6c06a402988c6))) (q (q (w 0x17da01ac90b128a 0x1b6c63180ed9d36 0x6844448973006a 0x8c44058759114a) (w 0x23fc1e083c31b62 0x168c3ff87e31aa2 0x1c340cf818d0f9e 0x2bf40be845f08ca)) (q (w 0xb7c1d0836311f6 0x2a4a01ac8bd08c6 0x1264304828718c6 0x241401a841f07fe) (w 0x24019820b0422 0x80407181030a0e 0xa41e18db102f6 0x208c6a888ff0782)))))))) (q (q (q (q (q (q (q (w 0x1f3c2d187ff0fc6 0x2bf40be81a1033e 0xd8c47d82df0e1a 0x119423183a112e6) (w 0x22f40c6890108be 0xd6610838a8053 0x84605819f02f1 0x105420c80091616)) (q (w 0x126c63a850a831b 0x150c2088cb30782 0x1fbc004811503be 0x48c3ff817b1616) (w 0x24043e78bbf0b46 0x11fc45283f90e1a 0x2c2a162c889120e 0xb1420b80090aaa))) (q (q (w 0x9fc16f817d033e 0xd8c47d8285050e 0xb960108008858b 0xb140bb81790096) (w 0x22cc0bb42c59582 0x5045df890085d7 0x1b6c48543178246 0x174c541898313e6)) (q (w 0x16943ca83a11006 0x23fc0ac869116ae 0x30c08180b905ba 0xe1418b817b01c6) (w 0x11fc0c982eb070e 0x1c3416280d9114a 0x241c520825d07f2 0x23ec1428889050e)))) (q (q (q (w 0xb946db40d986c6 0x2a42162c415082e 0x2458580250aaa 0x9641b188fb031a) (w 0x63606c8257009a 0x11844838eb50cd1 0x242a172c46508fe 0x174c6e285e9174a)) (q (w 0xd2e16f870d0cca 0x9c3c587b30765 0x47c33882bd0552 0xc6c4f982f115de) (w 0x1b4c33e8efa804f 0x105463942f1995e 0x6cc0f882170ed2 0xb7c38682f103be))) (q (q (w 0xfb4013890b009a 0x241c5418499079e 0x10c45c38ec50696 0x1d643cd87e31306) (w 0x202c3ff880308c2 0x5645ab85a50742 0x5ec071810311fe 0x222445282e5062e)) (q (w 0xbac0be81a1033e 0x6ec0c68005014e 0xfe406c825904ae 0xb7c45e870d0052) (w 0x2ffc47e836311f6 0x332c386801e804f 0xa601388d511ca 0x23fa013c02711c9))))) (q (q (q (q (w 0x84453340d98206 0x6360858c031e3e 0x1b543bc84e91369 0xbec03686db05cb) (w 0x13412d8a671aaa 0x300c08581070e1a 0x118c64d845e85e3 0x23fc0ac82f10e1a)) (q (w 0x9c071810b0332 0xbc647d8029117a 0x329218bc0030f41 0x240e98db70dc6) (w 0x5ec0d58139026e 0x22f401382f102f2 0x37e462f42f18052 0xb945f3434b8a6a))) (q (q (w 0xcc4790800318be 0x25cc79442e58056 0x1347b58b8f175a 0x42c1728a6703aa) (w 0xcc4790868d0696 0x1c341788a7b0056 0xbc601488bd004e 0x6841428d8d02ed)) (q (w 0x12453387a08697 0x3dac04d8258869b 0x1b21c2ca6703aa 0xbec23087790db6) (w 0x95c12d8d550136 0x5dc1c28729009a 0x41c0858c03069a 0x26c5c0434d8e1a)))) (q (q (q (w 0xe540ac43859b1a 0x229448080c719a6 0x48c0e980091c1e 0xffe70f80088767) (w 0x96c60d84150289 0xfe41d983ff000a 0xf0c0bd817902fa 0x5f41fc83b307fe)) (q (w 0x221e1c17b02f2 0xf0c5458a39018e 0x9ec04d845f08c2 0x5ec0bc8385033a) (w 0xe5439443c3869a 0x241d980c707f2 0xf0c12c81d503a6 0x5e40be819d070a))) (q (q (w 0x22f4178834d02f6 0x9e47e80270052 0x3552014cf5b1505 0xa45f38ccd185e) (w 0xac01081d5050a 0x1c345a0802a85e3 0xd3601381670f8a 0x144c2e9817d0f29)) (q (w 0x2e3c36a88891a16 0x29e412e82851fae 0xd3412c80c31482 0xcc45328eb7120e) (w 0x59c3e2870d0056 0xb14178434d804e 0x94435986ab0d62 0xcc477582d91942)))))) (q (q (q (q (q (w 0x1c343e2802b1d6e 0x1de45f342c594ca 0x118416281051aaa 0x9440ea802108be) (w 0xcc477582d91942 0x1c343e2802b1d6e 0x141c3bc42c594ca 0x3d8c6668a830767)) (q (w 0xb646508285058a 0x8435886ab0d66 0xac1988eeb03aa 0x1f1475b8a650e1a) (w 0x9e4574838a858b 0xd340e482c50372 0x299447e802b0662 0x9c0b3870d0f8a))) (q (q (w 0xb16013836b11ca 0x19e21a6cc81004d 0x72434081b91d1e 0x37e4182830105a2) (w 0xdae01583311dea 0x3adc162834d14ca 0x1c3401381670f8a 0x2984574894e804f)) (q (w 0x3f2437186e50b66 0xb1601583310716 0x3bac38082d90cf1 0x3f241c582c5212e) (w 0xb92162c02b0662 0x1de44da42e58216 0x344a1a6cd5517ce 0xa45f382f100e6)))) (q (q (q (w 0x1acc172834d1ece 0x75477582510cf2 0xac198802105fa 0x3daa014c27f050a) (w 0x8c1e080091e52 0xfc4039c25b1506 0x2e3c16886d518fe 0xa45a08e910186)) (q (w 0xa6142802b0662 0x32e41f880730bed 0x2d0474880c3171e 0x2902039c02b0662) (w 0xa40398eeb0d62 0x9fc142802b0662 0x3bac3558a408053 0x9e40148b251682))) (q (q (w 0xdac47e82c504fe 0x1182014c02b0662 0x2c92039c4630862 0x342c1c89097046a) (w 0x9265a083310492 0x5e2162c01f11a9 0xa416242e58342 0x13ac05c80de8053)) (q (w 0x1ac41a98d6305ba 0x37e39089068173 0x39445a040298052 0xb761568fab1342) (w 0xe32178c7171219 0x7a17ec32b1fae 0x1182195c8d505e2 0x39cc015434d903e))))) (q (q (q (q (w 0xae691802a86d7 0xcae014832b00ca 0x3afa1e1c2871da5 0x397c23043ff9d1e) (w 0x17cc62f8c0119f6 0xb641a881d30602 0x292c7eb8fb311ea 0xa1c1e18fc90722)) (q (w 0x8bc12b436b86d6 0xdac24cc1b90863 0xa1c1e18a4b07fe 0xcac47e82872006) (w 0x147421540298052 0xcae445889d1102 0xdae46590471191 0x244448d89211225))) (q (q (w 0x16821e1c917122a 0x17d433443ff8a36 0x111c65680568857 0x73e0e7834c80af) (w 0x6b2304ceb70f89 0x4dc2ff41ad80ca 0x18be00289328bff 0x36ba337c7230f81)) (q (w 0xda44df46738416 0x1c063908b288d03 0x2dea3b4c71710ed 0x380401347a18e42) (w 0x1ad635a80268f67 0x2cc2052c71d0149 0x1c8421647c18e26 0x21de4428026885b)))) (q (q (q (w 0x269a123c365048d 0x3bf401348818e3e 0x22765518026910b 0x28721b6c36d0711) (w 0x1c8458a438982ce 0x244677f80269167 0x143240ac0051029 0x386c013491b8196)) (q (w 0x269e0c28b029267 0x2c424dac7151461 0x1c4c4fe49bf8e2e 0x20f6391883c93fb) (w 0x2fc250ec7231719 0x1c9459e4a3182ce 0xc0e1818b7c8e4b 0xa3a38ac715143d))) (q (q (w 0xcd405c428f8e46 0x5e1b380168173 0x1e9a1b3c3651789 0x283c1bd471f8e3e) (w 0x8c1d9437b86e2 0x29635e80a48767 0x7f238dc71b15b9 0x6dc09e41fd86d2)) (q (w 0xda6061891a827b 0x3f3a0f4c71303d1 0x1c8458c4713865a 0x1c8e0828bb48e43) (w 0xc0a3d3c1851461 0xd9414743038782 0x246e2f48a22851f 0x27dc1f48d311529))))))) (q (q (q (q (q (q (w 0x252c0e88ea2943f 0x10d420e41d1924e 0x252e28d8a68886b 0x117a518c25d04b1) (w 0x142a532c9731a96 0x6444fe46838d06 0x24224fec56f0a56 0x2ba41c746dd8dba)) (q (w 0x48c7c14a6984f2 0x2972541c5490a86 0x29760da802b0662 0xcc42f886a70bc5) (w 0x12c22f1ca5d0056 0x12c601583311d1e 0x1c4c15680d112f1 0xa422381b51ac6))) (q (q (w 0xac19883051682 0x2976679890492f3 0x369c2e886171b6d 0x6e474788989527) (w 0xcc43bb85e30e26 0x1b7c4bc47778056 0x25e674781d50372 0x12c454ac0df0589)) (q (w 0xcc44bc44b19d7a 0x12c43bb85e30056 0x2a4a258c0df058a 0x3da46fc8de90046) (w 0x178e015833103aa 0x290453c8c7f171d 0x178c25886e31c9a 0x2d0418280c3152a)))) (q (q (q (w 0x1b523bbc02b0662 0x16b41688b8f18f2 0x178c25883310cf2 0x16b60158b41152a) (w 0x1ddc5208bd31941 0x2a542f185ad05ba 0xc1406180090056 0x16b601583311682)) (q (w 0x6e413c8ae91941 0x16b40e4802b05ba 0x2b6a16eca950bc6 0x1dde310888902b2) (w 0x24320e8c1d11269 0x111c71381d10eee 0xa140048f67120e 0xe2c071817d04ba))) (q (q (w 0x3f2c16c83011a16 0x12c406f82dd1caa 0x178c1988e530052 0x2a542d681d30056) (w 0x23fc628890083a3 0x5f40718f671212 0x3f2c1808d0b1c4e 0xe2c14280df0dce)) (q (w 0x1b8c258867905b2 0x178c2d68e5303a2 0x111c54a802b0662 0x16b40e980090052) (w 0x4ac2a241d1952a 0x1fbc56287330956 0x2224484890114a2 0x168c1b787ff114a))))) (q (q (q (q (w 0xb7c00f8e270afa 0x37c014844706e2 0x12c445681d10066 0xcc433c8faf1206) (w 0xb760b384b10056 0xc1458686851ca5 0xa4223810b0602 0x744001802b0662)) (q (w 0x16b62e281d086df 0x5644828a531205 0x389c371890111fe 0xb741b785ad115a) (w 0xa422384b101be 0x240c0ac8d0685bb 0x41fc62a848e8bc7 0x38c2f1448f9346))) (q (q (w 0x111c06f8e2702f6 0xdbc0e881430052 0x20d42f042dd85ba 0x38c104853486df) (w 0xcc433c81b514de 0x178625880df0056 0x38c2898b611619 0x1dac3ff8b690f42)) (q (w 0xa422387d714a2 0x100448045e38056 0x1b8c3728b6b120a 0xdbc47f85e10bc6) (w 0x241c06f81d10006 0xa444480791206 0x31fa1b7c2dd117a 0x3884285861f17be)))) (q (q (q (w 0x84447f83a119ae 0x24141fb84550dc6 0x261c5288a3f07f2 0x157c3ff880110ee) (w 0xac19889010c02 0x7c46a81d1000e 0x12c4486890701be 0x22f401480791206)) (q (w 0x168c4b8805c8bc3 0x804027405d8c42 0x24c30383f900a2 0x20e43a588230f9a) (w 0xe2c12e8b131086 0x15bc452813f06a2 0x19e448485ab00ba 0x74401583310dca))) (q (q (w 0x188448180df0052 0x241448384b1121a 0x1e41b785e10dce 0x111c7138889117a) (w 0x1a32028c2dd0052 0x394c0e4805d85b2 0xcc41428ca103a2 0xd82049c0510056)) (q (w 0x24c7eb82530416 0xa1465083910346 0x744258802b0662 0x14606f82c500a2) (w 0x394c5cc81ef00b9 0x16b4845405d8006 0x17412482fd06c2 0x5f46858391046a)))))) (q (q (q (q (q (w 0x12c4015833100a2 0x1d042db405183a2 0x2c945c780d10ba2 0x3f2420982791482) (w 0x111c5a08305152a 0x74401583310052 0x754162405d80a2 0x14606f805100ba)) (q (w 0x243202ecff11235 0x24e015805100ca 0x7e0498717003d 0x7c46a8ae91495) (w 0x24e028802b0662 0x114656848d013d 0x7fc45e41d19762 0x22b42d0880b0ed6))) (q (q (w 0x6940e882170dce 0x3004071851307e6 0x3ecc1a882d90602 0x74c48681b90e2e) (w 0x24c12c825714f6 0x5f452580650c12 0x7c46a82870722 0x24e015833100a2)) (q (w 0x125c6dd86470ccd 0x30040858533073a 0x23d416c83010be6 0x95c57481b91f66) (w 0x6845258029088e 0xe44049819f158e 0x19400f88d5050e 0x7e028802b0662)))) (q (q (q (w 0xa64d1811b14e1 0x34ba015c51d0b49 0x57a028c7c5003e 0xc9c485409382ba) (w 0x57610682568237 0x33d20d2c1ef178d 0x11c42be41d19a5e 0x25ec47d41898312)) (q (w 0xc9c547420d8f8a 0x92623284da846b 0x323a129c55f125d 0xd2448642c58636) (w 0x94c49142dd914a 0xbf61d484fa84a7 0x1022198c19d1871 0x11245c243518842))) (q (q (w 0x2bc00c8421007e 0x13f42a18545157e 0x12943f187ef10ea 0x17021b7c51b0abe) (w 0x65c4d143f38742 0x19ec14f8a388813 0x104e33685a90b6a 0x112614283351d75)) (q (w 0x1236273896f1acd 0x12c648c846f121d 0x2222276c4e709d9 0xa0c21545ad833a) (w 0x1e8451e82fc8857 0x7ce0f9897a8b6b 0x16842d2846b1f11 0x178e19388ce8bc3))))) (q (q (q (q (w 0xad2112c3d70449 0x35b438440c38186 0x2dc233cc63b0be7 0x1a3a342c6630e06) (w 0x3464157856d0d9e 0x12fc0e385b30fa2 0x32d20e3cd19055e 0x3c3225fc5e9091a)) (q (w 0x1294515456d8d22 0x1dde0018a908e97 0x245c4788ad912b1 0x24546ab891c8f9b) (w 0x1f123e8ca0f1232 0x100422948778462 0x24d63108b329237 0x2ab24b8c5211899))) (q (q (w 0x244a4bcc01f06b2 0x24844a649878626 0x24dc4ae894312aa 0x220e44185bc9243) (w 0xc9c451801f114d 0x14642b448a38636 0x2b5a453c5a31322 0x15844344937800a)) (q (w 0x21a653889a31d86 0x18124aac66d196d 0x16fa210c4210852 0xfa20f2c1ed03ca) (w 0x2722dfc9f70876 0x1c5c435409d82fa 0x7ee0fd890490d7 0x268a4aece4511e1)))) (q (q (q (w 0x943bb4a2b8a36 0x133a3bbc25b1b62 0x2e040bd4a7987b6 0x2a3e3ea845694f7) (w 0x3cac01e83ad0f61 0x10841e884ab0942 0x21942d589b708ae 0x2b9c3e984011236)) (q (w 0x2a4e4e287f710f6 0x26cc4fb81ef0f51 0x419c5c48af8952b 0x12ac3e14aa382fa) (w 0x150c00a8037094a 0x1fbc48d896b136e 0x293a3e1c40114a2 0x3b9412c4ac18abe))) (q (q (w 0x10262388408958b 0x7c0be8c390bf5 0x2b6600f88fa95af 0x5a56ec10702f5) (w 0x1072571c26300ee 0xc22f86670c7e 0x74c0018e2e8c7f 0x22b416e8a4695df)) (q (w 0x291c62b8094948f 0x23fc507832b05ba 0x361c67f80668657 0xd7c0a3832b09de) (w 0x2edc35381a915aa 0xa0c5d582811e22 0x9c57781f903ee 0x1456c801f088e))))))))) (q (q (q (q (q (q (q (q (w 0x9740018db71c46 0x7e656b81d304b2 0x7e41968e1705fd 0x2640ad432b83a6) (w 0x34ec63c40998136 0x26422e8619171e 0x96412d801f053a 0xb3c5db8fd7036a)) (q (w 0x2660e9832d05fe 0x2646dc8ffb1385 0xb447eb8e23003e 0x2b540a382ff059e) (w 0x3c440e98db7176e 0xc00281f9065a 0x2640ac8a468133 0x2b6422380270656))) (q (q (w 0x2b5456b825904ba 0x36dc0fc832d176e 0x36dc36f800303a6 0x1c4204cc00303a6) (w 0x22f4444814795c6 0x283c3338e5b15f2 0x283c4eb8c4883f3 0x2d42167c8d5003e)) (q (w 0x283c0ac89a308ca 0xbfe00f8447004e 0x2b6417f8309059d 0xb3e22380270132) (w 0x2a2195c5e91a79 0x2e7445e8a6f00fa 0x2a638887ad02b2 0x1cf43ab8ad90612)))) (q (q (q (w 0x283c04c88d5199e 0x13be2238027003e 0x22f469a87570151 0x235456c801f141e) (w 0x2a622380270132 0xbfa30cc7eb09f9 0x376a054c0a90612 0x228217fcd3b0dca)) (q (w 0xc0aa8c8d0606 0x1dac054415583b2 0x283c13286591086 0x235456c8d3d0ba6) (w 0x55400f85fb0132 0xca4483832b05fe 0x2a619580050006 0x111c01380951961))) (q (q (w 0x55456c801f141e 0x20f204ac32b05fe 0x34f42e980a90612 0x235456c826515ae) (w 0xcac17f81550132 0x2a2a054c447004e 0x2a6054815588ca 0x25605481550129)) (q (w 0xc12054c0051d59 0x34742fa834d157a 0x25422f84150dc2 0x55656b84ef0132) (w 0x117c0aa855515b9 0x6e43a4863e82ab 0xc2419683330dc6 0x11840128bb709e6))))) (q (q (q (q (w 0x9c56c801f141e 0x7660aa8ad7088e 0x3294371843503f1 0x7c1968333069a) (w 0xc0028ad9012a 0x111c013809911aa 0x2af422f81d902aa 0x5540e7830482ab)) (q (w 0x25604c8095157a 0x25404cc10d1b35 0x120c6568b92812b 0x5644d14155812a) (w 0x254232815515ae 0x7c5078447004e 0x25404c82ce812b 0xc431409595ae))) (q (q (w 0x73e13288b282ab 0x2e5c27184110de1 0x371412c41d98a16 0x8bc10b8a230006) (w 0x7e6525828704ae 0x2c82117c17710b1 0x121c47542cf836a 0xbfe13283711996)) (q (w 0x90453886bf0b09 0xc9436081e68607 0x1a0c63441e7863e 0x33745b1839f07c6) (w 0x2f045ec8a5b073e 0xca62f485bf195a 0x1b6a195c073073d 0x78a1a6c5f51a4a)))) (q (q (q (w 0xcaa0f1c39b0a5e 0x28342a1432b8782 0x2fd425a832a87c7 0x7546538e0c886b) (w 0x46c2b68906890f 0xdfc4a386f90612 0x20b441187ad10ce 0x22942a6818f1e56)) (q (w 0x9745338201120a 0x1c3429d825905ba 0x1bac0ea85a9004e 0x16c448444ef91f6) (w 0x13be6a1833d09de 0x2f3c0dc82ad1471 0x383469c8bb70046 0x2fe40ea8027088e))) (q (q (w 0x155643b8f7689e7 0x28e42b6c2cb0459 0x299c0118bcf04b2 0x2fe42aa8e0d176e) (w 0xcf42778d4303aa 0x13be013844700a2 0x9c2238555090d 0x17445db8e0c890f)) (q (w 0x350a2c2c027088e 0x13bc3368051090e 0x242c7bc82548c7f 0x215c1bf87c104ba) (w 0x104c42688750f5a 0xb7447f818f094a 0x1d0460183090e1a 0x1bac028866d0b6e)))))) (q (q (q (q (q (w 0x7542aa874112d2 0x14431f85b71a86 0xcf4277866d11f6 0x13be2db848684ab) (w 0x1d44838db91111 0xeac4b5845708d2 0x26dc099875b0eba 0x129c41587d50fee)) (q (w 0x8044148f2b093a 0x16a46db803314ce 0x2414277840109e6 0x23fc0ea8167004e) (w 0x16c427940758aaa 0xeac07785008267 0x150c2a284030eb6 0x29c42587eb0fee))) (q (q (w 0x129460180090826 0x4cc4848487194e 0x155447f80750e82 0x5240b3802703aa) (w 0xcf412a80511a86 0x6942b640758abe 0x96c12c8f11060e 0x4e4004810703a6)) (q (w 0x142077c051026e 0x23ec4e880ef11c2 0x5f40ac86948267 0x9c0bb817b0976) (w 0x3bc09989e111fe 0x23ec028890313a2 0x2b3c3f240ef80ea 0x1a3c348885a8267)))) (q (q (q (w 0x126c742890b0236 0x4cc0308a61055a 0x27ac33983a90372 0x42c0b98c0311fe) (w 0x144013853b01c6 0x2984374406193a2 0x1fe43d6837f0236 0x48c6c689b704ba)) (q (w 0x27ac33981b902f6 0x9c028870d0a76 0x4ce2fe82dd13a2 0xf642d5899d1a19) (w 0x1374164842f0456 0x170c2e086fb0df2 0x219c0a8815310aa 0x1fbc3b087d31352))) (q (q (w 0x1c344db87f90fea 0x3e8c0a9c0270752 0x6ec0e986ad11fe 0x240c22380511b6e) (w 0x18409985fd004e 0x153445289d11206 0x3bc37582dd0a76 0x9c200817d11f6)) (q (w 0x18603a85fd0b66 0x4ce4378a0110fd 0x9c0308907160e 0x1bac16e853b0a9a) (w 0x1860be88fb01de 0x4ce0be8133004d 0x175c2ec8bcb0a85 0x97471089c707f2))))) (q (q (q (q (w 0x3c047888f910422 0xadc11a890b065a 0x6ac37e82810372 0x21fc23787ff0fde) (w 0x4cc37d86f90c3e 0x240c02880270e1a 0x14ec2a689d100ea 0x23ec07786eb05ba)) (q (w 0x4ce030890502fa 0x13ec2e18eef1211 0x1ffc3f18977183e 0x56415583a90b42) (w 0x74c356800911fe 0xa040dc82110376 0x1c3437e8dab1b72 0x5f44818027088e))) (q (q (w 0x1d402886910356 0x3bc2a688fb13a2 0x241c03089050a76 0x302c44f41738266) (w 0x42c4f0850f0cd2 0x97447f85130ba6 0xdfc597885b0d8a 0x144386890b0236)) (q (w 0x15344e88027088e 0x69647d86eb05ba 0xe5485080cb19ad 0x9c22388770216) (w 0x140461685428197 0x324c25285170a3e 0x242406588ff0752 0x240c013853b0dc6)))) (q (q (q (w 0x1540d288fb13a2 0x1d843f187ef1306 0x21c4433886d0f5a 0x4cc48381730df2) (w 0x1c340be8061120a 0x1534452807500a2 0x3bc37582dd0a76 0x464280406191f6)) (q (w 0x1fcc3b08a2702a2 0x129452b85450ff2 0x54c0dd8df28197 0x32c48486e3120a) (w 0x22940c781770246 0x3bc16e853b0a9a 0x18401688ff0752 0x23ec4e886eb00a2))) (q (q (w 0x350c01380751206 0x1d600f8e3680c3 0x3c45e440cb80c2 0x242425281910a3a) (w 0x157c030801f11ca 0xc6c05e40ef8dc6 0x52400f890b11ca 0xfe422240bd8dd6)) (q (w 0x5240918043177e 0x35417086768087 0x242e580330b52 0x38c081810901a2) (w 0x144c656804302f6 0x271c31585d30db6 0x97413c8907092a 0xcfc30f838b1496))))))) (q (q (q (q (q (q (w 0x160422386f90dea 0x2394118853b0292 0x32c05e8909003e 0x1ffc43a880b0eb2) (w 0x11c42d18801147e 0x1bac02881a11112 0x1c342af802700c2 0x4b4029404382fa)) (q (w 0x1541f083a50e66 0x9cc37781b1187e 0x174c5708b3704da 0x1a6478686d5120e) (w 0x2a1402186910d36 0x168c40588050ec2 0x5f40d0888908e2 0x14411880270e1a))) (q (q (w 0x1842af80bd1212 0x64c28987948087 0x241c44486d70ba6 0xa1c14282d911ea) (w 0xe441c68a1704ba 0x32c03080bd0086 0x1bac02882310292 0x3bc47f89030dc6)) (q (w 0x354c6a38abe8087 0x14e25282e705c2 0x215c430836f17b5 0x1a4c02986c7137a) (w 0x157c386890b1d0a 0x18400f88e511fe 0x15629b81b880a7 0x24240298faf0b0e)))) (q (q (q (w 0x144030819f0196 0x39bc02a40538dd6 0x14a02ac19f1f5e 0x17f445289030dc6) (w 0x4e451440538086 0x22940cf880d02ee 0x184028804300a6 0x5ec0cf8c0a8087)) (q (w 0x22029c10902f2 0x14c05ecdb10422 0x32458640d5803e 0x14013844702f6) (w 0x2032077c0510206 0x3bc06a4119833e 0x32c03080510a76 0x77a06ac0430b72))) (q (q (w 0xa140d082591292 0x2e2a002c005003e 0x11c4386815901e2 0x144002888901df) (w 0x23942dc855f0196 0x7c06a88ff0752 0x4ce013804300c2 0xea4472855f01dd)) (q (w 0x9c02180d511fe 0x1a2a021c061003e 0x3e4412c80090396 0x222414281a10dfa) (w 0x18402881330086 0x8c446f40438196 0x36743b38a5281ab 0x241c2f484311206))))) (q (q (q (q (w 0x9c38685d319aa 0x9e447f8043120a 0x32c19b83350372 0x8c40ac855f00c2) (w 0x8cc6d740ef80a2 0x2d92099c2790cca 0x1ffc48188231b52 0x2e2c2ce8a530742)) (q (w 0x3bc099890708de 0x6e4078855f02b2 0xcdc118833511fe 0x239406580510e1a) (w 0x10c4828401003e 0x49a077c061004e 0xe2c444833f100e 0x9e4452854d1b8e))) (q (q (w 0x144386853b08fa 0x188407780610196 0xd82099c043120a 0x9fc7a78391033e) (w 0xe2a0a8c0510372 0x2804093415391ea 0xa1458988891082 0x9c237815304ba)) (q (w 0x3ebc4528043120a 0x32c077813302a2 0x153403086eb00a2 0x14ec09981511f5e) (w 0x32c03086eb00a2 0x40ac525415381de 0x1bac0a98907050e 0x3bc03080430196)))) (q (q (q (w 0x7c2f481f882a7 0x64e0be8b3682e7 0xa1419f8a111111 0x64c1c8838d04ba) (w 0x4cc0a88faf0a9a 0x174c0b989070c42 0x9c29d80ef02a6 0x32c03086eb00a2)) (q (w 0x35d2077c043120a 0x67c19f88a5128a 0x1441c8838b02fa 0x188407780610267) (w 0x49a0a8c043120a 0x280460288a50a9a 0x22242398b131082 0x9fc13c82850372))) (q (q (w 0x14429d815104ba 0x10c48280cb00c2 0x174c35a4151804e 0x222430f86650636) (w 0x241c1438dc70266 0x2394065805102a2 0x3bc4858061003e 0x222450089748267)) (q (w 0x67c0d088610a9a 0x174c51786c902fa 0xa1c72b8a970372 0x3d2a0a8c3090dd6) (w 0x9b413985af006e 0x49c3d98be91aea 0x22942a6888915b6 0x28bc6968d9d02fa)))))) (q (q (q (q (q (w 0x24143108243088e 0xcec16982b71ab6 0x544483889d1cae 0x14ec3868027151a) (w 0x23940788e850612 0x242c028823111fe 0x18400f80cb0086 0x2222093c13301de)) (q (w 0x49c12e828515e6 0x3a140a889070c42 0x242c0998231151a 0x1c3429d890501de) (w 0x18400f8051004e 0x2efa021c0430196 0x1860138403025a 0x32e021871717d9))) (q (q (w 0x2212077cd4f0b45 0x2b9c682412781e2 0x32e40dc412d90f6 0xda416882b28267) (w 0x54680b8bbd0dae 0x268c2ad846b0f75 0x28045d08b7714e2 0xc8c6244153938a)) (q (w 0x2c42a4417384c2 0x27143fb812f1586 0xea428d84fe8163 0x9043af82248327) (w 0x15bc4e289bf18aa 0x8961288a96834b 0x118a115c31b05e5 0x11bc62a42358c36)))) (q (q (q (w 0x9b62908d4884ab 0x5c625380f502e1 0x9ce26d85e90865 0x334213fc2cb1471) (w 0x1345484195832a 0x2ea45bb42c988c6 0xb862f4876e8597 0x29c2173cbaf17a9)) (q (w 0x6c47c287b70a46 0x2204134847b08ee 0x9a64cc87a31abe 0xdbe12c8eb508c1) (w 0x187411c865f150d 0x118c22f8b430dbe 0xdbe1b786688473 0xdfe1cc863b1645))) (q (q (w 0xe965e786171c29 0x3da47e482ad1c9d 0xd7e7f8835e8757 0x1ebc15184a30cf5) (w 0x316c41788310e4e 0x89c0f5864f0c66 0x1c2c1ea803b002a 0x1c4439f8eb3049e)) (q (w 0x2a84423887b1352 0x89e2d5860b084a 0x114a127c6e51211 0x20d420d42a38a7e) (w 0x1e446e8b6887c3 0xe0614483808807 0x19ea209ce131211 0x157452144258166))))) (q (q (q (q (w 0x11c45ab442f8ab6 0x1c742d244458752 0x348c03280de88af 0x1d4a06fca0f05e2) (w 0x19b437442f19442 0x11de40d8fb888d3 0x16da23ec01f1559 0x7c2f489651342)) (q (w 0x125600f89a4890f 0x255a24ec6870b6d 0x1732251c065003e 0x7c47244a7a00e) (w 0x145e74c81bc89e7 0x1c4228fc04b08c5 0x15163cd852181be 0x6e22a6c9371211))) (q (q (w 0x2f8a0c5c4db0316 0x23f42aac0df010a 0x2404021890c8adb 0x23f464f89068087) (w 0x27122c0c90d120a 0x37c58045af81be 0x59421e88cc8b63 0x5c230ec2d505a6)) (q (w 0x9f479f4171825e 0x105c2b988da8c57 0x18fe66186da8c67 0xaca32fc52b119d) (w 0xab448442b38cda 0x1a0e3558908855b 0x1ada343c68f1211 0x19b42db468b8cda)))) (q (q (q (w 0x1a2634489088b6f 0xdf233ec67d1211 0x19b4263437d81be 0x169606f85a4898f) (w 0x1b1a2d0c0df0b41 0x37c364468f81be 0x1a6e06f86c28d2b 0x2422355c0df0d89)) (q (w 0x12e448444b5896a 0x131633684c48973 0x195a264c66d0991 0x37c329465781be) (w 0x1ab606f86f48ca7 0x195235ac0df0df5 0x37c37b465581be 0x168e06f85a28d6f))) (q (q (w 0xad22cec0df0b39 0x1aa448442b58cda 0xabe15789088d53 0x19621bcc0df06f1) (w 0x37c537465981be 0x1b063368ae48d7f 0x2d5a361c0df1565 0x19b459546c581be)) (q (w 0x1b2606f8a708d8f 0x2a72371c0df16cd 0x37c54f46e581be 0x1bbe06f89888dd3) (w 0x1ff2378c0df1705 0x19b463246f581be 0x1be65e089088def 0x266237dc0df107d)))))))) (q (q (q (q (q (q (q (w 0x37c43c470b81be 0x1c4606f8aa08e1b 0x219238bc0df10f5 0x3034484471d81be) (w 0x1d6e06f8ac28e67 0x34423aec66d1969 0x19b4653475f81be 0x1dbe33689c08ec3)) (q (w 0x24223cac66d189d 0x37c43e47b3998a 0x1fce3368c2e8fcb 0x3292190c3211211) (w 0x37c4d147f58cda 0x1ff63368ccc8ff3 0x26aa403c66d198d 0x37c576481b81be))) (q (q (w 0x20a63368e3e9047 0x3d222bec0df0af9 0x37c4cd482d8cda 0x161e33685869063) (w 0x22e2353c6a71211 0x19b46bb483581be 0x20fe06f897a907b 0x1d0a30ac0df0c29)) (q (w 0x37c80d474381be 0x165e06f85969083 0x18a2426c0df15fd 0x37c3f3462981be) (w 0x164e06f85928fcf 0x3d4a42ac0df134d 0x37c41b485b81be 0x1063368040906f)))) (q (q (q (w 0x180a431c66d1131 0x37c58446038cda 0x21be06f89ac90cb 0xba109c0df0425) (w 0x19b41df402f81be 0x21c606f88aa877f 0xdca1c1c0df0705 0x19b43c143738cda)) (q (w 0x21d633688a08f07 0x2cfa43cc66d1169 0x37c036487b81be 0x124e336849280db) (w 0x242243ec8d91211 0x37c0fe405b80b6 0xa4e06f829283fb 0x2422440c0df14a9))) (q (q (w 0x19b449c406380c6 0x22663368b4a910b 0x4f244fc66d16e9 0x37c5d0413d8cda) (w 0x5e06f80169143 0x2eaa455c0df1811 0x37c62448b38cda 0xd9e06f8366916b)) (q (w 0x13022cfc0df0b3d 0x296c48444c18cda 0x23367d589089173 0x31ca46cc66d1e8d) (w 0x314246dc0df0cda 0x37c64348dd81be 0x24de06f8c5c91eb 0x242249cc0df1689))))) (q (q (q (q (w 0x37c30549479342 0x1e4606f87908c17 0xffa4a4c0df1881 0x37c5a643ff81be) (w 0x223e06f888e92af 0x2422015c0df0055 0x287c48449759a6e 0xf0e33683c292f7)) (q (w 0x335a4c4c66d1ee5 0x37c24749998cda 0x266e3368d3e891f 0x33da014c0df0051) (w 0x298448449a18cda 0x248633689209347 0x21a24d2c0df1a2d 0x19b4061486981be))) (q (q (w 0x7ce06f81f28187 0x267a120c0df0481 0x37c106499f81be 0x178606f85e0841b) (w 0x1d2a453c0df114d 0x37c0e8474b81be 0x71e0e3890883a3 0x1d223e6c0df0f99)) (q (w 0x37c0b9474981be 0x51e06f814682e7 0x13ba25fc66d097d 0x37c3e344ef8cda) (w 0x269e06f8a928f8f 0x622077c0df01dd 0x37c17f418981be 0xc0e06f830285ff)))) (q (q (q (w 0x2a20a9c0df02a5 0x10d448440a98cda 0x5463368150886b 0x2b8a4d5cb391211) (w 0xca448449ad81be 0x102606f84088653 0x24220d2c0df0349 0x3bb448441e383c6)) (q (w 0x4b606f812c937b 0x652058c0df0161 0x37c173419581be 0x9a606f826885cf) (w 0x242211cc66d0471 0x37c51543ab8756 0x89e06f82268cdb 0x11121f0c0df07c1))) (q (q (w 0x62c48440df81be 0x11160be88b48317 0x194143805d1495 0xd8e1b188fa80bb) (w 0x219a484c1b31531 0xc4c12049c18e16 0x271638588569387 0x271e00182111b61)) (q (w 0x5ea506c4650b45 0x13412b4a0f8272 0x27ca508cb170012 0x15141794a178d26) (w 0x9746c6817b01c6 0x15160dd8363116a 0x15140be8be1031d 0x12422281768a8b)))))) (q (q (q (q (q (w 0x151412c825b04ba 0xf1c189800906c6 0x3e4a222c3710206 0x249c2a2c7170b56) (w 0x181a493c027124a 0x1c5c573879114fe 0x292c3e78786943f 0x8c44f0833d0b8a)) (q (w 0x289c50080ad11fe 0x38c0be88271056 0x1c140bd81771e56 0x240448181fb0092) (w 0x85c10a846900a2 0x287c11986110402 0x23023c3c2010c3e 0x17140fc8ac7050e))) (q (q (w 0x14411889e1067a 0x9646e28a9683f3 0x209e001801f050e 0x1c5c57381fb0c0d) (w 0x155c1ce84c503f2 0x191c32180070092 0x1b8410b821516b6 0x1844100861f0f0e)) (q (w 0x18444938c7b0466 0x2eca0fcc61f0402 0xe7426246078982 0x1b845ad86470aae) (w 0x12400382330c22 0x18440fc89048f0f 0x19745c78f4083f3 0x9643fa850713de)))) (q (q (q (w 0x7544fc8bf90926 0x8cc10a80070b6e 0x184448245078c22 0x23061848f429057) (w 0x249e4d9825105c1 0x17324e2c9c50d55 0x135c4e24225844a 0x24344e8890b0d26)) (q (w 0x1aac46086b6938b 0x1c2c349898310ce 0x230648588fb0e1a 0x292c452833f13f9) (w 0x8c419e890b0b8a 0x271448688c100a2 0x141c49382250ba6 0x187c23486430f0e))) (q (q (w 0x8540fc85b718f6 0x5ea321c6110466 0x1e446428a4b01aa 0x23f448088e511f6) (w 0x12441582010c3e 0x2b6432187050dc2 0x3563088233042a 0x197612c865d0b99)) (q (w 0x240206dc0db02c5 0x27443c3c8fd0f22 0x20ac100861f01aa 0x19740ea86430dc2) (w 0x184411982150b6e 0xd419e40d583f2 0x187c0ea82510f0e 0x85441581f90402))))) (q (q (q (q (w 0x190c38286e10466 0x171405c40358c22 0x1976028833d02f6 0xad432e86e10f0d) (w 0x27bc01a8e0d0a0e 0x16dc100861f1cde 0x124001882b03f2 0x190c3088233042a)) (q (w 0x8c41c54035800e 0xf243c38051067a 0x3e344d881d504a2 0x35473b8399006a) (w 0x7e42db82010c3e 0x8cc10a80031056 0x190c38286e10c22 0xd61198611042e))) (q (q (w 0x80430f87871209 0x184436e824f0086 0x93c4804035806a 0x25d42d989a281ab) (w 0x191c2418c1683f3 0xe6601a82330c22 0x36c83388db11c9 0x2c5c0ea8b7311fe)) (q (w 0x1c0c38286e10dba 0x29940228049000e 0x964762848b08ca 0x85c01a8f6b0f72) (w 0x18441198399042a 0x22c440d88ae8793 0x190e47d81950a0f 0x191e482881b1205)))) (q (q (q (w 0x14ac178c2f10239 0x19764ac88f105e6 0x23bc4c082f105e5 0x2814071865d1036) (w 0x13ac272817d0a1a 0x58c0b0894f019e 0x206c4ef40cf81b6 0x15c06786431282)) (q (w 0x6ec1e4872909ea 0x1ee41d081bd04b2 0x118c53284650cb6 0xc02480451ed6) (w 0x18ec10b82151d8a 0x1b7437087050e06 0x9c11986110732 0x305a067c035088e))) (q (q (w 0xd40678e770876 0x3aca067c6110466 0x34cc32a40db8baa 0x6d438941618cae) (w 0x1fac2c285ae842b 0x16dc2e883a1183e 0x23fc36e85130dbe 0x11244444233874e)) (q (w 0x114474784730372 0x38dc48289070802 0x8cc2d78027067a 0x17c41d08c1f0fd6) (w 0x1b7c2db85cd0ba2 0xe9c47f84a50a26 0xfc407642338dba 0x212c3f58c9285e3))))))) (q (q (q (q (q (w 0x7ec4118675004e 0x1b7c34884a51206 0x40e447243998dba 0x204c1e4c9051206) (w 0x6d47c58e370e1a 0xfc417885f711aa 0x8cc1cc86d50ba6 0x23fc28983a70dbe)) (q (w 0x147c54842338dba 0x2bd447e88bd02f6 0xe8448188e50fca 0x129427e80e3183e) (w 0x144c1d385af0fd6 0x1b8436e88ff0dbe 0x1c36f8db68733 0x13f436e80e30fea))) (q (q (w 0x17ea21dc6dd094a 0x23543e3817d102a 0xa7c49083c30876 0xe6400f83070fea) (w 0x1fac42484fd01c6 0x144c37085af0e1a 0xc241d388ff094a 0x16dc1198e690b9a)) (q (w 0x336a14fc6df0dba 0xea422887e90c9a 0x7ec61a840105fa 0x9c48289071206) (w 0x8cc73485cd053e 0x1b742db88ff094a 0x8ce28983a70dbe 0x3d62118c23100a1)))) (q (q (q (w 0x41a4444429f88f2 0xcdc19a81b9139e 0x8c42d78a010a26 0x1564364439991f6) (w 0x190444b8709032e 0xcd40dc906906ae 0xe641cf8919066e 0x1b3c29785310a26)) (q (w 0x26521ccc2330462 0x1f1c48343c38c82 0x22d412e825911aa 0xc241cc81990877) (w 0x10ea1ccc2330462 0xdc42fd82310612 0x6e221dc2330732 0xcdc19a8e390786))) (q (q (w 0x144c47d839f0d92 0x8c4367852f0a62 0xf0e1d382330876 0x17ec845854b1841) (w 0xe661cc83c302fa 0xe341c88ce31a1d 0xf0e298817d097a 0x1a9221dc7cf0d91)) (q (w 0x8547c54449909e 0x1ac470244518dba 0x1944441451f836a 0x2394390847915f6) (w 0x241c48181fb11f6 0x1fe4213870d1026 0x1b242ad833d0d92 0xf0c27a8513074e))))) (w 0xe64228833d0466 0x2a5c6df0dba 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(2,8486371564852415193233),(11,130868618266211813188427790),(14,13423141001),(15,1581239),(19,639039),(20,76169927396920718954840096),(21,193519885615136),(22,118209782218911),(23,1032479775976032704315389599826),(26,15906488491),(32,74962256293718162583183475),(33,16913219647),(40,1294399),(41,981902929220067463),(42,75264155684692350341472413),(43,76473745654659724246352064),(44,9298244509318174482601),(45,995415378846400626),(46,9187564043224099520687),(48,3357667744022092029963),(49,972895727683526770),(50,139104932995265),(53,4888573282713417055802934101672075),(54,136354878382214),(55,138553297944777),(57,13893214406),(58,12953436223),(69,23575750664013640577925126),(70,105563922071569),(73,623988277804270923362629533844),(74,136903090692231),(76,118211393020039),(78,6494010598407149764641),(81,12886081569),(82,126456119214201),(84,824254949143666803),(86,103367400792108542871592982),(88,3357640721874572009491),(90,28110587807869520008265734),(92,76473745438468248488345751),(93,66498742345067554189582476),(94,8671005642625087848582),(95,626472924402976964624937893966),(97,100067571851379),(101,68725584298016),(103,1941675),(104,119310837670039),(105,972895730904850567),(106,933978),(108,87421309050966),(109,108203325485551235583762470),(110,1085473624679514269),(111,31133086873890274567962641),(118,1080992019110232239),(119,4169432585602509176864),(137,117659959279767),(139,1657386792527913033),(140,968380033428332691),(141,16643530809),(144,136345616367648),(146,1841989291568414730),(147,31133086873890826404421664),(150,7674777839166848221226),(153,9335174025159879524520),(154,3320540048901900681222),(158,75264524642086874934255731),(163,2398355978599809671185),(165,1085495066498539680),(166,1925210),(167,8486430102296889712670),(168,5050916743698128676759985917853811),(169,1837518681048334368),(170,128655142805639),(172,1753177),(174,129204428857517),(176,7464223873909382567510261274902572),(181,10551816850933027127318),(182,10551816850933027127310),(183,10551816850933027094542),(184,7018560560291902968517783527350291),(185,292768063793995808),(196,414374600588386321),(197,75264524642104469267742834),(198,8670902060383414247575),(199,10469515297),(201,12618117938602933084182),(202,409871550918410269),(210,309504657153580314506679263258),(211,824246153520488582),(214,1139547611097399374),(216,222104838832168),(222,139104396050625),(225,1121528811319795872),(227,8634044614227690414194),(231,34155991723241357808361504),(232,76170370235879774339989534),(236,5050926654774266365506549070626955),(238,8892375584756506886304),(241,9187514494833447780466),(242,1612345298024603689),(243,517290344743233387603466977292448157933625),(244,4612231017211466842174),(249,72541969292369486036828192),(252,75264524655616365983866994),(253,128658296430691),(254,463901001343385614),(255,86446239585457752233992214),(260,8855486620552029077654),(262,864777993900654624),(263,9187564045424129376432),(265,8855364982671904800830),(266,9335174029561080242357),(268,134702590951592),(274,5111763977949877277288987136196779),(275,20605366681673887102344423472401563686),(277,11437526295343385591830),(278,98967926169768),(279,864779099855601697),(280,14429921343),(281,9335174029560208081062),(282,129206509420715),(284,71032029764230422686130291),(285,119848848039963),(288,292768064666533920),(290,3288653839),(291,11142342363015744405542),(292,1121528813869965393),(293,9335174030110903435477),(295,1794162),(297,1135026966689980494),(298,4612194968620151078941),(307,11142342353119804121105),(308,309521582816053719262191419409),(310,1540297598853234743),(313,75264524642109967228846253),(315,118477091726176767405522960),(319,8523229028602338467990),(320,100617059377297),(327,34155991687204313848209440),(329,9150566895862279553056),(332,7084382987553988771984),(333,1179681),(335,4169342507561641214001),(337,100948737442090797922213902),(342,100617462112370),(343,100617327632498),(345,98968060182643),(346,100067571810419),(352,4612082370932885618717),(353,297140974715081595626671513649),(354,4464621029225755238432),(356,1053962173465280683),(357,3283862735735954161670),(358,1585329197147217937),(359,1080969475833340048),(366,138548934615101),(368,76171514199766513923522731),(369,59822521210098784730594229708680224808),(370,106113543618705),(371,1012672735531708855931235532832),(373,10738720915),(376,1080992019110371503),(379,13208620921142909927527),(382,12618036865563303231567),(383,4464621016580431929376),(385,309521583221999184124253274144),(390,1080985420496978064),(395,1035945575932190859),(400,132505044328562),(404,9187564043225575850098),(405,1040449725651345608),(407,128654605631527),(408,824246153520488583),(414,12886392895),(421,869290946021433483),(422,1121528812863619241),(423,4575067278447493840924),(424,32039633637626512138633226),(429,139100905865373),(431,76171514199764862038941876),(433,12885418039),(435,1072111387911702669827462397966),(436,118761685672083),(437,911200040096166688523939086366),(438,10552186154348875866134),(439,8892267506062165672111),(441,69521019978094682364231795),(444,11806208975238779568160),(445,11806208975238779502624),(446,11806208975238511067168),(447,9335169526511208890573),(448,1085495067438080145),(449,1117024664419754118),(450,7637740264971633303691),(452,10552465377525772836886),(457,869298093518282912),(458,968374537145278527),(459,220457719136328),(460,9335174029560207843494),(466,8671010147874519769257),(467,2072666),(469,8892371076209278574706),(473,126458401448087),(477,132505044328583),(479,828762948495548531),(481,626472924366146532371403833377),(483,1040455773166362759),(484,108207494967663784778072111),(496,3948013103325702045758),(497,1589821252104241226),(498,1992482575180009390086),(499,119857236664347),(500,1121528813870252208),(503,1085496716705276043),(505,1612398074985766950),(506,1080969473349263407),(507,12322888959833724805134),(510,534855082268526168386226962446),(511,1585333595462623264),(513,55501070128021961757398629006233034769),(516,48383813730321),(517,827043686533867342118183862342),(521,1058472919313989746),(525,12322906976431257542726),(528,1630361895557537869),(529,1630361895557636173),(530,13651108582383788711955),(533,1121528812326477993),(534,1855545174051389472),(535,213311497658440),(536,103915661418669),(537,8560329705974331482318),(538,8523368657784718033010),(539,1277985),(541,981870486579822624),(543,1121528812863414441),(544,93696215596104448922165270),(546,571996610391542082602971701303),(548,990463861641951598581708652594),(552,76473745650164369412513958),(553,1504246261309063182),(554,1504246261309030414),(555,1585333595194130464),(564,138554170359923),(566,4169360520860974448654),(571,960749673774033640112840310822),(574,1116998823077904544),(578,9298140877040802046033),(579,623997044324487282062639145134),(582,1085495068377948360),(583,9298122869237147484192),(584,824246703410618502),(585,1040455771018829939),(586,9298276011971886448796),(587,117112015798416),(588,851279297432117416),(590,15705333971),(591,34759827421229969580310534),(593,139104395731117),(595,8560329705972183736494),(600,1080977173152145472),(602,118211795902578),(604,117112149532786),(605,87421711687819),(606,1572897),(607,76171514199764863985188979),(608,569518312498392242719450267763),(610,963886882650996851),(611,981901281160478835),(612,981902380672106611),(615,28110329535413350150782982),(619,136351656190009),(621,1121528813870252205),(630,9187559539076595622088),(631,579425760936014692741844721727),(633,1581110),(637,1540279456911474758),(638,1540279456911474710),(639,1540279456911376406),(640,1540278906820018198),(643,579425457376087913271931486236),(651,9335137974921914081449),(655,76473745650164370486263989),(656,3539006),(666,1121523862846480534),(667,869290946961080477),(668,136350046027809),(673,1558296054712647754),(674,4243237584543737692202),(675,1558296054712582170),(676,1558295504352788506),(677,76473745650164371627180198),(678,8486470661086043594866),(682,2914864812663677116442),(690,8117553800061904306330),(692,224306613780509),(694,7600337807385903226906),(696,37480131907821365445066780),(697,121510733349021),(698,136904768422005),(702,50582904094752),(703,544986137815924768),(704,9298240005716868317232),(705,1585329197147226129),(706,69823804974937639165935679),(707,9298280536463375671411),(708,1585333595462557769),(709,35738154893343),(710,1080950782457413665),(711,856689267197407851383156326406),(712,12322934004626561294350),(713,34760565381070958293868591),(714,26599578080272879938953242),(715,355810211233259542),(718,193520221225040),(719,1035927973074952206),(720,193520221224992),(721,193520221159456),(722,193519952724000),(723,11806425149669825175584),(726,88521357631504),(727,3506238),(728,2914864804417272725521),(730,34155954829757059821068320),(731,15705333875),(735,1121528813870227632),(738,106113543676043),(739,11806425149669892284448),(740,1657393389933232205),(743,120407194779787),(751,716158662213771398),(752,15054128499941211496480),(753,1116979573369020446),(757,1585333594590093344),(759,981890282352779328),(761,626472924403067043765989015740),(765,12886196257),(767,824246153520504977),(768,12987070839973459787793),(769,569517405434966534088903802995),(771,569518312498405754068088193139),(772,16174530623),(773,481939041164967978),(778,11806208971939372072977),(780,1932092624492707862),(782,544756790485752738703819907216),(785,76171182131349388753494155),(788,11806208971389213605905),(789,1085496714558021798),(790,127008023109782),(791,8486488680436113793171),(792,37480722275694266527842348),(793,8080619774019407945867),(794,1139543212648169648),(796,9187564045425672847533),(799,108208048306936699987476518),(803,8634112117636982095910),(804,11437373169657520209951),(809,1657386792527921232),(810,1657386792527921200),(811,1657386792527724592),(812,1657386792259289136),(815,136350045773854),(822,544983389036855328),(823,11806425149670160719904),(825,132502896615563),(828,626472924402994984522079641788),(830,16443531378),(831,91282754466612317631332366),(832,11142297321521979711530),(833,136905640812658),(834,1085496168627806416),(835,1099002567986659442),(836,15235178610),(837,1117027411990839411),(838,869293695874433163),(839,1693419988130136120),(842,1693419987324829752),(845,1693419988130267224),(849,106114483200145),(850,921139219441970303187357696050),(851,1139547610493157490),(852,136905641074802),(853,1693419988130267192),(854,1711436585663037532),(858,1711436585126035516),(859,1711436585663037500),(860,4462635250374772020400477166534800),(861,109412029908202684592807978),(863,279240771163570190),(864,1117027412326383731),(865,13872496542212319518776),(866,3247018814125625311254),(867,9298280537014675341427),(868,50583440965664),(869,1080983771161509969),(878,2072690),(881,3246987288378746650656),(882,279253966913945622),(884,544983387828838450),(887,26599319789814406535397398),(888,3394610785512663023642),(890,396364600662482975),(891,8043753311868605218931),(892,9187564043225643262066),(893,225331384312137681361747558431),(894,129204361732241),(895,1932092074401251350),(896,1585329197415661585),(899,66526628003872),(901,3383358),(902,3440702),(903,26296202859679909463449626),(904,3407934),(906,1020120928945470868044624134224),(907,3473470),(908,4612208498113751007292),(909,4464621029226359275576),(910,3948017612972844769342),(911,4888645085047202526140889806864416),(912,508955141706596384),(913,8486470661088258408595),(914,36574175403855696391241760),(915,213856219643910),(916,1035945575932575878),(917,216055242899462),(918,218254266155014),(919,213308745809960),(920,4206091864026900660242),(921,828762947421626482),(922,224851335921670),(923,224853617901608),(924,9187577558973267247304),(925,119311441748175),(926,3514655),(927,3547439),(928,129204361674891),(929,463901001410535438),(932,797172872333688864),(933,4464634546622512685111),(935,4464634531778367258656),(938,1085473625686122641),(939,3514649),(940,3547417),(941,279240771163602966),(942,76171514199764863985320051),(943,7707625170669437038695704552898632),(944,1040432129907941491),(945,3383583),(947,9664340047),(948,1585335794418778144),(949,3547423),(950,33853797224871843798065196),(951,1135044009322422387),(952,220455571390504),(953,216059672625224),(954,3187015),(955,70730646931628243549544618),(956,1035947225669755014),(957,3186987),(958,1697298636805591089158),(959,103915929821352),(960,1121502421430042769),(961,950360137830416499),(962,69519986919880963575038067),(963,8043708217041411883050),(964,3186995),(967,3350835),(969,25995004526041467670028294),(970,981902930294153331),(971,1044962121573064870),(973,3547447),(974,4575067277897738027036),(975,3219787),(976,1585329197147611168),(978,5050916748228279671985533182509088),(979,508956791510786079),(980,75264524642109965081100456),(982,3547457),(983,218258695880776),(984,3099395317538511470598),(985,1121515066753458290),(986,3285329),(987,222656742391880),(989,224306009833544),(990,10551929453568162258970),(992,13872514559911175839800),(993,8376919924859704747417007618121800),(994,12886196287),(995,4169256928722756689952),(996,64685206127272410331078795),(997,465561775549407417097021457150760446427167),(998,6490985162157264901172992024117280),(999,14631010397),(1000,911198831170329078187952701488),(1001,3481935),(1002,3514703),(1005,562999987106463776),(1006,3187027),(1009,3383639),(1010,34760417753075723381891134),(1011,34760011924706101771370518),(1013,3514711),(1015,3383643),(1016,23288348830),(1017,9187460451637516640371),(1018,824250001341431923),(1019,3514715),(1020,48383880839200),(1021,916177787583101432530488442964),(1022,623997044287575771271648575603),(1027,1135041810500395123),(1028,9150666042123619909664),(1030,968361891486474387),(1031,8486326530506415587462),(1032,1135012669683376192),(1033,3449191),(1035,544971292731113504),(1036,118207567044679),(1037,4243233078742872473638),(1039,1035937327380496551),(1041,522480785270915134),(1042,3416427),(1043,623994626214575600481917567115),(1044,9297807598024261525520),(1046,9298239943588489093232),(1048,4464580488031875031078),(1049,33853944816845430664527933),(1050,3357663246472329019406),(1051,3357667743472269107214),(1053,37783101309053563100954672),(1054,1135041810835865715),(1055,292768064666468384),(1056,7707625169460437423097580949741640),(1058,1085487920612253835),(1059,3416435),(1060,3449203),(1062,409869901449396250),(1066,50033618042911),(1068,105563720744993),(1069,13873068568094002020408),(1070,623996742093032377856596467912),(1073,69520023853918002194219123),(1074,106394770402113085169074208),(1076,65894057930196370969837600),(1077,563013732344234046),(1079,544992735422562360),(1080,292764765259038737),(1081,508957341333971006),(1082,8043748803866770071667),(1083,118210386403391),(1084,569518312461471699435135221875),(1085,3394610785512663367712),(1086,8338887703498350567538),(1087,1585329197416046624),(1088,414381199000584218),(1090,623997044287575774020696080499),(1095,569517100915682962544873619472),(1098,8080642278821190688903),(1100,1121528811319795827),(1102,299615645461891783584133873686),(1103,76171514199764863649734771),(1104,1585317101915709472),(1105,85770027606044),(1107,1010265460739090184216986771485),(1109,4243165518152533000218),(1110,138553096110173),(1113,824256050333294707),(1114,292768064398032928),(1116,1139547610493419634),(1121,117659959279639),(1122,129203220201502),(1126,1121515067424546930),(1129,1085494517749383337),(1131,886441239347285044675279118434),(1132,1135041810433212531),(1133,8043298377928637079584),(1134,4243161012353412366358),(1135,117659959222411),(1136,100615985512586),(1137,13892198475),(1141,544983938792669216),(1146,1585403415860207648),(1156,9298244509315087335593),(1160,34155954829757058545614870),(1165,12322906976431257542670),(1171,623997044324487282064853688491),(1173,139101174472872),(1176,1040450275608486038),(1177,2332742054721546701964535277076506),(1178,13577366650333239771216),(1179,3800425643785434152982),(1180,3357586662186302021646),(1181,616564870211051010642616639692),(1182,1040445877024604298),(1186,2031705),(1187,1121523863517569138),(1188,32342566113845914806902846),(1189,4464634533977860276256),(1191,824257699667894444),(1194,9298280541962477576307),(1195,396364600662540310),(1198,8634112154473641828406),(1201,75264524642109967430238414),(1202,623997044324487282064853745838),(1204,828762947891486858),(1205,1504246261309063238),(1206,12322934004626561294410),(1207,14832836817),(1208,1020135437826175645975858102304),(1209,13893189833),(1211,3383655),(1212,9335169500119573987485),(1213,41875732783973988881666786822137716850),(1214,136355548889177),(1215,113813212446865),(1216,136354877718617),(1217,3449209),(1218,1135039612953682121),(1219,981890277923299383),(1220,9298280537012527595635),(1221,1925244),(1222,11437373169657520111647),(1223,1711436585662898236),(1224,1585315452715278367),(1225,157233854013454),(1226,9335151509361906786461),(1227,13577366650333239451665),(1228,9187460449436949430387),(1229,981904029939548275),(1230,36573880323514957748928556),(1231,544999332492329015),(1232,8523364149784292188275),(1234,4612167953620597465105),(1235,284758551601755814940188852238),(1236,3481959),(1237,986407080079573106),(1238,15975173127648921772049),(1239,4464634545523806371902),(1241,1121528813870399654),(1242,4612208498113751253054),(1243,12765628834750780792858),(1244,4612194984016132833342),(1245,116562259992721),(1246,824250001945419890),(1247,562998336093945885),(1248,3121214),(1249,292768064666525728),(1251,1058472368484507787),(1252,2482463),(1253,9187523502581048852648),(1254,13577312604387052888111),(1257,9335169526511208628397),(1258,11677474879),(1259,131945757810735),(1260,37783396497483990596558865),(1261,1040451924674601105),(1262,1020099166546521173416250572832),(1264,118209782210714),(1265,11437526296992653131814),(1266,4612194984014522073136),(1267,1121528812594897041),(1268,1080981022450434192),(1269,132503433502889),(1270,1040450825364340943),(1272,132502963167313),(1273,206716307144759),(1274,1139543212648366288),(1275,1121528814205984944),(1276,1044962122311065775),(1277,103914385932352),(1278,563016481592803357),(1279,2066283061724913590286),(1280,3514721),(1281,2892097),(1282,136352328237113),(1283,3449143),(1284,8855301943827094438029),(1285,86322065752154),(1286,193528072994848),(1287,87421711728779),(1288,69823399115038421580660870),(1289,299615947176828843780154654738),(1290,87421711769734),(1291,1693422187489157175),(1292,129207314809039),(1293,8855473083357954695207),(1294,792351447360743394244156686368),(1297,76171514199765411257778348),(1298,1049465171377447046),(1299,3449175),(1302,2547999),(1303,106115020226720),(1304,11745411121),(1305,96768768712843),(1306,7932820615057198170257),(1307,1139516820342284448),(1309,1117010367546597430),(1310,2892119),(1311,3416445),(1312,106114953126063),(1313,213310893555784),(1314,968389932254576791),(1316,128655746220065),(1317,1085473625686343855),(1318,120410952958111),(1319,544986138285834302),(1320,3383631),(1324,118211460325577),(1326,15680786373692984262704),(1327,1139543209829310624),(1329,1661872248266997774),(1331,127005875364010),(1332,106114617548960),(1333,4611978786491248934941),(1334,13208413754460270542886),(1337,1558314196654440474),(1338,972895731307700371),(1339,1116971876250738704),(1340,230281330858954635311359008774),(1341,936862532618076299),(1342,4612231017210124419128),(1344,9187564043225508806832),(1345,856711332602670283501880361034),(1346,3481969),(1348,131955691233424),(1349,127007553347719),(1350,136351858475181),(1351,1932087675817869326),(1352,1053962173465280650),(1354,75264524664630714949877934),(1355,9298244509318241452204),(1357,8486484158686758821927),(1361,120409409323041),(1362,968361341193633926),(1363,118208171532426),(1364,13893156945),(1365,9335174030109359808685),(1367,27918860446),(1368,32340684347767820887670790),(1370,4206091864025759563782),(1371,9298275992726473170974),(1372,123624987840968476690931730),(1373,927828394320977935),(1374,114363102060679),(1376,4612231004015917924414),(1378,9150670557824788332719),(1379,9298244486775031799964),(1380,12214345785),(1381,132505379938511),(1382,1504253408134668358),(1384,13208332681418425950255),(1385,1053939081573400711),(1387,12282028065),(1388,1499200),(1391,846849518089030855946956030024),(1396,12685009069),(1397,11745444009),(1400,284757342233196325944452268058),(1403,1630433364417462346),(1404,105563720646689),(1405,4362526768),(1410,508942496047685664),(1411,14020088508102268911676),(1414,8486470663288824971398),(1415,8080538683934596358288),(1417,13577366650333239574576),(1419,127008023109834),(1421,995413729243398294),(1422,1085485721589465289),(1423,120407194779795),(1427,136352328261805),(1430,7969961801734012715155),(1434,4206091864026900660247),(1435,4169450606598893985824),(1437,136905573990569),(1443,1121528812863496361),(1444,1121515068766822581),(1447,562999986703908926),(1449,27506161805062804009533446),(1450,127007620407462),(1452,96718677547956825762299933),(1454,4206132396423546994706),(1455,9187564032779745763501),(1458,13356005721448725102666),(1460,86441110967250403264217105),(1462,7626978365443625745080110658600992),(1463,12766200827087828934687),(1467,27381145676),(1468,1657386792527921231),(1471,1842020078430904330),(1472,114363102093451),(1475,188022327492663),(1476,120407261962397),(1480,968375087236817043),(1481,972895730905047175),(1482,16913219677),(1483,9187564034978970435768),(1485,1139516820946149533),(1486,14362591255),(1487,12322785372643577421855),(1489,72543260780689007853240461),(1491,9187523502031762817175),(1494,9187564043223428407462),(1495,1842040971433844776),(1496,117658348609675),(1497,8486475169637500305608),(1500,1121523865061089449),(1501,36271648864101102483046444),(1502,8486331036855090659496),(1505,37481017459623294560436276),(1510,9335174030110903435433),(1512,1121523315976364201),(1515,1040455772629491847),(1516,1121530463808970968),(1518,1080992019110232231),(1520,87971601817739),(1522,9150553451042149302422),(1525,1139543209829384365),(1527,101716906614955),(1529,1860035030454681622),(1530,1040450275608510671),(1531,1121528814205984976),(1532,1040455772025577647),(1533,8855378519866314465441),(1534,106114617491601),(1537,100615985488010),(1538,869295895300268189),(1539,869298093920878737),(1541,119857237680263),(1543,15827824379233628250182),(1544,12765664862997775466522),(1545,41875570507365394249641955350841368724),(1546,1085496714893582504),(1548,1121530462130905259),(1550,224306345467980),(1551,12618090910408166268998),(1552,136902151184556),(1553,132502963200105),(1554,968374537145409671),(1555,103371053603256341564637254),(1556,8486466158589753491595),(1557,12765664862996902658067),(1560,75264635318065312367788238),(1561,1666466560019808338),(1563,76473745654651475627057297),(1564,100616052662407),(1565,869298643475431581),(1566,1085473625753395357),(1567,37783101318056363772248104),(1569,13577366650333239771215),(1570,30830486416546749686562822),(1571,75264524642109967228846280),(1573,136903694131257),(1577,7383693401798483610300883088785451),(1578,562993938047434781),(1580,139103053611165),(1584,118761684885575),(1587,1085494518957547718),(1589,1085473625686147217),(1590,1121523315976626377),(1591,132506990485703),(1592,132506990485680),(1595,9150670557827942645841),(1598,1085473625417687185),(1601,198465338834984),(1604,127008761258150),(1605,1085481872358776937),(1608,828762947421692051),(1609,103367400792108542938767439),(1610,12322780866295170981919),(1611,12618090908207934595091),(1612,11437274093764252844054),(1614,1040450275608092807),(1617,8560329705972183711912),(1620,14564319433),(1621,9187564032779745624237),(1622,136903762043084),(1623,1121523315976560841),(1628,1139547610493149365),(1629,126454441230369),(1630,1918668573440794230794),(1631,111225787599529898595065903),(1632,127008761233513),(1636,1121523315305275561),(1637,12885418031),(1639,28724166703),(1644,14564376781),(1647,819742003734659211),(1648,87421711761553),(1650,128648968003659),(1651,1044962122311327951),(1652,1121515068766748853),(1653,118211460325511),(1654,9335174029561080512725),(1655,7464550728467797665528642026471471),(1656,921139219441970303187357958226),(1660,10551929453568162258958),(1662,179775788908616),(1664,13208413748962376736809),(1665,34760011924705551143452694),(1668,1139516820946133137),(1670,36272091640008665385730100),(1671,1139547610493198520),(1674,129206576603275),(1677,129206509478033),(1678,9298244509318241714379),(1679,9187564043225576104141),(1680,76171514199766512648708300),(1683,127008023118031),(1684,111611168940171),(1685,932353985255563403),(1687,12215107647),(1690,28723126303),(1693,1040455772629557383),(1696,869295894897623185),(1698,9150666051479267909830),(1704,188022327394359),(1705,12618090910408166268950),(1706,70428415458710187276583046),(1711,96718677800160054565314592),(1714,9335174027361385939125),(1717,1121523865061171369),(1730,37783396502006285545832488),(1734,96768768565387),(1735,116008611299462),(1738,3910943954999190028298),(1739,70730204169238078947467402),(1740,119311173279942),(1741,118211392749703),(1742,869298093987979409),(1743,132505044336785),(1744,9298280541963685331113),(1745,1824007878944710662),(1749,132502896590993),(1751,132502896615594),(1752,1035927981598785670),(1753,32039412254177976394047494),(1754,109413152407687),(1755,128654605861002),(1756,132502896558225),(1759,284758551601751309691831050266),(1762,1049465169229701254),(1763,869295894964723857),(1765,4746593926611233867846538387513376),(1766,76169041660440417046806560),(1770,86871888756769),(1772,118761685573767),(1781,8523413684433464967302),(1782,8634112154477668819078),(1783,118208238706823),(1785,128654605861019),(1788,1040432681274695830),(1793,1040455773166624934),(1796,120407261962379),(1797,69823804979453883109982342),(1799,120407194820742),(1804,131951059410991),(1806,1121515618656968902),(1809,96218878623882),(1811,131955220938833),(1813,1925234),(1816,136349911556124),(1817,136354072313945),(1819,12215238719),(1820,10469744731),(1827,129204831092790),(1828,91819959640199),(1829,1121502421899878560),(1830,96768768532615),(1833,9187577558973266985127),(1835,12416573609),(1837,132503232192657),(1838,9335174027362191507637),(1841,132505379938449),(1844,131957033476281),(1845,1135026963468754974),(1846,10604478497),(1847,1121523315976298665),(1852,16643727447),(1853,1117024664621293736),(1858,16644751449),(1863,1139516820946280621),(1867,1085494518219399313),(1869,15637799081),(1872,1134993977985957921),(1874,127557711626329),(1875,1121528814205788361),(1879,12214067223),(1880,1121523863517569184),(1881,13208386729564038815782),(1882,128106460790951),(1892,8892389086209204600913),(1895,11812593703),(1903,9298194954321929101383),(1912,70730646931632093517660294),(1916,105563585773601),(1920,6789226072426199376019),(1922,828762947488833683),(1924,986406528176349318),(1926,1121530463808970936),(1928,6789226074074862731402),(1929,828762948898177171),(1931,869295894427861149),(1933,869293696008708268),(1935,1058472370632253579),(1936,828762948495466634),(1937,100615985512595),(1941,13355924648408021327914),(1945,7084274891266051932299),(1950,963879732268687506),(1952,74962256293718160435437736),(1957,2250736989464842010634),(1959,1121502422705234089),(1971,968375087236792467),(1972,1040432681274720431),(1973,114363102224523),(1979,8523364137141049614495),(1986,222659493994568),(1989,828762948831068275),(1990,9150666051479267565734),(1991,34457559077345613054541851),(1996,100617126535303),(1999,4612172455569883889693),(2000,12470512453119216607250),(2003,963870386218524806),(2004,127005405601961),(2007,1121502422235340957),(2008,1751930493697449994),(2013,1085495067438227601),(2017,9335174032310597722319),(2018,1823983689688825871),(2020,127005875372207),(2025,1010267275345448851108805279782),(2026,7261399777570449922909246547361830),(2031,1135043460169924701),(2033,32039633637626512138633243),(2035,11812519982),(2039,27203745666519785963405327),(2040,1121528813870096557),(2041,7600923328665922953231),(2042,1035907085978181711),(2046,1121528812259319953),(2048,981863889644429391),(2049,100617126535337),(2056,1135026962529230864),(2059,1121528813870317752),(2063,4612104892779514535976),(2066,13872496536164938293303),(2069,9298244509318241558704),(2074,9335174030110903369933),(2077,12323073616215009779759),(2078,113260301246479),(2080,86446239585457752233992206),(2081,9663946783),(2092,136353266999374),(2096,1139547609419407541),(2097,869298093786652817),(2099,10470162465),(2102,138555109113945),(2106,1135043456009175133),(2112,1121502421430018193),(2114,869293695404581009),(2117,10604380193),(2120,1135026962529230881),(2130,74055192922060975312060616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2398858 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ec2c18d091111 0x1b842d78a01120e 0x3d3c0dc45f78a26 0x38dc1788e8f1a1e) (w 0x114428f854b0bee 0x8cc29883990786 0xe6623786e285e3 0x9c48289070802)) (q (w 0x241c39088fc8787 0x1b7c1d383c308a3 0x5f4495838c8a3f 0x12c41f0451f8a3e) (w 0xe9c5248199121e 0xcf4228833d0dbe 0xe8406883050a3e 0x174470185f11cd2))) (q (q (w 0x144c11982f10b9a 0x34636f86dd0b6e 0x60645881811191 0x8ce6a98a270e19) (w 0x4c40b6803b1821 0x1b241e8842f0e4e 0x8cc07a80fb11d6 0xbc62d787f70e7a)) (q (w 0x15f219ec7ff0b49 0x297c25e451f8f9e 0x1a14384454b82fa 0x26541ae83f107d6) (w 0xfae0db86c10c7a 0x144c2f984650ff1 0x18f403283630a96 0x17ce3ca860687e3)))) (q (q (q (w 0x241448089491205 0x119422385f311fe 0x27dc13e87a88be7 0xf2446a45f78366) (w 0x198c409827d0ba6 0x17dc2f9870d0cce 0x1abc2db83f1035a 0xd8c16f87090dbe)) (q (w 0xd7431e86dd00ca 0x2aac62c43f18dc2 0x15642be45f387e2 0xd8c2a585f308ca) (w 0xfaa1f8c3f100ca 0x319a1f5c3f10dbe 0x1b7c2db8c5918de 0x11941f045f38c7a))) (q (q (w 0x281448288fd0e3e 0x2fd41b182df11f6 0x1a443a546119202 0x18f41ae85f30e12) (w 0x119428d874e8c83 0x190448983150e3e 0x128c1b186e10a96 0xd742f987090d22)) (q (w 0xe8430846418c7a 0x1b8432088ff0a16 0xfac25186df0a96 0x6dc34584e30d22) (w 0xd742f9870907e2 0xd761f8890b0c7a 0x974485881711f5 0x128c1ae89d307d7))))) (q (q (q (q (w 0xd3a1aec3f10a96 0xd7436e43f18616 0x128e16f8bea86bb 0x199c23283630a3d) (w 0x152c370863d07d6 0x1a921f5c4a306ba 0x1cdc427882105c6 0xb8e18583110ee2)) (q (w 0x1d2433384650329 0x1c34409884905c6 0x2294480890303f6 0xfac35e85f711f6) (w 0x192c36e86df0b6e 0x18f410d82df0dd6 0xd8c1ae854b0dc2 0x9847ea435d8946))) (q (q (w 0x152e12e89f687d7 0x30aa2f9c4650af9 0x61445e412b8256 0x7c1c981da8bef) (w 0x5fe0bf88a483b7 0xa6a1c9c2331201 0x7c0be8e37180e 0x184428e83928c23)) (q (w 0x7c1ac88e501e2 0xe4e25e857711fe 0x2c6a320c80d1469 0x464263857b154e) (w 0x2f841c985770af2 0xe4e25e85f702fa 0x10da263c1991df1 0x149442043938726)))) (q (q (q (w 0x219c2d185a110fe 0x27d403745778ffe 0x2b7a037c96f091a 0xafc1a74579894a) (w 0x19bc0e7822903da 0x1eb423789cd0b8e 0x1e844028a851016 0x174c2ba86b683db)) (q (w 0x20145428c430c42 0x6e22bac801147e 0x1a4c4ec457b9d36 0x243445288fd1112) (w 0x119401546439216 0x196e0eb825a8ca3 0x21c232ec15908a1 0x8645ec4663864e))) (q (q (w 0x866141827d202e 0xde2141c4a5170d 0x1bfc2d74685862a 0x23b44c382f28d17) (w 0x1b3e64c88f88d83 0x1b8e623896312a9 0x9c14d84710b49 0x270458346ff9112)) (q (w 0x1a1450183fe8e07 0x1c4e31085448e0b 0x29238fca0306f9 0x434054474982aa) (w 0x15f23a7c3830e97 0x43443a4791853e 0x1b5c17d89a08f2b 0xf8c2d147b98e72)))))) (q (q (q (q (q (w 0x2056232865687c7 0x111c01380770d7d 0x2d5421a48219112 0x2be441044359342) (w 0x208607188bd003e 0x2a0a3f8c01f0fe1 0x126c2a483e70352 0xcfc480801f0fe2)) (q (w 0x7c57c820c87cf 0x95c12e804707ce 0x2e4c0048417009a 0x208446a80c50a0a) (w 0x83645e846307f2 0x3142828b930011 0x241c3e388fa87cf 0x138c39c806c8fe3))) (q (q (w 0x26ec2458489086a 0xbec2828b9308c2 0x33ba1f3c3e7041a 0x33b436c89070ba6) (w 0x235438588390706 0x111c013825b086a 0x11942828b93003e 0x1b64036443589c6)) (q (w 0x1ee402046d997ba 0x14145c984350db2 0x122425a85b709c6 0xf9c23089bb0916) (w 0x118c0268419041a 0x3142828b930012 0x289c74284fc841b 0x44404a88ff0e1a)))) (q (q (q (w 0x126c0718447004e 0x3cf2088c20d018a 0x44606281110a12 0xf8a106c2dd11f5) (w 0x2af4231846507f2 0x44408942dd8046 0xb762af82dc8227 0x24321f1cb950af9)) (q (w 0x444087890105ba 0x17dc36f849b018a 0x2914089410f8dce 0x142454842dd8a9e) (w 0x337c087811305ba 0x34aa087c0c50222 0x131412741118a12 0x43c08588fe8227))) (q (q (w 0x44e08984c285bb 0x1fe219ec7e30679 0xb7456c851d0332 0xf9e2328447004e) (w 0x38c23083a10d15 0x111c01382dd0936 0x119419e42dd87ce 0x4547428abd09fa)) (q (w 0x31424d80e311fe 0x58c718433d85ba 0x168c19f8e330ac2 0x1e8c3ff83790b4a) (w 0x107402580470e16 0x120c27284e10966 0x111c01384651596 0xf9e19e850908c2))))) (q (q (q (q (w 0xb4c0b188ad0af9 0x107419c804b008e 0x13842598b971676 0x2b2c24184e509c6) (w 0x14240d6846108ca 0xb7422380270a0a 0x153c20e404787ce 0x237c01180730673)) (q (w 0x31402383e7822a 0x3141f3404785ba 0x76400443e785ba 0x42428285090dae) (w 0x11c1848a0507ce 0x23ec16e810f018a 0x7662648e2a808f 0x11c1f3c415018a))) (q (q (w 0x43c0238419154e 0x43c0848d8e808f 0x3144cc86dc886b 0x1224367891e8913) (w 0x1b041848a05169e 0x131624d80e305e6 0x70450d85a71229 0x122447c44c5898a)) (q (w 0x1f1c5a78309140a 0x131447388ed11e6 0x1e8c3868a070936 0x36c446a44898e16) (w 0xb7422380270912 0x5da244c10f0212 0x382c1f68a1117f6 0x1224693849d19ce)))) (q (q (q (w 0x43c08482dd018a 0x10640258411009a 0x11c1fc8435082e 0xfb446f833887db) (w 0x1034261448985ba 0x1ce419e449d873a 0x130c209839b09c6 0x122420a8d990992)) (q (w 0x4540108023093a 0xb74062804707da 0x12741f38338808f 0x45616e80c511be) (w 0x111c01385f308c1 0x34ac0cf88ad0a12 0x142437b86dd086a 0x11c08a854f0a0a))) (q (q (w 0x1942344339821e 0xa4e2a18292867b 0x1fe471985611c61 0x1184232833d0526) (w 0x111c01385af0fee 0x5dc0d0819f13d2 0xe7425a841d0096 0xfe424d854f0672)) (q (w 0x454284810f008e 0x11c20c8aa6808f 0x23fa023c10f022a 0x38c1d085090a02) (w 0x16bc3f584630936 0x11e0238447004e 0x314087810903b1 0x15440bb40c5883a))))))) (q (q (q (q (q (q (w 0x8c2318073018a 0x11c0be810f1b1e 0xb7408888de818b 0x43c062804702fa) (w 0x1cf4821836c808f 0x1a1a062c8bd0b5e 0x304a087ce2b0b66 0x8aa088c2d50c3a)) (q (w 0x395c0dc411581e2 0x8ae517839103b3 0x77a149c19f01ba 0x7c0328da105c2) (w 0x95c534821685bb 0x20fc26c82c2842f 0xb0e38c87030482 0x109c08e8a79023d))) (q (q (w 0xce6281877885c3 0x24c219ec5370455 0x32b41b6cbf5008e 0x30821f6cd1f07cf) (w 0x176143805d0c72 0x3652209c1871169 0x38ac0e34415843e 0x1eb4518837c8833)) (q (w 0x1fc098816c886b 0x39607281248913 0x4962ff83310bbd 0x104a24ece630ccd) (w 0x122c675441384ea 0x4640cf8a348987 0x13160ce802c8233 0x14ca264c0b509f9)))) (q (q (q (w 0x12144b044d98d52 0x1ffc2d287db0d92 0xdf2242c51d0e16 0x1da440587ad1592) (w 0x66c38f870089c3 0x15841bb879089cb 0xdde1358271069e 0x13f62ae855b1785)) (q (w 0xe841e086f511fd 0x40409b817a8a03 0x148404280168a07 0x155401e8fb08a0b) (w 0x54c0b987368a6f 0x54622417386ca 0x1a2c28c8037025e 0x129411986bf0eb6))) (q (q (w 0x3e40f282ee86cb 0x1814110877d197a 0x16ac33885410c16 0x204c5038711104a) (w 0x153e09781310e1a 0x176c2de83d30d35 0x93c36e80428aa3 0x3c46a983a68ac3)) (q (w 0x1944a288e511fe 0xd4c28b81b88b4f 0xa1c2d382311496 0x145e2b088e50946) (w 0x6846e38a2f03b1 0x28f437f41d9850e 0x76403289450a2e 0x182400f88e50946))))) (q (q (q (q (w 0x10c373890883b3 0xe3c51783910932 0x1b8a24cc1d9050e 0x37c48186390b6e) (w 0x8c447f815901e2 0x22241278643050e 0x111c00f88e502fa 0x764021819f004e)) (q (w 0x37e30484990342 0xa1c06f84311495 0x241417b825881bf 0x187c33285d30dce) (w 0xcfc78686b51206 0x30840dc8a4b05b2 0x28fc4bb828701be 0x1ffc12786431002))) (q (q (w 0x2434452856f0b46 0x23940be888908e2 0x67c0138447003e 0x12640d081d90086) (w 0xcdc56340df8c12 0x67c127864301be 0x76402184990342 0x7c013844711ca)) (q (w 0x37e00f8e370c12 0xe341c883531e35 0x12cc85241d99d1e 0x3b216cc8070736) (w 0xb6436b86d50a62 0x3b61188027088e 0x15d42b781910b45 0x3b402a88a508de)))) (q (q (q (w 0x34bc06f8907004e 0x1b844868231003e 0x16dc482833f00ea 0x260c4f940558dce) (w 0x242c34986b710da 0x1b9c482862100aa 0x239406f8907067e 0x156370890d003e)) (q (w 0x21fc3738a5d1009 0x97471388a50ade 0xe2c0be81a1033e 0x9c2238055071a) (w 0x7c69780df120e 0x156370890d0462 0x1a5448283d50f85 0xc6c16286df0786))) (q (q (w 0x389c472890b128a 0x260c3ff84470342 0x2e6c71c887f1006 0x241c0be80271202) (w 0x15402181d901be 0x7c6978e370462 0x290c1d1890280eb 0x32b40dc841f1cde)) (q (w 0x1c9c061850b0172 0xe840bd849b0942 0x106c00a85430256 0x16dc6e5891b0802) (w 0x1fbc03a86df120a 0x18443f87ff14a2 0x5f40d08e271c72 0x2e6c74781d9114a)))))) (q (q (q (q (q (w 0x8c4021890100a6 0x111c71b89071a5e 0x15406f801f004e 0x389c28e812680ab) (w 0x7c5208e3680c3 0x684030890280eb 0x111c7258e6f02fa 0x23fc02880df004e)) (q (w 0x18600f88e51c6e 0x11cc061c6e111b5 0x418c51b888902fa 0x9c03081b906ae) (w 0x241c71b805111fe 0x16dc00f88e501be 0x18602a80750dbe 0x7c0d9833b1d1d))) (q (q (w 0x22747d4890281db 0x6e4742831b01e2 0x1d4030890b01da 0x37c4838e3711fe) (w 0x18600f805511ca 0x36740be8e270185 0x37c0138447145e 0xd4c00f88e511fe)) (q (w 0x30e02a805100c2 0xd4c370861111b5 0xa14444847300c2 0x38dc47f88e50186) (w 0x1544838027003e 0x3304621406181be 0x1b9c48285b70187 0x201448183a1150a)))) (q (q (q (w 0x5642d289110d8a 0x111c0be81a11c4e 0x243406f8907004e 0x3c402880610086) (w 0x7c472805511fe 0x24342b7883a81db 0x241c013847300c2 0x1b9c482412781be)) (q (w 0x222460288a5024e 0xcfc12e828500ea 0x38dc076838d0722 0x7c02880610086) (w 0x9b41d080c280a3 0x217c48187e3150a 0x3a143e0889d10ae 0x37c48380271216))) (q (q (w 0x23fc0788061121a 0xc2400f88e500aa 0x30e2db890500a2 0xcfc45281591f3d) (w 0x1d40dc838f06aa 0x30c19a80ed066e 0x37c48389050c42 0x14402a8061121a)) (q (w 0x14603080430dce 0x156028824f0085 0x14602a80510db9 0x23fc02884bd1221) (w 0x1f141b188e5005a 0x1f14016815900a2 0x156028836311ca 0x38c02881790f89))))) (q (q (q (q (w 0x240202ac05500c3 0x1b74370806111ba 0x11943668995031e 0x18f463886670cca) (w 0x275402a890704fa 0x1f1401688ff11f6 0x156028836311ca 0x1f1436e86df09dd)) (q (w 0x23ec4ea836311ca 0x1294499406180a2 0x50c7c589010376 0x48c4828f110dba) (w 0x1540bb86df1e0a 0x6e403089030752 0x23fc47d89d5004e 0xd8c47287c5005a))) (q (q (w 0x36fc36e405580a2 0x50c48289031202 0x5dc36f80610246 0x1f1401688ff004e) (w 0x3c44028836311ca 0x41841968f010a26 0x23ec4ea8055036e 0x1441b188e50f8a)) (q (w 0x5dc61c8e0e80ab 0x1441b188e50f8a 0x1b7c6728af080eb 0x12453389030dba) (w 0x3a1408081070012 0xb447f802702f2 0x48c03a80431202 0x27541b188e502ee)))) (q (q (q (w 0x15402887c511f6 0x1f3a02ac0750086 0x16942d084710b5a 0x14ec64987e30ffe) (w 0x5f402887c5004e 0x7ea03ac90300aa 0x36e40dd85c30dce 0x1ffc2d284711112)) (q (w 0x9c3f487e31352 0x14447d89d51206 0x5ec0e98e0e8187 0xd8c47287c51b72) (w 0x37e02888fb13aa 0x38c06f8b0f02f5 0xea40be80c309fe 0x1443e280271206))) (q (q (w 0x23404340c39202 0x1cb40bd87470276 0x12a407180110076 0x16d423689110732) (w 0x1d448080c3120e 0x59c66580270752 0x1540be80510f8a 0x173c43c403b9206)) (q (w 0x2a430182ab0012 0x111c085839510ee 0xd8c47287c5004e 0x9e02888fb13aa) (w 0x9c47f81590075 0x18402140278ac2 0x10a01dc027049e 0xec27780610dce)))))))) (q (q (q (q (q (q (q (w 0xd8c47280270f8a 0x9e02888fb13aa 0x3da47bb86890b09 0x23940e484ef1cae) (w 0x23ec4ea87c506c6 0x25a201dc02700a2 0x1f1401d8741074a 0x23ec4ea80270392)) (q (w 0xee028836311ca 0x9c19983bf0ac1 0x23ec4ea836311ca 0x2274483404380a2) (w 0x27ac08d88ff1d0a 0x1f1418280e30216 0xd8c47280270392 0x242c02888fb13aa))) (q (q (w 0x400c01340559206 0x23ec4ea836311ca 0x10c02a81f700a2 0xa2013c0270076) (w 0x115a01dc0270a3a 0x9c2d740438a36 0x156013852080a3 0x1861f484970d8d)) (q (w 0x1fe203ac4710055 0x3ec42174087804e 0x1b2439e846b0912 0x23601385af0ff2) (w 0x166421783d307c1 0x3c4c7c540c3804e 0xbbc516816a81bf 0xf046a240ed804e)))) (q (q (q (w 0x4ae121880e824f 0x1b920d9c0270e15 0x9c4e141b7804e 0x76637385b68393) (w 0x452118c1d51379 0x1d6a136c0270382 0x314c79542c5804e 0xaf427e42d98802)) (q (w 0x1ffc34785a10ed2 0x1d943b183d11306 0x1ef42ca86ef0e1e 0x202217bc02701fa) (w 0x9c1264337804e 0xcee013837c849b 0x5aa1aac02706f5 0x9c0b7416b804e))) (q (q (w 0x5b6013816c82df 0xbca177c02705dd 0x9c1bc42f3804e 0xd8e01389dc86af) (w 0xbd2176c02705d9 0x9c35f42f5804e 0xdee0138a6a86f3 0x2d3a1bec0270d91)) (q (w 0x9c5ac438b804e 0xe660138a7c872b 0x2db21d1c0270fb5 0x9c37443a5804e) (w 0x107e01386fa8787 0x1c32218c02710e5 0x9c3884457804e 0x11ce013871688db))))) (q (q (q (q (w 0x1e9224cc0270e39 0x9c3f244a1804e 0x12a60138d5e8947 0x206a25ec0271371) (w 0x9c41144ef804e 0x145e013857c89fb 0x20c2290c027135d 0x9c4354543804e)) (q (w 0x15d601387068ac3 0x15fa2bec0271069 0x9c4f2457f804e 0x1656013883e8b0b) (w 0x2132160c0270581 0x9c2d84599804e 0x16ae01388548b4f 0x1c6a2d6c027106d))) (q (q (w 0x9c4da45af804e 0x16d6013886e8b63 0x84a2edc027137d 0x9c3904213804e) (w 0x17ce01387248bbf 0x11022ffc0271101 0x9c0ff4441804e 0x180e01388aa83ff)) (q (w 0x2872304c02716d1 0x9c5274611804e 0x190e01388b48c3b 0x7a233fc0270cfd) (w 0x9c49b41e9804e 0x1a2601389388d0f 0x182a347c0270e31 0x9c62a460b804e)))) (q (q (q (w 0x1afe01389568d6f 0x123a360c027111d 0x9c014448f804e 0x1b1601388688053) (w 0x9020f9c02703e5 0x9c4cf4241804e 0x1b3601390408d93 0x1f32090c0270241)) (q (w 0x9c0a346cf804e 0x1b6601387c6828f 0x622372c027134d 0x9c1814189804e) (w 0x54e01381528607 0x1022374c0271581 0x9c0d24409804e 0x4b6013812c834b))) (q (q (w 0x952058c0270161 0x9c2b64255804e 0x65601381948adb 0x1602113c027044d) (w 0x9c1344581804e 0x1556013855484d3 0x19b21f0c02707c1 0x9c201466d804e)) (q (w 0x5c601381708807 0xb9a377c02712e1 0x9c28342e7804e 0x31601380c48a0f) (w 0x1c1232ec0270cb9 0x9c34246f5804e 0x1bee01387128d0b 0x8ca345c0270d15)))))) (q (q (q (q (q (w 0x9c21d4233804e 0x114601384508877 0x191a2a2c0270a89 0x9c3c34647804e) (w 0xbc601382f08dff 0x1fc228fc0270a3d 0x9c08a4703804e 0xb0e01382c2822b)) (q (w 0x122221ac0270869 0x9c2094489804e 0xf8e01383e28827 0x3732242c0270909) (w 0x9c2704705804e 0x139601384e489c3 0x14121bbc02706ed 0x9c29b4505804e))) (q (q (w 0xd9601383648a6f 0x15a013c0270a9d 0x194243405780ca 0x153e7078176890f) (w 0xc0be8187117a 0x18ca0c3c01f11f6 0x22f42e78973008e 0x98c1bd8147114a)) (q (w 0x7c47d841711aa 0x198422f4187830e 0xdee0ea89f904b2 0x211448681871111) (w 0x105c12785b706f6 0xdee2328516830f 0x105c00184f50e51 0x1c2e28985a48e0f)))) (q (q (q (w 0x9741848d8d02a1 0x155c2ca8357087e 0x145c2ac881120ea 0x1eb400f8003014a) (w 0x144500870b00aa 0x419c00f820d0966 0x119456584b30c66 0x2c74422824f08be)) (q (w 0x105c0c3870711fe 0x165447d41518dce 0x7c6c6825d030f 0x54458289068e0f) (w 0x7c106870711aa 0x50c42c801f11f6 0x7c1174707803e 0x11942c2422f82fa))) (q (q (w 0x2c1448f891708be 0xfd600f820d07ea 0x2f44105829d04b1 0x7c53381d51f1a) (w 0x7c459829c8b0b 0x14d41968ba68e17 0x9640dd86468e1b 0xe84105870b0e1f)) (q (w 0x2bac50482568e23 0x118c2c28711009e 0x1b9c2db801f082e 0x7cc48c4585849e) (w 0x105c2c288d507ea 0x7c106822f02a2 0x145a0f9c7070dce 0x241c2328b051022))))) (q (q (q (q (w 0x834117841708be 0x1c1c0a888d5003e 0x105c001872887eb 0x155c27683828b0b) (w 0x105c00185850966 0x9742ca44ed873e 0x2b640ea82590e23 0xfd44bf897309da)) (q (w 0x834383822f03e6 0x7ce0a8801f082e 0xce425987fd0705 0x11c3c181d50b0a) (w 0xc23189730c66 0x7cc0a8824f082e 0x18cc1db8462845f 0x11c1b943f5882e))) (q (q (w 0x1614127800307ea 0x116c73d85ca86e7 0x13ea1dcc3b9195e 0x126c23183a10a3a) (w 0x1443f583b90c66 0x23fc37385b70926 0x8bc1b9824f082e 0xdcc58b815103e6)) (q (w 0x1b8420b81f3045e 0xc0248db082a3 0x7ce0a88417162e 0x8be2ab85590a2d) (w 0x2b2c4138aa30966 0x1b9c22f8465108a 0x7cc6d8820b0dc2 0xc20b8b1702a2)))) (q (q (q (w 0x2164106859486e7 0x26c14287d102ee 0x15cc4b7830d110a 0x1b8422f846512e6) (w 0x6cc41c825d082e 0x175c2ec8c3e8773 0x260483686570cb2 0x145c2d284d312fa)) (q (w 0x97452082b72116 0x6cc41c80511402 0xd8c589896687eb 0x2be43e889070d9e) (w 0x5ec4dd87fd07ea 0x155c02384b30672 0x6cc3d688390772 0x118c001837300aa))) (q (q (w 0x1b9c22f846512e6 0x1b840a88b17049e 0x1c3c12e841703e6 0x118c1d0824f0dce) (w 0x61a0f9c417162e 0x4fc0c3c859041a 0x363412e86e10286 0xb1441c836a8673)) (q (w 0xa146ea88c30366 0x363412e8339050e 0x4fc0a186e70dc2 0x117c23281510246) (w 0xd8219cc1f3082e 0xa146038a2f067a 0x5dc534908b067b 0xdae19c86e102fa))))))) (q (q (q (q (q (q (w 0x2a2418681130aad 0x7cc20b845f000e 0x68c24740078672 0x1c1428a33067a) (w 0x105c370845f08ca 0x2a5a089c36b03e6 0x96451981a39d6a 0x118c0a88113050e)) (q (w 0x44e20b86e10dce 0x239a0d1c1a304b1 0x1e6c19d88bd131a 0x3a1427d433d8f5a) (w 0xcf21b5c8ff0fda 0x5ec44f836b140a 0x18cc24d804709be 0x8942e6806b0376))) (q (q (w 0xe840d1825d0cc2 0x1b840a888ff08c6 0x2b2c373824f0b6e 0x25cc0f9872908be) (w 0x21140898aa30006 0x1ae33984170672 0x68e1058237009d 0x68c0278aeb1745)) (q (w 0x8de4b78564844b 0x1b5c16a815b030d 0x1acc0bb82371832 0x15ec14e89bb0136) (w 0x9442e68f8d0be2 0x9740d18225008a 0x1b84001872908be 0x105c12785b703e6)))) (q (q (q (w 0x1ac08983390dce 0x230c28e86be82b7 0x135a0c3c8ff0976 0x23ec12083090db6) (w 0x8dc04e8187041a 0x1b8422f83a11376 0x118c0a88eb50226 0x7cc3948259039a)) (q (w 0x56c12b80450006 0x1ac00384170672 0x2adc133882c800f 0x1ac133895e80d7) (w 0x20a444d406b956e 0x1a2c47f406b80d6 0x19d204ec49b1186 0x13c100806b03f6))) (q (q (w 0x1ff421e873f1092 0x2b2c1cf805508ae 0x235458b84b30e76 0x117c37086e7000e) (w 0x126c127841712e6 0x105c23183a1013a 0x375428b400782a2 0x1c2ab86330ab2)) (q (w 0x105c4b9845f08ca 0x11c0be822e800f 0x119400385cf02ee 0x117a003c41708be) (w 0x5f42ab855906f6 0x105c2e78e09008e 0x163438a8180809f 0x145c0be88591d42))))) (q (q (q (q (w 0x156422f84650366 0x105c2ab86e10c66 0x13c3738007108a 0x1fac61388fe80d7) (w 0xe844dd80510966 0x54420b846308be 0x1ac24d804f000e 0x2392003c41712e6)) (q (w 0x48c16280e902a2 0x50c45e817f000e 0x2582003c007027e 0xa943d8404f8bbe) (w 0x1152035c2ef0d86 0x36dc46a409d9032 0x4fe0ea8bac8227 0x50e75989a908e5))) (q (q (w 0x13dc55c8acd1839 0x19c430c415181ee 0x3c436481b700a2 0x1fac028415b8636) (w 0x4e609c820c82ff 0x1862f4821900c1 0x15320c0c1d51b71 0x1cba0c3c1010832)) (q (w 0x16543218347064a 0x68e0d987a30952 0x96418281f70371 0xea464b8fee839b) (w 0x157426741f3815a 0x16842d283db001a 0x1d5c500811f023a 0xbbc07680370f32)))) (q (q (q (w 0x3b6074818513fe 0x1694006813105c1 0x47c0b589930b42 0x6143ab873d1402) (w 0x19c4378400d81d2 0xe5c15481310aba 0x1d343a887890e4e 0x3c05584dd01ae)) (q (w 0x61408f811d07be 0x1ac55a400f857a 0x4c4009855d07b2 0x5ac4c985a10b4a) (w 0x1d4c3ac87631016 0x1a5417982bd001e 0x34430879913e6 0x14ac0c280e901da))) (q (q (w 0x3e0cb8892801b 0x1f9a035ce490011 0x188459b40ab8abe 0x3b6113854481af) (w 0x146408ec51516a5 0x128c2528171083e 0x1fdc3f5873d0752 0x6942ca411f80a2)) (q (w 0x2a3c02841718692 0xc2432141a58752 0x896289808683ef 0x1e8415f83dd1775) (w 0x1e8c3ff83550676 0x16fc6568bd8844f 0x17a409e8a22845f 0x16fc6569016827b)))))) (q (q (q (q (q (w 0x8dc16b822e846f 0x94613f8df8846f 0x12ac3dd84070e69 0x17fc2cc85470022) (w 0x1fdc0948689058a 0x1cd40a9412980a2 0x99e14a88d282a7 0x9fe0b680830b1d)) (q (w 0xa56073855d0595 0x114c1da83fb19f9 0x168c3ff8a5108aa 0x12240b780e7052a) (w 0x11bc29485250ed6 0x17943188b7881cf 0x89a135c27104d6 0x89e32c86570452))) (q (q (w 0x1d8c3d1826b06aa 0x157c29f881d02da 0x246c45085a30ee6 0x1f5c405884308a6) (w 0x11bc294852501ce 0x8a6151857e81cf 0x974144850511a9 0xf4c393842e84d7)) (q (w 0x14fc4b58453002a 0x7a214ac489025e 0x148c521429d8abe 0x1cf42448fb1011a) (w 0x5c02a408d80a2 0x37461e8a968547 0xa5c24a42a99c56 0xb860be90670597)))) (q (q (q (w 0x1d5423e81110719 0x44606e8e2b0552 0x226c53b852b0b69 0xb8408885d30232) (w 0x7c472819702fa 0x84a02dc05b0bee 0x389a088ce31115a 0x84e406859d146a)) (q (w 0xaa64068a352021 0x84c29581191135 0x5f402d81110552 0x1ffc2fb8191032e) (w 0x16e36e824f0366 0x110c03387550c89 0x2f840b287090dbe 0x25e454682d505ae))) (q (q (w 0x5f41c98b9b06b2 0x14ac3644067803e 0x1b22088c89b1052 0x46408841658d26) (w 0x65c00f88e500ce 0x644452805b0bee 0x1e6c0e082f280b7 0x235458b8055115e)) (q (w 0x40c004834b1a52 0x37bc172831b01c6 0x5f47369067116e 0x16c00f88e50322) (w 0x1714553817880cf 0x3eec465411182fa 0x4662da85af0ba6 0x197c845862d118e))))) (q (q (q (q (w 0x44429c831b030a 0x7c472805b00ce 0xbcc0dd8796832f 0x4643cd85d31976) (w 0x65c07180550b6a 0xc6c0c2865f2116 0x16c03381110a72 0x308202dc01f11ca)) (q (w 0x2352033d08b0d46 0x420478b41119a82 0x19e8458e6d00ce 0x229408ccfaf2109) (w 0x5f402d87810322 0x3740e181b8830b 0x19c0c2829a8323 0x243202dc17d00b6))) (q (q (w 0x6c2033c90b02ca 0xef41cf41859f8a 0x143c4cd8510832f 0xaa612e859e8427) (w 0x96a16ac05b0bf5 0x131a170c25917de 0x144c1b6433980b6 0xd266d588d4867b)) (q (w 0x12d4087c6a9021d 0xdae14488d48697 0xb5419c86410145 0x190202dc17d00b6) (w 0x2742ef42d5833a 0x1f5402d890f0962 0x994151409d80a2 0x143c39d85108547)))) (q (q (q (w 0x166c11186b48673 0x1edc32986550362 0xdce34e85c91b0a 0x11e430e86ed0ca5) (w 0xc64187869b06e6 0x16d451f883910ae 0xc3e28d846d0366 0xc54583c51b2d)) (q (w 0x1e6c19782f48633 0x249c12b432f80aa 0x27c42da4373850e 0x35ac0ef4393810e) (w 0xed600f8dd91b8a 0x142c18483a10c7d 0xee6071804705e6 0xb121decfe30715))) (q (q (w 0x5427743c5825e 0xfc30543d98026 0xb5c5ec403d807a 0x9f446a43dba02e) (w 0xfd61d08bf887bf 0xbc669a82f1181d 0x5401b84270991 0xde41be87eb07a2)) (q (w 0x21c02886bf058a 0x2404055890c87f7 0x101e80f81c88157 0xf442bc8775085d) (w 0xdf404387eb183e 0x9741f443d180a2 0x53c35f441788ca 0x36bc46a414f87f6))))))))) (q (q (q (q (q (q (q (q (w 0x57613c815c883f 0x21a13cc42b11a9 0xfc0d2442788ca 0xbf424f807f02da) (w 0x289c3e98acd08d6 0xdf404380fb0ed6 0x1a1c02a845708e6 0x97432141a58752)) (q (w 0x129448042fd8612 0x30446d9816c8887 0x1443fb873d0b32 0x11ce2498f4088a7) (w 0x1f2a1c0c5e90701 0x21fc23783a9159a 0x124e1d1890c88fb 0x1c9c045842f0e01))) (q (q (w 0x16645bf8c1c892b 0x4002258c3d106ca 0x69447444c98946 0x1ec20a7c14f01fa) (w 0x10141fb84cf8106 0x11bc23e8acd192e 0xfde43f83a912da 0x23fc47280fd06c9)) (q (w 0x137624f868a88fb 0xc3a276c2e11bf1 0xffc496430f8baa 0x95c46a44fb90fe) (w 0x14e64eb824c8a17 0x9460ea825109d9 0xf8423881811111 0x38c1284181920a)))) (q (q (q (w 0xfd40c044ed858a 0x15d20c0c6df0b6e 0x242c0c0890d0abe 0x148c26741819202) (w 0x974046839306f2 0x281448586430bd6 0x23ec09788e51142 0x14439e84891402)) (q (w 0x23942f5808c87eb 0x14450088a11216 0x6041fa82c5011b 0xfd628984028303) (w 0x59c2fd81811201 0x2ac400c857c8303 0x6e437f8401056e 0x234c30f863d120a))) (q (q (w 0x6622386670c6a 0xc0c5d785230f75 0x64486855f0746 0x8a412e826108ca) (w 0x242c45085eb002e 0x15541c488fb025e 0x28043ea873d088e 0x60446a808500a2)) (q (w 0x24040b385fb00aa 0x38aa0c0c6dd0033 0x284c24c42298032 0x242c48283ff0b12) (w 0x2434450855f0ed2 0x13b40464303825e 0x641148303058a 0x8a60c080511402))))) (q (q (q (q (w 0x23542aa8e2b0605 0x6040288a010452 0x24040b385fb0032 0xd1c296876c8033) (w 0x90432183990d56 0x1a4c0d988570236 0x23f20c0c4a91216 0x3a1460f42298032)) (q (w 0xe8447f80510fd6 0x100e0ea8bf91c06 0x126647f8e8505e1 0x242c0a388891d2e) (w 0x8a420188d511f6 0x349a201c6df0b6e 0x133e1b68513084e 0x100c47e85b908fa))) (q (q (w 0x148c41940198032 0xa744c783d70852 0x243434980cb0746 0x59c5578a3f1216) (w 0xa762fe80190c96 0x11a219ec33d11fd 0x243200cc019053a 0xa764858a050732)) (q (w 0x299a1ccc0190db9 0x122c23044038592 0x26b440587688853 0x100c46a84291112) (w 0x23ec1b683c10a26 0xe641148e2b121a 0x75421a452d8032 0x153674287688a7f)))) (q (q (q (w 0xeac184853f1016 0x122c3774565921a 0x23540d981471112 0x242c29688ff0aca) (w 0x641cc822911f6 0x144c160800c8a5b 0x242c48688e5140a 0x8a41cc836d11f6)) (q (w 0x7ac398400d8a5a 0xd1c19d8649204a 0x1a7c3d6879b1306 0x202c40186f5025e) (w 0x15342af82f71296 0x281448588ff1d0a 0x6447d890d11ca 0x36006852d0732))) (q (q (w 0x240200cc3c10805 0x3647d8183001a 0x1f5446a829509d9 0x14417f85170e7a) (w 0x242c483846f0bbe 0x23520f5c90111fa 0x177a114c55509da 0x248c4a182c19c66)) (q (w 0x7ae00681ea85ef 0x6dc06582a106ed 0x11bc40b808d0482 0x239450289070a46) (w 0xe6622888fd1216 0xe62201c00d120d 0x3417b81eb001a 0x9d423f836283d7)))))) (q (q (q (q (q (w 0x144c1b68e8485ef 0xd8c08d85f286c7 0x3e2a1ccc90b120e 0xc240ea8fc9059e) (w 0x22240a3841311aa 0x46c36c452d920e 0x341cc456591aa 0xdb447f41eb83d6)) (q (w 0x17cc1ccc5130a36 0x242c50285f28ae7 0x7aa2bcc3630aeb 0x106a0f5c8fb0306) (w 0x1f5414a441b98c2 0x1442ef85170ed6 0x23f4237822900aa 0x8a416089228453))) (q (q (w 0x148c15d83768453 0x23440b8241036e 0x32c472890b0bbe 0x100c1148a0508de) (w 0xdb2114c90111fa 0x2ec46db4127824e 0x119409642c184a2 0x24347a586211626)) (q (w 0x1b7418f832506ea 0x90c276853f0262 0x18440d98839120a 0x242c2b280550f5a) (w 0x7ac11489071c56 0x241a096c901001a 0x28ec2f941eb8af2 0x8a400681ea863f)))) (q (q (q (w 0x360c188fb025a 0x23ea096c1d50581 0x15ac2d1400d801a 0x2ddc2f0422988ce) (w 0xb06114831d0e6e 0x21c3b587d507e9 0x17ca1bac05500a2 0x24b44949059064e)) (q (w 0xbfe23782fe864f 0x177a1fac47311a9 0x32201c91d0a56 0xffc48544ed8dce) (w 0xffc27d895e8a7f 0x1543d6818087ff 0x192c2dc890b121a 0x14243c141818dc2))) (q (q (w 0x299c0268db689f7 0x6060c0800c8a13 0x241a1bac47106e9 0x241a17fc8fd05fe) (w 0x6cc3ff88fd11ea 0x59c2fd81810acb 0x1eec29185e08ad7 0x23ea2bcc2290bd6)) (q (w 0xd140c2456b8ad6 0x15c20c2c595002e 0x407c0c289db0996 0x242168479014e) (w 0x14ec29683370a7e 0xafc0d987ff11fe 0x994582890b064a 0x34ec48386d900aa))))) (q (q (q (q (w 0x15ac020800d000e 0x16dc0c0847311aa 0x15ac0c081eb09da 0x75406f80088303) (w 0x59c2fd818081bf 0x36006824f11f6 0x15d20c0c0f902dd 0x2b1446a4185928a)) (q (w 0x241c81e82a283d7 0x2dbc47e432582ce 0x1c9c41743379202 0x29416c80b10016) (w 0x7ec45084010912 0x23f4485890511ca 0x1cf40d987ff1202 0x2a446a447380a2))) (q (q (w 0x13b63a580a48153 0x1b7c557882508e5 0x192c375800d02ce 0x1fdc19b44738dc2) (w 0x8743ce433780a2 0x1a1435d8d01036e 0x240c0fd808d102e 0x23f44858905140a)) (q (w 0x6cc3d182df1202 0x2abc41284571026 0xcdc0a4800d02ce 0x1a5c15d8676811b) (w 0x1b8404642bb869e 0xcde37584730dbe 0x122c22f837f0839 0x55446a81471112)))) (q (q (q (w 0xdfe48580a50006 0x24043e781291149 0x4a40a482ba8253 0x88c1c985230a4e) (w 0x205c680868504ba 0x1bac1bf88e5140a 0x7ec4818905066e 0x204c48580550f5a)) (q (w 0x3436f84571092 0x26405241298dc2 0xaee24c890a8133 0x216c291869706ed) (w 0x28142ba88170d0a 0xbc4365433791ca 0xbc647f866d0a36 0x1eea07ac0f508a5))) (q (q (w 0x9d427243778aba 0x13b417f88d486ff 0x4a4006890b05e2 0x1bac04688e485e3) (w 0x2402046c2f10dbe 0x4a41c187950576 0x2402046c08d001a 0x1e8c4858907066e)) (q (w 0x1bac04681b310ae 0x96a046c00d0252 0x232094c8d50592 0x108c3c9408d8dc2) (w 0x19b42bf84cb0a4e 0x111c23289bb010e 0x17ac29188408577 0x1a4c2af80cb0746))))))) (q (q (q (q (q (q (w 0x242c486890111fa 0xbc60d988670ffe 0xe8c29185271081 0x6cc433855f0196) (w 0x2434349814d05ff 0x192c046890b0bfa 0x149c0f386aa866f 0x20e442b88670a46)) (q (w 0x175434981b30a42 0x242c483890d1206 0x23419b800d03cf 0x189c1348480866f) (w 0x15e40d181e90a2e 0x1e3c3c487b51f0a 0x145a0d1c78b0f1a 0x407c291899d0842))) (q (q (w 0x340414e86ab068e 0xa9c16f83150d0a 0x154433b80b70346 0x204c42488250952) (w 0x192c3d68a0110ae 0x13f40d98457155e 0x79c02a869300a2 0x2414486890303f6)) (q (w 0x1d2446a41a39216 0x340b381a283cf 0x23647d8337011a 0x21020d1c25b11a9) (w 0x7a62d185a107ae 0x96e237829510fd 0x278a134cb930149 0x1b74486429d837e)))) (q (q (q (w 0x5aa19bc08d054f 0x29641cf416b81d2 0xab4170441d9376 0x4340e98c25060a) (w 0x10c1dd8c76821b 0x1cd43f04043814a 0x55446a42ad895e 0x114e0468e2a82ab)) (q (w 0x9a613485130745 0x2352090c55f0241 0x1ffc18144739f32 0xc0e48086eb0366) (w 0xc0c134c26911f9 0xab2181c9011216 0x26dc05885490ac6 0x443fb807f0802))) (q (q (w 0xb14028873d02da 0x2404482830304d2 0x114c19b800d1216 0x2402008c4f5011a) (w 0x440d987ff0a9a 0x2d741774011866e 0xa74397416d8882 0x5b407c8fb1156a)) (q (w 0xb120b6c131025e 0xd1c0b6826981d2 0x239450284a90d0a 0x281c48589031202) (w 0x340d987a308ae 0x93c0468011066e 0x2cc7f7400d811a 0x23ea008c1b706f2))))) (q (q (q (q (w 0x2b4480400d801a 0x32046c8fd1206 0x1b1a006c8fb0306 0x17a42328497044a) (w 0x20f416d86b88167 0x83436d8f0d00de 0x190c2ca8309067e 0xfa45fb825d0c6e)) (q (w 0x59c36f80b309b6 0xf6a037c00d0bd2 0x99c31b81b9195a 0xe22059c4db17ee) (w 0xa2447f88d501d6 0x14439e83e90166 0x24c04b81628167 0xb140ff835f0246))) (q (q (w 0x2f6407182d709e2 0x14bc44f850d202e 0x12fc73180510e7a 0x19d2049c00d0ede) (w 0x21245ec86910886 0x10cc2d4822508ae 0x2cc232809311fe 0x342f4806f0dbe)) (q (w 0x32b4125839e80df 0x9344e486cc8127 0x23540d48abb0176 0x39740dc8ff104fa) (w 0x10e421e825d03de 0xe742df90350c76 0x17a40b38c6d0126 0x24e00689b30376)))) (q (q (q (w 0xfa480b82190531 0x17a4219827312c6 0x2cc04984688167 0x24e006806f0b6e) (w 0x6e41448cb90f51 0x17a426d83e904ce 0x10cc297824a8177 0x2ee2f480bb1cc6)) (q (w 0x1bc2db809308d2 0x2694482406f801a 0x2434444890111fa 0x24e0378e2b0dba) (w 0x6e434181f70da9 0x136c1f4826704ba 0x24c006806f0bd2 0x22b410684a081d7))) (q (q (w 0x58c091856c82db 0x8fc46a890d02da 0x27dc54b902b1f92 0x1b5436e82fd12f6) (w 0x1aa437c84e709d6 0x38ac04980eb1cc6 0x1be00685e900de 0x24e483846f11f9)) (q (w 0xb847c540eb80de 0x60e830816d83aa 0x7b2068c1d501a1 0x16b4042890701ce) (w 0x13d437585b90d7a 0xdda042c901010a 0xc8c18e80ef0e6e 0x99410d85290a4a)))))) (q (q (q (q (q (w 0x24a40dc81cf051e 0x418466480851246 0x1eb42e38906810b 0xe8447e8b9f0fae) (w 0x1b4c18486af0dee 0x235404285d30db6 0x5a042d06102da 0x202c4838265207a)) (q (w 0x235428981671322 0x23f2042c08501a2 0x1f5404384f7173e 0x23fc028873d0712) (w 0x2354068818281cf 0x5aa042c08501ce 0x145c39e87d5052a 0x2404472845100a2))) (q (q (w 0x1bc00680eb010a 0x9c419d408591fa 0x196412e8fc881a3 0x24c1f140e78ba6) (w 0x216037808501d7 0xf4c1ee89350815 0x3aa077c79f0ee6 0x1be03780850dba)) (q (w 0x602042c31101a1 0xeb464a40d18106 0x20bc3bd8727040e 0x122430282d90442) (w 0x1f5430588251142 0x2abc05887ff0e7a 0x24140d980510802 0x59c48188fd03f6)))) (q (q (q (w 0x192c37586df02d7 0x2ecc24d838a82db 0x2b41bc88ff0896 0x144c02887eb0196) (w 0x2c5a940ad8746 0xff426083cb0996 0x47a005cbb30a1e 0x5a400588ff01f6)) (q (w 0x255409780ad01c6 0x1fdc235851304fe 0x14406583a30e7a 0x240c48688fd0abe) (w 0x2b61968b908017 0x3ee006816d0015 0x1ecc30f8e5b0ccd 0x11ac289875f1112))) (q (q (w 0x624433846508ce 0x157c0d980cb0746 0x1b7435e890d11fa 0x2404006806f01f6) (w 0x24c065898a81f7 0x2c42448726823f 0x100439e80c3075a 0x14404383e10a2e)) (q (w 0x240c47e8093120a 0x3ec037811f0187 0x23fc28c83f681f7 0x3ee07d8900823f) (w 0x5b637e82810371 0x24020c0c0cf0ccd 0x60e36f800b8016 0x2394228825b04d1))))) (q (q (q (q (w 0x1ffc48088fd120e 0x1443ea873d0366 0x1bc00681830313 0x2a0c1ce2b01f6) (w 0x34480816b0dd6 0x3ec03781890c96 0x3e841c5400b8306 0x13d436e890d0746)) (q (w 0x3f460e84fe82d7 0x1f7c0b588ff0752 0x122406880010e6a 0x1cf43f580b11142) (w 0x6cc02884010ffe 0x240c47e88e5120a 0x1bc0c1800b1202 0x14c43ae400b81f6))) (q (q (w 0x2364286406f897e 0x2c62df822f195a 0x1f5c058825d002d 0xbec26d8465173e) (w 0x1b8438689890372 0x27e446a8bd11366 0x17a42db85cb0742 0x5ae05d80b281f7)) (q (w 0x235481e80fb0dc6 0x23f40b385b713f2 0x93c373800d0bd2 0x60e373800a81f7) (w 0x2fe407383a114c5 0x5c42140e793f2 0x39c46a8265197e 0x35c2ac855681cf)))) (q (q (q (w 0x36dc2e984fb0092 0x27e45fc8a670a12 0x39c81e88d503aa 0x24142db86e1121a) (w 0x241c47e81670306 0x35e00580fb0126 0x35c073c159010d 0x93c00580fb0126)) (q (w 0x16dc0b540d78016 0x76437140fb8dbe 0x1b84005416b81f6 0x62627d85d08307) (w 0x6ec54b85d30285 0x24146d582590416 0x1d2c14486e70012 0x6ec0728fd28353))) (q (q (w 0x24140fd803d0fea 0x5c07182610dce 0x235481e85550b2e 0x18bc1ba88890352) (w 0x15432586bd02ce 0x5e48184571026 0x5c47f81590349 0x5e00689030dc2)) (q (w 0x696259852f1765 0x2a0d4c53112a9 0x1cd200bc0d7002e 0xb1404180b5084a) (w 0x108c5bb80e502de 0x1b9c294890503f6 0x18bc3a580090066 0x1cf404980870a2e)))))))) (q (q (q (q (q (q (w 0x47c22b884900a2 0x1ffc3ea87eb104a 0x14455788d509a6 0xc9428b80870366) (w 0x59c48189070126 0xccc1df40338a76 0x2c00b80328107 0x2c12788fd01ae)) (q (w 0x1b7c2db80ba802f 0x1adc00882c48067 0x2c4232830901c6 0x9ac1f4813d046e) (w 0xdd44448033121a 0x14ec0b588e511fa 0x119c4534011801a 0x1fc0f98735093e))) (q (q (w 0x34428c8c970d16 0xea407e8cf90f7a 0x240c47e88e5029e 0x1cf40d987ff02ce) (w 0x165203fc0510fd6 0x6fc7a58cbd043a 0x15143028143080a 0x6e430f85d3056e)) (q (w 0x10ac24e89e70cd2 0x2d673182430512 0x165c130853708ed 0x40f40e081fd0a0a) (w 0x24140fd80b511aa 0x23941ba86e71112 0x1af40b3890311fa 0x69422b88130c96)))) (q (q (q (w 0x1fc47f40b58352 0x20940c180b500ff 0x340b38011155e 0x1652008c0170016) (w 0x2d60d98839044e 0x2ecc39c849b1865 0x35e00b88e48177 0x241425e83dd0bc9)) (q (w 0x159c077881d0dce 0x24c114808510fe 0x1af44868451120e 0x1ffc3d185b90a76) (w 0x1443ea81b31072 0x3400580110306 0x1ff206bc8fd01ae 0x21fc20383cf034a))) (q (q (w 0x11444838513010a 0x6cc3ff87a3121a 0x35c03f88fd11ca 0x2c00680110306) (w 0x93c005407f802e 0x242c73c815a8017 0x1da436540d791fe 0xf140a940e58b4a)) (q (w 0x3a4028873d0912 0x1cf448088fd01a2 0x65a068c4f300a2 0x47e286850f0966) (w 0x9640dd831b05e5 0x1e446a8889050a 0x115c1bc8597140e 0x1e647e80e91216))))) (q (q (q (q (w 0x4f448382551fdd 0xbcc17a8309054a 0x243414282590376 0x182446a86e11112) (w 0x3a41bc82c50b2e 0x14439e80d10a76 0x23f403c8457140e 0x7c47280d1049e)) (q (w 0x3f431688fe80f3 0x1182068c07901c6 0x146c1fd4143884e 0x1e448584cf11fe) (w 0x45448540d181a2 0x54e2808142829f 0x7c267847d1201 0x56e03c84470b72))) (q (q (w 0x5ae1b6852f0655 0x54c2db8caf02b2 0x1e4068815b0dce 0x56e0ac815281a3) (w 0x34600f80d111c9 0x4c55a416f849e 0xf0c3648115057a 0xb1450380371cf2)) (q (w 0x3f4485845706f2 0x45627980d111fe 0xdb428983a3054d 0x240403c80d1022a) (w 0x56c03c40d182de 0x1cc1f3411589e6 0x34408a815b8782 0xb1c686407980f2)))) (q (q (q (w 0x16dc1b9896481a3 0x17da08ac065003e 0x243203cc07902ce 0x36d46d8416f960e) (w 0x1344256418388c6 0x1d7a0cbc67b0cee 0x5453641a588ea 0x204c07c81c506f2)) (q (w 0x236439c41b788ae 0xe6c5a4850d19da 0x16c18788fe837f 0x7666118544839f) (w 0x228c56982dd116d 0xc245258c7d15d2 0x36e46d581bb05e6 0x7b61438457140e))) (q (q (w 0x115c5038ecf05e9 0x11541e9856883df 0x24c228887f026a 0x6cc3ff88fd0186) (w 0x5a448380510faa 0x239407980f90e6a 0x7ce48281fb007a 0x191c75983d50761)) (q (w 0x182a0fbc9051206 0x9c2a081af0efa 0xba433b867b032e 0x1efc0f9844703ee) (w 0x3cc000872b0fbe 0x239448180fd01f2 0xf422b88491026 0x9da000c90503f6)))))) (q (q (q (q (w 0x310c077821d0bb2 0x241448685810df6 0x1443ea81b31072 0xe9c04988fd120e) (w 0x21fc2d384d30846 0xdc447e80c308a2 0x11b441281b30ffe 0x240c48281fb120e)) (q (w 0xf542b4402780f2 0x4d43238eb30e02 0xa940dd808b0e6a 0x14ec003832f1b6e) (w 0x115c40981b30ffe 0xf640fd803d0486 0x111c481890506f2 0x10bc2938cf08187))) (q (q (w 0x1c04300853d0ab6 0x21440458727059a 0x30c4808da3078a 0xde41ec8027088e) (w 0x240c0fd803d0002 0x6cc3ff890511ca 0x1e400f84571092 0x3aba000c243120e)) (q (w 0x96c06a4027803e 0x6cc3ff88fd0bbe 0x241c02887d50e7a 0x11d40db875e807b) (w 0xe8c2af81170116 0x1ffc31086010196 0xa9c0d988671072 0x111c1278901078a)))) (q (q (q (w 0x9c1bc8037007a 0x7c47289030002 0x90c483890500f2 0x600f88e504d2) (w 0x2ac201ec6fb01d9 0xbd404082a50542 0x3a422b8a0706f2 0xf2432385d9007a)) (q (w 0x70422b8813120a 0x1e4481801f11ca 0x35615c8ab48187 0xbd4179808100fa) (w 0x3a601382c506f2 0x446a81c10186 0x115c50388e51206 0x64838079003e))) (q (q (w 0xa8401e83af1561 0xbd432385d9054a 0x239448181c10792 0x115c4098a07120a) (w 0x59c2fb8000807b 0x240c0e080e88003 0x7c22b8a0711ca 0x35417940c380f2)) (q (w 0x96444481bb00e2 0x7bc11d803703da 0x9c1628379049e 0x239406188d5050e) (w 0x400f8457140e 0xe3 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,131957100388383),(2,8486371564852415193233),(3,14698537099),(5,7600923312173315522591),(6,16644571167),(7,126453501706273),(8,72845381555094130847383583),(11,7600923350106466680863),(12,70730683825120790692946095),(14,13423141001),(15,1581239),(19,12952264727),(20,9298086840444423700512),(21,193519885615136),(22,118209782218911),(23,1032479775976032704315389599826),(25,76473745654668520271782003),(26,15906488491),(29,9298086840444423692320),(30,579425458335318628746005962774),(32,74962256293718162583183475),(33,58491062448876438067377824836033896480),(35,14161666199),(39,9298239945235810082848),(40,428),(41,981902929220067463),(42,432),(43,9335174030109829619916),(44,9298244509318174482601),(45,1761313),(46,9187564045425672986799),(48,5111783787106089066645849631752307),(49,972895727683526770),(50,139104932995265),(51,1135043453257449527),(53,752189109372600458),(54,136354878382214),(55,76171514199764863985311859),(56,1053948423327449119),(57,13893214406),(58,1585314902892085265),(60,15503728671),(63,7600923312723071336479),(65,1121496924274630771),(66,11806425149669825126432),(67,5906235424),(69,23575750664013640577925126),(70,103371644061222677013782550),(73,16107814993),(74,136903090692231),(76,1035946125688234105),(78,594276206220710150237466394638),(81,12886081569),(82,126456119214201),(84,824241204241522734),(85,76170369934100116868956182),(86,1121514516997644435),(88,5111783787106089062127956420378739),(89,616566985868164851538708660368),(90,297139765346391501691985199136),(92,76473745438468248488345751),(93,61481845719324408449308839558192717922),(94,8671005642625087848582),(95,626472924402976964624937893966),(98,86871082655766),(101,68725584298016),(103,1941675),(104,36272091640008665385730109),(105,972895730904850567),(107,136353804083255),(108,87421309050966),(109,108203325485551235583762470),(110,1085473624679514269),(111,69822255308818908292628595),(114,106394327545140724812677152),(115,14361952288),(117,1135039062124118048),(122,19109802600157536914409200847297896454),(125,626472924403044522468578951283),(134,968374536943755378),(135,9187514493733734596722),(136,869295893890867246),(137,128654001651758),(138,9187564044875917172851),(139,1657386792527913033),(140,9187347835805087539345),(141,16643530809),(142,225331988959514929963320098822),(143,8523382169133892862102),(144,136347831197728),(146,100615985537169),(147,9150666051479267893455),(148,8634058125027579314222),(149,8486326530504804843567),(150,8634116675670019268766),(153,9335174025159879524520),(156,9298023791699646570557),(158,76171514199764861501964403),(159,9187564043223428407471),(161,113812741750816),(163,292759816450072593),(165,1085495066498539680),(166,1925210),(167,1396252229765619750),(168,826972057051852366034575482903),(169,8523328055558881411103),(170,128655142477870),(172,1753177),(173,136904701567183),(174,129205569708205),(176,7464223873909382567510261274902572),(178,563016481593032759),(181,1121523315238363336),(182,1058446529827037329),(183,14020660465254944964668),(184,562985689696935962),(185,27505977274559026069602336),(191,343),(192,132505111232683),(193,8486434630092149088426),(194,9150449851751534698528),(195,8486470648442263855218),(196,69823804979456082200281203),(197,75264524642104469267742834),(198,8670902060383414247575),(199,10469515297),(200,9187564022332505981085),(201,12618117938602933084182),(202,50033148305437),(209,11409866798),(210,63140865398124028405534711678618968136),(211,824246153520488582),(212,9298280541962410467443),(214,1139547611097399374),(216,222104838832168),(217,413),(222,139104396050625),(223,5050914272049327507766868048003187),(225,1121528811319795872),(227,8634044614227690414194),(228,35738154885152),(230,6752319075129434095766),(231,4612231016111619366945),(232,76170370235879774339989534),(236,72844274403668141605183530),(237,7121289984850552684678),(238,8892375584756506886304),(241,9187514494833447780466),(242,1612345298024603689),(243,1053968768923803694),(244,7708187196958503680857185354154016),(245,9150670557824788332590),(252,75264524655616365983866994),(253,128658296430691),(255,10552519480644684996630),(260,8855486620552029077654),(262,138551351279677),(263,9187564045424129376432),(265,8043748798918967836787),(266,9335174029561080242357),(267,8633945517992921268362),(268,9187564043225642967215),(274,14563278880),(277,869291496851210400),(278,98967926169768),(280,8523220017003560591474),(281,517963990832963606),(282,129206509420715),(283,9187564043225575891120),(284,71032029764230422686130291),(288,35738154893344),(290,3288653839),(291,11142342363015744405542),(292,1121528813869965393),(294,1360113478899384334),(295,1794162),(296,127005875363990),(297,1135026966689980494),(301,58492806847479776049039024765580599323),(310,11437526317885521584175),(316,1121528812326428718),(321,1540294300586926135),(329,8892199935024854982813),(333,1179681),(335,4169342507561641214001),(337,4169256920474808737806),(339,1015922),(340,1035927981731995662),(343,100617327632498),(345,98968060182643),(346,100067571810419),(349,60151806345425610737718343447699783686),(352,871547569503648999651615768608),(353,309521281802300121991927529504),(354,17594266632214),(356,1053962173465280683),(357,76171477306255821751156881),(358,1585329197147217937),(359,1080969475833340048),(362,118208171581585),(368,101716906598566),(369,4126125166683064173642484422395012804478689324),(370,106113543618705),(371,123617277286585553232658464),(373,10738720915),(374,1396146674501828646),(376,623996741244355986448028876832),(377,1396146674501730326),(378,1396146124410372118),(379,15200662114418351669265),(383,37783396497502135961477152),(390,1080985420496978064),(395,1035945575932190859),(396,8634116677870652891271),(399,5030567475053017821370536084029472),(400,132505044328562),(403,9150666037725439205408),(404,9187564043225575850098),(408,824246153520488583),(412,118211393142934),(413,1441187618644951072),(414,127007485272150),(420,132502560841774),(421,9187514494833447551090),(422,1121528812863619241),(423,4575067278447493840924),(424,32039633637626512138633226),(426,1441187618913386528),(427,1441187618913452064),(429,139100905865373),(430,139104395567159),(433,136354945687641),(434,284757040001736913736574427158),(435,1072111387911702669827462397966),(436,118761685672083),(437,132503030603822),(438,127008090284239),(439,8892267506062165672111),(444,17594266599438),(445,14026506272),(446,6174736416),(447,508957339790278673),(448,9187564043225038971025),(449,1117024664419754118),(450,7637740264971633303691),(453,68725584314442),(457,8892123343588780605472),(458,11806479192865420607517),(459,220457719136328),(460,127007485534297),(465,68725584363552),(466,931027632500442595834974445600),(467,2072666),(469,8892371076209278574706),(473,126458401448087),(474,9187514495383337705639),(476,59489240974911546821687636308655530022),(477,132505044328583),(478,2535563671250949122188586854711323),(482,409845160357314579),(483,1040455773166362759),(484,108207494967663784778072111),(488,34760380859587575962779680),(492,517972787932028935),(495,132503030833198),(496,481935193277063238),(497,138553095487520),(498,1992482575180009390086),(499,1121523315238363340),(500,1121528813870252208),(501,487304290122605574295806762269036482232358),(502,1121528813870309583),(503,1085496716705276043),(504,307028777038102558309920079900),(505,1612398074985766950),(506,74962256293718160434946094),(509,396364598112149526),(511,106394622792125093753053216),(513,9150449813816101830688),(516,5906227217),(521,508942495779119121),(522,3910984491793882873866),(523,1121528813869211697),(524,968387731620257906),(525,827009236169475100496634708047),(526,968390482010407057),(527,132502762373166),(528,1630361895557537869),(529,1630361895557636173),(532,132505044304017),(534,1855545174051389472),(536,62128581705807),(537,8560329705974331482318),(538,15975668589031089176608),(539,1277985),(541,119857237131296),(543,1121528812863414441),(546,571996610391542082602971701303),(548,990463861641951598581708652594),(552,131955220480032),(555,420),(564,138554170359923),(566,416),(569,100617126207534),(578,76171182054740908302852128),(579,75264524655623513480536238),(582,1085495068377948360),(583,1135024764311175200),(584,824246703410618502),(585,138544572727328),(586,479136349816014232833928739083931342684166),(587,117112015798416),(592,616566985867709920896671514656),(593,4243215057748501389391),(595,8560329705972183736494),(600,2332729671694228797330017707311114),(602,118211795902578),(604,117112149532786),(605,87421711687819),(606,563012083009781840),(609,1085485721588998279),(610,968374535870193809),(611,12886179873),(612,539785382701146982605474373711),(619,136351656190009),(620,9187582049927437025394),(621,1121528813870252205),(622,284752505976443478272754401286),(624,55010736888360003801841696),(631,517972787932479526),(633,1581110),(638,63779392733266),(641,100615985537171),(643,70730646652354481600380956),(644,8634116669622705316006),(645,11812552750),(651,6174670880),(655,119857237065760),(666,1121523862846480534),(668,11142914320168420425742),(673,544992735355396134),(674,517973337956999210),(675,1558296054712582170),(677,1121528814205984817),(678,12987624838255245746208),(679,120407261962374),(688,68727262249052),(690,136355549659168),(697,69823103579789032274984992),(699,1020100375583138360922542243872),(700,15054128499943426088992),(705,1585329197147226129),(707,9298280536463375671411),(709,35738154893343),(712,12322934004626561294350),(713,34760565381070958293868591),(714,35738154827808),(718,193520221225040),(720,193520221224992),(721,193520221159456),(722,193519952724000),(725,6107619359),(727,544997684231733304),(728,563013732679901276),(730,66527433523256),(731,15705333875),(735,1121528813870227632),(738,106113543676043),(749,68725382578205),(751,62128313196576),(753,1116979573369020446),(759,981890282352779328),(763,1294369),(765,12886196257),(768,12987070839973459787793),(769,517964540790104090),(771,569518312498405754068088193139),(772,10551893412126692392977),(776,96722588789153246367678496),(778,11806208971939372072977),(785,76171182131349388753494155),(788,11806208971389213605905),(789,1085496714558021798),(790,127008023109782),(791,8486488680436113793171),(796,9187564045425672847533),(801,35737886392352),(803,1053968764359983142),(808,193528072953888),(813,127005338452103),(814,131955758317600),(815,136350045773854),(817,544971292194111505),(822,66526292607008),(823,11806425149670160719904),(828,626472924402994984522079641788),(830,16443531378),(831,11142914363599129722894),(832,11142297321521979711530),(835,463919145969901590),(837,47834259308566),(838,869293695874433163),(839,563013732679901244),(850,921139219441970303187357696050),(851,1139547610493157490),(852,136905641074802),(854,1711436585663037532),(859,68724845707293),(861,109412029908202684592807978),(864,69521130482871455388450832),(866,8043708243432174190624),(867,9298280537014675341427),(876,508942495779250208),(878,2072690),(881,623997044324473768516387455091),(882,34760565381073707878440974),(884,563016479982411856),(892,9187564043225643262066),(893,4612203994514123972650),(896,1585329197415661585),(897,1080969467443666976),(898,9297978718315480530976),(901,72542301482442081034174579),(904,97311141625888),(913,8486470661088258408595),(915,213856219643910),(916,1035945575932575878),(917,216055242899462),(921,828762947421626482),(922,224851335921670),(926,3514655),(927,3547439),(928,129204361674891),(929,463901001410535438),(933,968374536943755379),(935,74962256289208513494114419),(942,76171514199764863985320051),(944,1040432129907941491),(947,9664340047),(948,1585335794418778144),(949,3547423),(951,1135044009322422387),(952,220455571390504),(955,70730646931628243549544618),(959,103915929821352),(960,1121502421430042769),(962,69519986919880963575038067),(969,25995004526041467670028294),(970,8043748803868984664179),(973,3547447),(979,508956791510786079),(980,75264524642109965081100456),(982,3547457),(983,218258695880776),(987,222656742391880),(990,10551929453568162258970),(996,64685206127272410331078795),(999,14631010397),(1002,3514703),(1006,3187027),(1013,3514711),(1017,9187460451637516640371),(1018,824250001341431923),(1019,3514715),(1021,916177787583101432530488442964),(1030,968361891486474387),(1033,3449191),(1034,1657439569421631536),(1035,544971292731113504),(1036,118207567044679),(1039,1035937327380496551),(1042,3416427),(1056,7707625169460437423097580949741640),(1059,3416435),(1060,3449203),(1070,623996742093032377856596467912),(1073,69520023853918002194219123),(1074,106394770402113085169074208),(1080,292764765259038737),(1084,569518312461471699435135221875),(1085,3394610785512663367712),(1086,8338887703498350567538),(1087,1585329197416046624),(1098,8080642278821190688903),(1100,1121528811319795827),(1103,76171514199764863649734771),(1110,138553096110173),(1116,1139547610493419634),(1122,129203220201502),(1126,1121515067424546930),(1131,886441239347285044675279118434),(1136,100615985512586),(1137,13892198475),(1181,616564870211051010642616639692),(1182,1040445877024604298),(1186,2031705),(1187,1121523863517569138),(1191,824257699667894444),(1198,8634112154473641828406),(1202,623997044324487282064853745838),(1206,12322934004626561294410),(1213,41875732783973988881666786822137716850),(1214,136355548889177),(1218,1135039612953682121),(1221,1925244),(1227,13577366650333239451665),(1237,986407080079573106),(1238,15975173127648921772049),(1241,1121528813870399654),(1245,116562259992721),(1251,1058472368484507787),(1253,9187523502581048852648),(1264,118209782210714),(1267,1121528812594897041),(1269,132503433502889),(1270,1040450825364340943),(1275,1121528814205984944),(1276,1044962122311065775),(1277,103914385932352),(1278,563016481592803357),(1280,3514721),(1282,136352328237113),(1283,3449143),(1285,86322065752154),(1286,193528072994848),(1287,87421711728779),(1290,87421711769734),(1291,1693422187489157175),(1292,129207314809039),(1298,1049465171377447046),(1299,3449175),(1303,106115020226720),(1305,96768768712843),(1313,213310893555784),(1317,1085473625686343855),(1318,120410952958111),(1331,127005875364010),(1337,1558314196654440474),(1338,972895731307700371),(1341,936862532618076299),(1344,9187564043225508806832),(1348,131955691233424),(1349,127007553347719),(1354,75264524664630714949877934),(1357,8486484158686758821927),(1362,968361341193633926),(1364,13893156945),(1367,27918860446),(1368,32340684347767820887670790),(1374,114363102060679),(1381,132505379938511),(1382,1504253408134668358),(1384,13208332681418425950255),(1385,1053939081573400711),(1387,12282028065),(1388,1499200),(1397,11745444009),(1403,1630433364417462346),(1405,4362526768),(1410,508942496047685664),(1414,8486470663288824971398),(1423,120407194779795),(1427,136352328261805),(1430,7969961801734012715155),(1434,4206091864026900660247),(1443,1121528812863496361),(1444,1121515068766822581),(1455,9187564032779745763501),(1458,13356005721448725102666),(1467,27381145676),(1472,114363102093451),(1476,120407261962397),(1486,14362591255),(1495,1842040971433844776),(1496,117658348609675),(1497,8486475169637500305608),(1500,1121523865061089449),(1502,8486331036855090659496),(1510,9335174030110903435433),(1512,1121523315976364201),(1515,1040455772629491847),(1516,1121530463808970968),(1522,9150553451042149302422),(1529,1860035030454681622),(1531,1121528814205984976),(1534,106114617491601),(1537,100615985488010),(1538,869295895300268189),(1539,869298093920878737),(1541,119857237680263),(1546,1085496714893582504),(1552,136902151184556),(1556,8486466158589753491595),(1560,75264635318065312367788238),(1563,76473745654651475627057297),(1564,100616052662407),(1565,869298643475431581),(1573,136903694131257),(1580,139103053611165),(1589,1085473625686147217),(1590,1121523315976626377),(1598,1085473625417687185),(1601,198465338834984),(1604,127008761258150),(1605,1085481872358776937),(1608,828762947421692051),(1614,1040450275608092807),(1617,8560329705972183711912),(1620,14564319433),(1621,9187564032779745624237),(1622,136903762043084),(1623,1121523315976560841),(1628,1139547610493149365),(1631,111225787599529898595065903),(1639,28724166703),(1644,14564376781),(1648,87421711761553),(1652,1121515068766748853),(1653,118211460325511),(1654,9335174029561080512725),(1656,921139219441970303187357958226),(1660,10551929453568162258958),(1665,34760011924705551143452694),(1674,129206576603275),(1677,129206509478033),(1678,9298244509318241714379),(1680,76171514199766512648708300),(1685,932353985255563403),(1704,188022327394359),(1706,70428415458710187276583046),(1714,9335174027361385939125),(1741,118211392749703),(1743,132505044336785),(1763,869295894964723857),(1781,8523413684433464967302),(1782,8634112154477668819078),(1783,118208238706823),(1785,128654605861019),(1793,1040455773166624934),(1799,120407194820742),(1804,131951059410991),(1806,1121515618656968902),(1809,96218878623882),(1811,131955220938833),(1813,1925234),(1820,10469744731),(1827,129204831092790),(1830,96768768532615),(1833,9187577558973266985127),(1835,12416573609),(1845,1135026963468754974),(1847,1121523315976298665),(1858,16644751449),(1874,127557711626329),(1875,1121528814205788361),(1880,1121523863517569184),(1881,13208386729564038815782),(1892,8892389086209204600913),(1903,9298194954321929101383),(1912,70730646931632093517660294),(1924,986406528176349318),(1926,1121530463808970936),(1935,1058472370632253579),(1936,828762948495466634),(1937,100615985512595),(1945,7084274891266051932299),(1971,968375087236792467),(1973,114363102224523),(1979,8523364137141049614495),(1989,828762948831068275),(1991,34457559077345613054541851),(2003,963870386218524806),(2007,1121502422235340957),(2013,1085495067438227601),(2017,9335174032310597722319),(2018,1823983689688825871),(2026,7261399777570449922909246547361830),(2031,1135043460169924701),(2035,11812519982),(2040,1121528813870096557),(2041,7600923328665922953231),(2042,1035907085978181711),(2046,1121528812259319953),(2059,1121528813870317752),(2063,4612104892779514535976),(2077,12323073616215009779759),(2078,113260301246479),(2112,1121502421430018193),(2114,869293695404581009),(2120,1135026962529230881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2398858 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dc2e98fbb1111 0x59c00f83c9207a 0x76475940c380f2 0x96412b81bb0402) (w 0xde406188d5050e 0x24144818071004e 0x403c84571026 0x38ac000c1670bee)) (q (w 0x30e0e7890c80e3 0x1cd42168b770599 0x240c0e282450116 0x1ffc00f88e500f2) (w 0xee40df40d58486 0x144c68d841d01d3 0x243430083a31112 0xc6c47f890b0dbe))) (q (q (w 0x240c06a82f30b56 0x1ffc483807111ca 0x115c4098a070366 0x24041e28447006e) (w 0xde416280010dce 0x3560138079003e 0x242c20e8cad01d1 0x346c3d3831b11fe)) (q (w 0x23540e080c505e6 0x59c373890101aa 0x1c400088e51206 0x115c4098a07120e) (w 0x1c603c801f004e 0x23f4228825b0299 0x401382c500e2 0x1cf40d987ff120e)))) (q (q (q (w 0x59c2fb80510faa 0x119406589fa80e3 0x1b9c1b7890103fe 0x292c028873d06e2) (w 0x9640dd82f30612 0x115c5038001050e 0x1c4013801f11ca 0x31f437381fe818b)) (q (w 0x31447e86091112 0x9640dd82f30612 0x403888e5050e 0x115c50380510e7a) (w 0x1182000c01f004e 0x3eec24585d307e6 0x70481e80771112 0x9c1bc800111aa))) (q (q (w 0x240c0b384571026 0x1c400f88e500f2 0x168c1da8ec88003 0x1da42af8513128a) (w 0x17dc0004027850e 0x16ac47f400182ce 0x1de0bf808c80e3 0x1d1203cc1c1029d)) (q (w 0x22f2044c0890e56 0x85a062c00102ee 0x48c06240d5850a 0x3a600088bc818b) (w 0x24341f188e314e5 0x1fdc48086df01db 0x31637380c500a2 0x3be48081211219))))) (q (q (q (q (w 0x3ce48083630925 0x8c07cc1590285 0x5dc1728e0f1bde 0xb4c346412181d2) (w 0x44406a8c071cae 0x38e40b740d591aa 0x241c0dc8c0506a6 0xa5c148828b067e)) (q (w 0xdea09acdc7071a 0x2450a8b811c72 0xbcc0e089030632 0x1e6c48081350612) (w 0x24140d9886700aa 0x5dc06080e301aa 0x31409080e905ca 0xbac0358df2818b))) (q (q (w 0x2aa4015406b82ee 0x5e4011810911fe 0x14450081771c1e 0x3b448040d581d2) (w 0x10ec05c836281db 0x124575868d1bda 0x1b7c03580030b8a 0x48c0bc82b501da)) (q (w 0x1fdc00f817705d6 0x1a4c17f400380a2 0x426252838a8173 0x14c1dc8b2d0011) (w 0x115c40980550f36 0x12941fc838a8243 0x242c09088ff08be 0x70468a85130172)))) (q (q (q (w 0x240c232847f0ed2 0x240444483e3121a 0x17f446a80511402 0x1ea43068bf68173) (w 0x119423f8587120e 0x7c44483e301e6 0x160c015833c8243 0x50e448894308fe)) (q (w 0x1b7c00181210171 0x2e606280d501d2 0x1194090c945010d 0x38c01e414d88c2) (w 0xf642ad81790f26 0x241c33f8701085a 0xf540a680651c32 0x240c56885bb0742))) (q (q (w 0x111c00f81fb0792 0x1cfc0288a010366 0x222448084571026 0x380a0a6c05511aa) (w 0xd6447f8a8b03b6 0x21c21d83d108ca 0x53e2dc8901088e 0x53c289836d02b1)) (q (w 0xc48285b7029a 0xe8468e845a829b 0xf244818ad10ba6 0x2594079414f83f6) (w 0x119423f8907029e 0x16dc444814d07c6 0x7c00188d50172 0x35406284571026)))))) (q (q (q (q (q (w 0x1534486400381d2 0xc71540b99202 0xe00186dc829b 0x5dc3bb804900d5) (w 0xee41d98e1c8093 0x204c02a879b02f2 0x1da20b7c1c108ae 0x5fe480890d02b2)) (q (w 0x2354077890302de 0x144500801f0092 0x2e04456837a81df 0x5be0bb806b0b8a) (w 0x137c6958aa50a21 0xdb41e0805313da 0xc07980ee832f 0x6be06a80e9029a))) (q (q (w 0x22244868601120d 0x12140a141b79202 0x50e47f80511402 0x121c0e185e903b9) (w 0x6bc0b781970286 0x3a40a6800301de 0x2f2001c0c501aa 0x39340bc40bd85d6)) (q (w 0x31600f80bd050e 0xe00f800311c9 0xe4206ace850bbd 0x3be0ae82871842) (w 0x50e456880d0011 0x1b9c075c6df01d5 0xbc20b7c003029b 0x1b7c32585fd01de)))) (q (q (q (w 0x144c62582f281df 0x157c1d181c10aee 0xf8c486890308d6 0x1543cd81b311fa) (w 0x5e407182f1032f 0x17f407788d51202 0x3be07486df0c96 0xe2c07f80f70239)) (q (w 0x2434046846b0746 0x1443f588fd07c6 0x3bc0b7408d894a 0x13a077c0030dce) (w 0x94c7ef851b01ca 0x17f4178404f87fe 0x1b9c00186df0c96 0x3ac40dc40e582de))) (q (q (w 0x4760e185e90296 0x396077816f01ca 0x33c2077c0030ac9 0x1b4c24d85d3097a) (w 0x1fea0a5c6bd1862 0x52c34884fd0836 0x290c1cb87dd109e 0x134c21180bb079e)) (q (w 0x1144049887f0a26 0x28043ea890703f6 0x209422b884900a2 0x23f405dc4f508da) (w 0xc072890501de 0x10141ec84dc81df 0x21fc28c8151159a 0x24c1d4896d0b22))))) (q (q (q (q (w 0x1f54481890708a2 0x23f40a5c0511402 0xc48280ef11fe 0x28540bb40ef81ca) (w 0x197464e854f0a3e 0x22f422880930a26 0x3be07780030002 0x95a0a8c2870455)) (q (w 0xaa4335416f850e 0x174c0908465089a 0x5bc46a83c915a2 0x1aec30282010c3e) (w 0x7c52689010802 0x209422b8813120a 0x240c47e80e908da 0x38c0bc412183f6))) (q (q (w 0x242c09088ff0326 0x1443f588fd1206 0x1dfc1c7412181d2 0x5be143816f145e) (w 0x1b920c9c4091111 0x24041f1855f089a 0x164c56888ff149a 0x23f448181fb121a)) (q (w 0x5bc46a80651026 0x4840e1845701d2 0x27f44864121920a 0xe3c1ae88a5067e) (w 0x54614381510526 0x1d9a0d7c11d01ad 0xe8451783e1052e 0x14c2f68deb0372)))) (q (q (q (w 0x6bc37081bd1202 0x24320d7c01f06ba 0x242c0a881af142e 0x3a42db890511fa) (w 0x6cc42b8121023a 0x39607780e50006 0x39412740ef8dba 0x54616a88648243)) (q (w 0x144500887f115a 0x250c4be83a2835f 0x23fc47e81af12c2 0x14445e8a01009e) (w 0x14c0a1404f8002 0xb5471385170b8a 0x22b404985168287 0x389c3c09084835f))) (q (q (w 0x3ebc0a188ff0056 0x3a40288a01035e 0x3bc0018121009e 0x3be4a2843a809f) (w 0x28040a882cb10c9 0x2e20a1c0e900a2 0x50c0a8c0511402 0x3ebc0c841438dba)) (q (w 0x78c5af81b88323 0x144c23288cd0316 0x22b40e1837d0a2e 0x28040bf418b8322) (w 0x4840a180510316 0xc02786dd01d2 0x19a001c4f301ca 0x1fcc0b5404f928a))))))) (q (q (q (q (q (q (w 0x1f3c380888880cf 0x14450086e1120e 0xc074819f0342 0x229423f86b681cb) (w 0x394483890d1112 0xc074819f0342 0x4861cd86c681cb 0x50e467865f02c9)) (q (w 0x1b5c1c38335041d 0x7440f484650d22 0x144c29286e71cd6 0x280446885fd0c96) (w 0x40d9886700a2 0xe8c4624165803e 0x23440a181650002 0x400180e50dbe))) (q (q (w 0x1b9c45640019c56 0x50e0288a010b42 0x59636f804f1c55 0x174c28781c107e5) (w 0x9c369810311aa 0x240468a86910012 0x1b9c232884101a6 0x1adc29485250ade)) (q (w 0x243445281591206 0x14450085fd0c96 0x115c40981b310ce 0x67c07281430a26) (w 0x59436f80030002 0xbcc0cb8a9a804f 0x1b5c60a830911aa 0x143c2718b4901c6)))) (q (q (q (w 0x1e6c2898bb30c0e 0x17f400f80550052 0x2264001819f0342 0x437380530796) (w 0x1b7c07281650352 0xec47f4029804e 0x67c0d080270052 0x38ac36f80030002)) (q (w 0x18341bd8bf6804f 0x161c3738ca3115a 0x1b7c0b285e900ba 0x40cf80271c56) (w 0x60728003003e 0x39403286e101dd 0x7c143836e804f 0x3a40cf80268053))) (q (q (w 0xa446a40278006 0x229435b8465029e 0x115c409801f121a 0xc074819f01ca) (w 0x176a014c001004e 0x14e48688a5128a 0x9c00180e9033e 0x32ac158834a80bb)) (q (w 0x5640dc8063051a 0x144c5a388cd003e 0x22b41be851708ca 0x394014805d049e) (w 0x9c00180e9033e 0x23f44a284088053 0x39403280639112 0xa400180e90342))))) (q (q (q (q (w 0x23f423886b680cb 0x1944868889114a 0xa407481a1033e 0x92428b40298006) (w 0x93c4a388ad0372 0x16402e81150bd2 0x401480e5004e 0x600180e9033e)) (q (w 0x1e2001c1230c05 0x2352013c0550f36 0x74c46a40298422 0x1960eb88d480bb) (w 0x235203cc1cb11a9 0x75446a40e5850e 0x45613d88d48207 0x23520a1c20b11a9))) (q (q (w 0x1d0446a414f8f92 0x62e121878482ff 0x23520c8ce2311a9 0x299c46a41979e42) (w 0x6866aa88d4833f 0x23520d7c9f911a9 0x2b4c46a41bd9eee 0x70e1218bbc837f)) (q (w 0x218a0e2c2430f51 0x188c46a41cb8486 0x7464f588d4839f 0x23520e9c24312c9) (w 0x39bc46a41d5980e 0x7661e388d483af 0x207a0edcc1511a9 0x90c39141dd8486)))) (q (q (q (w 0x7a61c288d483c7 0x23520f6c94f11a9 0x90c54a418d831a 0x1600288d483df) (w 0x129a0f9c77711a9 0xeac46a41f78486 0x7fe31588d483fb 0x2352103c21911a9)) (q (w 0x111446a420b97ae 0x84651988d4841f 0x235210bc9c711a9 0x37cc46a42198cb6) (w 0x87621a88d48437 0x2352110c23111a9 0x18446a42278e16 0x4fe09f88d480c3))) (q (q (w 0x2352114c38111a9 0xb8446a41cd839a 0x5760ae88d48457 0x2352117c74f11a9) (w 0x20c46a416d82da 0x8c628488d48107 0x235211dcbfd11a9 0x37c46a423f84a2)) (q (w 0x1ae03588d481bf 0x235205ec0bd11a9 0x12446a41838306 0x6600c88d48093) (w 0x2352121c74b11a9 0x5bc46a40c5818a 0x4b609688d482df 0x23fa086c10d11a9)))))) (q (q (q (q (q (w 0x23c126424580b6 0x8d40d1408f8122 0x2f40bc80210046 0x3a4000817d003e) (w 0x7042ea85428043 0x914481890b120e 0x241a010c0010042 0x30ea011c90b0186)) (q (w 0x754088814503e2 0x5740bb80050476 0x8a002c01f042e 0x1ba2011c0010dbe) (w 0x24fc4a9892508de 0x1b9c0118951129a 0x8400082450dbe 0x8f40ab83608043))) (q (q (w 0x31ac51780a10cce 0x8e0bb848b052e 0x1674047826d1135 0x91402d8e852122) (w 0x6cc3ff80230382 0x31402a879b0e7e 0x3a40be80210dce 0x8c00780010dbe)) (q (w 0x84074800102fa 0x9c002400f8dbe 0x3a4000824502fa 0x7c411540058dce) (w 0x3940b78391145e 0x24bc04786e88047 0x914496888d1246 0x15439f81c12076)))) (q (q (q (w 0x8c12280510faa 0x40be86e7000a 0x1600786df0042 0x1ba42da84651915) (w 0x146c14b8dc70612 0x224c23886e88047 0x2494373893f0046 0x3c002895112a6)) (q (w 0x412280210dbe 0xea46a8400581d2 0x4640a2400f91fa 0x5dc17287810182) (w 0x16c78f86e702fa 0xa6c07480050002 0xc0ba40058002 0x1dc48680e30abe))) (q (q (w 0x1b9c0028e2b1202 0x4122817d0dbe 0x1c035400381d2 0x3c48140058092) (w 0x7c00280510fd6 0x5f412280e90006 0x35c36e40058002 0x10da007c00100b6)) (q (w 0x4074817d1712 0x240418481348043 0x3a40be81c105e6 0x1543cd81b310ce) (w 0x40018905000a 0x38c17240038042 0xa6c07489030006 0x16c06b40038002))))) (q (q (q (q (w 0x1b9c1418900800b 0x91422b8a271c56 0x1400040238002 0x30449e4005849e) (w 0xa6c2e2817705ca 0xc000817d0126 0xa5c14d402788ca 0x16406e81b9145e)) (q (w 0xc074817d004e 0x8c007890d0dd2 0x144808001048a 0x1600084371216) (w 0x3ebc14d90812109 0x3e000800501d2 0x5dc17283191f4d 0x16c0be801f0536))) (q (q (w 0x84000802301d2 0x56421840238006 0x16c48388fd0f9e 0x140be8003023a) (w 0x8c00780210002 0x22f2000c01f11ca 0x16ba001c001001a 0x242c4838903128a)) (q (w 0x1600082df140a 0x1992007c00111f5 0x1e423185f90c26 0x5ec50a83bb004a) (w 0x3f9c0dd82f301c6 0x9743cd820d0a16 0x440b80550482 0x3c18a80050dbe)))) (q (q (q (w 0xb5405c401f8006 0x122c3ff820d1432 0x21c444481b30482 0x1b7c001801f0002) (w 0x7e0078315000a 0x22242da82d51d09 0x15e4173826f0bba 0x6cc12087ff041a)) (q (w 0x240c48688fd102e 0x1b7c00183150002 0x3a00fc01f001e 0x242c00f80218332) (w 0x1a2c00a8494803f 0x240428c812f094a 0x3f401b86e707f6 0x22f448387bd19f2))) (q (q (w 0x1543b581b30ffe 0xbca011c8ff088e 0x9747f381bb01e2 0x9e02a879b0c86) (w 0x1fcc6568ced073d 0x1a0401c84148093 0x9a01cc9030e86 0xc2c01c40598626)) (q (w 0x1c0c1328b05010a 0x1e8c00088fb120e 0xe602a873f0366 0xf8c20e84cb053d) (w 0xd0c44486e71a36 0x24342c586430826 0x8c189800111f6 0x447d88bd00fe)))))))) (q (q (q (q (q (q (q (w 0x2222011c9070dbe 0x229447f827505aa 0x23ec1ca80270c86 0xc4c0d987a30002) (w 0x23ec483802300ef 0x8e36f8001121a 0x8401185fd0071 0xe609181708047)) (q (w 0x872011c0231c55 0x15467581df0626 0xf8c2328279001e 0x7c16f86e70dbe) (w 0x4c41a840798046 0x12943de85150716 0xf5c03c808f91fe 0x1b7c48683e30746))) (q (q (w 0x17f445e86e71202 0x1e602a876b088e 0x2425b8d1b073d 0x1fcc1dc84c30a1a) (w 0x115c40980550f36 0x144c1f789030382 0x243437389010746 0x23c00f80230dbe)) (q (w 0x24041f183a307ae 0x24344d686e71112 0x111c2fe88bd00f2 0x1b7c00780550ed6) (w 0x2468180d880f3 0xe841fc80e3157a 0x48c230845f02f6 0xf8c076855f08ca)))) (q (q (q (w 0x1fdc10b86e71202 0x23e36f890d00a2 0x12dc2e085d30d8d 0x143c28680090742) (w 0x1543cd80d30772 0xef2048c4571026 0x23fc25286030a2a 0xf5c2898d150122)) (q (w 0xf8c2af83a308ca 0x23c37381c11202 0x17f416f8903121a 0x1e400f86df088e) (w 0x103c22f401f9c56 0x3c405540798906 0x2402047c8ff02b2 0x2222048c90d0212))) (q (q (w 0x2440cd83f91b3e 0x1b9c122800111f6 0x38ac011801f0dbe 0x23ec00888bc803f) (w 0x4600f80230002 0x222416a820d0391 0xf8c046847111fe 0x1b9c00088fd1202)) (q (w 0x1b7c00f8011001e 0x142a008ce2b0042 0x12c014817f0472 0x23ec03f88bc803f) (w 0x99405a40238002 0x23ec48388fd0126 0x42fd80228097 0x23636f808e80ff))))) (q (q (q (q (w 0x24041f3828311fd 0x1fac373801102ca 0x286010814d00a2 0x22242af831306fd) (w 0x23ec483890d1202 0x346c37386df0002 0x8407540a18142 0x1b62050c6e70142)) (q (w 0x447d89070626 0xfb4373808c816b 0x23600881650142 0x4400082290146) (w 0x57a05ec1650142 0xfa42788163012e 0xe7c1038bd900c2 0x1860d4806f195a))) (q (q (w 0x1b1c12e851309c1 0x17a4030839d0b7e 0x157c250820d067e 0x2f403f40618002) (w 0x144c10383e880df 0x24341f183a308ca 0x185c10c40979202 0x8340308a1503b2)) (q (w 0x23ec486855f0942 0x2404037808f0002 0x28437386df05be 0x18605e801102ca) (w 0x1b8c30b83490145 0x405e806100b6 0x59400880a10dbe 0x144c1a689ca80c3)))) (q (q (q (w 0x244c06583a308ca 0xd1c0b9406f8bd2 0x23f42af84a10686 0x2344c5806f1202) (w 0x59400882df0002 0x8403080a10dce 0x12e000804a8023 0x23fa008c0111c55)) (q (w 0x241447e814b0176 0x6541f840618022 0x193c32685950c86 0x15141d086250b7a) (w 0x24040f982010592 0xb7c37580610dc2 0x7ec48184571026 0x241c0428005120a))) (q (q (w 0x23ec00881b30f46 0x60c030406f8002 0x1bec5b2820107f2 0x14483806f121a) (w 0xb7c48181fb120a 0x84008846d104a 0x1dc41528448800b 0x91c10f83d91562)) (q (w 0x1764337830b0a72 0x241c38181c10baa 0x7ec1e4890511f6 0x1e8c16f80011206) (w 0x204c02a873f0366 0x1400884571092 0xaf427e40618dd6 0x91c27c8ab10cf6)))))) (q (q (q (q (q (w 0x2b442ec80ff01ee 0x2414483803d0382 0xb7c48181fb0792 0x212440980550e7e) (w 0x3c002801108ae 0x23f201ec061048a 0xfe4227846508ba 0x2d9465f85390742)) (q (w 0x241c48681c115a2 0x20e448181fb120a 0x204c02a873f0366 0x44236882508ae) (w 0x1601e800f000a 0x9c47f80410ac9 0x16dc16f8001140a 0x9e00780050022))) (q (q (w 0xf6002816b0045 0x23f4049881907c1 0x83c31683a708a2 0x3c2db8c6d007a) (w 0x9c0028011120a 0x9c02c88fe804f 0x1a3a013c021001e 0x1a2c33885b1203e)) (q (w 0x22c009801505ea 0x14640038009014e 0xd940a980371202 0x23fc07e8cf90f7a) (w 0x111c657820b007a 0x16e42db807f132e 0x1543cd876b1072 0x214013890d120a)))) (q (q (q (w 0x440d987a3120e 0x445e800d11f6 0x447d8077000a 0x84013890d120e) (w 0x18841a38160800b 0x8405a80048027 0x40c288fa800b 0xde00286dc804f)) (q (w 0x16c41be84d50d41 0x21c1ee84bc807b 0x214c01e901f08f2 0x1af41618343175e) (w 0x21400088fb004e 0x1416f81b30f46 0xdc486800111f6 0x840088905120e))) (q (q (w 0x9e6708888800b 0xe4a01bc21b02f5 0x3c40b825d128a 0xb7c502890b000a) (w 0xd3a01ec0210002 0xbb40f080598542 0x3f9c0df81bb03be 0x904321825d0446)) (q (w 0xd74375801105be 0x1e6c002800111f6 0x23ec18986dd00aa 0x23fa030c1490002) (w 0x6e41d082371aa2 0x75c2e5825d0fd6 0x1b742db8afb00a2 0xd7400880610bd2))))) (q (q (q (q (w 0x1400088fb007a 0xf5464185e680c3 0x77c3238eb303c2 0x9747f381bf0376) (w 0x90432183450682 0x241435e835d0c96 0x204c481800111f6 0xf400886dd08ae)) (q (w 0x23ec18982df000a 0x1be03088a50002 0x144c0dc86b117b1 0x1b842db843b03ae) (w 0x44030806f0dba 0x18601e800506ba 0xbb4111826100b1 0x1543cd82410c86))) (q (q (w 0x80c12f868080b3 0x1641a083ea80df 0x7ec17182410c86 0x1af437580050c96) (w 0x115c42488130382 0xf402a873f00de 0x241400088fb1206 0x2a0202cc6dd0022)) (q (w 0x18ec5e681f1195a 0x17340f781c503ee 0x105c32140778bd2 0x144c184807f810e) (w 0x1dc2db88b90d4e 0x23ec03080590bd2 0x1400882df0002 0x13c02cc021007a)))) (q (q (q (w 0x1bcc5068666809f 0x142c10085450c3e 0x1e8c1ab864304ba 0x243418981b30ffe) (w 0x448288fb1206 0x186002801100b2 0xd5c321834307d5 0x115c40981b30f46)) (q (w 0xc2c1888fd480ef 0x24340e0806f00ee 0x241447d81fb1206 0x1cfc002864b0002) (w 0x16422b881300aa 0x13c35e80610022 0xf7c655404f8042 0x1de0c0850a80c3))) (q (q (w 0x119403b825d15f5 0x13c12789010196 0x164486800111f6 0x98459a4077800a) (w 0x190c17682f30686 0x1e6c0d987a306ae 0x704037831300aa 0x23ec481890d00ee)) (q (w 0x1cfc0278001120a 0x84008805900aa 0x155c22c8432809f 0x282c1f485bf023e) (w 0x974071889f0eba 0x190c1798513041a 0x3c000807f0482 0x1543cd85e90b96))))))) (q (q (q (q (q (q (w 0x16dc4d981bb00b2 0xf402780050022 0x11ec80f406f8a76 0x21c1be85951112) (w 0x4f4289825d06d6 0x1bc1848311202e 0x3c02c890d012e 0x442db89b300ca)) (q (w 0x196027803d000a 0x192037c40d08bd 0x18a480f40658042 0x222430f86ad0a32) (w 0x25ec4fb869111fe 0x144c12e8bd90652 0x403f82410c86 0xf4027800505be))) (q (q (w 0x6cc43387a3001e 0x1de02c890d0022 0x664032800f0626 0x19f47864065801e) (w 0x74c2db80770612 0x13c02c800500ca 0x84008803d05be 0x732008c8e5000b)) (q (w 0x1742398191059e 0x40ce81370012 0xe0a010c17b02f2 0x6340bd80211816) (w 0x1b9c45e81cf0022 0xf6000800d0dbe 0x1445d81e7119d 0x1182027c001001a)))) (q (q (q (w 0x221c00d83a10576 0xbdc06d85d50b7a 0x23dc47788f112ba 0x1400088e711e6) (w 0x209422b88130366 0xe0a00dc03d08da 0xf400d805982aa 0x8650780208037)) (q (w 0x4200dc01b1c55 0x15ca00dc01b00b2 0x232c46788bf0bc6 0xf600d8001001a) (w 0x4402cc18d047d 0xc7a02ec01b007a 0x239c47988f709ae 0x1742db83f50082))) (q (q (w 0x10600d8001000a 0x1b74127870511d9 0x6c02088f70732 0x28042d2405d800a) (w 0x58c19f83550f56 0xc341678a8901c2 0x3a14232809b0356 0x1147b5817704ba)) (q (w 0x86c1188fe70216 0x88411f819f0226 0xf402e810315b2 0x400d80411c56) (w 0xaac7b381588037 0x241d1816d065a 0x2544868901036e 0x1b9c0d987ff0dbe))))) (q (q (q (q (w 0x4400d86df039e 0x6ec1158f8a807b 0x12403983a10c8e 0x4410a86e1007a) (w 0x22f41d380710036 0x117c12e88148083 0x2d9410083f90a16 0x24340fd86210df6)) (q (w 0x20e448289071206 0x11623688250366 0x27a020c041007a 0x6ac08a89bb00be) (w 0x5e4010839d0062 0x408580490fe6 0x20c10a81b9012a 0x3a9411940218dc2))) (q (q (w 0x68c0d080e305f6 0x1ca418b804d02f6 0x1b8401088ff1de2 0x22010c095074e) (w 0x1c018cc03163e 0xf4010804480bb 0x86008801b0082 0x32c1d181170349)) (q (w 0x243448086210abe 0x20e448289071206 0x7b2020c1b310ce 0x93c02040458422) (w 0x8436e86bd007a 0xcb406f40218036 0x67c7f38029045a 0x254014c1030106)))) (q (q (q (w 0xf600d80210022 0x380c11f8bb10225 0x4401e81030b6e 0x26c113403d8042) (w 0x44c0a181771ed6 0x67c014821b1fce 0xf400880950206 0x34201ec01b0042)) (q (w 0x16c41eb84750a2a 0x157c06583a30586 0x2414483890d1202 0x6447f8ad90d7a) (w 0xf436e8e2b049e 0x6e01080110036 0x17ec010c18d02f1 0x23940be8001007b))) (q (q (w 0x5da02fc0050036 0x16c0be806b062e 0x17c038c5fb00cb 0xf202fc01b0002) (w 0x16c096403d82fa 0x400288e5007a 0x1de10d817680e7 0x17c081803d00e6)) (q (w 0x400d817d11ca 0x1c094401b800a 0x33a41cf405f8226 0x21ea03fc1a9195a) (w 0x1ca425283f902b2 0x76c196807f11fe 0x157c0418079012a 0x243400d86e71202)))))) (q (q (q (q (q (w 0xe7a042c0110dbe 0x22e0d48cad14ea 0xe7a042c0850005 0x3a9c36a86db09d2) (w 0x1ca430d860f0342 0x2540ed832d00fe 0x19e203cc0790dbe 0x10ec49d835b18b2)) (q (w 0x20c042808708ca 0x405f8ca90a26 0x4400186e1088e 0x684099407f8036) (w 0x1ca4778804d083e 0x13600d86e102aa 0x6e420880ad0011 0x14bc241806108be))) (q (q (w 0x55400d804d00ae 0x22c1e680f8809b 0x11a40038009130a 0x55400d800300fe) (w 0x1ba02bc011010a 0x1fc23480570906 0x3cca02bc01b010a 0x42c0bc89e103d2)) (q (w 0x1b7c0aa806c80df 0x122c04f407f8022 0x2c9c0d5806906d6 0x31c09b8307003a) (w 0x5ec01081970012 0x1e540c68339076e 0x760c6817b003e 0x1a603f86e702a1)))) (q (q (q (w 0xedc064839d17c9 0x1e5419c8009003a 0x1b9c00d800100d2 0x15c0c6817b003e) (w 0x174234401d8022 0x4403f801d02aa 0x1340d6401d80ae 0x20c02e807908d2)) (q (w 0x111c02b801d012a 0x11200ec0110036 0x6c0e881b907be 0x3bc40e38008803f) (w 0x13625c810e808b 0x2b2c03082790371 0x93c0fc82af009a 0x7c026c0091c56))) (q (q (w 0x254715824f03f2 0x4400d801d0006 0x11c43e839e80af 0x1ca40bd84110642) (w 0x11400f806f062e 0x38ac0aa85b300ba 0x7402b801b0002 0x164001401d8022)) (q (w 0x53a022c01d0022 0x44c023cfe70cc2 0x16dc0d78e031912 0x74081801b008a) (w 0xf7c31c40458022 0x15e4d981b90b6e 0x6c022813f0106 0x116008801d0206))))) (q (q (q (q (w 0x3a1419d8bf30f45 0x17c071825d0742 0x23fc00180371fce 0x2b64715824f0032) (w 0x1140fe83090206 0x66008801b003a 0x7f400c813f0455 0x4400e8103008a)) (q (w 0x2b5c05240198036 0x5f4010801d919e 0x84032804e8043 0x34002801911ca) (w 0x1ac03940218002 0x16dc0d78c89008e 0x40108103007a 0x239402d817d0036))) (q (q (w 0x1c201bc0050032 0x644728001007a 0x4fc02b403d800a 0xdc041803d0206) (w 0xde00288e50036 0x1dc00c80730041 0x5f40108e2b0206 0xdc002801911ca)) (q (w 0x1ac039804c8043 0x38ac12781f9003e 0x239401b8021012a 0x1400d801902fa) (w 0x5ec1988c0a8033 0x31c0c5401b820e 0x7e08589e10256 0x8608082af0255)))) (q (q (q (w 0xde000811b0e05 0x63a01ec019001e 0x3c0be8177142a 0xf4000800d003a) (w 0x5f400e8c390022 0x40068011007a 0x760368010801b 0x366a01ec26306cd)) (q (w 0x1b7c05c4045820e 0xc00e80450dce 0x11600880511402 0x1b7402181fb15ed) (w 0xfe448280511402 0x23fc336846508be 0x11b4412890b0132 0x217400680450022))) (q (q (w 0x23fc336846508be 0x341dd890b0132 0x360088045003a 0x5f40018c390039) (w 0x36002800d11ca 0x1b9c47683a31c8d 0x1447b800d0732 0x34085862c803b)) (q (w 0x1b9c36f81510006 0x504791401d803a 0x343b080308087 0xc600380110006) (w 0x49c47f83d11201 0x742db85b9088e 0xe9400683990062 0x119402a87ad001e))))))))) (q (q (q (q (q (q (q (w 0xe640d98857010e 0x93c00ec90b001a 0x3436e80f28063 0x131a006c031003a) (w 0x760be8c390922 0xc006803191ca 0x290a001c0050002 0x29c1c58727099a)) (q (w 0x345422f800907f2 0xe8c06583d708ca 0x1243d388fe801b 0x1f468d800d121a) (w 0xa8c21688890102 0x240413281b3028e 0x447d8907117a 0x1b9c0018011012a))) (q (q (w 0x3d2006ce2b0032 0xa8c1b2808102d2 0x111c48388bd1202 0x19c47f40458032) (w 0x16e42fe8003008a 0x38ac00786e7001a 0x1a92006c0010bf6 0x1f47e283e510a2)) (q (w 0x20455840458102 0xa8c0f286fb014e 0x240c0fd890d0012 0xafc22b8813120a) (w 0x22f400c86d9160a 0x241c006800f0dc2 0x1c0088003012a 0x12ac057867a808f)))) (q (q (q (w 0x211c15f8045078a 0x24045578b050546 0x241c45e81fb0e06 0xc35e80050002) (w 0x11c0078019001a 0x6c434c87b6808b 0x80c2b0811708ea 0x2c1415f81e50abe)) (q (w 0x240437d8621197e 0x241c48181fb0e06 0x11441c8813120a 0x3400081b308ae) (w 0x116023800f0032 0xc35e86dd0081 0x114006824f0083 0x4e15f8012808b))) (q (q (w 0x2404258816906c9 0x23fc009890d0dc2 0xa8c36c807d02b6 0x2414483861104ca) (w 0x1e8c2dc86bd088e 0xc00c81b31072 0x1b6400982a6808f 0x2414483861104ca)) (q (w 0x20e43d185b90d7a 0x11c00c80030366 0x440068045001e 0x4aa006c5f7117a) (w 0x4e04a810506d2 0x23fc22f83f90121 0x22241f780090026 0xe8c0a384650a26))))) (q (q (q (q (w 0x23ec480890d0196 0x1b9c00880950002 0xc00686df0032 0x18ec6b281b88027) (w 0x10ec49d8c3706b6 0x22247fe86e11952 0xdf40a384650ab2 0x6400988fb010e)) (q (w 0x3400080bf0a26 0x235a022c4470006 0x7ec0a388890916 0x11400688fb1206) (w 0x4c22b88130002 0x1a6401740478032 0x12043ec87af099a 0xe8c2af83d70842))) (q (q (w 0x243448081470196 0x64223890503f6 0x192c0008aaf104a 0x4c023800f001a) (w 0x3f0c3844013808a 0x6e431e84db1fe2 0x1b7c2db8bd1005f 0x2fc65c8ca9091a)) (q (w 0x117a022c5e9088e 0x51c444848b1a3a 0x11e00c800111f6 0x1b9c00180498bd2) (w 0x440068013008a 0x2aa026c0010006 0x13447f8b9d02b2 0xfb40008011008a)))) (q (q (q (w 0x4e001800d0026 0xbe428640459c56 0x13636b834b096a 0x279c21486a9144a) (w 0x17d444485130372 0x25402381470746 0x243400088fb03f2 0x6436e824f1202)) (q (w 0x11e0018011001a 0x348465686a90099 0x1140098046809b 0x38ac36e8048808b) (w 0x4c001800d008a 0x3382006c5f7117a 0x1b7c10681b7142a 0x25400680010dce))) (q (q (w 0x4e001800511ca 0x19dc2c180b70111 0x144c10280150cea 0x91c29c85c30d22) (w 0x6ec0fa8e531772 0x111c10a8f8b0396 0x144500800d02ce 0x212440980550e7e)) (q (w 0x5600c800308ae 0x8344cb8a15004d 0x24140fd8015121a 0x165450088390026) (w 0x99418480510366 0x241c4818703012a 0x1400088e511f6 0x4e00c800d0006)))))) (q (q (q (q (q (w 0x1c00440159c56 0x4c00180950082 0xc2439980150022 0x3400789070db2) (w 0x4e00980110032 0x1b641848c911e45 0x23fc28e83d0802b 0x1b742dc844702b6)) (q (w 0x4e0018013074e 0x2c1410684bb036d 0x254004800d000e 0xc00780511402) (w 0x4400980010032 0x540074013920e 0x4c48380110032 0x14541a84013801a))) (q (q (w 0xfb400f40158a32 0x3471580950032 0xfc00a40278006 0x157c30183a30196) (w 0x111c48689010122 0x23fc36f86e70bfa 0x4c0088e2b004e 0x25400f8018802b)) (q (w 0x7e00686dd0006 0x21c2328cd91275 0x6b42898015003e 0xc00886e1088e) (w 0x1234017401f8026 0x7c2f48bd11972 0x6b436e8ca90b6e 0xc0088013088e)))) (q (q (q (w 0x254004401f802a 0x540018469000e 0x4423480430022 0x1e00a801f001a) (w 0x24026848314f5 0x9e04a810b0832 0x23fc00486511851 0x340038321004e)) (q (w 0x4c0088095003e 0x5400180511402 0x25400680190042 0x8600380030022) (w 0xc2480b84d91e19 0x168440587ad0c2a 0x4e4670888902b2 0x242af84a1041a))) (q (q (w 0x64000890d1202 0xc84127801f012a 0xfb40068011000e 0x3c00180130042) (w 0x8341ab88fa8033 0x202c06687ad026e 0x194425c86f909d6 0xccc0dc84db1596)) (q (w 0x40439982af0612 0x841f688ff0032 0x7c003824f03f2 0x4400680130002) (w 0xc2001c0150006 0x40068003000a 0x239c00588ba8007 0x2e0018022800f))))) (q (q (q (q (w 0xc0028001000d 0xc00b800e800f 0x22f400580070002 0x8bc085823e800f) (w 0x3c00183268017 0x1c008800b01aa 0x4841e5400b920e 0xc04385130a1e)) (q (w 0x1b7c04182090216 0x1c08582430016 0x90c00580290022 0xe4454400d8022) (w 0x389c49784c513c2 0x1c001800d08de 0x3600886df001e 0x39c009c0030125))) (q (q (w 0x2782006c00d002b 0x2c3478488790192 0x5e08582430006 0x143200cc011000e) (w 0x6f40d781890da2 0x1c08580190206 0x342db800b0022 0x3600188fc8017)) (q (w 0x3400cc46f0055 0x2c47f81b30ffe 0x40c78488788017 0xc121810b0fea) (w 0x2e0058906803f 0xc0008403121d 0x17ba010c00b006e 0x2784092850d0aa6)))) (q (q (q (w 0x177c43f8ff30a26 0x1c085890f013a 0x46678a010022 0x832011c0030016) (w 0x77410a82130276 0x9e0da810b0002 0xacc01385b90095 0xc1418089e1018e)) (q (w 0x8c36c8b050612 0x4408580030016 0x8601086bd000e 0x333c500801911f9) (w 0x2c000802111fe 0x6da005c9070006 0x93c36e88ad098a 0x1c00588fd10fe))) (q (q (w 0x8600181b30ffe 0x42c4d580130449 0x8e003800b0022 0x22b4507810d0011) (w 0x8c36e80130a2e 0x2c00881870216 0x44085823f000e 0x42005c015000e)) (q (w 0x280400c40138042 0x23fc0068001199e 0x2e483800b0026 0x4e001862f003d) (w 0x1fd200ac1070151 0x78c1098879004a 0x2a00cc0030216 0x72010c0010bf6))))))) (q (q (q (q (q (w 0x7600288e50002 0x6e2005c00b0042 0x40c04185b703fe 0x17a400881af027e) (w 0x17ec00340218016 0x14ac1c940078002 0x1400088f7140a 0x33c0f540238016)) (q (w 0x2c1a4836b0016 0x8e005836b0046 0x8c012c00300c5 0x29419880528047) (w 0x4401286e11216 0x6c0364027800e 0x198c446401b8022 0xbe2648ff48053))) (q (q (w 0x146c336800f0052 0x6447f801b1216 0xc0118011004e 0x69c029401b800e) (w 0x1c00887610dc2 0x3ba011c0250036 0x440038761034e 0x6e012801b0046)) (q (w 0x42c0c588950fe9 0x2394092829a8047 0x1600d8007000a 0x1600284370035) (w 0x1c00880150921 0x243c03a888a802b 0x3200dc0030002 0x4c47f851d0326)))) (q (q (q (w 0x67400280110042 0x2382009c007002a 0x42c00f8a0f026e 0x3200fc0070022) (w 0x67428e802b005e 0x6cc3ff88ff002a 0x1c00e80210026 0x22009c01f000a)) (q (w 0x56281810b141e 0x3403a851d0d81 0x6cc3ff80090976 0x140c0c580e311fe) (w 0x14cc363401f802a 0x1b7c5fb876f092e 0x12ec05985b70c1a 0x5400f85e90012))) (q (q (w 0x14005801d0002 0x1c00180110a06 0x128c44840098026 0xf200ac8930a3a) (w 0x6c006801500f6 0x6cc02a88ff0ffe 0xcc40bd813b0032 0x440048761020e)) (q (w 0x26003801d0026 0xd241b580350ccd 0xac362800d88ca 0x1ffc00580030a3a) (w 0x3401d40138366 0xc00986e1091e 0x7400b88ff0016 0x8400380090022))))) (q (q (q (q (w 0xb440e5400d800a 0x2c21f86d70386 0x4c289837c8027 0x83400782410612) (w 0x436f86e7115a 0x440f18022802b 0x5e001800d000e 0x6e45485db125d)) (q (w 0x38c34382c112a5 0x13ba00fc309060a 0x864a9895b1dbe 0x176c45783a90a0d) (w 0x6c00f81bb0042 0x97c18480130a26 0x8342ca824104c2 0x400b88ff0dc2))) (q (q (w 0x3c00181b30ffe 0x240068011002a 0x56421d4013800a 0x3400480130032) (w 0x1c00e80070022 0x16dc78486e2801b 0x1d8400186e70dc2 0x2c003800d000a)) (q (w 0x40d5802c8027 0x83438880b0802b 0x14d400780150066 0x17a400180010216) (w 0x2400680110016 0x152a00ac007000a 0x11a437185950c1a 0x400780fb041a)))) (q (q (w 0x4c00a800b0006 0x14004800d0022 0x93c000c007003a 0x14742338f8e800b) (w 0x1fdc2a385290a4a 0x157c1d180cb0716 0x241448680510802 0x38ac00188fd1202)) (w 0x436e8005003a 0xe 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h29 h55 h59 h61 h71 h76 h93 h95 h97 h112 h125 h128
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3924 u29 29) u76 76) u93 93)
  have u17 := (R (R Z3985 u29 29) u93 93)
  have u81 := (R (R Z3986 u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u48 := (R (R (R Z4056 u29 29) u93 93) u112 112)
  have u50 := (R (R Z4057 u29 29) u93 93)
  have u114 := (R (R Z4058 u29 29) u93 93)
  have good : Claims4 f s2398858 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3759,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1023,Z1866,Z2707⟩,⟨⟨Z317,Z3896,Z317,Z317⟩,Z1214,Z2034,(R u125 Z2945 125)⟩,⟨⟨Z550,(R (R Z4055 u29 29) u93 93),Z550,Z550⟩,(R (R Z1390 u95 95) u123 123),(R Z2196 u59 59),(R u125 Z3210 125)⟩,⟨(R u48 Z781 48),Z1643,(R Z2378 u112 112),Z3540⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3800,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1083 18),(R u34 Z1906 34),Z2755⟩,⟨⟨(R Z403 u71 71),Z3943,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1239,Z2070,(R Z2989 u50 50)⟩,⟨⟨(R u12 Z591 12),Z4103,(R u12 Z591 12),(R u12 Z591 12)⟩,(R u12 Z1410 12),(R u12 Z2233 12),(R u63 (R u48 Z3272 48) 63)⟩,⟨Z811,Z1746,(R u48 Z2458 48),Z3613⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3831,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1126,(R u98 Z1949 98),Z2799⟩,⟨⟨(R u65 Z443 65),Z3969,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1302 18),(R Z2111 u97 97),Z3091⟩,⟨⟨Z657,Z4128,Z657,Z657⟩,Z1512,Z2294,Z3341⟩,⟨Z935,Z1789,(R (R Z2619 u55 55) u59 59),Z3647⟩⟩,⟨⟨⟨Z293,Z3863,Z293,Z293⟩,Z1187,(R (R (R Z2009 u71 71) u111 111) u119 119),Z2904⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4032,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,Z1342,(R u98 Z2148 98),(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z721,Z4164,Z721,Z721⟩,(R Z1551 u93 93),(R u48 Z2333 48),Z3458⟩,⟨Z970,Z1824,Z2665,Z3706⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3763,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R (R Z1048 u17 17) u29 29),(R Z1875 u33 33),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z322,(R (R Z3902 u29 29) u93 93),Z322,Z322⟩,Z1218,Z2044,(R u125 Z2956 125)⟩,⟨⟨Z556,(R (R Z4062 u29 29) u93 93),Z556,Z556⟩,Z1394,Z2211,(R Z3229 u128 128)⟩,⟨(R u48 Z786 48),(R Z1653 u95 95),(R u63 (R u48 Z2390 48) 63),Z3553⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3806,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u18 Z1094 18),(R u34 Z1917 34),Z2763⟩,⟨⟨(R u1 Z411 1),Z3949,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1260 u17 17) u29 29),Z2080,Z2994⟩,⟨⟨Z622,Z4110,Z622,Z622⟩,(R u12 Z1414 12),(R u48 (R u12 Z2241 12) 48),Z3318⟩,⟨(R (R Z828 u76 76) u112 112),Z1763,Z2488,Z3617⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3837,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1152 u55 55),Z1959,(R Z2805 u114 114)⟩,⟨⟨(R u65 Z450 65),Z3976,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1308 18),(R Z2116 u97 97),(R Z3096 u59 59)⟩,⟨⟨Z671,Z4132,Z671,Z671⟩,Z1516,(R Z2302 u61 61),Z3395⟩,⟨Z948,(R Z1794 u97 97),Z2636,Z3663⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3874,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1196,Z2014,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u12 Z518 12),Z4038,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1355,(R u98 Z2157 98),(R u125 (R Z3175 u93 93) 125)⟩,⟨Z735,(R u63 Z1571 63),(R u48 Z2342 48),Z3465⟩,⟨(R u18 Z982 18),(R u98 Z1829 98),Z2678,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3786,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1065,Z1882,(R u125 Z2735 125)⟩,⟨⟨Z373,Z3908,Z373,Z373⟩,Z1225,(R Z2058 u112 112),Z2965⟩,⟨⟨(R Z560 u76 76),Z4068,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1399,(R (R Z2222 u111 111) u123 123),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨(R u48 (R u12 Z790 12) 48),(R (R Z1657 u95 95) u128 128),(R u63 Z2398 63),Z3572⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z3813,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u82 Z1108 82),(R u98 Z1932 98),(R Z2778 u50 50)⟩,⟨⟨(R u1 Z421 1),Z3956,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1282 u81 81) u93 93),(R Z2089 u33 33),Z3004⟩,⟨⟨Z633,Z4114,Z633,Z633⟩,Z1427,Z2257,Z3324⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1768 u33 33),Z2525,Z3632⟩⟩,⟨⟨⟨Z247,Z3848,Z247,Z247⟩,Z1156,(R Z1979 u55 55),Z2878⟩,⟨⟨(R u12 Z460 12),Z3980,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u82 Z1323 82),(R u34 Z2125 34),Z3117⟩,⟨⟨Z694,Z4156,Z694,Z694⟩,Z1538,Z2320,Z3417⟩,⟨Z952,(R u34 Z1800 34),(R (R Z2646 u119 119) u123 123),Z3683⟩⟩,⟨⟨⟨Z305,Z3879,Z305,Z305⟩,Z1200,(R u48 Z2020 48),Z2922⟩,⟨⟨(R u12 Z522 12),Z4045,(R u12 Z522 12),(R u12 Z522 12)⟩,(R Z1365 u59 59),(R u98 Z2163 98),Z3196⟩,⟨Z750,Z1606,Z2354,Z3491⟩,⟨(R u82 Z998 82),(R u98 Z1839 98),Z2682,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3792,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1075 u81 81) u93 93),Z1894,Z2745⟩,⟨⟨Z395,Z3915,Z395,Z395⟩,Z1229,(R Z2063 u112 112),Z2971⟩,⟨⟨(R u12 Z569 12),Z4075,(R u12 Z569 12),(R u12 Z569 12)⟩,Z1403,(R u48 Z2228 48),(R u63 Z3268 63)⟩,⟨(R u48 (R u12 Z796 12) 48),(R u98 Z1735 98),(R u48 Z2446 48),Z3578⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3826,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1115 82),(R u98 Z1942 98),Z2783⟩,⟨⟨(R u65 Z434 65),Z3960,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1290 18),Z2100,(R Z3016 u114 114)⟩,⟨⟨Z646,Z4121,Z646,Z646⟩,(R Z1441 u76 76),(R (R Z2275 u76 76) u112 112),Z3333⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1778,Z2594,Z3639⟩⟩,⟨⟨⟨Z276,Z3859,Z276,Z276⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z1985,(R Z2884 u55 55)⟩,⟨⟨Z491,Z4024,Z491,Z491⟩,(R u82 Z1332 82),(R u34 Z2134 34),(R Z3121 u123 123)⟩,⟨⟨Z711,Z4160,Z711,Z711⟩,Z1542,Z2329,Z3439⟩,⟨Z963,(R u34 Z1811 34),Z2654,Z3691⟩⟩,⟨⟨⟨Z309,Z3883,Z309,Z309⟩,Z1210,(R u48 Z2028 48),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z529,Z4049,Z529,Z529⟩,Z1370,Z2185,(R Z3200 u61 61)⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),Z1629,Z2374,Z3500⟩,⟨(R u82 Z1009 82),Z1852,(R Z2697 u114 114),Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3760,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1027,Z1867,Z2710⟩,⟨⟨Z318,Z3897,Z318,Z318⟩,Z1215,Z2040,Z2946⟩,⟨⟨Z551,(R (R Z4059 u29 29) u93 93),Z551,Z551⟩,(R Z1391 u123 123),Z2198,(R u125 Z3211 125)⟩,⟨(R u12 Z783 12),Z1644,(R Z2379 u112 112),Z3542⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3801,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1087 18),(R u34 Z1910 34),Z2756⟩,⟨⟨(R Z404 u71 71),Z3944,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1245,Z2074,(R Z2990 u50 50)⟩,⟨⟨Z618,Z4104,Z618,Z618⟩,(R u12 Z1411 12),(R u48 Z2235 48),(R u63 Z3273 63)⟩,⟨Z817,Z1752,(R u48 Z2459 48),Z3614⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3832,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1129,(R u98 Z1950 98),(R Z2801 u114 114)⟩,⟨⟨(R u65 Z446 65),Z3970,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1303 18),(R Z2112 u97 97),(R Z3092 u59 59)⟩,⟨⟨Z659,Z4129,Z659,Z659⟩,Z1513,(R Z2297 u61 61),Z3353⟩,⟨Z936,Z1790,(R (R Z2620 u55 55) u59 59),Z3651⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3866,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1190,(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z512,Z4033,Z512,Z512⟩,Z1343,(R u98 Z2151 98),(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z722,Z4165,Z722,Z722⟩,(R u63 Z1560 63),Z2335,Z3460⟩,⟨(R u18 Z971 18),(R u98 Z1826 98),(R Z2670 u50 50),Z3716⟩⟩⟩,⟨⟨⟨⟨Z88,Z3764,Z88,Z88⟩,Z1052,(R Z1877 u33 33),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z323,Z3903,Z323,Z323⟩,Z1222,Z2047,(R u125 Z2957 125)⟩,⟨⟨Z557,(R (R Z4063 u29 29) u93 93),Z557,Z557⟩,Z1395,(R (R Z2217 u111 111) u123 123),(R u63 Z3235 63)⟩,⟨(R u48 Z787 48),(R (R Z1654 u95 95) u128 128),(R u63 (R u48 Z2392 48) 63),Z3559⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3808,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u18 Z1095 18),(R u34 Z1918 34),Z2767⟩,⟨⟨(R u1 Z414 1),Z3950,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1264,Z2083,Z2995⟩,⟨⟨Z625,Z4111,Z625,Z625⟩,Z1421,(R u48 (R u12 Z2242 12) 48),Z3319⟩,⟨(R (R Z829 u76 76) u112 112),Z1764,Z2499,Z3618⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3840,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1153 u55 55),Z1962,Z2859⟩,⟨⟨(R u65 Z452 65),Z3977,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1316 82),Z2117,Z3111⟩,⟨⟨Z677,Z4153,Z677,Z677⟩,Z1519,(R u125 Z2308 125),Z3399⟩,⟨Z949,(R Z1795 u97 97),(R (R Z2641 u119 119) u123 123),Z3670⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3875,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1197,(R u48 Z2016 48),(R Z2911 u128 128)⟩,⟨⟨(R u12 Z519 12),Z4039,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1358,(R u98 Z2158 98),Z3177⟩,⟨Z747,(R u63 Z1572 63),(R u48 Z2343 48),Z3467⟩,⟨(R u18 Z983 18),(R u98 Z1836 98),Z2679,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3787,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1070 u81 81) u93 93),Z1887,Z2736⟩,⟨⟨Z377,Z3912,Z377,Z377⟩,Z1226,(R Z2059 u112 112),Z2966⟩,⟨⟨(R Z561 u76 76),Z4069,(R Z561 u76 76),(R Z561 u76 76)⟩,(R u12 Z1400 12),Z2223,(R u63 Z3265 63)⟩,⟨(R u48 Z792 48),(R Z1658 u128 128),(R u63 Z2399 63),Z3574⟩⟩,⟨⟨⟨Z194,Z3816,Z194,Z194⟩,(R u82 Z1109 82),(R u98 Z1936 98),(R Z2779 u50 50)⟩,⟨⟨(R u1 Z423 1),Z3957,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1286 u81 81) u93 93),Z2091,Z3007⟩,⟨⟨(R Z639 u29 29),Z4118,(R Z639 u29 29),(R Z639 u29 29)⟩,Z1429,(R (R Z2271 u76 76) u112 112),Z3325⟩,⟨(R u82 Z906 82),(R Z1769 u33 33),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3633⟩⟩,⟨⟨⟨Z249,Z3849,Z249,Z249⟩,(R (R Z1176 u71 71) u95 95),(R Z1982 u55 55),(R Z2880 u55 55)⟩,⟨⟨(R u12 Z471 12),Z4017,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u82 Z1325 82),(R u34 Z2128 34),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z695,Z4157,Z695,Z695⟩,Z1539,(R u125 Z2321 125),Z3432⟩,⟨Z960,(R u34 Z1801 34),Z2647,Z3684⟩⟩,⟨⟨⟨Z306,Z3880,Z306,Z306⟩,Z1201,Z2021,Z2932⟩,⟨⟨Z524,Z4046,Z524,Z524⟩,(R Z1366 u59 59),Z2166,Z3197⟩,⟨Z751,Z1607,Z2362,Z3493⟩,⟨(R u82 Z999 82),(R u98 Z1840 98),Z2690,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3793,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1076,(R Z1901 u97 97),(R u125 Z2746 125)⟩,⟨⟨Z399,Z3916,Z399,Z399⟩,Z1231,Z2064,Z2972⟩,⟨⟨(R u12 Z587 12),Z4076,(R u12 Z587 12),(R u12 Z587 12)⟩,(R u12 Z1404 12),(R u48 Z2229 48),(R u63 Z3269 63)⟩,⟨(R u48 Z797 48),(R u98 Z1736 98),(R u48 Z2450 48),Z3579⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3827,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1119 82),(R u98 Z1943 98),Z2793⟩,⟨⟨(R u65 Z437 65),Z3964,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1293 18),Z2102,(R Z3017 u114 114)⟩,⟨⟨Z648,Z4122,Z648,Z648⟩,(R Z1444 u76 76),Z2276,Z3335⟩,⟨Z917,Z1779,Z2604,Z3641⟩⟩,⟨⟨⟨Z277,Z3860,Z277,Z277⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R Z2005 u111 111) u119 119),Z2897⟩,⟨⟨Z504,Z4029,Z504,Z504⟩,(R u82 Z1334 82),(R u34 Z2135 34),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z718,Z4161,Z718,Z718⟩,Z1545,(R u48 Z2330 48),Z3445⟩,⟨(R Z964 u81 81),(R u34 Z1812 34),Z2655,Z3692⟩⟩,⟨⟨⟨Z310,Z3884,Z310,Z310⟩,Z1211,(R u48 Z2029 48),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z530,(R (R Z4050 u29 29) u93 93),Z530,Z530⟩,Z1375,(R Z2191 u59 59),(R Z3201 u61 61)⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z1630,Z2375,Z3517⟩,⟨(R u82 Z1010 82),Z1854,(R Z2699 u114 114),Z3745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,Z1868,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z320,Z3900,Z320,Z320⟩,Z1216,Z2041,Z2948⟩,⟨⟨Z554,(R (R Z4060 u29 29) u93 93),Z554,Z554⟩,(R (R Z1392 u95 95) u123 123),Z2200,(R u125 Z3212 125)⟩,⟨(R u48 (R u12 Z784 12) 48),Z1646,(R u63 (R u48 Z2385 48) 63),Z3543⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3803,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1088 18),(R u34 Z1911 34),Z2757⟩,⟨⟨Z405,(R (R Z3945 u29 29) u93 93),Z405,Z405⟩,Z1251,Z2076,(R Z2991 u50 50)⟩,⟨⟨Z619,Z4108,Z619,Z619⟩,Z1412,(R u48 (R u12 Z2236 12) 48),(R u63 (R u48 Z3274 48) 63)⟩,⟨(R (R Z825 u76 76) u112 112),Z1753,(R u48 Z2460 48),Z3615⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3833,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1135,Z1955,(R Z2802 u114 114)⟩,⟨⟨(R u65 Z447 65),Z3971,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1305 18),(R Z2114 u97 97),(R Z3093 u59 59)⟩,⟨⟨(R Z669 u93 93),Z4130,(R Z669 u93 93),(R Z669 u93 93)⟩,Z1514,(R Z2299 u61 61),Z3384⟩,⟨Z937,Z1791,Z2624,Z3654⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3868,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1191,Z2011,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u12 Z513 12),(R (R Z4034 u29 29) u93 93),(R u12 Z513 12),(R u12 Z513 12)⟩,Z1346,(R u98 Z2152 98),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z723,Z4166,Z723,Z723⟩,(R u63 Z1562 63),Z2339,Z3463⟩,⟨(R u18 Z972 18),(R u98 Z1827 98),(R Z2671 u50 50),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3774,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1053,Z1880,(R u125 Z2731 125)⟩,⟨⟨Z353,Z3906,Z353,Z353⟩,Z1223,Z2053,Z2958⟩,⟨⟨Z558,(R (R Z4064 u29 29) u93 93),Z558,Z558⟩,(R u12 Z1397 12),(R (R Z2219 u111 111) u123 123),(R u63 Z3236 63)⟩,⟨(R u12 Z788 12),(R (R Z1655 u95 95) u128 128),(R u63 Z2394 63),Z3560⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3809,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1103 82),(R u34 Z1922 34),Z2768⟩,⟨⟨(R u1 Z417 1),Z3951,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1265,(R Z2086 u33 33),Z3001⟩,⟨⟨Z627,Z4112,Z627,Z627⟩,Z1424,(R u12 Z2243 12),Z3321⟩,⟨(R u18 Z891 18),Z1765,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3619⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3841,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1154 u55 55),Z1965,Z2871⟩,⟨⟨Z455,Z3978,Z455,Z455⟩,(R u82 Z1319 82),(R u34 Z2119 34),Z3112⟩,⟨⟨Z678,Z4154,Z678,Z678⟩,Z1520,Z2311,Z3412⟩,⟨Z950,(R Z1796 u97 97),(R (R Z2642 u119 119) u123 123),Z3680⟩⟩,⟨⟨⟨Z303,Z3876,Z303,Z303⟩,Z1198,Z2017,Z2912⟩,⟨⟨(R u12 Z520 12),Z4040,(R u12 Z520 12),(R u12 Z520 12)⟩,(R Z1363 u59 59),(R u98 Z2160 98),Z3194⟩,⟨Z748,(R u63 Z1573 63),(R u48 Z2344 48),Z3488⟩,⟨(R u18 Z985 18),(R u98 Z1837 98),Z2680,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3789,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1071 u81 81) u93 93),Z1892,(R u125 Z2743 125)⟩,⟨⟨Z379,Z3913,Z379,Z379⟩,Z1227,(R Z2061 u112 112),Z2968⟩,⟨⟨(R Z562 u76 76),Z4073,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1401,(R u48 Z2224 48),(R u63 Z3266 63)⟩,⟨(R u48 Z793 48),(R u34 Z1719 34),(R u63 Z2401 63),Z3575⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3817,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1113 82),(R u98 Z1937 98),Z2781⟩,⟨⟨(R u1 Z424 1),Z3958,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1287 u81 81) u93 93),Z2093,(R Z3013 u114 114)⟩,⟨⟨(R Z643 u29 29),Z4119,(R Z643 u29 29),(R Z643 u29 29)⟩,Z1433,(R (R Z2272 u76 76) u112 112),Z3327⟩,⟨(R u82 Z907 82),(R Z1770 u33 33),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3635⟩⟩,⟨⟨⟨Z261,Z3854,Z261,Z261⟩,(R (R Z1177 u95 95) u119 119),(R Z1983 u55 55),(R Z2881 u55 55)⟩,⟨⟨(R u12 Z472 12),(R (R Z4018 u29 29) u93 93),(R u12 Z472 12),(R u12 Z472 12)⟩,(R u82 Z1328 82),(R u34 Z2131 34),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z700,Z4158,Z700,Z700⟩,Z1540,(R u125 Z2322 125),Z3434⟩,⟨Z961,(R u34 Z1802 34),Z2652,Z3686⟩⟩,⟨⟨⟨Z307,Z3881,Z307,Z307⟩,Z1202,(R u48 Z2025 48),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z525,Z4047,Z525,Z525⟩,(R Z1367 u59 59),Z2170,(R Z3198 u61 61)⟩,⟨(R (R Z773 u95 95) u111 111),Z1617,Z2364,Z3495⟩,⟨(R u82 Z1000 82),(R u98 Z1841 98),Z2691,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3794,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1077 18),(R Z1903 u97 97),(R Z2749 u119 119)⟩,⟨⟨(R Z400 u71 71),Z3917,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1234,Z2065,Z2977⟩,⟨⟨(R u12 Z588 12),Z4077,(R u12 Z588 12),(R u12 Z588 12)⟩,(R u12 Z1406 12),(R u48 (R u12 Z2230 12) 48),(R u63 (R u48 Z3270 48) 63)⟩,⟨Z805,(R u98 Z1739 98),(R u48 Z2456 48),Z3602⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3829,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1120 82),(R u98 Z1944 98),Z2794⟩,⟨⟨(R u65 Z440 65),(R (R Z3965 u29 29) u93 93),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1297 18),Z2103,Z3071⟩,⟨⟨Z651,Z4123,Z651,Z651⟩,(R Z1446 u76 76),Z2283,Z3337⟩,⟨Z924,Z1780,(R (R Z2615 u55 55) u59 59),Z3642⟩⟩,⟨⟨⟨Z281,Z3861,Z281,Z281⟩,Z1182,(R (R Z2006 u71 71) u111 111),Z2898⟩,⟨⟨(R (R Z506 u66 66) u76 76),Z4030,(R (R Z506 u66 66) u76 76),(R (R Z506 u66 66) u76 76)⟩,Z1337,(R u34 Z2137 34),(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z719,Z4162,Z719,Z719⟩,Z1546,(R u48 Z2331 48),Z3449⟩,⟨(R Z966 u81 81),(R u34 Z1813 34),Z2656,Z3697⟩⟩,⟨⟨⟨Z314,Z3885,Z314,Z314⟩,Z1212,Z2030,(R u125 Z2943 125)⟩,⟨⟨Z531,(R (R Z4053 u29 29) u93 93),Z531,Z531⟩,Z1381,(R Z2193 u59 59),(R u125 Z3208 125)⟩,⟨Z777,Z1631,(R Z2376 u112 112),Z3524⟩,⟨(R u82 Z1011 82),Z1855,Z2700,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3762,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1044 u17 17) u29 29),Z1872,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z321,Z3901,Z321,Z321⟩,Z1217,Z2043,(R u125 Z2955 125)⟩,⟨⟨Z555,(R (R Z4061 u29 29) u93 93),Z555,Z555⟩,(R (R Z1393 u95 95) u123 123),Z2205,Z3221⟩,⟨Z785,Z1649,(R u63 (R u48 Z2388 48) 63),Z3546⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3805,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u18 Z1089 18),(R u34 Z1916 34),Z2761⟩,⟨⟨Z406,Z3946,Z406,Z406⟩,(R (R Z1256 u17 17) u29 29),Z2077,Z2992⟩,⟨⟨Z620,Z4109,Z620,Z620⟩,(R u12 Z1413 12),(R u48 Z2240 48),Z3317⟩,⟨(R (R Z826 u76 76) u112 112),Z1754,(R u48 Z2461 48),Z3616⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3835,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1151 u55 55),Z1958,(R Z2804 u114 114)⟩,⟨⟨(R u65 Z449 65),Z3975,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1306 18),(R Z2115 u97 97),(R Z3094 u59 59)⟩,⟨⟨(R Z670 u93 93),Z4131,(R Z670 u93 93),(R Z670 u93 93)⟩,Z1515,(R Z2300 u61 61),Z3385⟩,⟨(R Z941 u17 17),Z1792,Z2630,Z3661⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3873,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1192,(R u48 Z2013 48),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u12 Z517 12),Z4035,(R u12 Z517 12),(R u12 Z517 12)⟩,Z1347,(R u98 Z2154 98),(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z724,Z4167,Z724,Z724⟩,(R u63 Z1563 63),(R u48 Z2341 48),Z3464⟩,⟨(R u18 Z981 18),(R u98 Z1828 98),(R Z2673 u50 50),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3784,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1059,Z1881,(R u125 Z2734 125)⟩,⟨⟨Z362,Z3907,Z362,Z362⟩,Z1224,Z2056,(R Z2962 u123 123)⟩,⟨⟨(R Z559 u76 76),Z4067,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1398,(R (R Z2221 u111 111) u123 123),(R u63 Z3246 63)⟩,⟨(R u12 Z789 12),(R (R Z1656 u95 95) u128 128),(R u63 Z2396 63),Z3561⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z3810,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,(R u82 Z1107 82),(R u34 Z1924 34),(R Z2776 u50 50)⟩,⟨⟨(R u1 Z420 1),Z3955,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1277,(R Z2088 u33 33),Z3003⟩,⟨⟨Z631,Z4113,Z631,Z631⟩,Z1425,Z2252,Z3323⟩,⟨(R u18 Z894 18),Z1766,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3620⟩⟩,⟨⟨⟨(R Z244 u71 71),Z3847,(R Z244 u71 71),(R Z244 u71 71)⟩,(R Z1155 u55 55),Z1971,Z2872⟩,⟨⟨Z459,Z3979,Z459,Z459⟩,(R u82 Z1322 82),(R u34 Z2122 34),Z3113⟩,⟨⟨Z688,Z4155,Z688,Z688⟩,(R Z1525 u29 29),(R u125 Z2319 125),Z3415⟩,⟨Z951,Z1799,(R (R Z2645 u119 119) u123 123),Z3682⟩⟩,⟨⟨⟨Z304,Z3878,Z304,Z304⟩,Z1199,(R u48 Z2019 48),Z2920⟩,⟨⟨(R u12 Z521 12),Z4044,(R u12 Z521 12),(R u12 Z521 12)⟩,(R Z1364 u59 59),(R u98 Z2161 98),Z3195⟩,⟨Z749,(R Z1574 u29 29),(R u48 Z2345 48),Z3489⟩,⟨(R u82 Z997 82),(R u98 Z1838 98),Z2681,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3791,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1074 u81 81) u93 93),Z1893,(R u125 Z2744 125)⟩,⟨⟨Z394,Z3914,Z394,Z394⟩,Z1228,(R Z2062 u112 112),Z2969⟩,⟨⟨(R Z563 u76 76),Z4074,(R Z563 u76 76),(R Z563 u76 76)⟩,(R u12 Z1402 12),(R u12 Z2227 12),(R u63 (R u48 Z3267 48) 63)⟩,⟨(R u48 (R u12 Z795 12) 48),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z2402 63),Z3577⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3823,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1114 82),(R u98 Z1938 98),Z2782⟩,⟨⟨(R u1 Z426 1),Z3959,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1288,Z2094,(R Z3015 u114 114)⟩,⟨⟨Z645,Z4120,Z645,Z645⟩,Z1438,(R (R Z2274 u76 76) u112 112),Z3328⟩,⟨(R u82 Z910 82),Z1777,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3637⟩⟩,⟨⟨⟨Z275,Z3858,Z275,Z275⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R Z1984 u55 55),(R Z2883 u55 55)⟩,⟨⟨(R Z484 u2 2),Z4019,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u82 Z1329 82),(R u34 Z2132 34),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z705,Z4159,Z705,Z705⟩,Z1541,(R Z2324 u111 111),Z3437⟩,⟨Z962,(R u34 Z1810 34),Z2653,Z3688⟩⟩,⟨⟨⟨Z308,Z3882,Z308,Z308⟩,Z1203,(R u48 Z2026 48),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z528,Z4048,Z528,Z528⟩,Z1369,Z2179,(R Z3199 u61 61)⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),Z1620,Z2365,Z3496⟩,⟨(R u82 Z1007 82),Z1850,(R Z2696 u114 114),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3799,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1081 18),Z1905,Z2753⟩,⟨⟨(R Z402 u71 71),Z3940,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1235,Z2067,Z2978⟩,⟨⟨(R u12 Z590 12),Z4078,(R u12 Z590 12),(R u12 Z590 12)⟩,Z1407,(R u12 Z2232 12),(R u63 Z3271 63)⟩,⟨Z806,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u48 Z2457 48),Z3611⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3830,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1121 82),(R u98 Z1948 98),Z2795⟩,⟨⟨(R u65 Z441 65),Z3966,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1299 18),Z2106,Z3087⟩,⟨⟨Z653,Z4127,Z653,Z653⟩,Z1500,Z2285,Z3339⟩,⟨Z926,Z1781,(R (R Z2616 u55 55) u59 59),Z3644⟩⟩,⟨⟨⟨Z289,Z3862,Z289,Z289⟩,Z1184,(R (R (R Z2008 u71 71) u111 111) u119 119),Z2901⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z4031,(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,Z1341,(R u98 Z2145 98),(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨Z720,Z4163,Z720,Z720⟩,(R Z1548 u93 93),(R u48 Z2332 48),Z3456⟩,⟨(R Z967 u81 81),(R u34 Z1815 34),Z2664,Z3703⟩⟩,⟨⟨⟨Z315,Z3886,Z315,Z315⟩,Z1213,(R u48 Z2031 48),(R u125 Z2944 125)⟩,⟨⟨Z532,(R (R Z4054 u29 29) u93 93),Z532,Z532⟩,(R (R Z1389 u95 95) u123 123),(R Z2195 u59 59),(R u125 Z3209 125)⟩,⟨(R u12 Z778 12),Z1632,(R Z2377 u112 112),Z3539⟩,⟨(R u82 Z1012 82),Z1860,Z2706,Z3758⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
