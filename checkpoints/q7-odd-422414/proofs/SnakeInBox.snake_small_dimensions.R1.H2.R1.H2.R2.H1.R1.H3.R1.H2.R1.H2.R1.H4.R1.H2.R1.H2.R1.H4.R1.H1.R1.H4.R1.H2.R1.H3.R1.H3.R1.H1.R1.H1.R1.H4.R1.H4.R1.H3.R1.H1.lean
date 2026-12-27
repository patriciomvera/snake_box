import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 9664503824) (lf 90119) (lf 90119)) (lf 1400995) (lf 50033081278475) (lf 139104127393965)) (node (node (lf 1171471) (lf 14362632278) (lf 1171471) (lf 1171471)) (lf 15906218155) (lf 133605092925651) (lf 16712016057)) (node (node (lf 47830433718291) (lf 138552827412566) (lf 47830433718291) (lf 47830433718291)) (lf 1499191) (lf 12765570287955624935450) (lf 3408175)) (node (lf 102815008776331) (lf 139100905906333) (lf 127008828350631) (lf 3309923))) (node (node (node (lf 4764852231) (lf 119856968712216) (lf 4764852231) (lf 4764852231)) (lf 3691307015) (lf 1053955576194228362) (lf 132506990739632)) (node (node (lf 113809185431687) (lf 12214362166) (lf 113809185431687) (lf 113809185431687)) (lf 401453) (lf 7852499029) (lf 1056863)) (node (node (lf 118207768879251) (lf 133056342933606) (lf 118207768879251) (lf 118207768879251)) (lf 136901614182553) (lf 68725718491165) (lf 3440955)) (node (lf 6936696433977169445004) (lf 614467) (lf 136905372803303) (lf 3178861))) (node (node (node (lf 84122371432583) (lf 119857237147676) (lf 84122371432583) (lf 84122371432583)) (lf 11342766217) (lf 1695823) (lf 134156727763122)) (node (node (lf 720655664502898824) (lf 126456320278586) (lf 720655664502898824) (lf 720655664502898824)) (lf 63225610018867) (lf 1540278906820018198) (lf 3350935)) (node (lf 10268876937) (lf 12685107371) (lf 139103053717661) (lf 3293509)) (node (lf 88521357615247) (lf 56630687948871) (lf 1630362445917470762) (lf 3342709))) (node (node (node (lf 10403029131) (lf 10604027934) (lf 10403029131) (lf 10403029131)) (lf 129205167038635) (lf 62127843434573) (lf 139104664576181)) (node (node (lf 10403111059) (lf 117661569302606) (lf 10403111059) (lf 10403111059)) (lf 133603213598867) (lf 16711868569) (lf 3440927)) (node (lf 50029859659787) (lf 68723570860085) (lf 133606435250403) (lf 3359063)) (node (lf 88521357631641) (lf 963883583378350214) (lf 68726792478765) (lf 3383707)))) (node (node (node (node (lf 9518817198302440800262) (lf 133050571571216) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 10773348927599370633250) (lf 99740291233316286277107722) (lf 1974385)) (node (node (lf 43432789811215) (lf 15436374118) (lf 43432789811215) (lf 43432789811215)) (lf 12684992653) (lf 133604958691475) (lf 14020102025498824900700)) (node (node (lf 30238247673863) (lf 131956025983066) (lf 30238247673863) (lf 30238247673863)) (lf 170427993604118) (lf 121510733373595) (lf 3522863)) (node (lf 120409073868939) (lf 1532087) (lf 127558852591782) (lf 3424615))) (node (node (node (lf 9597689991) (lf 131951596797976) (lf 9597689991) (lf 9597689991)) (lf 100616656707719) (lf 6241755211) (lf 64329148424243)) (node (node (lf 711647915559436422) (lf 12214640694) (lf 711647915559436422) (lf 711647915559436422)) (lf 925745) (lf 16443416787) (lf 1056893)) (node (node (lf 100615985488019) (lf 133056611369066) (lf 100615985488019) (lf 100615985488019)) (lf 1116994424628641944) (lf 16980353243) (lf 3277117)) (node (lf 8117414155484147122316) (lf 630857) (lf 136904835915945) (lf 3285391))) (node (node (node (lf 900803498022609030) (lf 131951865233436) (lf 900803498022609030) (lf 900803498022609030)) (lf 15637815465) (lf 52232104534031) (lf 68727597867123)) (node (node (lf 792721505079361672) (lf 136351925076026) (lf 792721505079361672) (lf 792721505079361672)) (lf 63225878470707) (lf 14430134423) (lf 3514795)) (node (lf 1269787) (lf 103916399583387) (lf 6376087631) (lf 3244363)) (node (lf 10671546511) (lf 98531217821732469624815622) (lf 130307900137643) (lf 3424633))) (node (node (node (lf 11476787339) (lf 133051511095326) (lf 11476787339) (lf 11476787339)) (lf 1053936882281627786) (lf 12396716465226540220488) (lf 139104664330421)) (node (node (lf 14161240211) (lf 128656685744206) (lf 14161240211) (lf 14161240211)) (lf 8929061900174174208146) (lf 2040009) (lf 3178789)) (node (lf 85232590831888008332066826) (lf 4094074909) (lf 827491) (lf 3490135)) (node (lf 10805829785) (lf 5436416071) (lf 62129722466349) (lf 3506559)))) (node (node (node (node (lf 1204363) (lf 86871619387416) (lf 1204363) (lf 1204363)) (lf 1417385) (lf 129207314784459) (lf 13577380161132188991536)) (node (node (lf 5301723147) (lf 16107462768) (lf 5301723147) (lf 5301723147)) (lf 3288686607) (lf 133605361344659) (lf 139104664527069)) (node (node (lf 47830836371475) (lf 15435874405) (lf 47830836371475) (lf 47830836371475)) (lf 12282388647) (lf 120960977617050) (lf 3359031)) (node (lf 8043618171440365453450) (lf 4094042145) (lf 62129454243881) (lf 3178857))) (node (node (node (lf 11208351879) (lf 86871887822876) (lf 11208351879) (lf 11208351879)) (lf 819747502366670982) (lf 7315628109) (lf 1666395641519685682)) (node (node (lf 1187857) (lf 133053121708086) (lf 1187857) (lf 1187857)) (lf 7583703081) (lf 16443482325) (lf 3162371)) (node (node (lf 118209782210711) (lf 136355548954736) (lf 118209782210711) (lf 118209782210711)) (lf 33539064487963) (lf 139103053766861) (lf 3440961)) (node (lf 18144022421519) (lf 1679561) (lf 1117024664621465800) (lf 3482023))) (node (node (node (lf 1138699) (lf 10603487262) (lf 1138699) (lf 1138699)) (lf 8560118009301034123400) (lf 12322848423588720590862) (lf 64329148440629)) (node (node (lf 1812127763) (lf 14630469699) (lf 1812127763) (lf 1812127763)) (lf 92487031301390908245950482) (lf 1761493) (lf 3375385)) (node (lf 32437539397651) (lf 102816351084699) (lf 6375989279) (lf 3440975)) (node (lf 2214846493) (lf 127008023060679) (lf 1062978719843958954) (lf 3187075))) (node (node (node (lf 13624500363) (lf 12215148598) (lf 13624500363) (lf 13624500363)) (lf 7315234859) (lf 63227623530515) (lf 1135043461982617780)) (node (node (lf 29139004497941) (lf 138552290541646) (lf 29139004497941) (lf 29139004497941)) (lf 4094074901) (lf 1117010369560772760) (lf 3326245)) (node (lf 120407194837147) (lf 8389107741) (lf 1892455) (lf 3440987)) (node (lf 10805813393) (lf 15638012103) (lf 132507057873101) (lf 86871082516496)))) (node (node (node (node (lf 1105927) (lf 102264782405656) (lf 1105927) (lf 1105927)) (lf 1368103) (lf 120410416439435) (lf 16175169768)) (node (node (lf 5301854223) (lf 16644333688) (lf 5301854223) (lf 5301854223)) (lf 166029477363726) (lf 1089990970819895442) (lf 139104597278908)) (node (node (lf 47832447049751) (lf 16643981413) (lf 47832447049751) (lf 47832447049751)) (lf 828762948696850582) (lf 68725718605909) (lf 3506487)) (node (lf 85837127663781805736280084) (lf 175930450870304) (lf 66528037642313) (lf 3391851))) (node (node (node (lf 7305658333200028598407) (lf 102265050841116) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7046766631) (lf 15906611405) (lf 134706483585203)) (node (node (lf 82209907429036952849072140) (lf 113262180548666) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 97318323159184) (lf 52232641470487) (lf 3260675)) (node (node (lf 7896026202252887867526) (lf 138555109113976) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1414163272303001626) (lf 14832803997) (lf 3547567)) (node (lf 10551960966121102983182) (lf 1630279) (lf 1925227) (lf 3424627))) (node (node (node (lf 2885902347) (lf 10603749406) (lf 2885902347) (lf 2885902347)) (lf 3959775243) (lf 113813011087502) (lf 139104933028083)) (node (node (lf 5570256915) (lf 16107044931) (lf 5570256915) (lf 5570256915)) (lf 133603213615283) (lf 2040023) (lf 3244315)) (node (lf 50031738724379) (lf 4094124077) (lf 63229100089443) (lf 3211601)) (node (lf 18143888220177) (lf 118211393151111) (lf 1941613) (lf 3416479))) (node (node (node (lf 112710479126669) (lf 1335363) (lf 112710479126669) (lf 112710479126669)) (lf 90673421238059478307651596) (lf 102157552558725185994768402) (lf 206716776947828)) (node (node (lf 954862087519273109) (lf 128657222615126) (lf 954862087519273109) (lf 954862087519273109)) (lf 16443154611) (lf 52232909840411) (lf 3244331)) (node (lf 120407060603019) (lf 103916399599773) (lf 1612345848116297766) (lf 3318163)) (node (lf 352291) (lf 15638012041) (lf 130307900154029) (lf 9664225296))))) (node (node (node (node (node (lf 155655) (lf 126453501706256) (lf 155655) (lf 155655)) (lf 1466531) (lf 58829979607051) (lf 1080994218401956012)) (node (node (lf 17043571204107) (lf 14630469667) (lf 17043571204107) (lf 17043571204107)) (lf 12685025453) (lf 118211795902611) (lf 136905574121656)) (node (node (lf 17044108140551) (lf 14630559834) (lf 17044108140551) (lf 17044108140551)) (lf 30239992635415) (lf 12765570287405265141786) (lf 3440943)) (node (lf 120407194820747) (lf 851282596235411612) (lf 127558852821190) (lf 3342691))) (node (node (node (lf 2617434119) (lf 10201374744) (lf 2617434119) (lf 2617434119)) (lf 6912663591) (lf 1053962173263995018) (lf 1990771)) (node (node (lf 113810124972175) (lf 113261912113206) (lf 113810124972175) (lf 113810124972175)) (lf 401449) (lf 7852433429) (lf 25636634718)) (node (node (lf 87421443301511) (lf 136354877866086) (lf 87421443301511) (lf 87421443301511)) (lf 833265998702641304) (lf 12839492372788570325020) (lf 3473723)) (node (lf 8117288054694580748428) (lf 680003) (lf 132506789404873) (lf 3244397))) (node (node (node (lf 92918464454791) (lf 10469810204) (lf 92918464454791) (lf 92918464454791)) (lf 15637749927) (lf 44535523139655) (lf 1099011914909499570)) (node (node (lf 792713258540826760) (lf 128655343566906) (lf 792713258540826760) (lf 792713258540826760)) (lf 63225878454323) (lf 1540282755446259734) (lf 3416479)) (node (lf 10805780617) (lf 12685107355) (lf 139103053652125) (lf 3342661)) (node (lf 10805829787) (lf 47834057990151) (lf 1630362445917274154) (lf 3252619))) (node (node (node (lf 11476770955) (lf 126454441230366) (lf 11476770955) (lf 11476770955)) (lf 129204227498123) (lf 62127843434569) (lf 134706483601589)) (node (node (lf 12013723795) (lf 119860592590926) (lf 12013723795) (lf 12013723795)) (lf 6863008549520194945170) (lf 2040021) (lf 3473695)) (node (lf 50031738740763) (lf 33539064438813) (lf 128658297348258) (lf 3408215)) (node (lf 88521357631633) (lf 1035941177416278150) (lf 59930564993069) (lf 3408255)))) (node (node (node (node (lf 1138823) (lf 136349106503696) (lf 1138823) (lf 1138823)) (lf 1384611) (lf 120410416455883) (lf 62129722695761)) (node (node (lf 5301739535) (lf 15704342563) (lf 5301739535) (lf 5301739535)) (lf 15906349229) (lf 133605361377491) (lf 14020102025498824900668)) (node (node (lf 47830433718279) (lf 133055537627226) (lf 47830433718279) (lf 47830433718279)) (lf 1396146124410372118) (lf 120410684874907) (lf 3162419)) (node (lf 6862900449933387776138) (lf 1532063) (lf 127008761233574) (lf 3457383))) (node (node (node (lf 11208302727) (lf 133051108442136) (lf 11208302727) (lf 11208302727)) (lf 127005875314855) (lf 7315497035) (lf 63228563054643)) (node (node (lf 927820697673220230) (lf 126456051843126) (lf 927820697673220230) (lf 927820697673220230)) (lf 7583703057) (lf 14295916693) (lf 8658034801)) (node (node (lf 118208171532435) (lf 136355146301546) (lf 118208171532435) (lf 118208171532435)) (lf 1116994424494424216) (lf 14832853149) (lf 3350935)) (node (lf 1302559) (lf 827469) (lf 136905372803273) (lf 3375473))) (node (node (node (lf 900812294115631238) (lf 133051376877596) (lf 900812294115631238) (lf 900812294115631238)) (lf 12416524425) (lf 52232104501263) (lf 66528306159701)) (node (node (lf 1204243) (lf 138550948364346) (lf 1204243) (lf 1204243)) (lf 63225610002451) (lf 14430036119) (lf 3547567)) (node (lf 17044376608779) (lf 12550824107) (lf 6376087583) (lf 3260747)) (node (lf 720663361889681550) (lf 118211393167559) (lf 129207851638955) (lf 3449251))) (node (node (node (lf 13624270987) (lf 136350046027806) (lf 13624270987) (lf 13624270987)) (lf 1417261) (lf 1728595) (lf 1135043461982863540)) (node (node (lf 14161436819) (lf 131955220676686) (lf 14161436819) (lf 14161436819)) (lf 1482805) (lf 1646745) (lf 3195173)) (node (lf 85232590957988797898440714) (lf 8389107765) (lf 860261) (lf 3539287)) (node (lf 10805829777) (lf 7047028807) (lf 110016382146554406048989228) (lf 3539327)))) (node (node (node (node (lf 1335435) (lf 10200834072) (lf 1335435) (lf 1335435)) (lf 1482921) (lf 120410282221707) (lf 13577380161132188794928)) (node (node (lf 2080497671) (lf 16241279011) (lf 2080497671) (lf 2080497671)) (lf 3288653839) (lf 1089990970954121427) (lf 139104664395965)) (node (node (lf 47832446984211) (lf 15704342629) (lf 47832446984211) (lf 47832446984211)) (lf 12282388631) (lf 120960977551514) (lf 3408183)) (node (lf 8043618172539877081226) (lf 8657543217) (lf 66527500755017) (lf 3211625))) (node (node (node (lf 13355835527) (lf 10469269532) (lf 13355835527) (lf 13355835527)) (lf 1035927981128999074) (lf 14832738507) (lf 1666395090623021106)) (node (node (lf 44532435656719) (lf 136351656640566) (lf 44532435656719) (lf 44532435656719)) (lf 7583703057) (lf 16443416725) (lf 3187075)) (node (node (lf 118209782145159) (lf 138554572243056) (lf 118209782145159) (lf 118209782145159)) (lf 33539064422427) (lf 121510733389981) (lf 3473729)) (node (lf 17044242358287) (lf 1745097) (lf 1080992019110232232) (lf 3539313))) (node (node (node (lf 1812062219) (lf 10940039198) (lf 1812062219) (lf 1812062219)) (lf 1400875) (lf 12322848423038629232654) (lf 68727597867093)) (node (node (lf 3422740499) (lf 827459) (lf 3422740499) (lf 3422740499)) (lf 92487031319405306755432466) (lf 16711868629) (lf 3424537)) (node (lf 50029725442067) (lf 846779546229620890) (lf 1810593) (lf 3457359)) (node (lf 18144022437905) (lf 118210990497927) (lf 129758144315562) (lf 3219847))) (node (node (node (lf 15944059559947) (lf 12482723875) (lf 15944059559947) (lf 15944059559947)) (lf 4094042157) (lf 63228026216531) (lf 2039929)) (node (node (lf 46731190542357) (lf 119861129461846) (lf 46731190542357) (lf 46731190542357)) (lf 7852236853) (lf 1794139) (lf 3211559)) (node (lf 102814874558611) (lf 95509714816837451367415836) (lf 57731273482279) (lf 3473755)) (node (lf 10805780625) (lf 13490512009) (lf 132507057873069) (lf 9663963152)))) (node (node (node (node (lf 1006706695) (lf 10201096216) (lf 1006706695) (lf 1006706695)) (lf 3691323431) (lf 129206509461643) (lf 132506990739632)) (node (node (lf 87420906365067) (lf 16912449571) (lf 87420906365067) (lf 87420906365067)) (lf 166029477330958) (lf 1744981) (lf 139104060407996)) (node (node (lf 47832446984199) (lf 16912449637) (lf 47832446984199) (lf 47832446984199)) (lf 136901614297269) (lf 68725718605901) (lf 3522871)) (node (lf 85837127663781805736280076) (lf 1441222253529661472) (lf 66528037642281) (lf 3441003))) (node (node (node (lf 13745036271623) (lf 10469531676) (lf 13745036271623) (lf 13745036271623)) (lf 3288670217) (lf 14832738445) (lf 133605898215603)) (node (node (lf 97316511015049) (lf 117660227125306) (lf 97316511015049) (lf 97316511015049)) (lf 131953275011240) (lf 47834326425623) (lf 3285391)) (node (lf 1253401) (lf 1414163272302936090) (lf 16980353229) (lf 3178821)) (node (lf 10551960966121102950414) (lf 47834058006599) (lf 59930564976683) (lf 3473779))) (node (node (node (lf 5033385995) (lf 113260301500446) (lf 5033385995) (lf 5033385995)) (lf 7181131819) (lf 13893189774) (lf 136905641320661)) (node (node (lf 5570453523) (lf 16241279043) (lf 5570453523) (lf 5570453523)) (lf 102816619585683) (lf 1761433) (lf 3391773)) (node (lf 32437673615379) (lf 4094124061) (lf 106993846205060452603936802) (lf 3277139)) (node (lf 2214830105) (lf 127007486173319) (lf 68727060930667) (lf 3441021))) (node (node (node (lf 774704907479523466) (lf 13825064995) (lf 774704907479523466) (lf 774704907479523466)) (lf 11879686315) (lf 102158438002440724053245970) (lf 206716776947816)) (node (node (lf 1237015) (lf 131955757547606) (lf 1237015) (lf 1237015)) (lf 12685090997) (lf 50033349713947) (lf 3309867)) (node (lf 120409073885339) (lf 139100906021037) (lf 1612345848116068390) (lf 3514795)) (node (lf 417827) (lf 1663051) (lf 139104396091597) (lf 113259361976336))))) (node (node (node (node (node (lf 548875) (lf 128652524994576) (lf 548875) (lf 548875)) (lf 1859747) (lf 99739700883462732043010058) (lf 1135037413930401964)) (node (node (lf 1140973579) (lf 14631067738) (lf 1140973579) (lf 1140973579)) (lf 11879686285) (lf 133605361361107) (lf 2072701)) (node (node (lf 30238650343447) (lf 126458467762266) (lf 30238650343447) (lf 30238650343447)) (lf 170427993702438) (lf 121510733439179) (lf 3457327)) (node (lf 120409073901723) (lf 1135011022429913260) (lf 127558852821158) (lf 3359079))) (node (node (node (lf 4764917767) (lf 126454038577176) (lf 4764917767) (lf 4764917767)) (lf 6912532487) (lf 1679437) (lf 64329148555347)) (node (node (lf 113810124955787) (lf 117659958689846) (lf 113810124955787) (lf 113810124955787)) (lf 7583703081) (lf 1745107) (lf 8658067577)) (node (node (lf 100615582834823) (lf 138553901154406) (lf 100615582834823) (lf 100615582834823)) (lf 1116994424628740264) (lf 14832853205) (lf 3506491)) (node (lf 8117414157133615939732) (lf 811075) (lf 132506789404841) (lf 3309933))) (node (node (node (lf 92919001391241) (lf 126454307012636) (lf 92919001391241) (lf 92919001391241)) (lf 12416589993) (lf 52232104534087) (lf 133605831098546)) (node (node (lf 792721505079378060) (lf 131953878499386) (lf 792721505079378060) (lf 792721505079378060)) (lf 63225475784723) (lf 12617996332616565440534) (lf 3449251)) (node (lf 12416393353) (lf 103916399648939) (lf 9298154428528259072156) (lf 3211591)) (node (lf 10805829783) (lf 56630687883271) (lf 1630361895557480490) (lf 3375481))) (node (node (node (lf 13624254603) (lf 128653464518686) (lf 13624254603) (lf 13624254603)) (lf 129205167022219) (lf 62127843434513) (lf 139104933028053)) (node (node (lf 14161207443) (lf 13825253454) (lf 14161207443) (lf 14161207443)) (lf 8929061901273753084066) (lf 1745049) (lf 3490079)) (node (lf 50031738707987) (lf 68723570860077) (lf 133056343859362) (lf 3424599)) (node (lf 10805829789) (lf 1035945575462789254) (lf 68727060930637) (lf 3441023)))) (node (node (node (node (lf 1204359) (lf 138548129792016) (lf 1204359) (lf 1204359)) (lf 1417379) (lf 129206509478091) (lf 62129722695729)) (node (node (lf 2080497675) (lf 15704809578) (lf 2080497675) (lf 2080497675)) (lf 15906218125) (lf 120410953375891) (lf 14020102025498824769596)) (node (node (lf 47832447000599) (lf 136354072559706) (lf 47832447000599) (lf 47832447000599)) (lf 12416639155) (lf 120960977617098) (lf 3277107)) (node (lf 8043618172539944263826) (lf 1499295) (lf 1908841) (lf 3506535))) (node (node (node (lf 13355786375) (lf 136349643374616) (lf 13355786375) (lf 13355786375)) (lf 127004935774343) (lf 6241787981) (lf 1666395641519816786)) (node (node (lf 927828394321764490) (lf 128655075131446) (lf 927828394321764490) (lf 927828394321764490)) (lf 7583703085) (lf 1810645) (lf 1056889)) (node (node (lf 118209782145171) (lf 138554169589866) (lf 118209782145171) (lf 118209782145171)) (lf 1531963) (lf 139103053766869) (lf 3375425)) (node (lf 18144022454295) (lf 827477) (lf 136905372803241) (lf 3441009))) (node (node (node (lf 900812294652502150) (lf 136349911810076) (lf 900812294652502150) (lf 900812294652502150)) (lf 15637881001) (lf 12322848423588720623686) (lf 66528306159669)) (node (node (lf 1812111379) (lf 13825065027) (lf 1812111379) (lf 1812111379)) (lf 63225878437907) (lf 118211661586583) (lf 3383707)) (node (lf 32437673631771) (lf 12550824091) (lf 6376054863) (lf 3342667)) (node (lf 1318945) (lf 127007486189767) (lf 129758144512202) (lf 3473785))) (node (node (node (lf 11476885643) (lf 138549069316126) (lf 11476885643) (lf 11476885643)) (lf 3288703019) (lf 50033618231379) (lf 1117027414004367540)) (node (node (lf 7748434236364146507923) (lf 133054732320846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4094074931) (lf 2039961) (lf 3260709)) (node (lf 87421711769747) (lf 4094009373) (lf 893029) (lf 3359067)) (node (lf 88521223381137) (lf 7047094345) (lf 110016824881924623227781164) (lf 83572547584016)))) (node (node (node (node (lf 1335443) (lf 10939990040) (lf 1335443) (lf 1335443)) (lf 1482925) (lf 129206375243915) (lf 13577380161131920359472)) (node (node (lf 43432789794823) (lf 16241680498) (lf 43432789794823) (lf 43432789794823)) (lf 2886000655) (lf 981902380739747986) (lf 139104597410012)) (node (node (lf 30238650327047) (lf 16107044965) (lf 30238650327047) (lf 30238650327047)) (lf 100617327796375) (lf 120410617757850) (lf 3424567)) (node (lf 1286173) (lf 175925887369248) (lf 66527500754985) (lf 3342697))) (node (node (node (lf 11208417415) (lf 10940022812) (lf 11208417415) (lf 11208417415)) (lf 1384489) (lf 15906480331) (lf 134706483716307)) (node (node (lf 44533509398543) (lf 138550679928886) (lf 44533509398543) (lf 44533509398543)) (lf 132503030833297) (lf 1761367) (lf 3195139)) (node (node (lf 6715326495144419672198) (lf 136355683172466) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 32439015923739) (lf 139103053766813) (lf 3506497)) (node (lf 52228882915343) (lf 1745101) (lf 1117020816129196200) (lf 3359091))) (node (node (node (lf 2885804043) (lf 100066161770526) (lf 2885804043) (lf 2885804043)) (lf 3959791659) (lf 113813078204559) (lf 68727597867061)) (node (node (lf 5570224147) (lf 15435874371) (lf 5570224147) (lf 5570224147)) (lf 100617462112403) (lf 14430150809) (lf 3490073)) (node (lf 32437539397643) (lf 1548349) (lf 1802400) (lf 3490127)) (node (lf 2214846489) (lf 127007083520135) (lf 1062978719843958954) (lf 3375485))) (node (node (node (lf 24740957921293) (lf 12483584058) (lf 24740957921293) (lf 24740957921293)) (lf 7315267629) (lf 50033618214931) (lf 1693423836756607080)) (node (node (lf 86321931657363) (lf 14362124374) (lf 86321931657363) (lf 86321931657363)) (lf 12416622771) (lf 52233044189259) (lf 3309863)) (node (lf 120407060603027) (lf 103916399665309) (lf 57731273252903) (lf 3490139)) (node (lf 725166411895472272) (lf 1908937) (lf 139104127639757) (lf 100065222246416)))) (node (node (node (node (lf 1543626759) (lf 113259898847256) (lf 1543626759) (lf 1543626759)) (lf 6912548903) (lf 129207314768011) (lf 16175169712)) (node (node (lf 113809185431691) (lf 16912769148) (lf 113809185431691) (lf 113809185431691)) (lf 166029074677774) (lf 6241820755) (lf 1139544861982818492)) (node (node (lf 87421443301523) (lf 128658296356966) (lf 87421443301523) (lf 87421443301523)) (lf 136901614297257) (lf 68725718605853) (lf 3359035)) (node (lf 88521223397517) (lf 175930450772000) (lf 108807456308923179341512744) (lf 3457387))) (node (node (node (lf 22541666230281) (lf 113260167282716) (lf 22541666230281) (lf 22541666230281)) (lf 7046832169) (lf 15906480269) (lf 134156727894226)) (node (node (lf 97317584773263) (lf 119859250413626) (lf 97317584773263) (lf 97317584773263)) (lf 1466419) (lf 1540282755446358086) (lf 3293443)) (node (lf 1261025489527685140) (lf 1414162721943142426) (lf 14832738461) (lf 3195205)) (node (lf 10551960965571011592206) (lf 56630151028807) (lf 58830516477995) (lf 3506547))) (node (node (node (lf 5033517067) (lf 117658348077086) (lf 5033517067) (lf 5033517067)) (lf 7181000715) (lf 13893157006) (lf 136905641320629)) (node (node (lf 12013707411) (lf 16643981379) (lf 12013707411) (lf 12013707411)) (lf 133603213631667) (lf 16711868617) (lf 3359007)) (node (lf 50029859659795) (lf 8389107771) (lf 106994141352965631956762658) (lf 3293523)) (node (lf 2214830097) (lf 127008023044231) (lf 62129722712109) (lf 3539325))) (node (node (node (lf 918828891648401546) (lf 13825761358) (lf 918828891648401546) (lf 918828891648401546)) (lf 12684992683) (lf 102158438020455122562727954) (lf 16712114409)) (node (node (lf 17044108140563) (lf 133055269191766) (lf 17044108140563) (lf 17044108140563)) (lf 16443187381) (lf 12765570287955625001034) (lf 3391789)) (node (lf 102815008776339) (lf 139100906021021) (lf 1612345298024710182) (lf 3162467)) (node (lf 811043) (lf 50033081294923) (lf 139104396091565) (lf 117657408552976))))) (node (node (node (node (node (lf 548883) (lf 131951059927056) (lf 548883) (lf 548883)) (lf 434217) (lf 99740291179273090748661770) (lf 1135039063399170220)) (node (node (lf 2080514063) (lf 15435874339) (lf 2080514063) (lf 2080514063)) (lf 15906250925) (lf 120410819158163) (lf 68727329366077)) (node (node (lf 47830836387863) (lf 128657491050586) (lf 47830836387863) (lf 47830836387863)) (lf 170427993702422) (lf 121510733439131) (lf 3506479)) (node (lf 120409073868947) (lf 1135011022027194524) (lf 1044962122311188646) (lf 3408231))) (node (node (node (lf 4765048839) (lf 128653061865496) (lf 4765048839) (lf 4765048839)) (lf 88859811120682653817520134) (lf 5436448843) (lf 64329148555315)) (node (node (lf 113810124955783) (lf 119858981978166) (lf 113810124955783) (lf 113810124955783)) (lf 401425) (lf 14832804051) (lf 8658067569)) (node (node (lf 118209782161559) (lf 131957099724906) (lf 118209782161559) (lf 118209782161559)) (lf 1116994424628740248) (lf 14832853197) (lf 3522875)) (node (lf 8117414157133615939724) (lf 598083) (lf 136904835915977) (lf 3342701))) (node (node (node (lf 110511187435657) (lf 128653330300956) (lf 110511187435657) (lf 110511187435657)) (lf 11879653513) (lf 43435743043599) (lf 2007157)) (node (node (lf 792721505079378056) (lf 133053390143546) (lf 792721505079378056) (lf 792721505079378056)) (lf 32439284424723) (lf 14430134471) (lf 3482023)) (node (lf 6789122479188201341064) (lf 103916399648923) (lf 6376087639) (lf 3342663)) (node (lf 10805829775) (lf 98530627489893313900199942) (lf 130307900334283) (lf 3408249))) (node (node (node (lf 10403045515) (lf 131951999451166) (lf 10403045515) (lf 10403045515)) (lf 837764100167843978) (lf 62127843418129) (lf 139104933028021)) (node (node (lf 12013756563) (lf 126457662455886) (lf 12013756563) (lf 12013756563)) (lf 8929043885775664726162) (lf 16711852185) (lf 3522847)) (node (lf 50031738707979) (lf 68723570860061) (lf 133056612294818) (lf 3473751)) (node (lf 88521357598865) (lf 1646665) (lf 68727060930605) (lf 3473791)))) (node (node (node (node (lf 1335431) (lf 85772107743256) (lf 1335431) (lf 1335431)) (lf 1482915) (lf 113813212455051) (lf 13577380161132188991568)) (node (node (lf 43432789794827) (lf 16107044899) (lf 43432789794827) (lf 43432789794827)) (lf 3288686631) (lf 133605092909203) (lf 14020102025498287898684)) (node (node (lf 30238650327059) (lf 138553095848026) (lf 30238650327059) (lf 30238650327059)) (lf 12416639127) (lf 990912328639266970) (lf 3309875)) (node (lf 8043618172539944263818) (lf 12483739806) (lf 66528037642343) (lf 3539303))) (node (node (node (lf 10134610055) (lf 138548666662936) (lf 10134610055) (lf 10134610055)) (lf 127005875298439) (lf 7315529805) (lf 1666395641519816754)) (node (node (lf 927828394321764486) (lf 131953610063926) (lf 927828394321764486) (lf 927828394321764486)) (lf 3288670225) (lf 2007253) (lf 1056881)) (node (node (lf 118208171532423) (lf 133057014022256) (lf 118208171532423) (lf 118208171532423)) (lf 33539064487979) (lf 121510733455517) (lf 3408193)) (node (lf 18144022454287) (lf 11953940565911115726914) (lf 132506789159081) (lf 3457393))) (node (node (node (lf 900812294652559497) (lf 138548935098396) (lf 900812294652559497) (lf 900812294652559497)) (lf 15637749897) (lf 12322848423588720623630) (lf 68727329415221)) (node (node (lf 3422724115) (lf 14362001475) (lf 3422724115) (lf 3422724115)) (lf 92484965266054652776169490) (lf 118211594469526) (lf 3457297)) (node (lf 50029859676187) (lf 12550758555) (lf 6376054815) (lf 3359055)) (node (lf 18144022470681) (lf 113812943986823) (lf 129758144512170) (lf 3539321))) (node (node (node (lf 13624369291) (lf 12214255651) (lf 13624369291) (lf 13624369291)) (lf 4094009387) (lf 63227757764691) (lf 1135041812513849524)) (node (node (lf 15944596496403) (lf 136353267253326) (lf 15944596496403) (lf 15944596496403)) (lf 7852171315) (lf 16711753881) (lf 3309861)) (node (lf 87421711769739) (lf 8389107757) (lf 958565) (lf 3391835)) (node (lf 10805813401) (lf 1646791) (lf 139104396091627) (lf 85771570872336)))) (node (node (node (node (lf 89070240874630) (lf 100065759117336) (lf 89070240874630) (lf 89070240874630)) (lf 98967590600866) (lf 129207314800843) (lf 132507057856689)) (node (node (lf 5301723143) (lf 16643981347) (lf 5301723143) (lf 5301723143)) (lf 166029477363750) (lf 1089988771796639890) (lf 139104597409980)) (node (node (lf 47830836371463) (lf 16241279077) (lf 47830836371463) (lf 47830836371463)) (lf 12282290327) (lf 1810525) (lf 3473719)) (node (lf 51129237020685) (lf 175930450870320) (lf 57731273269289) (lf 3359083))) (node (node (node (lf 13356032135) (lf 100066027552796) (lf 13356032135) (lf 13356032135)) (lf 3288670247) (lf 13758980237) (lf 134706483716275)) (node (node (lf 44533509529617) (lf 12482797626) (lf 44533509529617) (lf 44533509529617)) (lf 132503030800529) (lf 52232641470535) (lf 3227907)) (node (node (lf 7895918115861830975622) (lf 138554706460786) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1414163272303001642) (lf 16980353237) (lf 3522881)) (node (lf 10551960966121102983190) (lf 14228750536) (lf 1117024664621220008) (lf 3391859))) (node (node (node (lf 5033287691) (lf 102265185058846) (lf 5033287691) (lf 5033287691)) (lf 7181017131) (lf 13893189830) (lf 112434676557187076642734132)) (node (node (lf 3422773267) (lf 15704342595) (lf 3422773267) (lf 3422773267)) (lf 133602945179827) (lf 1761481) (lf 3522841)) (node (lf 50029725442059) (lf 4094124085) (lf 1859683) (lf 3539279)) (node (lf 2214846481) (lf 127008023109831) (lf 129207784521898) (lf 3391869))) (node (node (node (lf 95118293082253) (lf 548899) (lf 95118293082253) (lf 95118293082253)) (lf 7315234829) (lf 63227757748243) (lf 1693423836756607080)) (node (node (lf 954862087250813074) (lf 126458199326806) (lf 954862087250813074) (lf 954862087250813074)) (lf 12685058227) (lf 52232909905947) (lf 3162411)) (node (lf 102814874558603) (lf 139100906021045) (lf 1612345848116297798) (lf 3178845)) (node (lf 319523) (lf 1646729) (lf 139104127639725) (lf 102264245534736)))) (node (node (node (node (lf 2617368583) (lf 117657945423896) (lf 2617368583) (lf 2617368583)) (lf 56628540153895) (lf 981897982156300426) (lf 16175136944)) (node (node (lf 87420906365063) (lf 102266795671606) (lf 87420906365063) (lf 87420906365063)) (lf 1450033) (lf 7852433491) (lf 1139544861982818492)) (node (node (lf 100615582834835) (lf 131956831289446) (lf 100615582834835) (lf 100615582834835)) (lf 136901614297241) (lf 68725718556701) (lf 3391803)) (node (lf 103914654638235) (lf 581699) (lf 108807751488355205353373736) (lf 3539307))) (node (node (node (lf 40133852274697) (lf 117658213859356) (lf 40133852274697) (lf 40133852274697)) (lf 11879653543) (lf 1062970472097464460) (lf 134156727894194)) (node (node (lf 97317584773261) (lf 12483076154) (lf 97317584773261) (lf 97317584773261)) (lf 32439284441139) (lf 1540282755446358038) (lf 3326211)) (node (lf 1261025489527685128) (lf 12685107379) (lf 16980353181) (lf 3227973)) (node (lf 88521357615255) (lf 56630687899719) (lf 1630362445917470794) (lf 3539315))) (node (node (node (lf 9597722763) (lf 119857371365406) (lf 9597722763) (lf 9597722763)) (lf 90068884532266470469812234) (lf 113813011087502) (lf 139104664576213)) (node (node (lf 14161191059) (lf 16912449603) (lf 14161191059) (lf 14161191059)) (lf 133602945163411) (lf 14430052505) (lf 3408159)) (node (lf 32437673615371) (lf 33539064504349) (lf 106994141370980030466244642) (lf 3342675)) (node (lf 2214797329) (lf 1035945575865450695) (lf 68726792478797) (lf 3359103))) (node (node (node (lf 918828892453707914) (lf 14362001443) (lf 918828892453707914) (lf 918828892453707914)) (lf 11611234445) (lf 120410953392339) (lf 16712114361)) (node (node (lf 30238247673875) (lf 136353804124246) (lf 30238247673875) (lf 30238247673875)) (lf 16443220149) (lf 12765570287955625000986) (lf 3359023)) (node (lf 120407194820755) (lf 139100905971869) (lf 128108608643271) (lf 3260771)) (node (lf 1368227) (lf 58829979639883) (lf 132507057627309) (lf 119856431841296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24ee1cf83a50aed 0xa6249ec3b90aed 0x1f843c2493f810e 0x1b763f086dc8f0b) (w 0x1f2c38149418e5a 0x25163f0872c9287 0x6da4a3c9410735 0x1b2c39b494982c6)) (q (w 0xe7436487348e6f 0x1f2c3e447358dca 0x19dc4a6c7311297 0x1f2c3d6494f873a) (w 0xacc1ce49518f92 0x25562b0858292a7 0x1bfa26fc4df076d 0x163c33a49578fc2))) (q (q (w 0x256e3f486a292b3 0x257e372895d8d92 0x1f7c35149618376 0x25963e289638d9a) (w 0x19e24b3c7e10f89 0x1f124b4c6c50f92 0x25642bb896b8f0a 0x1f8438e496d8b1e)) (q (w 0x1d043bc86ee8e3b 0x19e24b7c3af0412 0x1b1c3c5497192ca 0x25624bac57d12e7) (w 0x1f1433b497792ca 0x1bfe4a286fe92f3 0x14324b3c9670e21 0x90c2db497b882e)))) (q (q (q (w 0x25fe3f087aa92fb 0x1b9a4c0c40f076d 0x88c14b46e78d96 0x26164ab87aa9307) (w 0x1faa4c3c2a90739 0x1b8a4c4c6a30d96 0x21224c5c7050f62 0xee422e498d86b6)) (q (w 0x26460b181b8931f 0x215c4c9c25b0531 0x80c1708016932b 0x1c2e3e8870a932f) (w 0x266610482d10dd2 0x19c24cdc35d072d 0x1bfc4cd42fd85fa 0x18424cec2a9052e))) (q (q (w 0x1842152c2a50b36 0x163c4cfc67b12a2 0x268e35289a18bb6 0x1a5a4d2c2f505c5) (w 0x1cb24d3c27d0502 0x17bc30c49a98e3a 0x26b632c86409357 0x6ea4d7c5ef0b99)) (q (w 0x5a4d8c39b1282 0x1ec43a949b39102 0x26de354886c936b 0x1c1c3aac77b0ea9) (w 0x26ee36287149373 0x26f63eb87d90e5d 0x151c42f49bf8736 0x270e3f0876c9383))))) (q (q (q (q (w 0x1c7a4e2c6c90e49 0x272636f89c78fb2 0x5a4e2c9c50ee9 0x270c3ea4885910a) (w 0x273644e80169397 0x115a43ac875002d 0x1f9435149cf87ae 0xedc29d85548fcb)) (q (w 0x1c6a4e8c4eb09ca 0x14dc1db49899312 0x102c28949d38a76 0x135426f49d58a62) (w 0x15242a688f289bf 0x2766363870493af 0x1f524edc7330536 0x440c649dd92ae))) (q (q (w 0x153c480418d831e 0x153c470418f90da 0x153442e49df90b6 0x1c424efc9df0aa2) (w 0x253433c49e18fc2 0x27964f0872c93c7 0xaf419c49e78612 0xc24364871893d3)) (q (w 0x14a42aa49eb8dca 0x1d963e5876493db 0x27c626189ef8dc2 0x1f143b0c7e10ec1) (w 0x21c6438801693e7 0x1a8c38287b10fcd 0x1c224fac29b0e0b 0x27de14d87098d96)))) (q (q (q (w 0x14c41db49f98ed6 0x27f63ec87d693f7 0x22d2364c6c90dc9 0x1aec38646e593a2) (w 0x85a35dc6ed05a6 0x1cec1d748819102 0x227644e821693ff 0x1b0610486c10de1)) (q (w 0x227a378c4190a25 0x271c3894a018716 0x281632c863e9407 0xe6a503c5610b9d) (w 0x1f843a74a0993b6 0x1dbe3ec876e9417 0x1a944364a0d8ec6 0x2846356886a941f))) (q (q (w 0x284e49285a11265 0x23da50ac6ad11fd 0x187250bc8fb0b42 0x16942c44a198bf6) (w 0x28764b987669437 0xa6c38ac9430e29 0x168c4e949438612 0x115c03580a8943f)) (q (w 0x10cc1db4a2188ba 0x6ea511c55508ae 0x1f2c3a84a2593e2 0x27064e0885c8ea3) (w 0x27042a7854b11e5 0x289e20c850c9383 0x213a514c4731209 0x1f7a515c35d06b6)))))) (q (q (q (q (q (w 0x1f7e351839b128a 0xd6c422494586e2 0xd6c4634a2d9182 0x152c4864a2f9096) (w 0x163c2bd4a3190d6 0x21ac2a888ee9467 0x21ac2a788fe946b 0x1cd639a81ba946f)) (q (w 0x219243ec87d002d 0x28ee4348a398ab2 0x187a51ec5ff0c31 0x1fa251fc23f0486) (w 0xfd430f47e98ef6 0x290e36387ae9483 0x291603785d30acd 0x291e13e828b0ba5))) (q (q (w 0x1f14524c7e10f2d 0x29361ed845c9497 0x293e1b3825b0675 0xc9e1948213064d) (w 0xe72194c2a70739 0x294635082a713b6 0x1ee24c2c9850c21 0x1c8639087b98f96)) (q (w 0x1e5e308897f0f2d 0xc923f0c7e10f69 0x1082192c211042a 0x294e28885150866) (w 0xe6252ac2450571 0x241252bc68d137a 0x294252cc8a70446 0x1f643894a5b8446)))) (q (q (q (w 0x1f1433d4a5d8f6e 0x1a3436287da94bf 0x27f43e347c98f92 0xe62530c6770d12) (w 0x26a419c4a638e5a 0x1c541824a658732 0x1c5414e4a67853a 0xb2412d8a6694d3)) (q (w 0x29ae3e886b094cf 0x29b610480090dd2 0x19da537c25704ba 0x192c33c4a718b1a) (w 0x29d6324886a94e7 0x1f123dbc7d90f6d 0x29741834a778fc2 0x1f1433c4a5d8c5e))) (q (q (w 0x1a8453cc7b50d9a 0xc1c4b3867894f7 0x1a8453d86310972 0x259e12d829c8973) (w 0x21b2025c3f70095 0x1bfc1cd4a7594ea 0xa9c1ae8a7b8532 0x1ac40044a7d8d42)) (q (w 0x1c4418346b18d66 0x1ace3e282bd0d9a 0x18c2388c6470d15 0x1f643804a7f8c92) (w 0xcea541c71f1503 0x7fc11949a99352 0x2a1612d88c88467 0x2972543c1850a21))))) (q (q (q (q (w 0x88c14e4a5d8592 0x1b2e36587269513 0x15f2393c6490d19 0x8142b24a8b8446) (w 0x2a3638e87d48acb 0x175a547c6c70e2d 0x117a548c06d00de 0x1ac2eb4a93882e)) (q (w 0x192425c4a9580d2 0x163c52f4a978592 0x2a662c7867a94bf 0x1d3a54dc5ef0b9d) (w 0x1cca3a7c61512fe 0x191c34a46c78d8e 0x1a841ad8a6492ff 0x1b1e36387ae94cb))) (q (q (w 0xd5434c4a9d873a 0x17bc34a4a9f8c8e 0x2a8e1648a649543 0x27ea552c2c90c65) (w 0x2a9e28689fb8a5a 0xc1a554c4af0cd9 0x1442555c39913ca 0x280c19b4aad830e)) (q (w 0x1e763d8879c9407 0xbfc34a4aaf8e46 0x2a3c3c54ab18d36 0x2a3e16483388f17) (w 0x170c557caaf0675 0x1f643cc4ab384b6 0x171255bc713156b 0x176434d4ab98ab2)))) (q (q (q (w 0x2af60b883829577 0x186255fc6cb066d 0x2a043cc4ac18b46 0x2b0e11183049503) (w 0x1a6a562c5d90c31 0x191c33c4ac78962 0x2b2e32488f09593 0x254a566c4170a29)) (q (w 0x199434c49538d42 0xaa41538806959f 0x2b4e3508a9895a3 0x1eaa56ac5db0d1d) (w 0xf3422e4ad78ec2 0xf2c26883b695b3 0xfbc1f14adb899e 0x11142be4add899e))) (q (q (w 0x1b143cc87890b8a 0xa7438087030d86 0x1452361c55904b6 0x176c30946c58916) (w 0x2b7e3e587888f33 0x144a4c2c9850535 0x19c22d4ae18a4e 0x2b9629383b695c7)) (q (w 0x133a573c5270a19 0xeda574c035006e 0x10cc2884aeb895a 0x187412485b495db) (w 0x135c1db4aef8c32 0xa0c1c14af189a2 0x2bd61ec84ce95e7 0x144257bc1e50aa9))))))) (q (q (q (q (q (q (w 0xa5a57cc3b7095a 0x13a41db47158e2a 0x2bf61f783b695f7 0x18b257fc2110655) (w 0x1ed62ac86cd0f6a 0x2b92580c4a7076d 0x27dc3e74ae58a4a 0x2c160e3845a9607)) (q (w 0x1e2e2bd878b0611 0x170a583c2f50645 0x27743474b098f3a 0x1a8412d85db0532) (w 0x2c2e4ec829893bb 0x2b4a586c0a308b1 0x5a581c2231606 0x1f543474815902a))) (q (q (w 0x29ac39d46cd8d9a 0xec39dc3af0012 0x4fc07980ef007e 0x29b2079c1d9027a) (w 0x2432535c2bf058e 0x5a587c8ef0a92 0xaac581420b8416 0x229c2a488a29607)) (q (w 0x20742a488209623 0xec41da84f09627 0x238c2a388e0962b 0xd5434d4b1793ae) (w 0x2c6e25786949633 0x2c76474854d11f1 0x2c7e3fe854d0ff5 0x2c8647d854d11d5)))) (q (q (q (w 0x2c8e45d85471179 0x2c964798159107d 0x2c9e47b85471209 0x2ca640f85471041) (w 0x1a842ed851d0d1d 0x23ec2a389089657 0x2cbe1f783e0965b 0x2940e5806f08bd)) (q (w 0x2cce258863c9663 0x115a59ac4850a22 0x14a434c4b37882e 0x2cee1f784ce9673) (w 0x279618389e50739 0x145235dc6bb0411 0xd1c0c54aed95da 0x41c0db4b3d81ce))) (q (q (w 0xb743224b3f8a9e 0x2d0e32489709683 0x13f45a2c76f0fc5 0xf409f4b478d46) (w 0xff4200873a807b 0x2d2e2b0863c9693 0x1444286806f0841 0x1aa41b88398969b)) (q (w 0x1ab44f18398969f 0x2d4621c860493c7 0x1b3627e86cd0ed9 0x1323b6c5db0b7d) (w 0x187a5a9c02d07e6 0x11b439d4b558b42 0x1f9c3514b5788ea 0xeda5acc7b10fcf))))) (q (q (q (q (w 0x187a5adc4eb09ca 0x2d7e14f8b5d8b1a 0x2bea5b0c39d0cf6 0x53c2804afb89c6) (w 0xa1c5a84b6387fe 0x1dd25a8c61f0c32 0x5340db495d92ba 0x314014804c96cb)) (q (w 0xf5c26740298192 0x11740188a2096cf 0x2dae0378ae296d3 0x1d323f1c7e30d45) (w 0x2420386bf0e56 0x2db62fa85cc880f 0xb7431f4b6f881a 0x2dce15e864096e3))) (q (q (w 0x1d4a4c4c989060d 0x6da3a9c45316b2 0x27bc0dd4b7592be 0x27c40db4b77897e) (w 0x2de62d2858493e3 0x1fa43b44b7b8456 0x2df626187e98d46 0x1f8a5bfc95f1291)) (q (w 0x2e0e3eb8b818fb2 0x1d0c1d74b858d12 0x181c1168b788e87 0x26f43474b79842e) (w 0x1ebe5ac87ae937b 0x2df23b4c77b0ed1 0x9944cb4b598232 0xcf436587ea96fb)))) (q (q (q (w 0x1cdc5a74b878d46 0x1c6e39c871a9713 0x2a25c5c10d1311 0xcc22b4b8d83e6) (w 0xbc22f4b8f88b6 0xce25c8caf507b2 0x7342aa4b9386ce 0x2e5e38d830a972b)) (q (w 0x2e6622b8b8f07c9 0x2b5e3078ad70979 0x12f25cdc119036d 0x17c457d4b9d8fd2) (w 0x2e862c78576973f 0x2e8e2d4822b0b09 0x2e9632e82d70c7d 0xeba5d3c4a50929))) (q (q (w 0xdc1f0473f8e7e 0x2eae2c18ba98b0a 0x162a5d6c3db0b15 0x1c7a4bec58312fa) (w 0x2e0619d871f9702 0x1f5c3ec87630979 0x162c018845c8faf 0x196434a4baf87b6)) (q (w 0x2ece0b1833c9763 0xedc5dac40d1731 0x2b9e2088ae6976f 0x19c23a0c741075d) (w 0x2ee631e864505f2 0x15dc2be82390b3d 0x1dd63bd87748473 0xc1a5ddc1890a29)))))) (q (q (q (q (q (w 0x1c7c19c4bbd8232 0x1734038841e8e3f 0x25341cc4bbf8b9e 0x1d463a887889783) (w 0x197c3c4c5370d29 0x1a8c5a284fe9787 0x2f162568554968b 0x11325e3c9d30d29)) (q (w 0x9f41334bc98782 0x19f45d54bcb868a 0x168430c4bcd89b2 0x158e1028562979f) (w 0x8c2174c20305d1 0x8142b3423183fe 0xb9e10182e68acf 0x9a2133c20104cd))) (q (q (w 0x80c17242698402 0xb8e10182e285cb 0x2f2a4d2c2031349 0x1aac4ac4bcb8406) (w 0x16762b5859c97a3 0x10221e4c39f0791 0xe8420244098742 0x97e0fc825e880b)) (q (w 0x195a2cfc56b0b3d 0x7ec16946578ade 0xb460fd82d085a7 0x17b2167c1fb059d) (w 0x15b42f545ed8ada 0x11f61d1847c8bd7 0x11ea23cc3a308f1 0x7dc113447b8746)))) (q (q (q (w 0xf1e1cf83c6844f 0x156a2aec1fd0ab9 0x7f42af455b83fa 0x25262a589488abf) (w 0x25b2152c6ab0549 0x7ec4cc496d8d56 0x101e1d084069333 0x29124cec6af1339)) (q (w 0x7e45374a45840a 0x2d261d08b4894df 0x288a5abc3a316ad 0x1aa44a24bd38762) (w 0x2de60078b78928b 0x2235ec6bd0011 0x1ad400446bf8d7e 0x1ade35b80088d6b))) (q (q (w 0x822004c6b90011 0x1bac10446b98dd2 0x1bae37682088dd3 0x9e2104c6ef0411) (w 0x1cf41d742798dfa 0x1a8e3f586a2875f 0x9e236dc7d90db5 0x1f2c36942798fb2)) (q (w 0x1b3e3d886ce8da7 0x1b5a36ac77b0da9 0x1f443be46d78e72 0x1bbe3e886f68ddb) (w 0x1ba235ac7d30d69 0x1f4c1d746e98fa6 0x1ade3e186b6875f 0x1dfa37bc7c30e7d))))) (q (q (q (q (w 0x1ea43a546fd8f52 0x263d480088e73 0x1d72375c7a90dd5 0x1de435e473d8ef2) (w 0x1cfe3bc87408d7b 0x5a35fc72b0d7d 0x83c00b41ff83fe 0x8161028016841f)) (q (w 0x5a100c201002d 0x83400b42038406 0x1cae43c8016841b 0x5a3a0c853002d) (w 0x225400b474b9112 0x1de644880168ebb 0x5a3bdc835002d 0x223400b477d9132))) (q (q (w 0x3e0078216802f 0x85a009c013042d 0xe942ae4015802a 0x156e1d2855a842f) (w 0x85a2aec3a50abd 0x15a42ad42178ad2 0x15762b4855c8ab7 0x2e6a2afc6a91335)) (q (w 0x1b4522477f8a9e 0x1ec62a78b588f53 0x115a3e1ca1d0aed 0x136457747cb8772) (w 0x13140d984528fa3 0x1dbc3b289b50a06 0x1f4e3f187e50fce 0x12523ecc22f05c5)))) (q (q (q (w 0x1fae075820307ba 0x187a41ac3ff1791 0x181414382110b6a 0x2e4a43ccaef10a7) (w 0x258c4bc488982b2 0x4c0078202911b 0x2256219845a9123 0x18fa44cc35b0731)) (q (w 0x18724cdc49501d6 0x17ec5e34a1d8872 0x2d662fd8aee948b 0x2e4e2c9859512dd) (w 0x184a5cdc9630e59 0x1af438747af8f5e 0x2f5620985129793 0x27ce33c89f3097d))) (q (q (w 0xd6c5ebc14d0671 0x2f6e2058b9897b3 0x2f762aa81e909e1 0x1912599c4a71665) (w 0x140a5efc63f0952 0xacc3094be1941a 0x2f96035842297c7 0x18125f3c45d08ae)) (q (w 0x2fa630c861f050e 0x2fae34c828b0c05 0x70c2884bed8f12 0x2fc61b786c097df) (w 0x56434789cb0a01 0x1cea4e5c3670a3a 0x2d8a5f9c3c30776 0xdc43474bf58a3a)))))))) (q (q (q (q (q (q (q (w 0x2fe65cd839c97ef 0x1db25fdc0e50929 0x1afc3c14bfd8aae 0x1552600c21717ff) (w 0x301629e8c0383e2 0x19ea603c72d0735 0x1634604c39d129a 0x302e30e8619053e)) (q (w 0xaf4606c46b0c81 0x163410c8588981f 0xeec5ab4c118772 0x30564ae85009827) (w 0x1eba60bc5a116a1 0x10d434d47af8bb6 0x169414182b89833 0x17ec30c861d0d36))) (q (q (w 0x191c1aa89e29837 0x133a60fc69b183b 0xf742674c21891e 0x27ce08689f29847) (w 0x1b362ed83ff0d99 0x1172612cb9b0731 0x309e035800b07ca 0x30ae5cc8c298846)) (q (w 0x1a34444862909fd 0x30b64a083989113 0x14741b889bf0d19 0xdf434c4c2f8c92) (w 0x30ce14086069863 0x30de2e68c358bae 0x1e523e4c7c90cf1 0x2efa61cc59d0d7e)))) (q (q (q (w 0x1e4c2ce4c3b8bde 0x2ffc2ad459d8dd2 0x16fc3ce87668f27 0xffc1e08559097a) (w 0x105c2894bff88e6 0x2f44525876c987b 0x263a525c6490ab2 0x74c59f498f8102)) (q (w 0x179c2f2896e987f 0x179e1ae89e28bcb 0x19944b7cbeb0d29 0xfec0a4851297d7) (w 0x310e20b8c369883 0x2222622c35d0fbd 0x2caa444c51d02b2 0x13fa623c371137e))) (q (q (w 0x1a6a624c14f0a3a 0xbfc3364c4b85fe 0x313e3dc8770989b 0x2d1a628c033099d) (w 0x313434d4b4787fe 0x10cc2e64c4d8d2a 0x16fc13885ec98a7 0x15042a183b698ab)) (q (w 0x52404081ca8a87 0x31662ab863298af 0x2c6a62dc6c10f4d 0x31766268b1b895a) (w 0x160a62fc5db0d11 0x318e1e88c618b46 0x2ee2632c3f10c31 0x742294c678ac2))))) (q (q (q (q (w 0x1732634c3c30986 0x120431e4c6b8ac2 0x31be115858898db 0x18fa636c65f18d9) (w 0x17ec5a64c718cc2 0xee42c14c738bde 0x18b406d847898eb 0x1e042ad4c778c5e)) (q (w 0x17c420885cc98f3 0x31f60998c2298f7 0x31fe21884290b7d 0x1862640c6c10f29) (w 0xc5c2c44c838d22 0x32161e885a31676 0x144a62fc64918bd 0x1b42eb4c87883a))) (q (q (w 0x322e20e8c898a26 0x32362c583f10b09 0x2efa647c2ff0ce1 0x32462b08c6b0866) (w 0xe72649c3f51355 0x3a424b4c958e5a 0x10445738c978a26 0x2fa264cc3b50a4e)) (q (w 0x5244f44c9b87ea 0x157a64ec5110c82 0xfbc4aa4c9f8562 0x107c00884949943) (w 0x32962ec86209947 0x85a653c3c10979 0xac41cb4ca98dda 0x1a3432a86530bca)))) (q (q (q (w 0x168c5f44cab8d1e 0x10842894cad8762 0x2d3424b801101d2 0x25c454f83988843) (w 0x139e27383b6953f 0xcda657c29f1481 0x14bc1db4cb184a6 0x10e46194cb38a66)) (q (w 0x8c2619c5cd0bae 0x17ec34a4cb5806e 0x161465a8582996f 0x32e62f88618996b) (w 0x32ee23b81110989 0xeda65ec5f10b99 0x134c1db4cbf8b56 0x1b413344d389ba))) (q (q (w 0x13762e685d70bf2 0x2eaa660c5a70b05 0x139a661c58307de 0x325c28644e789de) (w 0x17dc523869a89df 0x325e2fa83b6948f 0x1442662c35d0731 0xd741cd4cc782ea)) (q (w 0x199c18d86829993 0x2db62088b6c9997 0x33362fb837b0d35 0x333e33383770d31) (w 0x33463f287b90c59 0x15ea669c46b15d9 0xe0434d4cd58b1a 0x336613d82b899af)))))) (q (q (q (q (q (w 0x1fa4653c473194d 0x336e24886448fd3 0x1a6266ec9fb1761 0xd341714cdf8516) (w 0x10e421a850c99c3 0x33962988bb099c7 0x339e2458ce309a5 0x3392674c9730aed)) (q (w 0x1a5a672c4d319ce 0x17ec5d84ce78bfa 0x12144fd8ceb876e 0x266e4cd863c99db) (w 0x2222677c3fb0f95 0x33bc27e488986ce 0x33c63b089c3097a 0x310c61983b509dd))) (q (q (w 0x25ec25284ee99e7 0x33de2f883b699eb 0x2e6267cc3d70b05 0x25ea67dc45707de) (w 0xd041334cfd894a 0x340620584ee99ff 0x99a681c40d076d 0x15642bb4d058502)) (q (w 0x12a44bd4d078772 0xac436044a98962 0x2fae5f583b69a13 0x33ca685c3b51a01) (w 0x32cc2894cf3882e 0x193c160862e9a1b 0xedc2fa8c4c9a1f 0x1a6034845a9a23)))) (q (q (q (w 0x345620d8d138bae 0x115a67ec4ad19f9 0x103465e4d17879a 0x34661d78744997b) (w 0x15e2684c2ad1a11 0x6ea68dc595043e 0x11cc6784d1d8232 0x347e1fd845a99e3)) (q (w 0x8c2690c489076d 0x10cc5754d238062 0x349e1fa897c9a4b 0x1442694c58d0b11) (w 0x20422d4d2b81ce 0x34be32d863c9a5b 0x61c28a4d318902 0x103422d4d338922))) (q (q (w 0x34de21a86189a6b 0x115a69cc5a1139e 0x103422b4d3b898e 0xedc2d58be89a7b) (w 0x2ed61d88bb49a7f 0xeda6a0c5631335 0x17bc6498d439636 0x273c5f2845c9a8b)) (q (w 0x4644a44be587ae 0xec41e58be69293 0x214e21a88529a8f 0x2bba69bcd3717d1) (w 0x10cc580485390a6 0x25964b2867a9a93 0x1a6432183470a21 0xb3a321c65f090a))))) (q (q (q (q (w 0x8bc5d64d4b8e1a 0x331e2488cc6975b 0x353611783db0b11 0x16226a7c4a50931) (w 0x349c2c14d51847e 0xed42fd8c4c9a4f 0x33061e68cc09aa7 0x8c26aac319071d)) (q (w 0xc743414d57847e 0x10d422b4d598b52 0x35761da86029ab7 0x286e1ed822f1435) (w 0x12fa1e7c3cf08b9 0x5b40e54d5f88e6 0x358e23984bc9ac3 0x2dda6b2c64913c5))) (q (q (w 0x297a5bbc10708e6 0x271419d4a5f92c6 0x34062938d00938b 0x2bec26c852709dd) (w 0x34464e98d109acf 0x2f9a6b4c3ef17cd 0x35ae1d883ef1926 0x15546b6c4e913a5)) (q (w 0x174c031807a9adf 0x154c2fa843f148e 0x198434c406395f6 0x35ce38d83089ae3) (w 0x35d61db84390c31 0x18646bbc67d0d29 0x12945a64d798bf6 0x35f614386969af7)))) (q (q (q (w 0x1792337c4af0cdd 0x1f26bfc6550ca6 0x56427f407d886e 0x360e2b0897c9b03) (w 0x22ba6c2c35b0fbd 0x15842eb4d878566 0x362e5cd855e9b13 0x11726c6c3670d1d)) (q (w 0x166c2f24d8f87b2 0xdac1cc4d918b32 0xa8415186b89b27 0xd744d48cc89b2b) (w 0x5740b086bc9b2f 0x14f429c83b69b33 0x367621785ec9b37 0x2b3a6cfc3570731))) (q (q (w 0xa8c1044acf8a82 0x4c4384da18542 0xc46ab4da3802a 0x368e0078da29aaf) (w 0x369625784a50c79 0xbdc34c4da78ac2 0x36ae02b84069b53 0x14326d6c41719e9)) (q (w 0x28926d7c51301d2 0x32e457d4a25820e 0x36ce1ae8d649b63 0x329a5fdc4a517f5) (w 0x12f25f0c47317c2 0x2d6a506c503141a 0x91c5a94db5980a 0x30226dbc0c1018a))))))) (q (q (q (q (q (q (w 0x15ea604c2a90b1e 0xa26dcc67b12d6 0xa6064824f07f2 0x36ee14182870d35) (w 0x30d663585611869 0x330c6dec3f5076d 0x18fa6dfc5611b4e 0x18726e0c2d90cba)) (q (w 0x5645274dc38506 0x53c2a581b89b8b 0x37261e683b69b8f 0x92c0274dcb93aa) (w 0xd9c4184145828a 0x293c5468ad48497 0x28422e4a8d86ce 0x27ec2884dcd87b2))) (q (q (w 0x374610c829a9b9f 0x214a6e9cadf0af1 0xa1403d4dd59936 0x3766164862e9baf) (w 0x376e1fa8b690b11 0x18b26eec28f0b81 0x1c2414c497f92fe 0x26a64d4839a9bbf)) (q (w 0x2aae1ad86a11555 0x80a6f0c9e70739 0xbe41714de381c6 0x1a2a6f2c6450c7a) (w 0x279c1cc4de78bc2 0x19124f3c6a106b6 0xbe43224de98916 0x29b26f5c48b0c7a)))) (q (q (q (w 0xb8c3224ded84de 0x27926f7c48b1bd6 0x2bb457c49e58d42 0x162c121823095f3) (w 0x2a0c19d4df18b06 0x279e0ed89e69507 0x37ce1ad81dd0735 0x254a6fac4a515e9)) (q (w 0x29c5264df783be 0x37ee59d8af89bf3 0x34162eb8d050b99 0x1622540ca810b85) (w 0xf5c2c54dfd87ea 0x38061dc857c9bff 0x175a701c3d71be1 0x8745364e05882e))) (q (q (w 0x15643164e07844a 0x1c8639086309c13 0xfec705c5d90ba5 0x383e37786b89c1b) (w 0x34661cf8d19078d 0x18c24b5c96b15a5 0x1c2414b46318f6e 0x384e16483049c23)) (q (w 0x117270ac3d708b9 0x1bfc14b4e17898e 0xe942b48a6c9c33 0x38761eb85889c37) (w 0xc1270fc35d10e9 0xcda710c72d13c2 0xd9c4244e23851e 0xc4019858a9c4b))))) (q (q (q (q (w 0x133c1e88af88067 0x38a624785669c4f 0x29f2715c4551a09 0x29041db4e2d84b6) (w 0x38c61538cc89c5f 0x38ce24b84a70a25 0x4e600580110271 0x38d65f483f108b9)) (q (w 0x285a71bc5a10b09 0x187430c829f1306 0xafc1b083369c73 0x1a840868de086c3) (w 0x1ffc59482a71c77 0x27040e681eb03d2 0x77c71d4e3d8a8e 0x47409188849c7f))) (q (q (w 0x390629e85548247 0x319c5da4e4396b6 0x242c27684e516b6 0xce407489070592) (w 0x5245918191149e 0xa6c04081cb0716 0xe6c39689570e3a 0x390c42081dd06e2)) (q (w 0x20844e8890f0246 0x2c5c4e086a11c7e 0x2d6a091ce3d0a8e 0x22560518555112a) (w 0x301422e853915f9 0x38ec0ed88410aaa 0x1ffc05188951652 0x151c58b89c10246)))) (q (q (q (w 0x93c5a941239c7a 0x225430f80c708ba 0xaa43ff8b2d0146 0x2704091829f054e) (w 0x48e71e8547162e 0xf3429ccd250aa9 0x38b2527c45b08ba 0x242c635890703ba)) (q (w 0x13b4591890d152e 0x28c3ff80810716 0x2c9c5278a2308aa 0x270458b81230446) (w 0x210421c89d3121e 0x155425683b70a7a 0x174c4834b538a8e 0xd9c53e89dd04a6))) (q (q (w 0xaac040838b1646 0x270458b80a30ffe 0x7645e78e3b965a 0x21045a98b2909e2) (w 0x1154487853d0872 0x1ffc51189d3076e 0x88c5938a4f0146 0x151c4e08b170246)) (q (w 0x293e2aa84ad0a2e 0x293c5a9c3cd1bf9 0x48c1118b270432 0x1ce42024a4f962e) (w 0x17143ad80850bbe 0x29bc23e8a7b0b82 0xee42ab89070982 0x242c2c485850ac2)))))) (q (q (q (q (q (w 0x359432a86530b1a 0x234448186790cf6 0x1cb452487610a8e 0x1a841ce87311296) (w 0xfc2f2447d854e 0x4f409f8b2d0946 0x191c17786830b42 0x128e46888831206)) (q (w 0x17941d7875908d1 0x65c01f80850172 0x147c09e813f01e6 0x220c48189d70a42) (w 0x2c8a01fc54711a2 0x270415f80b98716 0x128c01f868c832f 0x2cb201fc5470d42))) (q (q (w 0xebe2c685a10c22 0xfc34586470d06 0xdc423e890d032e 0x4344f2854713ae) (w 0x1cc4369872f13fa 0xe7439986cf1486 0xeba01fc2a70d42 0x103403141978d42)) (q (w 0x1a0c32c8afb0ace 0x2c5c0cb80638b0a 0x65e4e081eb03ca 0x11ac31486411215) (w 0x16342c483b90982 0x1a8433c867b0c8e 0x35da1d7c2bd0a8e 0x176403185a713a6)))) (q (q (q (w 0x151c1d7890d032e 0x27940f581e5162e 0x252c3968761021a 0xe743998a430e62) (w 0x270435081e91652 0xb1c05c4063839a 0x2794031890f007e 0x1ffc59482a7021a)) (q (w 0x7940f581e91082 0x86c5938a4f039a 0x48c10c82230442 0x229a01fc5471382) (w 0x270401f8063871a 0x1924487403f8a8e 0xf344e940b99216 0x65e5208cf68247))) (q (q (w 0x364434743af8c3a 0x155430f8517165a 0x19e42c686550ca6 0x220c48186a10cf6) (w 0x252c4e8890f11a2 0xe5c397873113fa 0x243c3ff835d054e 0xc944e8889514aa)) (q (w 0x2c5c350890d064e 0x2c8c1c6803f0a8e 0x38ea192c9c10716 0x116c67d8bcf03b6) (w 0x14f421984391082 0x2c5c2768afb1652 0x35bc48785550a2e 0x2aaa192c547064a))))) (q (q (q (q (w 0x103458244698592 0x161457d86230ace 0x1cb44ab829b0432 0xa9c0e686a1073a) (w 0x27042a381eb0ffe 0xfc3408b17064a 0x4341c488a688fb 0x97412d80f31646)) (q (w 0x11f44858561120e 0x234444189030b0a 0x7a459481e51082 0x109434087310da6) (w 0xa6c10c829915f6 0x1a841ce872d12ae 0x1ffc153803f039a 0x2704192854703d6))) (q (q (w 0x2c9c111806288fb 0x1cb44ab829b08fa 0x7ac3ff82a7073a 0xc944e081cd0d42) (w 0x434031447d8a8e 0x11f404280f300c7 0x210446888831206 0x1b4c0f48b2903ca)) (q (w 0x1ffc153839d0e62 0x27040e686a103d6 0x151c57d8425064a 0x2141c68326810b) (w 0x270401f832503d2 0x1ac42f486b8807f 0xec07880ef0c26 0x3cc09f813d08ce)))) (q (q (q (w 0x106c22d40858d42 0x1d42ee8278864b 0x266a13cc36d04ae 0x2432193c6590f12) (w 0x116c2078afb0cf6 0x2c5c4e080a50d42 0x11f6350867a86db 0x1cc44a5858d06d9)) (q (w 0x73401f86a1073a 0x151c0f587ff054e 0xfc41f2436d9382 0x116c2078afa8947) (w 0x2c5c4e0803f014a 0x3bc01d8c388983 0x4f409f80850752 0x15c4031803d01e6))) (q (q (w 0x151c46888831206 0x95c70d403d80a2 0xec56285c30b7e 0x4f409f80f101de) (w 0x2cb422d83fb00c6 0xc942c78595120e 0x144441803d164e 0x210458b803f014a)) (q (w 0x1cb4524836d03ca 0x11f43998a430da6 0x1a841ce87311296 0x7ac3ff82a7039a) (w 0x2ca42a384c1121a 0x260201ec9c103d2 0x155422d84ad07de 0x2704052803d08ba))))))))) (q (q (q (q (q (q (q (q (w 0xf9201ecb17007e 0x2534569406387de 0x29b2042c6a1073a 0x662039c07300ea) (w 0x186203ac15301de 0x134c4cd41538b56 0xcfc2eb86990a0a 0x196431e863f0696)) (q (w 0x26946de8682864b 0x18f4075832506db 0xb8a192c6590c7e 0x10cc17b85d5068a) (w 0xea62fa86950d2e 0x3ac1d48da50649 0xc9632c863f0c7a 0x844122861f0c0d))) (q (q (w 0xedc1fa86830646 0xd2c6e085cf09ce 0x18f4075832506da 0x175a191cda50c7e) (w 0xf821b6c5cf086a 0x2c68a8df1098e 0xb8c10a82668753 0x16cc1d480eb0696)) (q (w 0xb8c10983b10be2 0xf96075836d0696 0xf942e6841504cd 0xb8c4d282150d06) (w 0x3ac191836d0696 0x1fc2191c63f0c7a 0x1fea1a5c08b0132 0xf961a5885b010e)))) (q (q (q (w 0x114223ec4d913bd 0x119430a44c18782 0x1486382829c8a3f 0x12fa2d9c09912c1) (w 0x104457045d58232 0x216c0a6883c8bbf 0x53442445e99172 0x173a367c8c510ce)) (q (w 0x1abc49947058be6 0x266a3acc6a90e73 0x17342898607076a 0x1d86038806d1866) (w 0xd743c4cabf0d45 0x4c007875c9107 0x4c0078874912b 0x129c24c49d7802a))) (q (q (w 0x4c3a049e58a0e 0x2b52527c015001e 0xdc40ee851d137e 0x18fc5ef82fc937f) (w 0x2afe1ed80389557 0x162a570cc8d07c1 0x15842c24b238ac2 0x2cb63c28578964f)) (q (w 0x1252564c94b1591 0x2b1c3364c39894e 0x337e66f8694958f 0x19aa6dec5f70b9d) (w 0xfd42da466b958e 0x2b1e2f7861a8b6b 0x85a6fec10901e5 0x2b7271dc6c10f06))))) (q (q (q (q (w 0xfdc0a24e3d891e 0x120e24183b6828b 0x23b2722c43515e1 0x19244044acb9596) (w 0x196434b4e47901a 0x392e2ac88aa9c93 0xff620083fd16ad 0x3032726c4390c05)) (q (w 0xecc2a24c0d8c8e 0x39462aa8e4f8762 0x393634b8e4d0d31 0x293a710ce21072d) (w 0x163c3084e538502 0x161272bc2a91cab 0x293a72cc5af147e 0x277a72dc2b5056e))) (q (q (w 0x312c5504e5d899e 0x274c34d4aa18bde 0x397e2d0861a9897 0x1a5a730c06f0315) (w 0x2bea731c66706ee 0x17bc34b4e659af2 0x19f45228afa9ccf 0x17ec57d4a458b56)) (q (w 0x291652286191cd3 0x1442735c3ff0a01 0x1d442bb4e6d82f6 0x39be1bf86988ea3) (w 0x18fc07584d3174d 0x16da5d3c5c7086a 0x1a041268e7187ea 0x89c10382d0849b)))) (q (q (q (w 0x35c35e86f50e1e 0xa6419b833b003e 0x1cb44ab871d052e 0xcea103c25b072e) (w 0x255c38e829900a6 0xe5c103872d0d03 0x96c340420784b6 0x1bd612d85c08d03)) (q (w 0x3412650c3f51941 0x39ce11582e30022 0x191432e8b7d149e 0x1d0273ac5610c7a) (w 0x18e607586390ec2 0x2e721d4c3a90e81 0xea40088491007e 0x18fc32e8a4f0456))) (q (q (w 0xdb473a846b0c72 0x1a9c2fc885d0ac2 0x103463585f510da 0xfe4338da7076e) (w 0xea631e86390c7d 0xea433e803f0b09 0x32f42068c6b0bea 0xee42b08da7076e)) (q (w 0xfe1e683db07ae 0x31ac3a0840d1a41 0xf6c01f828104c6 0x12243a0403f879a) (w 0x175c1b6841b076e 0xf341ed8561007e 0x293c2d48584807f 0x103463585f91cea)))))) (q (q (q (q (q (w 0x196c32e83b706da 0xf6c2b0803f0c7a 0x1f5c344403f879a 0x27040d488310a3a) (w 0x217424880e910be 0x34543a043a988d6 0x19c417f83a88913 0x124406f899b0c8e)) (q (w 0x17d44368bb90912 0x1aac2ec8439087a 0x32f4206886718d6 0xea64358561076a) (w 0x122641883550351 0x293c2d28e730b09 0x175c61a828116fa 0x20c22fcc56118d6))) (q (q (w 0x272c146828b0352 0x18e643685d90c0e 0xfc1d48da7076d 0xee41eb83db079a) (w 0xea60388266807f 0x107c34d83b51771 0xfc41f08e271922 0xea4108827d196a)) (q (w 0x3ac16f80e701c6 0x172401f8561001a 0xa0c527476180e2 0x1f5e2d2869b0c3a) (w 0x16dc4e5c21104cd 0x2ee44cd86610fae 0x324420f83b50fd6 0xf541ee8bab0b92)))) (q (q (q (w 0xfc03887610e82 0x6a412547d78ac2 0x2e1c4e38149066e 0x293c13f827d0fc6) (w 0x197c43686a51396 0x121431e86630966 0x1f5c20883b71666 0x1d041ee83d513be)) (q (w 0xfc2b088570ec2 0xaf4038825310d6 0x104459a83b68497 0x1a6c5dc47618ac2) (w 0x324420f83b50fd6 0x265c1a883d50ec2 0xfc2b0824b068a 0x1252125c0710b92))) (q (q (w 0x1d021a2c3e1001a 0xd121a8c3dd091e 0x1d023b0c3b70822 0xec41ea8bbf0922) (w 0x19145ef83510ec2 0x15842e480710496 0x10743a0424b807e 0xa6a3ebcca30922)) (q (w 0xaa422987eb9372 0x2a5403280c30696 0x34ac3a049cb87f6 0x293c11f89cb083e) (w 0x17bc2fb869110ce 0x18f43228bb905f2 0x32344ef82190fae 0xecc1e883d507e6))))) (q (q (q (q (w 0x173c01f885b0772 0xfce2b0824b06da 0x39c0718e2707c1 0x1c142db4691801a) (w 0xf745bc8bab0422 0x198c32f86910e82 0xfc20e84850c7a 0xfcc1db8bdf0b9e)) (q (w 0x1a462b0824b06da 0x1a24345851d0911 0x12cc35289630faa 0x31b431e886d0c8e) (w 0x19403783e10902 0x217c20f85490016 0xfcc1db8b330d22 0x92c2e7836d0bb2))) (q (q (w 0x21ac01f885b0ac2 0x18f433185f88497 0xed45ef848118da 0x131c5dc43f38ac2) (w 0xfcc1db85f50913 0x31ac01f800b07c2 0x2ee22fcc5610496 0xf741a883f3192e)) (q (w 0xfce1258c6b0ac2 0xedc1a285f51771 0x17e41f98da70ac2 0x17e61258c6b007e) (w 0x18f4331865f16f1 0x2b5a348c3b5090a 0x11ac06187f108ca 0x16dc5dc86ab0492)))) (q (q (q (w 0x31ec21e85f510ce 0xcc0168691076e 0x277c5d583e10b1a 0xfc42d83b910ba) (w 0x31ac14085d910d6 0x17e42b0824b0bae 0x1b1403683f287c3 0x92c2eb85f907c2)) (q (w 0x394a125c3ef0ac2 0x2eac1b68c6b0b52 0xd441f783b70ec2 0x197432d803f0ac2) (w 0x2df413343e18496 0x293c2d48585006e 0x1d021f9c24b0ac2 0x161465a803705be))) (q (q (w 0xdb41f982110cfa 0x92c32e865b076e 0xf841f785610c8a 0x18fc16b832287c3) (w 0x34146d3876087e7 0xc8a2fcc5610c7a 0x1d041ea85f905ba 0x18f431f835101d6)) (q (w 0x92c01f856107c2 0x17dc4d38a0686a3 0x18fc16b8ba3149e 0xf562b08659064a) (w 0x175c20e8ba70c79 0x92c1a882630b9e 0x196c57e43e18ac2 0x293c131836d07c2))))))) (q (q (q (q (q (q (w 0x92c1a882d71746 0xdb457e43e18ac2 0x196c32e82e316fa 0xd44008800b0ac2) (w 0xf8419183e10496 0x1f5a1f0c24b0ac2 0x175c1b683b707a2 0x19141a8800b007e)) (q (w 0x17e62b083e117be 0xfc61a83b11799 0xf541a885f900e2 0x158412583e10c7e) (w 0x16a42c2823f032e 0x1c41318c6b149e 0x18fc5ef865d0bf2 0x1584125835107c2))) (q (q (w 0x17c42d183b6807f 0x16dc1d88c34832f 0x1974125c661032e 0x293c16b863f17be) (w 0x1c41318c6b1be2 0x15842c582430016 0x99a131c03f12aa 0xb6413343519b82)) (q (w 0x198c12543e18c7e 0x1724527835107c2 0x15842c582430502 0x92e131803f12aa) (w 0xa5a2fcc38904cd 0x34c169870b1b2a 0x1c2438d8309060a 0x218442886770f9e)))) (q (q (q (w 0x16343118267065a 0xbac129821912aa 0x21ac43686a50c8e 0xf8433085f910aa) (w 0x162c131821506a2 0x19da1a8c561007e 0x1f643a043e19296 0x19c2348c0eb0cc7)) (q (w 0x1a4431f8bdf0cfa 0x293c342826104c6 0x15842c5824306a2 0x37c2348c03f12aa) (w 0x162c331800d05be 0x13f428b869a8cc7 0x219c355895b0eea 0x9f41258c6b07f6))) (q (q (w 0x123c4e0886b08d6 0x18fc348886d0cb2 0x198c322849110be 0xd44527826104c6) (w 0x25542b0858b0486 0xf843814761807e 0x30c3f882ab052e 0x1aac1fc87410066)) (q (w 0x187443385b70ec2 0x1a44436865910d6 0x198c31f86450c8e 0x293c13d827f04c2) (w 0x94c131824b06a2 0x162c12182190b1a 0x92e01f89550ac2 0xfc1ea85ef1a4d))))) (q (q (q (q (w 0x98e2b0824b0b9e 0x1fc41f282ab1309 0x198c54a841b0186 0x162c10c89550b1a) (w 0x173c2ec85d7007e 0xc121a8c5610496 0x18441eac7b30e36 0xcc06187f10556)) (q (w 0xd4416e88551be2 0xfe4338863f057a 0x8642c685b70766 0xfc4aa858b0486) (w 0x21b443386a70bb2 0x181c1468287042a 0x92c2e7826306da 0x196c19143518ac2))) (q (q (w 0xfc4aa85a7076e 0x1a462b0824b06da 0x215c331806f0c71 0xf442f869105ba) (w 0x18f442e84850956 0x196c5998bdf1a62 0x8541a885a7076e 0x255443386070d4e)) (q (w 0xfec1b685cf007e 0x21b42b0824b0bae 0x369c0cb426384c6 0x173c01f895504c6) (w 0x64a01fc5610496 0x105c22d424b80de 0x15644ba87e684c7 0x12ae0ac8c1486a3)))) (q (q (q (w 0x2d6a31cc3ff1259 0xfc43446638762 0x1d861d88e348d23 0x1f5e1d8842308b5) (w 0x215a3ecc5ad0c3d 0x1a6a4bac389071a 0x14ac2aa49858bea 0x272e04c88a2934f)) (q (w 0x2b9254ac669076d 0x2c444528ad789ae 0x15525bcc4410a9a 0x12d401e4b7d83d6) (w 0x2e762648bfa807b 0x1f24f2c0e913c9 0x1aa4664407d80ca 0x1e663538798974f))) (q (q (w 0x1c9a448c0151121 0x1a9c56a47278d4a 0x17562a785d495ab 0x2d8a5d5c5471abd) (w 0x152441a4b638a92 0x2f362a58c48906b 0x26425fac54917e9 0x152465349918a96)) (q (w 0x30562a78cba97f7 0x3472624c6a51b25 0x7f470d4ca38a9e 0x32ee3558e56994f) (w 0x1fa25e9c3b517a5 0x1a9c54647e98a92 0x11a60ed8468951b 0x2d0a4bbc6ab12ed)))))) (q (q (q (q (q (w 0x15346344b438d4a 0x2f6e1d88bda98d3 0x311a617c6a5185d 0x1aa452b4c478d4e) (w 0x17962b685e494af 0x28325f0c54917c1 0x15ac6c84a0d8a8e 0x190e29686429993)) (q (w 0x2dda68ec56d1afd 0x7dc7034b778a96 0x2e4e2b58b929a43 0x26fa512c54f1449) (w 0x138c6b349bf8d5e 0x1f4e2a887d29a57 0x302a446c6a51119 0x1ab45b04c0b8d5a))) (q (q (w 0x2b400580ae96c3 0x2be2a38d62815b 0x365a62fc6ab18bd 0x1aa47184d318d52) (w 0x261e35789869abf 0x31125a3c549168d 0x1aa44414c458d52 0x26fe15989be9107)) (q (w 0x30225ffc54d17fd 0x151c6784c098d5e 0x2f7c338863e99e3 0x31460178c509ac7) (w 0x359e005800d0315 0x2ea26bfc37114ad 0x15e25d4c9550ac2 0xf042bd4d918ab2)))) (q (q (q (w 0x365e3c1855c9b27 0x381e47883c11249 0x16da70dc9fd15a9 0x24e2713c585191a) (w 0x1732718c9250b1e 0x3da1d4c5cf0752 0xdb430344b38966 0x163c49a4e358b9e)) (q (w 0x163c4954e539242 0xe0c34c4e57923a 0x4c00a877c9ce7 0x2b842c54e75801e) (w 0x23f4324890095c3 0x39e61ff85c49cef 0x1fa73dc3f90099 0x11cc3164e7d887a))) (q (q (w 0x17f43358ce69cff 0x3a0e29e8af09d03 0x3c00980150409 0x3a1e00a81fe9d0b) (w 0x3a264998649125d 0x3a2e426851d1219 0x2bea375c6eb0e51 0x192445947298816)) (q (w 0x3bc07880729d1b 0x18f2039c19b0332 0x5ec28940ef8916 0x6661b88ad481e3) (w 0x1a5a5ddc41d1775 0xfbc575466b8cd6 0x35743364e8f899e 0x4da336ce4d0cd6))))) (q (q (q (q (w 0x18726aec4d909da 0x1fc2748cafb0bfe 0x2e0c3934e938556 0x30343464b838d4a) (w 0x1dd43ea8c0d89fe 0x216a74ac95b12c6 0x105c5cc4e978782 0x3a6e01f88649d33)) (q (w 0x332433a4e9d90d2 0xb241834e9f8d4a 0xc6c18e8e849d43 0x1b403886c49d47) (w 0x94c541829880db 0x5644ee88270ba6 0xe2c155881906ce 0x20405188290fda))) (q (q (w 0x20444e7845b15de 0x10e429e880f0a96 0x2ca426b8af11a4a 0x3a9628b88211626) (w 0x205c3d9822313ed 0x176c1c682ab0c22 0x28c41487ed0b1e 0x209422e8b510102)) (q (w 0x153c40886a50d0a 0x153440e8b37104e 0x1a945fb47b3903e 0xdc41cb49f78bb6) (w 0x1f7439b82a90d4a 0x2ca24fbc51713ee 0x203c295853d17ca 0x2bc24fbc82713ee)))) (q (q (q (w 0x3aa64e78ea78866 0x20a44fb84e91059 0x20bc1e68b37195a 0x14942938529076e) (w 0x20b24fbcea91652 0x2bec1f783f50f66 0x149c29283b713ee 0x149c5788529105e)) (q (w 0x1ecc26c8b288f67 0x274a4fbc7b31d4a 0x27dc4178ea589ae 0x207a3d9c7b31652) (w 0x2c4c40e854d15ae 0x276c1cb47b38f66 0x11ac390833c93b7 0x1c86289850d0292))) (q (q (w 0x54009800f002d 0xa6437f839693ef 0x5400782008dff 0x239c11188a29653) (w 0x3aae0a688409d53 0x264a756c1b91322 0x32d2540c25b1502 0x19643414eaf8b42)) (q (w 0x3aae0b18eaa9d63 0x207a759c08b11d9 0x1e2a75ac119020a 0x58c418478b8446) (w 0x152c42d4eb782b2 0x41c45d4eb98a92 0x229275dc81910ae 0x3af675a8817020e)))))))) (q (q (q (q (q (q (q (w 0x3afe11181051049 0x3b0614c898b1321 0x4c00a800f0e95 0x225600a88949d87) (w 0x26e614c89b9089d 0x3b02762c3fb0b85 0x38443514ec1810e 0x22cc11189229c23)) (q (w 0x3b262458dfa9d8f 0x144436283f51a49 0x1a9c3f346c58916 0x3b3608c83089d97) (w 0xa6c14b80551bd9 0xaa454e8cba9bdb 0x3b3e70c8396953b 0x36f2768c2d918e1))) (q (q (w 0x94c14b4dbd84c2 0x3b56154839a9da7 0xc2a76bc1d50731 0x10f43034ed9858e) (w 0xa9c04387349db7 0x3b7e2af892c9dbb 0x1ce62af8739072d 0x26f62af86a91379)) (q (w 0x24c2770c6a91b15 0x1bd2771c6af0d5a 0x14f45ad4ee58bb6 0x30412382ba9dcf) (w 0x7544314ee9818a 0xb743204eeb904a 0x3bb625784f085bb 0x85457f4eef9482)))) (q (q (q (w 0x27164e2850095ff 0x3bc614682870189 0x3bce0b180870371 0x115a77ac6a90d1d) (w 0x96c7604afd95fa 0x17ae3d285ea9def 0xe5a3d2c36b17e1 0x3be633d8bf1929a)) (q (w 0x38d277dc05504bd 0x3bec14d4efd84a6 0x195471d4efb852e 0x3bfe3458e3b8c92) (w 0x30f2780cc451175 0x1a1c3084c3d82f6 0x32341db4f038cee 0xdec1bb88809e0b))) (q (q (w 0x23f473b8dd89e0f 0x3c26040845c9bb3 0x2932785c4911559 0x20468f4f0d8142) (w 0x3c463ce85c09e1f 0x2e3a789c4171b5d 0x31042e24f15882e 0x310638e8a490676)) (q (w 0x27478bc41908b5 0x3c6e0af86b09e33 0x19c278ec5a10d05 0x53441f4f1f895e) (w 0x2e641d98afc9e43 0x3c8e20685d295fb 0x10442e94f258be2 0x105c4e04f278be2))))) (q (q (q (q (w 0x36d441f4f2993be 0x359447e4f2b8ffa 0x75c0e88f2a9e5b 0x1252795c1d5103e) (w 0x1402797c64517be 0x3032798c68f0b76 0x3402606c9fd0ede 0x4543584d01876a)) (q (w 0xdfc1c088809e67 0x29c63238a709e6b 0x35c679a8d711101 0x195a79bc4eb13a5) (w 0x14a44e04657893e 0x3cee2d5861e9e73 0x1c7a79ec6590d31 0xd8c35c4f3f8592))) (q (q (w 0x3d061548c4486c7 0x3d0e47d8a170c3d 0x281c19185d90e21 0x3d161dc8cd48e23) (w 0x15e42be83eb0b3d 0x3d26154855e9e8f 0x32f46f88da51b91 0x145c3e44f4b8ac2)) (q (w 0x39dc79681cd0aaa 0x1f2648086a911fe 0x1ae43c0855d1a35 0x95400e86b10d7a) (w 0x1e1414b830904b2 0xafc163895713c2 0x38844ed872d0592 0x88c1ae86a90abe)))) (q (q (q (w 0x7ac5e283ae9e9b 0xaa415388fb0ffa 0x37e47a543af853e 0x31ec6df47c98f92) (w 0x96435f4f4b8ac2 0xcdc11080d10f06 0x384c7508a8f0ab6 0x233c47e8dd90592)) (q (w 0x3d2c58b4dd990fe 0x376447b8ee10f92 0x1cb44f0871d0fc2 0xe3c1d78f4d0abe) (w 0x16e446788f510fe 0x2294480835d11fe 0x84c6b147c99176 0xcdc10c82bd1c4e))) (q (q (w 0x163465a4f4f852e 0x38d42ec82110c22 0x23ec7a78253140e 0x290c6ec85610f92) (w 0x255c4f0871d0fc2 0x3d34396873311ee 0x233c2dc83af0abe 0x1aa4452887f11ea)) (q (w 0x22ec480835d071e 0x38642af47c991fe 0x386621c83b69bb3 0x15547a6c61d1482) (w 0x3d460f58f4f978a 0x376414f82a70ffa 0x2404111899d11f6 0x1bd24cec8f904b6)))))) (q (q (q (q (q (w 0x1ae43c085e1042e 0xb2416386b10d7a 0x2924340833706c2 0x1cb4110821b0e3a) (w 0x96c1ae855f1bb2 0x2f1470c85549ea7 0x1ff465681eb0c3a 0xa7c15482a711f6)) (q (w 0x23e44ce88f71ea6 0x21fc47a88cf0f92 0x22ec480838f114a 0x112e22583c68f93) (w 0x15742bc857d0b2e 0x1afc35c87810e8e 0xc2400e86b10d7a 0xafc16389e10f0a))) (q (q (w 0x1cb412c82550592 0x157c6ec8e2113b6 0x88c1ae86a91dc2 0x240443f88f5119e) (w 0x36c24cec3af0b72 0x16a44404e198b42 0xc8c2c2826b0cba 0x23f435e85610412)) (q (w 0x88410d82c9058e 0xd8419d80530432 0x233c37f8dd9066e 0x1aa4452887f11ea) (w 0x157c396871d06ba 0x1c462b087109dc3 0x8242ad864f0c5d 0x34435f86bd0f06)))) (q (q (q (w 0x384c75082210436 0x1c4447e8a8f0592 0x3b84129825904aa 0x278438e87e113fa) (w 0x233c2af872d0e5e 0x1aa4452887f11ea 0x267447b85b906ba 0xebe48088a5075e)) (q (w 0x10e421d80290c41 0x7ac2aa8afb09da 0xaa415388fb0ffa 0x88c7a94029853e) (w 0x23e412d80291bb2 0x233c1c787c9075e 0x2404452887f11ea 0x280c18243af9176))) (q (q (w 0x1f2610d83048e23 0x3c6a4cec25b11f1 0x376635c8a0382b6 0x29aa770c10f1e65) (w 0x95412c82210436 0x1e2612d87889e37 0x29ac35f8d971a35 0x14f457d4f33858e)) (q (w 0x23ea7aac5551ea7 0x397c47d4ac7958e 0xa5c2ec829f0552 0x158447c825b0b82) (w 0x195c3194f578aae 0x1f042ad86578c5e 0x3d6635c86c10dda 0x1612192c5610649))))) (q (q (q (q (w 0x29c62b0863f14e2 0xf5611183d51975 0x2aea38ac7150609 0x16c47985c30a6a) (w 0x163c5634abb82ce 0xa6c2bd829f0b1a 0x23ea563c01d004a 0x2a6c2ec858d0c22)) (q (w 0x3d6e2b08a070b0a 0x8242ad864d0c5d 0x745354f5d8f02 0x24c04686bc9ebf) (w 0x3d8e07582e29ec3 0x18727b2c65f0d31 0xaa447d8f678bde 0x2b1c1844f69853e))) (q (q (w 0x255c4f087851e66 0x3b3c396825904aa 0x233c47c8f69072e 0x88c356887f11ea) (w 0x31c1fb89d2958f 0x3d8442e81eb0aaa 0x3cce43f88cf0102 0x1cb41cc81cd1e9d)) (q (w 0x1ff47998a8912ae 0xaa41538da111f6 0x2b1c12d8ecf053e 0x21fc47a82bf058e) (w 0x2672563c2230d5a 0x1c4671087111ed2 0x1ab438882c9158d 0x300c3fe499d8446)))) (q (q (q (w 0x2e541ce4ac7854e 0xa5c4ab8f338e5a 0x88c356832f158e 0x26741ad883f0a7e) (w 0x17bc1ea88fa9ed7 0x1ff21eac69b0bb2 0x6d4153885d16fa 0x96c19e8a89052e)) (q (w 0x271c35183d511f2 0x1c5c389871b13b2 0x20fc29f8f6b060a 0x88c4ce835506b6) (w 0x166c7af433d8d5a 0x2a6c33b830911f6 0x95432389e11296 0x1cb4398825304b2))) (q (q (w 0xe5c4ed8ecf0c7e 0x23d44678f690ac2 0x23f415e86ad10fe 0x2df41c743d58592) (w 0x1ff430f85a313a6 0xa7c15482a711f6 0xf5447c825b1d9e 0x23fc19e88f70d5a)) (q (w 0xf5645d88a5075e 0x1ab47b48bf114e1 0x13e42248404933b 0x85c37a85c50bc6) (w 0x1af435f87810e9a 0x1a044b1833b14d6 0x1bfc396871d1492 0x112616382c9072e))))))) (q (q (q (q (q (q (w 0x20fc36581550675 0x1bd44e98d710f3e 0x17642fe85a30b4a 0x1bb410b861d0c3e) (w 0xa846ca88fb14d6 0x23e4224829f0552 0x88410d8f1b133a 0xafc47e83d50432)) (q (w 0x23d446782bd0592 0xcf447b86ad10fe 0x22ec45283af11fe 0x3d747ad88fc87ab) (w 0x94c12c82550d7a 0xc1c19c833701a2 0x278438e87e11486 0x3da41cb872d0e66))) (q (q (w 0x21fc47a88cf11f2 0x88410c833d11ee 0x178e35687110436 0x23ec30f8a1f0aa9) (w 0xe6414f82a9039a 0xcdc38e872d072e 0x1ab41ea85e304b6 0xebc47f833d11ee)) (q (w 0xeda1eac8bb114a 0x23dc2fa85e39942 0x197c34d88ff067a 0xd6c41f853f0d32) (w 0xb2447e83d506aa 0x1bfe1d788bb114a 0x2b1c14b89690e05 0x25a43cd47118d5a)))) (q (q (q (w 0x85c4b4c6f50e9b 0x1c4410d86b90dda 0x176432386ff11f2 0xb24197869b0d32) (w 0xcf4356887f11ea 0xd641aa88a511fe 0xd6c41f853f06ae 0x1bfe1d788bb07aa)) (q (w 0x1c462b0865f1e09 0x1c4447e8a790c5d 0x86c35c86ed0ab6 0x21fc47a87150432) (w 0x191c47c88f70d5a 0x26764f08f328e23 0x1af407f8b5b103d 0x1f2418382210412))) (q (q (w 0x1c4412c899d060a 0x3da434d86990bea 0x21fc47a88cf11f2 0x1c4629f833d0d5a) (w 0x1af238acac70e29 0x2e1c55a80d11576 0x21fc46787e31312 0x17643238968933b)) (q (w 0x188c10b869b0d32 0x2bdc4e049698d5a 0xfec3a685c2943f 0x1a6c32385d90e42) (w 0x1c8629f8a1f1672 0x23f23a6cebd10b9 0xcf435689690e42 0x229447f853f04b6))))) (q (q (q (q (w 0x82435c86ed133a 0x96c38a82210436 0x20fc29f86ff0e22 0xd541ac835b06ae) (w 0x21fc47a86ad07aa 0x23fc1d788a51176 0xf562568f4c867b 0xd6c79e853f107d)) (q (w 0xc9447c46ff86aa 0x86c47b84490e23 0x233c76782230442 0x1126452887f11ea) (w 0x15f42cb87470895 0x23dc53586bf0af2 0x276c1848f570212 0x112412c82551e36))) (q (q (w 0xaf41638a050aae 0x229443f88f5119e 0x29243c289e112ae 0x4261cb872d12c6) (w 0x88c12d871111ed 0x42471083370893 0xe5c396871d114a 0x112e0e68d6e8213)) (q (w 0x15e42f7858d0c31 0x3d5c47b85630b2f 0x17ec71c47118aae 0x28143888f1b15f6) (w 0x21fc47a88cf057a 0x1124182471191f6 0x1e145248711066e 0x1cb44ab89e10e3a)))) (q (q (q (w 0x424357844b072a 0x22ec37f84ed103e 0xe3c01483af114a 0x13dc23c4109867a) (w 0x156c31786330ca2 0x1afc7ac87810ebe 0x96c12c82550d7a 0x3a84547833701a2)) (q (w 0x278438e87e112c6 0x1cb411182210436 0x112616483971c42 0x20fc27bc1e51ea9) (w 0x386447c465186b6 0xcdc111825b11ee 0x1cb44f0871d1c26 0x1abc47d844b072a))) (q (q (w 0x21fc47a88cf0892 0xb2401486730d0a 0x42447e8651114a 0xcf41d788bb071e) (w 0xcf64c582988213 0xebe42e838d0211 0x2202224c38d10b9 0x174a388c31b063a)) (q (w 0x23ea38ac27b050e 0x17fc65f47219e82 0xcda3a3c61d0c3e 0x33b424a496984b6) (w 0x18f46d282df1482 0x150a4cec6590c7e 0x276e7588f3d07ea 0x158450fc2d718e1)))))) (q (q (q (q (q (w 0x2a2662d85ec94e3 0x171455dc42b0bd9 0x5444cc4bf18dea 0x2fc262dc3370676) (w 0x1e9c62d87230f3a 0xdfc3608557107e 0x21fc47a82eb143e 0x96c34281090602)) (q (w 0xe625f8c6231176 0x155c37a879f0e6e 0x8ac30d85850bb2 0x168c30f461b8b4a) (w 0x1a642fd8b0098b7 0x19845f886410d2e 0x22ec30d888105ae 0x2c0662d86090212))) (q (q (w 0x1a642fd865f076d 0xd6c41f85430d36 0x17f430e4bf186aa 0x316c45d8bf11602) (w 0x2fc615487de9603 0x19644ed8ce70e21 0x10ac10e8a888e23 0x276437a85c5052e)) (q (w 0x15643f187e7156a 0xd5c41f871111fa 0x1f7c1aa835906b6 0x1a14084887f11ea) (w 0x1c4645d825b0c12 0x17b24cec99d0211 0x1714360842b0f4e 0x2ad416189db8dea)))) (q (q (q (w 0x23f42ac87e30f12 0x1a1443f88f5133a 0xa7c45d825b0c12 0x1c4638882a10546) (w 0x397c2fe861b1101 0x332c45d87df053e 0x186e47c81090b42 0x17124cec6671c99)) (q (w 0x32fe2ac87e3156a 0x1b046b8c7951e8d 0xd743548c249c43 0x1872767c8bb1c73) (w 0xa7c30e4cf799ee 0x233c2ec82071e0b 0x1aa4084830110fe 0x1bd2103c8bb06ba))) (q (q (w 0xa843ce87d51dfe 0x34c4391871d0546 0x96c1ae86a90676 0x3b3e76789009dff) (w 0x341257ecbdb15f9 0x270457e85611a26 0x4241c68f2913be 0x326c43c4afd9d9e)) (q (w 0xe344ef89c117b6 0x1b1c65d4f1b8212 0x23ec15485db174e 0x240445d88f71e36) (w 0x2bf447c8ecf11fe 0x3c6e2958c028d8f 0x53453e883f0ffa 0xe3442e89c1036a))))) (q (q (q (q (w 0x21fc47a82071dfe 0x22ec12d86230212 0x34c40da8448840f 0x81c47d82a914f6) (w 0x23e412d86c70ae2 0xd74354810915fa 0x3b3c47f88bb1202 0x1b1e1c689c0840f)) (q (w 0x23fc103835d1e59 0x2642103c8bb1202 0x7c47aa4a7d8132 0x3bce77987fd15fb) (w 0x187277fcf011201 0x81c77f829f173e 0x1c8645d89010e42 0x22025cfcbdb15f5))) (q (q (w 0x31ac5d18ba50502 0x2e7c69585611b12 0xe3479489df1382 0x1c8608482070e42) (w 0x1ff456380871325 0x20fc295855503e2 0x255c38e833b029a 0x2c946984d8984b6)) (q (w 0xa64e0802909ee 0x264c14f82a91e85 0xcec5cf81b50ae2 0xd7439689570e3a) (w 0x240447c825b0052 0x1812592c9df10ba 0x1874748857117b6 0xa7c15488fb1e86)))) (q (q (q (w 0xa44ef8b25174e 0xe3448088f904b6 0x22ec10387211d9e 0x1ab41ce40298212) (w 0xa47b48b9b040f 0x258a302c8ff0d5a 0x3d846d047218d5a 0xb344c88207164b)) (q (w 0x256c5c386c90586 0x1ab443f88f5119e 0xeda748c16304b6 0x36944408ecf8b5e) (w 0x2c042fe8563143e 0x23ec30e861f1432 0xa7c15482a30542 0x42474888fd040e))) (q (q (w 0x1c8439688bb0d5a 0xa447f860511f2 0x1ab45cd4605875e 0x226441f472191fe) (w 0xa9c3fe855503e2 0x23cc2948721040e 0x22ec47f86ad0c0a 0x34d457d46058052)) (q (w 0x2644040809911c2 0x42445d838d10ba 0xd6c41f47218dba 0x1b740b18ef30676) (w 0x23e4224825b0e3a 0x42445d88f30e42 0x17d457d47218c0a 0x3a462948bb11603)))))))))) (q (q (q (q (w 0x3a467488c9915f5 0x13ba6c4c6ff1b11 0x1a6c33285d91d8a 0x3cd2332c5291672) (w 0x156441f88f71746 0xd5419d8c41029a 0x362447e85670cca 0x217474888f904b6)) (q (w 0x29243908529071a 0x181401488bb0e3a 0x261457d46658212 0xd541ad883f0a7e) (w 0x14ec6bb47218736 0x23ec2f78afb1b62 0x22ec7b487210d5e 0x186c47b47218052))) (q (q (w 0xe6c15488fb0e22 0x257c779461b91f2 0xd6c328883f10ba 0xa447985670c36) (w 0x199439687211176 0x1bfc1cc47118c0a 0x1cb401488bb0e22 0x341a388c6050cca)) (q (w 0x186422e88f70b1a 0x20404c88e1179e 0x1c944b986c91322 0x96c0b1833b0e46) (w 0x2f1c56085628e47 0x1122193c659064e 0x23cc47c88bb0e46 0x424734832711fa)))) (q (q (w 0xa439086af11f6 0x1ff40f88d6e864f 0x194441f885d1d82 0x1c44193835b0726) (w 0xa445d88f304b6 0x1994396872111f2 0x15c47a143278c0a 0x186c14f82a90ac6)) (w 0x199439687210736 0x1c9c6050052 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(7,98967590600839),(9,98967590600843),(10,98967590600851),(11,1053922586415644778),(20,1135024766324490272),(25,127008760782983),(30,14630510679),(31,1094503917570736158),(37,92368641532038),(49,126458200121478),(52,113813010866315),(54,1094495120404078731),(57,25942769225118331704186684376394212782683042488326),(58,703177750965524787600633831443),(62,111611974123661),(66,4464621029226828922912),(86,113260302041231),(87,1540294300586926150),(92,9298249004114326233178),(119,1099011914909573335),(120,990912328102273181),(121,46525008281619255220586300147805331466),(132,117660227911766),(145,1139537714150498503),(156,963870386017198219),(162,12416319625),(169,136905372827849),(198,981886983952629915),(199,1135024764445753439),(203,8892398125847945208020),(204,14020088508102268911645),(255,91819019944070),(256,94018043199622),(257,98416089710726),(258,124804368777350),(259,175929981009952),(260,14905419600110310195234),(261,92918531571846),(262,95117554827398),(263,99515601338502),(267,194621209362531),(275,10847144912192706764806),(280,100066833784966),(281,126456052383911),(284,7302553858654636807934968194465862),(293,8043694749126906568850),(294,16108036281),(303,10994736881380184383498),(305,129207314800782),(307,102266125508746),(308,128654404575370),(316,126034686140897301249630225),(338,1657391190910009385),(359,11289668611578937106450),(360,11289920813158069854226),(361,11289920815357093109778),(366,1099011913835569335),(369,837769598330101906),(370,1089973376620331187),(371,1089971177462849682),(372,1089973376486105234),(382,1135043461982617785),(401,9187577560622870315190),(402,9335174031210683621558),(403,8043744288718512111648),(404,175930450640913),(414,157783140155406),(418,65894353330339971014918343),(421,86871082917903),(424,38689869460746878073749542),(432,11585118260682304167978),(433,960671695881713977011655163933),(438,129207784546474),(457,64684394114690515921764384),(468,1062978719843827884),(471,117660227125278),(483,12027664488512367419398),(484,12027736550504451858438),(487,113812943519879),(490,16175046832),(496,1896085819988279400),(498,113260302041103),(505,9187577560622870315189),(510,2028466291749516073564784185065478),(514,12175256455500821782538),(515,262466865186225991416331452422),(516,12175328519691929477130),(528,599233709292125307270466224332),(549,16980582433),(564,34760122461037210118594582),(572,12470404365078758055954),(573,12470512451469814947858),(574,136903023378527),(577,968389932053233811),(580,76171477315281166639202503),(593,1049465171377447046),(596,1103511116020621519),(597,38689094629935189449990173),(601,1103480874954039442),(604,36574286205933822939684914),(608,100949106390486919353589774),(617,16711868620),(622,8670987640872774353051),(623,14430077081),(627,16711778457),(631,8929215044004330766538),(635,16711409821),(655,111225898279992691517685777),(656,576512432168812558),(668,13624737952),(673,139103053611165),(685,194620672491619),(686,194621209395299),(687,175930249535536),(689,15705358563),(690,16242229475),(691,16242262243),(715,108208195993507317894889510),(718,2271889873848535090615370251567138),(719,13282196226605859799080),(729,4722789864667475075094),(730,136355080093864),(746,1540278906819895327),(751,129207314784410),(753,1094503917571178700),(754,2535581007851665260734022372622370),(755,563016481659904032),(756,7600896314770914394139),(757,14905473674646081077292),(758,13429788193594314162220),(764,100616858067082),(770,9150548933141085208608),(792,1878064824006098994),(796,9298212923638247186507),(801,9335147000265996673211),(811,921139219441970303187357696050),(817,1646745),(818,15237974477465237241888),(821,9335169527061367193780),(822,626472622208523650349258932396),(823,138554908754100),(832,15237492523033526927371),(840,1058472916629209118),(849,28992077918),(856,14351864145614343323654),(857,207269954773014),(858,14499438098204019736582),(859,14647012050793696149510),(860,14315123789751604543522),(861,2312442300355490579888528234397714),(862,14942159955973048975366),(863,15089733908562725388294),(864,15089887040847405711394),(865,284758551601769319140658823182),(866,1094502817254269082),(867,119861130223711),(868,3514655),(869,3547451),(870,21270183513565901537836806884918157372),(871,8855274911783164182555),(873,3449113),(874,3514649),(875,3547417),(877,3416349),(878,3383583),(882,819743103380324406),(883,3547423),(884,14499591230488700059682),(885,11695686131284848214050),(886,3187043),(887,3186987),(888,990912328437547147),(890,1630362445917470779),(891,14647165200672710262850),(894,3285347),(895,76473745663666365623935035),(898,1085496717980573866),(900,3547439),(901,3186995),(906,129206173704365),(909,3547447),(910,3383611),(911,4722789854223926706202),(915,14020088512500852293692),(916,136903896195275),(917,80273610948675),(922,38689094431744367366684686),(923,3547457),(924,11807051246225632747568),(925,2028448957264014187361744988487686),(926,3318099),(927,14942313105852063088706),(928,711649014735487006),(929,15052993570294320398402),(931,1121528812594921645),(933,1035908187906162790),(934,7896026205551489368087),(935,12359895052267089952816),(936,1508763056686776390),(937,4722789864670293966862),(938,3514703),(940,16913399937),(942,1089951383434608754),(944,9298244509316563935374),(946,3449175),(948,3514711),(950,13356005721448725102666),(951,3416411),(954,3514715),(956,1080944184179867760),(957,702641815480746012),(958,1116972981198831736),(959,10551929453568162258970),(962,3383655),(964,4722848419710847377458),(965,468430990793433110),(969,262474119589653374185372729350),(971,13392912720395093475376),(972,13577366650333239574576),(974,3481963),(978,15089999657227509891106),(980,1090000867430719627),(983,38690238422652149052342320),(984,576508585757302815),(985,121506236194840),(986,15237533085669964701778),(987,3416435),(988,3449203),(993,1544791853705740358),(996,170427993702441),(997,13893189703),(1000,1085497268005167304),(1001,316940156329556390618482655263),(1003,8634058125027780444298),(1004,136905372336297),(1007,576512433376854048),(1008,3383667),(1009,27918336094),(1010,28186771550),(1011,28455207006),(1012,4722884453457749270607),(1013,184171419189262),(1034,684627416971264024),(1050,100949254004974105169363023),(1065,76171477306278366437531848),(1080,819735405792378934),(1082,837749804301860922),(1084,76171477306278366437540040),(1086,927821796849270862),(1088,963869287847886934),(1089,563001634427650090),(1090,981864992377716826),(1092,63145348290971402350547985950191345693),(1094,563016481660272734),(1096,98968060395688),(1098,1089970077414260850),(1100,1441222253462421533),(1102,1135006073687965820),(1181,196819561537603),(1182,1612398074985767010),(1183,1360113478563782673),(1184,2629919),(1185,247724370334760974),(1186,563001633689305117),(1187,1292603465826435104),(1188,86441553801713007995387935),(1189,3449209),(1190,3088705),(1191,4722911482203211169824),(1192,3088753),(1193,1441214009541132305),(1194,1094503917638443206),(1195,3383599),(1196,13872528070710125273191),(1197,28723642462),(1198,23287824478),(1200,4722789838828884639758),(1201,27717009502),(1202,70376865202270),(1203,1360145915297710094),(1204,1414189110893436978),(1205,1616858794263634015),(1206,4464634545523806453830),(1207,9335151511563212128460),(1208,70376865300574),(1209,3481959),(1210,12281397278),(1211,544999334170386526),(1212,1855553423341944936),(1213,1058466873409683663),(1214,9150666051479267770566),(1215,111834973429824961750253650),(1216,954876934080757899),(1217,1360143716006101034),(1218,1139539913106628796),(1219,21475762208),(1220,576512433041326102),(1221,2482463),(1222,1080949679992578107),(1223,13892116495),(1224,10551947470165694996494),(1225,1360145915297792014),(1226,91280762281327490861613070),(1227,1094477525801844870),(1228,282280554095039643588122443794),(1229,9003105606939157643476),(1230,76473745650166568704188588),(1231,4722911480554212622384),(1232,38690238458684245478793264),(1233,4612231016111888195632),(1234,837771247731761298),(1235,14698152093),(1236,38687840102695747849551898),(1237,139104396075240),(1238,1139547611231568050),(1239,1139543212648317130),(1240,316941062027643773381307973646),(1241,963850593868234838),(1242,3481935),(1243,138549069357086),(1244,28412708595820634847920142),(1245,3449143),(1246,4612172457768705810480),(1247,4612194984015260000273),(1248,119861130018911),(1249,3383643),(1250,232760536037143348928926007322),(1251,3416379),(1252,2580767),(1253,927841582420582415),(1254,1134987379708313724),(1255,127008023109834),(1256,16979853465),(1257,16980353224),(1258,1139531116141191322),(1259,837768498281513018),(1260,3481903),(1261,4036603679599397980529884507149926254457978914),(1262,2535581007247608269365023877758990),(1263,117661569892447),(1264,3383607),(1265,66528238600224),(1266,133055739748507),(1267,28714165179367012799029270),(1268,1414228693312036890),(1269,157783609884694),(1270,16980336800),(1271,2810143),(1272,28412966809682179250143254),(1273,316949224343168704206558650393),(1274,576512432571465742),(1275,1053941280395296874),(1276,188569465700366),(1277,139103053766856),(1278,3416445),(1279,14315123807345938333762),(1280,100066228912182),(1281,117570471193471488694116358),(1282,1139547611231699122),(1283,1094504467595583658),(1284,4722636725238116909070),(1285,3383631),(1286,3357699279667662995482),(1287,1134993976173994014),(1288,136350046101534),(1289,9298280537558256320614),(1290,136353804197974),(1291,9187528005075795230806),(1292,139104395829424),(1293,8892371088853662244999),(1294,132505983885488),(1295,1139544311555612853),(1296,932353985121222790),(1297,954876933879414944),(1298,3210048738393644539918),(1299,990912328639307915),(1300,8486484121853924925523),(1301,138548934582331),(1302,1035930179346415677),(1303,1089973374874959933),(1304,1117012564959494239),(1305,13208413754460270542886),(1306,1117005967889727583),(1307,1117010365936238687),(1308,8633787858466026315806),(1309,8929278060856559296542),(1310,132506722082989),(1311,16174620839),(1312,16174882992),(1313,3481969),(1314,16980582641),(1315,1139539913106604205),(1316,3383659),(1317,37783396492999086157127754),(1318,127007485706375),(1319,810742502202261534),(1320,427862857468747790),(1321,8634062630277010899082),(1322,101716705247376),(1323,563013731270230048),(1324,1035947773277192231),(1325,3800457151387485216782),(1326,4280162592937793216534),(1327,576527280341049438),(1328,38690238458685894813352028),(1329,226507985748000),(1330,3505147113872768081946),(1331,4243233054552609832974),(1332,170976877002766),(1333,16616688732438838669006218255830958086),(1334,2028404384168011861222355525255174),(1335,264949393987766173110248816646),(1336,9335147005214604058805),(1337,1693423836756598869),(1338,9298275992726473170974),(1339,3088755),(1340,203967997878388),(1341,4722636725238385344526),(1342,10551947481162623221791),(1343,13651153631026661179442),(1344,3984978645767281836046),(1345,1364623676401860634),(1346,1116994970223206443),(1347,990912328639144095),(1348,2515296122368525333366585419956258),(1349,1612345298024710199),(1350,37783101309053561691414554),(1351,11585073225236054728730),(1352,129207784136843),(1353,1058466322848465038),(1354,1139545409590984885),(1355,37783396492989189209940023),(1356,1693423836756582503),(1357,1139543212648317098),(1358,4722911480554212614176),(1359,96723400612533925896241184),(1360,1139543212648267957),(1361,34760122461037210319953946),(1362,13651108582383788974135),(1363,1139531116342493384),(1364,136355885498548),(1365,9298276039463032791218),(1366,990912328639144083),(1367,1634839654044090394),(1368,139104060407989),(1369,3984978645767349035034),(1370,3416427),(1371,2974007),(1372,13355960682153647882282),(1373,13429788193594314154028),(1374,66195662330929307807113371),(1375,69823103782471361639809159),(1376,132506990731465),(1377,170431214968882),(1378,16175136877),(1379,990909576302477361),(1380,231463640367225),(1381,9298248997517256466510),(1382,1058466323049865370),(1383,1139547609218121885),(1384,16107307057),(1385,1693419987928932447),(1386,14020088508102268911676),(1387,14832853207),(1388,127007486189710),(1389,968389382498779286),(1390,8486470663288824971398),(1391,3449191),(1392,8523413693231168536710),(1393,113813010735243),(1394,14832853192),(1395,129207314825421),(1396,118211594215559),(1397,14832730312),(1398,120410617782426),(1399,1117025214578606280),(1400,1761484),(1401,851282596235452572),(1402,968389382498336903),(1403,14765252765),(1404,120410617741466),(1405,2040012),(1406,16711393425),(1407,136351858401432),(1408,139104932962539),(1409,36574175471426183006134286),(1410,113813010784415),(1411,833265998635532440),(1412,1914089222441615402),(1413,233649442471950),(1414,932356186828955793),(1415,1117012568180719711),(1416,981897980679020598),(1417,981897978665754648),(1418,136353804820632),(1419,119861130412127),(1420,139104060407869),(1421,16980476117),(1422,1053959974374162527),(1423,963883579619401744),(1424,1080981572138434655),(1425,1094503917571063974),(1426,247607957051781775102520213519),(1427,1094503917638443174),(1428,810742502403670154),(1429,940872212958198064136441004061),(1430,1860043827621675046),(1431,117661570228358),(1432,7637843847213575487627),(1433,133605831188693),(1434,1094498968963555482),(1435,129207314800838),(1436,139104597270716),(1437,118211594494102),(1438,6973675491067398676618),(1439,10551929440923711389721),(1440,1094498968359362743),(1441,68727597850718),(1442,4722789871818260496410),(1443,4722848418613416312911),(1444,2028466290842674116885172300431366),(1445,1099011915513651410),(1446,8634067138824709456076),(1447,175930249314333),(1448,1135039612953886941),(1449,127007486189734),(1450,136905372786864),(1451,2028466291749516060052333485178886),(1452,9335169526511208865992),(1453,1671321),(1454,16174678121),(1455,16174096433),(1456,1693529397925978144),(1457,104576031414278396255133725),(1458,86441664356061815668711446),(1459,1040449725517127830),(1460,932353985725317264),(1461,13892804747),(1462,1139539913509396685),(1463,1139539913509298381),(1464,1099011914909311159),(1465,134156727762995),(1466,4722789838828884672534),(1467,34759975013172765759053838),(1468,995395579582996534),(1469,1085494518957400233),(1470,14765252753),(1471,38689094625413994817773590),(1472,4722789854223926640666),(1473,4612231017210527318076),(1474,4722929496601989464156),(1475,4722789853673566847002),(1476,238052656283677),(1477,4722789869067065245721),(1478,5940563244597837381766),(1479,13893189767),(1480,968389382498762887),(1481,2454431560583041301546289728946210),(1482,1802273),(1483,1950088878576943126),(1484,1035945575932575944),(1485,21542994014),(1486,14631461015),(1487,1121522765751042255),(1488,13208413754460270772294),(1489,1121523315976364201),(1490,1121529913046130869),(1491,1441220604195110944),(1492,73450914556265487358607560),(1493,1540294300586926102),(1494,1040455772629557383),(1495,127008761307271),(1496,1139547611231781084),(1497,11584965138294637936671),(1498,1058472370632253645),(1499,8671005660219757420744),(1500,9298276039463033012434),(1501,1058466323049701515),(1502,1396163716932059167),(1503,8707921672962785788108),(1504,207266532261920),(1505,139104530301141),(1506,1745056),(1507,139104597409992),(1508,11326598117525976858630),(1509,103915862712458),(1510,12765709898993713274909),(1511,136905372827879),(1512,1693419988130340967),(1513,113813212414112),(1514,990912328303329419),(1515,11584825526706189361181),(1516,1414162721943052317),(1517,1035948325181448397),(1518,9150575970139932000415),(1519,133605831123122),(1520,34760417753075173089165338),(1521,13577380161132188794897),(1522,8634116677871190270156),(1523,1053962173465329862),(1524,1135039612953886924),(1525,76473745650166570851860680),(1526,76473561182725833756418252),(1527,990912328638931103),(1528,576522881019117600),(1529,16617114724944771795730637837180223498),(1530,104576695564619044209549341),(1531,14020102025498287898653),(1532,70375052804128),(1533,12618090917005437362255),(1534,13356465095208189386826),(1535,34760602292582301121044559),(1536,282281160218219458583758716934),(1537,14765236369),(1538,13758603409),(1539,1855553419247747104),(1540,66528037625888),(1541,132506989830176),(1542,69290938346567771454956415572857290778),(1543,134156726722611),(1544,127000640020519),(1545,16617195862012035674647215093927985158),(1546,12618090908207934595091),(1547,9298280541963685781725),(1548,1139531665762771132),(1549,9335137995815588044944),(1550,134702858969120),(1551,9335156012962875908128),(1552,1094492920239800467),(1553,1040449725516660871),(1554,70375052902432),(1555,8486466158039729242251),(1556,579425459663930110101102878920),(1557,70730646931632093518201032),(1558,157788509012000),(1559,37783396492986987569217565),(1560,1139544860908806301),(1561,9298240006267967611082),(1562,76171292834334579537576138),(1563,9298240006267967471818),(1564,995415378779332754),(1565,76473450479738995181469900),(1566,8670960626971927077021),(1567,10551929440373620023313),(1569,76171182131347190535807180),(1570,563001634427633696),(1571,309519165923780305768411299869),(1572,1441220608355901472),(1573,139104060244156),(1574,9335169527061367455956),(1575,3039579),(1576,118211594018951),(1577,1062978719844114637),(1578,7383693401798483610300883088785451),(1579,720663361620238351),(1580,1666456664415027250),(1581,132506654941360),(1582,1139547061408858332),(1583,114852565094406983399596124),(1584,1085494518957547718),(1585,1085494518957662409),(1586,132506990485703),(1587,76171477315286115515269330),(1588,12619077196526933065735),(1589,1094504467595583690),(1590,1139544311555875029),(1591,1044962120432017577),(1592,1139544311555596466),(1593,76473450488742895968469198),(1594,127558852821063),(1595,916177787583101432530488442964),(1596,222108463186019),(1597,1085496717980950733),(1598,1040449725516931207),(1599,1630361895557636173),(1600,13318999609771288756258),(1601,1139545412074275037),(1602,8892371093253520957623),(1603,1058466873409224843),(1604,8670987649120252543115),(1605,1058470172011749515),(1606,127008761258150),(1607,1135043461982617789),(1608,73450951463264434129682638),(1609,139104396075209),(1610,226507985649696),(1611,1139541013624946888),(1612,1090000317138518221),(1613,1135039612953657545),(1614,777500098112323837167787278395),(1615,1441220607819079721),(1616,133606435250377),(1617,10551929453568162258958),(1618,132506721845357),(1619,29922832695026112912244742),(1620,213862662848611),(1621,4237577170420660731499775367793933014593404962),(1622,1135039612953878729),(1623,16174882865),(1624,1414224295265525810),(1625,121510733349021),(1626,1044962122311057576),(1627,1139544862318362829),(1628,132506923630797),(1629,1657391190910009447),(1630,1085496717980852429),(1631,38689869460746878073782314),(1632,1121523315976560841),(1633,1044962122311319758),(1634,1441222257891827744),(1635,1094495670428213395),(1636,2535600816102142132265419658395682),(1637,1139547610493149365),(1638,1139539913106481325),(1639,1139547609687875765),(1640,4722888963654916227154),(1641,120410281820243),(1642,1612416766616059942),(1643,1139540462862180509),(1644,97318256050320),(1645,1094498968963268755),(1646,9335174031210750632136),(1647,139104597278893),(1648,819754100241686674),(1649,130306826453197),(1650,1139547611231641815),(1651,1139544862318100653),(1652,1914087023150121030),(1653,76473745663681218024734920),(1654,76473745663681217957617864),(1655,13892149319),(1656,15237942913235048685655),(1657,623994928667413969166757707983),(1658,73148683047312037466726602),(1659,1085496717041270960),(1660,1044962122311327951),(1661,126458200187082),(1662,129207314849999),(1663,103915392950410),(1664,1089991520709894349),(1665,1058462474557808840),(1666,1058470170803519626),(1668,15089945614031377539106),(1669,8929215044004330725581),(1670,986399382491603098),(1671,13651153627726985224245),(1672,9335169527061300281544),(1673,1058470171139195019),(1674,129207784562827),(1675,127007486197961),(1676,247614002861602096447494873094),(1677,13208413748962376736809),(1678,2535600817311215543840439949131810),(1679,13892698187),(1680,255045873673483131460744527882),(1681,100066833784975),(1682,14832722120),(1683,1117024664487215302),(1684,127006881923177),(1685,136905439797450),(1686,13893189647),(1687,1121529913046376658),(1688,4611951757196500664346),(1689,1094495119531794579),(1690,129206509478030),(1691,1135039612953886923),(1692,9187564043225576104141),(1693,118211661652170),(1694,129206509478086),(1695,9298280541963685626060),(1696,73753441168080973772538068),(1697,139104060276936),(1698,139104396075212),(1699,1053962174002225353),(1700,121510196502728),(1701,14757656497436332810258),(1702,1044962121035997319),(1703,133055538421906),(1704,1044962120431968425),(1705,9335169527061703000269),(1706,6863017555619065610390),(1707,100067437764751),(1708,1121530463137489065),(1709,130306021105862),(1710,1121483178768482438),(1711,1441220604194979857),(1712,5903674262249538740366),(1713,9298276039463032750258),(1714,563016481592803360),(1715,837756402579759239),(1716,1053962173465329865),(1717,1139543211507310793),(1718,16980582621),(1719,16980582560),(1720,1010267275345448851108805279782),(1721,238047958712342),(1722,1085495068377907400),(1724,1139547611097432269),(1725,8634067138824910782668),(1726,1139544858761240749),(1727,563013731270000669),(1728,104575551798932480008347677),(1729,74962367014719950362837190),(1730,4722789853673432547357),(1731,1080963969751326737),(1732,68626527348593595699574997198360240159),(1733,576529478088876080),(1734,114852675792881974466011165),(1735,118211392684167),(1736,13208386729564038815782),(1737,13208337187767973437478),(1738,1747451634491203618),(1739,224308023345251),(1740,122407096840658888262115334),(1741,14832697501),(1742,13429788193594314203180),(1743,1441222253462593568),(1744,1819509228529131554),(1745,819754099772031030),(1746,16309305557),(1747,133606435250389),(1748,1139544860908757171),(1749,262466865186225991416331493382),(1750,8929282598548832698575),(1751,120960977551507),(1752,136905372819688),(1753,563016481592795168),(1754,10537345169),(1755,7342524800849396482188),(1756,4722911475606074474534),(1757,139102986313901),(1758,1139539913509134509),(1759,8966176092743230144716),(1760,1121529913046163637),(1761,132506990387373),(1762,11585118287072999202845),(1763,10551947455322220896270),(1764,1040448076048335047),(1765,76473081472792229632860314),(1766,118211392708743),(1767,1139531116342476954),(1768,166037463367694),(1769,1896072624640639014),(1770,76171477306278366437540043),(1771,797222905616375946),(1772,16616688732437931716369072554770653190),(1773,8523328117690885980304),(1774,13355929156955920539687),(1775,238047488983054),(1776,4722614207239980056598),(1777,98416425255046),(1778,8966135548799832473746),(1779,114852675792886373519163437),(1780,1094498968963571890),(1781,1094498968963571893),(1782,411077715929231053555777610326019267510278),(1783,73450582456316567458594962),(1784,1040455772025569414),(1785,11806492700365230940177),(1786,968391031765778567),(1787,1441214009541074961),(1788,127007485845639),(1789,986406529988247702),(1790,381132867843024945114088009244409315016711),(1791,1040455773166624934),(1792,1612398074918617126),(1793,8523413693780991590534),(1794,1058470171944542378),(1795,9298194954321929101383),(1796,13651113095330943262802),(1797,129206173646957),(1798,129204025663563),(1799,11031603344631304355874),(1800,576512432571498534),(1801,1396179110363324454),(1802,127008023109774),(1803,118211661652110),(1804,136905372819687),(1805,15385147569556775731260),(1806,1044962121573064870),(1807,6862846396840845221949),(1808,487304290122605574901487157182466651111458),(1809,11584825526706189508647),(1810,8855139785649448001595),(1811,9150666051479267508390),(1812,1053967121804583059),(1813,71032730763035317487394954),(1814,37782879894063337894453262),(1815,132505379897520),(1816,9298276032309361516649),(1817,73148092724475682144600210),(1818,9298240006267967209642),(1819,1121528813870399654),(1820,68725785452576),(1821,2535600817310809674953263623241762),(1822,73450730012249808406995078),(1823,28715198197040638696038417),(1824,13758627997),(1825,10738704537),(1826,15906562251),(1827,9298248963432396005392),(1828,1139547611231781052),(1829,8486321992267675230262),(1830,9335151511563211866284),(1831,1135028616763613340),(1832,1135026966354985116),(1833,9150675058121249792105),(1834,111225898316026438285582384),(1835,9150639029324163661929),(1836,1085494518957547689),(1837,8892141388778314014750),(1838,7748560361343505580127),(1839,1121528814205984944),(1840,7490215850328657715346),(1841,1139547610761617589),(1842,139104932995292),(1843,1139544862318485692),(1844,139104932995309),(1845,104576031423286146071388186),(1846,990912328639144093),(1847,1139544860908757149),(1848,136355549880488),(1849,76473561092627450245251228),(1850,1116991675178483832),(1851,9298249001915302977622),(1852,13355924648408021327914),(1853,1049431082355728518),(1854,1067447680156934282),(1855,13651113095330339184727),(1856,76473708765689468830515373),(1857,14832820381),(1858,124806650757288),(1859,6641602578041531351174),(1860,9298249016208954138736),(1861,9150566931049000927325),(1862,9150404784419448447030),(1863,995413729243398294),(1865,711647913545441310),(1866,4929066279031579845472555744329754),(1867,7600770183740147687454),(1868,8671005662968670707912),(1869,1094501713648107550),(1870,1040418382992457758),(1871,62476251402708055010567875212901515298),(1872,1396179110363324438),(1873,1121521114201645228),(1874,16980353239),(1875,14832820427),(1876,1035941176207327271),(1877,981870484633411611),(1878,708167594684214036332414230542),(1879,9187564043226314096808),(1880,1139547611231748280),(1881,1089984367171870735),(1882,963853886832238615),(1883,711654509138894875),(1884,113260301639771),(1885,7896044219949998620695),(1886,963870386016215063),(1887,8486186851288941322263),(1889,1035926881885814886),(1891,1117019163639873575),(1892,1094495120403939478),(1893,233104854622302),(1894,1396163716931960863),(1895,1085495617529675945),(1896,1139544311555645621),(1897,166037731803174),(1898,1441222257086529568),(1899,1441222253529522201),(1900,11437247068317056942099),(1901,1135039063398908045),(1902,4722789838828884639761),(1903,11807051242930184871984),(1904,117570471175457090184601610),(1905,16644964481),(1906,13356005721448725102651),(1907,14832345241),(1908,8855211862487154671756),(1909,1035914785915191329),(1910,1117027412125221016),(1911,9150688574974157258904),(1912,1067448230181216398),(1914,1711436585126035516),(1915,32342123247851514003447825),(1916,576527279736717360),(1917,91284894117785883143143462),(1918,9298240006267967209515),(1921,7627097173532180577970737516093488),(1922,16175169585),(1923,9335016375533689962582),(1924,13893156879),(1925,1094495670428459155),(1926,127007485730951),(1927,13892149263),(1928,1914089222441812010),(1929,1058466873409659027),(1930,129207314800775),(1931,120410415939723),(1932,120410415964299),(1933,14698127505),(1934,1121530463808970936),(1935,138555110105268),(1936,7895909072372517560347),(1937,1062978718568915114),(1938,1085496716705767594),(1939,1085496717511073962),(1940,1058463573800632415),(1941,117653515804703),(1943,8966135553199758000274),(1944,517286689427102108695301729244003095109658),(1947,16980353177),(1948,1139532216122196063),(1949,136905372541104),(1950,1139547611231649980),(1951,38689869402176441069002778),(1952,563012082136997920),(1954,1612416773058781222),(1956,175930249977915),(1957,73451135930705171090948302),(1959,16174678176),(1960,132502963609745),(1961,16711917725),(1962,16711418013),(1964,4125806661722910743014263376384913609589063714),(1966,549957784193497929607120731413282958934050),(1968,14942159955973921456143),(1969,950361788171845811),(1970,1139544311153205436),(1971,139104396075184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd6c41f8ac70739 0xa419385290726 0xe4e332872d1176 0xe4c3578e6511f5) (w 0xa430283270a52 0xc9c3638108864f 0x36ec12488808727 0x1a5417f861d0c32)) (q (w 0x112629482ff8d36 0x25ec2e686351899 0x277c34a8f290952 0x264c0da833a8953) (w 0x217425488f904b6 0x1c741c6869b06aa 0xaa41cd872d12ae 0x1a6c1aa844911f6))) (q (q (w 0x42445d83930a52 0x6d619386a10052 0x112639b894b16c1 0x170a254c79f0f36) (w 0x29244c986059e1e 0x96c103872d12ae 0x19ec1aa8bc0840f 0x187c777858d1672)) (q (w 0x277c5ad8207053e 0x1a8408488bb071a 0xe4c2ec88ff064e 0xa42f788f90bf6) (w 0x33f46e4461b836a 0x81c47c85f5166e 0x1a8445d8a9d11ee 0x6d42ec88ff064e)))) (q (q (q (w 0x23ec15480290726 0xe344ef41b58c36 0xc9c08481b5040f 0xbfe73482fe836b) (w 0x2ec430dcd0115f5 0x301a328cb010a52 0x2faa332c6ff1b12 0x199468085671982)) (q (w 0xaa45cf865111f2 0x21744ef82ff11f6 0x6d41c98529071a 0x22ec01483270d42) (w 0x7cc2aa40298212 0xa479583ae836b 0x96c54189928053 0x212c324884e85ff))) (q (q (w 0xe4e0458298864f 0x16221d7cbc905a5 0x169430f46518772 0x1adc36c816a8ccb) (w 0x6ec4c5829c82d7 0x368c2d688ae8dff 0xe7c1d184c48e23 0x7ec06b83ae8e43)) (q (w 0xabe157839c875f 0x26c21b9c6eb06e5 0xdc441e46eb810e 0x257e1e08a8a8e47) (w 0x328a375c2a70dd5 0x1cb4194498b8102 0xadc30f49b192c6 0x272c42a4a838b5a))))) (q (q (q (q (w 0x3af408688109397 0x2640dd4ac7896a 0x2ca25e4c1071783 0x19644cd4b298026) (w 0x31062fa8f22980f 0x2eaa683cd030b99 0x325c6834d7793de 0x36262148406992f)) (q (w 0x22424fac22313e9 0xd426ddc2b5056e 0x29ea734c2230782 0x24ca748c2a70116) (w 0x2422760c84906e2 0x1e82762c849029e 0x16412f4eef8d62 0x23445a388d69de7))) (q (q (w 0x1fac2604eff8746 0xaf438f47eb8446 0x238c0ac883c9e03 0x1b2414889909e1f) (w 0xd744ad8c451702 0x15ac33a4f2382c6 0xccc14c4f2d8ade 0x23cc08c88a69e67)) (q (w 0x3d0e0ae873a9e6b 0x494050822f157d 0x1dc0d341258082 0x2afe17c889080ef) (w 0x3d1e42683711271 0x64e005800d0325 0x1da7a6c0790345 0xa9c77b40778702)))) (q (q (q (w 0x2a16542892a8703 0x2fe277bc0d71ec1 0x19927abc6ad0552 0x29a41854f5b856e) (w 0x3c8e3548f2294d3 0x364a5f8c6af17e1 0xf042be4d938446 0x3da63768d949ebf)) (q (w 0x4c00780150ef1 0xb2423986329ed7 0xe1414481a29edb 0x5940b386bc8513) (w 0x59e040845882cb 0x2f3a1c2c25b1765 0x6b427f4bb38bf6 0x140a7b7c4731756))) (q (q (w 0x2ca2201c1610806 0x3dce1248f7184f6 0x3cba7bac2231b21 0x219a7bbc891002a) (w 0x22447974e939d26 0x21346e2890c9ef3 0x3dee464892b1272 0x3df6462825b124d)) (q (w 0x3dfe465899110d9 0x3e0645c809910ad 0x3de2790cf211175 0x20b27bcc0151d0a) (w 0x17a459f4f83820e 0x22c3ff45e9903a 0xaac14d4f8591c6 0x3e1e48487ff1f0a)))))) (q (q (q (q (q (w 0xea27c4c4171a09 0x3dfc4874f8b8bde 0x16062c084ce9eff 0x3e364658163121d) (w 0x21c3ff81630fed 0x8127c7c1bb036e 0x24ba7c8c12d0266 0x349a7c9c9331686)) (q (w 0x96c4964f9587ae 0x3e4c4984f979196 0x4c0078e869f27 0x35f66be8e4c9d0f) (w 0x393632c8b9d0c79 0x273c30e843517cd 0x2da46ff4f9987ae 0x20e40a788bc9f37))) (q (q (w 0x3e7e7b0870e9f3b 0x3e8611582490b09 0x23ba7d1c2010bad 0x20227d2c80b0116) (w 0x93c73d4eb39d66 0x39f61468e7c9cf7 0x2b1a76dc28d1db5 0x15342604ac78602)) (q (w 0x100e2a584028983 0x2fb272ac6ab1ca9 0x8547404bed8a6e 0x38ee0fe8e3a9d03) (w 0x1baa5e4c54d1791 0x75c76e46eb83ae 0x2a262b68a889dbb 0x29aa54ec6af1539)))) (q (q (q (w 0x15442d94a6b83f6 0x39a62a68e688b67 0x3dba3a9c5490ea5 0x76403945478a8e) (w 0x32ae3578caa80e7 0x2fb2735c5491cd5 0x15bc71d4bed8cbe 0x26f61ae89bc9c77)) (q (w 0x2fe27b7c6ad0651 0x1a9c3d74bf98d5a 0x1d1e15a87468f5f 0x23ac4738acb17a1) (w 0x3ea66a78c509f4f 0x2a527d5c2811651 0x3eb64fd86991aa6 0x218a7d7c159108d))) (q (q (w 0x41c5b24e979d2e 0x3ece5e284f09f63 0x20e27dac159109d 0x38c27dbc8bd0a3a) (w 0x21227dcc9651686 0x31720e7c867039e 0x35a47d94fbb8a52 0x1c844674b15962a)) (q (w 0x35a61458e348e43 0x3ef642281591209 0x3efe72a895117a1 0x394a6a5c0091a95) (w 0x20ba729c9651f72 0x3ec44244fb98c92 0x28927d8c82910ce 0x20bc4788e070112))))) (q (q (q (q (w 0x3f06480886d101a 0x2312729ce531f25 0x20a27c9c8fb1f62 0xf843d641cf839e) (w 0x346228fc58f0a3e 0x303c6c04fb18c96 0x303e38e89c30672 0x122c6c0cae715e1)) (q (w 0x3f16245850c9f87 0x238a5ebc36717ad 0xf5c7cd4fc78a3a 0x1fdc0438dc69f37) (w 0x89a6e3c8bd1072 0x1ba44cc86f30006 0x15b437a400383f6 0xbb411b80030ad2))) (q (q (w 0xe1419d829d04e6 0x2ad44ec825b1326 0x58c36f86e3138e 0x89e4ca88648007) (w 0x1b7e0a48dcf1d55 0x218c3f8851f10b5 0x216a28fc86710d6 0x14a44bd45e98bd2)) (q (w 0x3adc755885e8dc7 0x1bce1008e348dd3 0x25ee3a58c090ef1 0x17924cac2a9052d) (w 0x219a2f2c88b11ae 0x7b40a34999871a 0xdfc00a4fc981ea 0x11c2a18077034a)))) (q (q (q (w 0x144200ac0f5008a 0x12c0a340778a6a 0x336e16f8cda8097 0x18ca7e5c35705a1) (w 0x1a27e6c1fb03fa 0x2d641db406980e2 0x2a6c13e8e809f9f 0x2a6c6b14fd19f16)) (q (w 0x814100820f0406 0xec421a8aee9fa7 0x2a7a7eacbe708ae 0x24b254fc9630e5a) (w 0x249449b8f971572 0xbe617c8da89573 0x38026d4c4171f45 0x3a43224e018f0a))) (q (q (w 0x102c2874fd781ce 0x3f6e2b18bb89fb3 0x34c412d8f1510c9 0xa9c30d8f3d031e) (w 0x15540f887f1039a 0x67c2aa461b8a56 0x215c6b3852b0c36 0x337c739461b8292)) (q (w 0xa266fc6590a52 0x81c1c6861b0a9e 0xe346b3461b8712 0x186e26c861a9a63) (w 0x186c1c4838d0325 0x21942a788f88c37 0x3f7639485129ce7 0x22ec47d8a8d107d))))))) (q (q (q (q (q (q (w 0x277a546c54f1e42 0x1e5a790c38d173e 0x1e5e3508ee50bb6 0x21b479c89d517d5) (w 0xaa459b8e730f2e 0x155c2a7886712ea 0xa42c685a70b42 0x8bc1ed85890b16)) (q (w 0xe344ef861b1e42 0x186e36384d90712 0x3ae442f855111c5 0x186a772c38d1d73) (w 0x774532461b89b2 0xa42a6883d1172 0x2160e6808494cb 0x267e7dd85d9133d))) (q (q (w 0x1122790c4a5092d 0x11263cf879b039a 0x15527ddc3cf076d 0x3eec2928085810a) (w 0x28dc4ef8bdb10c6 0x29342a788670552 0xe3401489df0c36 0x2f1422485c29fbf)) (q (w 0x293457783b70bb2 0x2e3c1e783fb0816 0x186c51b89df1fbe 0x25d41c68e7304b6) (w 0x2e3a224c0290a9e 0xcc2ab85c507f6 0x2162a7808510c6 0x219c2aa81cd16c1)))) (q (q (q (w 0x37cc418852b010a 0x255c55a894b0e5a 0xa9c11387010e06 0x112404080a10fe2) (w 0x277c3508e7304b6 0x25d41c6861b146e 0x277c78a80290a9e 0x34c2042c389071a)) (q (w 0x338c34d89ed033e 0x2bc4572867114a6 0x2bd45a084d109ae 0x2c2458deb01de) (w 0x89e04281330c36 0xedc224c40b171d 0x21409984d71bea 0x239c7df88ea8e03))) (q (q (w 0x1a84568851f0aa2 0x67c59c8647146a 0x15542898d6703e2 0xed462685d9086a) (w 0x186c294870115e2 0x147e2b18227010a 0x3efa698cc0910cd 0x2b2c47885db0552)) (q (w 0x34c42a888e911d6 0x218c2a888e69bd7 0x28d45ca8dea9fbf 0x20726f5cfdf0c36) (w 0x149c6f54fe183aa 0x21428f870115e2 0x268228fc563044e 0x219c432886d1d26))))) (q (q (q (q (w 0x154447549a18d42 0xe2428f4deb90ce 0x102c578451f871a 0x3f9612d89289fc7) (w 0x2ae433c8f810c92 0x29244a582970536 0xe74396873112ae 0xfec21a8621053e)) (q (w 0x1b0c3fd46218d42 0x294440488050fee 0x144c6b381f107ca 0x15540e68fdf0c42) (w 0x154440e46218a4e 0xdc46b246c39022 0x21a443688311573 0x3fa60bd81a89fcf))) (q (q (w 0x13c18c821305d1 0x4cc0068039028a 0x8a42da8620828b 0x7c405681450432) (w 0x338c28984c71ace 0x28d41c48aef10a6 0x89c6a985550762 0x149c26d861b0ac6)) (q (w 0x147c380808515e2 0x3acc7168808828b 0x89e4638929126e 0x162a0a2c38d0289) (w 0x31f41ee848b0ace 0x5160428145045e 0x2bc42ef841109b9 0x2140a28fc30aca)))) (q (q (q (w 0x22c72342298712 0x255c7d386790536 0xe74398894b0e5a 0xba226ecad10d42) (w 0x93410983190712 0x1c54133451f8b6e 0xe242dac61d0ba6 0x2bc4208851f032e)) (q (w 0xf742c4847f09ae 0x3f0c114822f18fa 0x2c0428133028a 0x1b1c042c61b001a) (w 0x24142a58862828b 0x243c2a5886c8453 0x152c60489088a3f 0xedc5e981cd1a62))) (q (q (w 0x135c114861b1462 0x21475c83d91bea 0x239a310c1450266 0x2bd2380c9050a92) (w 0x34c60068df50932 0x18826fac00d1f51 0x17d45e34621871a 0x15244754fa78762)) (q (w 0xf647ea4fa99212 0x3fb62a487fe9fd7 0x21430d8feb1dc9 0x2e2310c621028a) (w 0x2bc205ccacb0a92 0xe3475c83d91a7a 0x18863108145010a 0x18ec2c4824d0631)))))) (q (q (q (q (q (w 0x8bc0998ee51bfe 0x214268849907ba 0x5143108c7d001a 0x3c3452a8f989fd7) (w 0xe3457f8eb90ac2 0x3fac2c5863b0632 0xf7426d84d10932 0x4cc310822f18fa)) (q (w 0x3430d8085028a 0x51651589dc810b 0x116224cca2b12d1 0x1064289806700c6) (w 0x2040a2818e80cf 0x116c28b85290a56 0x1d04154841900ce 0xa42a7897510ce))) (q (q (w 0x336c0428e730712 0x19e103838d0ac6 0x19c0a2c41719f5 0xc4c3224067840e) (w 0x149c513461b8916 0x21430d8adb0406 0x186e245864519b6 0x18863a0855110f9)) (q (w 0x191430d831315b9 0x23c230dc48b010a 0x158a31dc86d0aa2 0x19c245861b1b02) (w 0x1d042a5888480cf 0x24242a5886690fb 0x4c14f8250910b 0x1242ec86011f7e)))) (q (q (q (w 0x191c02f809d087e 0x16c4207863d08b2 0x135c2658af1173a 0x287c5028a311c9a) (w 0x21f475c8229024e 0x4c44428085025a 0xc3c18980670d8e 0x132c22b4013862e)) (q (w 0x4c024c5630836 0x214096887d1d72 0x4e03386c70262 0xf2c22b806b08b9) (w 0x3ae400989d300bf 0x4c4042812d10fa 0x2ee2009c0670d8e 0x94626c84d1173a))) (q (q (w 0x1b1a187c4d91771 0x124009806704a2 0x214096887d1d72 0x4e03386c70262) (w 0x155c1dc896d1461 0x191426784d90c8e 0x12616f848f0c82 0x16c62aa81cd1811)) (q (w 0x12041db840f1a75 0x2214024887d09ae 0x19c36380130452 0x152c45e49dd810a) (w 0x28c44e985b0973b 0xb5c26c84d10ce2 0x135c4ee86450c7a 0x19c3638229110a))))) (q (q (q (q (w 0x10e42d88a3093bb 0x174c2638adb09b2 0x158c20d806908ae 0x214024887d13ba) (w 0x1b1c00988850452 0x19c772838d00ce 0x21a452588668027 0x292c47e404990c6)) (q (w 0x26cc2a7874080cf 0x23dc2a788628d8f 0x23ec2a788669367 0x1f1425b87b493bb) (w 0x28ec53a8bd112da 0x12de51b854f10d2 0x163c3cb899f031d 0xaa44e086a1146e))) (q (q (w 0x153c4ba8a3b15f6 0x277c68083890052 0x27744d989c10026 0x3ce46d747979ce6) (w 0x1b1c3cb841719e6 0x27040098565010a 0x12dc739479793be 0x1ed67198514896f)) (q (w 0x2704008841916d6 0x1e5e4ef87970026 0x49c40a81d512f5 0xe0a40ac0850efa) (w 0xcac34c89d103de 0x205418c8aa90712 0x7fc3a087970026 0x82c1068203041e)))) (q (q (q (w 0x1e5c26c80850a52 0x2b742058ada8657 0xcac096848d1b5e 0xcae3cb80850a52) (w 0x120e26b848315b5 0x28c462685d91539 0xed444282290026 0x274c2418555039a)) (q (w 0x1e5c75c812d09ae 0x214195887d09b2 0xf843ed432b8f2e 0x387a1f0c58f0d42) (w 0x19241f0868b0712 0x1de44e685db0d42 0x1df23a0c085002e 0x1d743a5874109b2))) (q (q (w 0xcac3cb8013010a 0x205620584828e83 0x20544bdcad71b5d 0x1d04096848d15ba) (w 0x242a3a0c797010a 0x8a452580490a96 0x152c4324815910a 0xaa44d1499f920e)) (q (w 0x267c28f88850452 0x28c2195c7410656 0x1e5c3a0832b09b2 0x1d066d486208657) (w 0x2b9c56e86e31885 0x2143a0812d091a 0xcac3cb80130aca 0x1d061c48d048dc7)))))))) (q (q (q (q (q (q (q (w 0x1d0256dc54b0ffd 0x21f40968483081a 0x21419586e31d72 0xcae3cb80130aca) (w 0x120e20c8ae30a25 0x338c62e46e38a52 0x1d0629484c915e2 0x3f7c29485b11469)) (q (w 0x11f419586e31bd6 0xcaa23ec32b0dc6 0x2bc43cb46e38906 0xf861f08c5e96d7) (w 0x1b8e371852716d5 0x2bc45b5c4130a19 0x15444764c438992 0x1db451d855919e7))) (q (q (w 0x176c30787ab1492 0x15444744d3b8d42 0x33cc4344d8190ca 0x1f842358e0899e7) (w 0x183c1fd87ab0a1a 0x1a842c786491a76 0x34ee6798d810bb6 0x310e1958c430f2d)) (q (w 0x19247048a7717a1 0x11ac53bc4d9146a 0x1e5c0428c4315ba 0x33cc23e863b1bd6) (w 0x1b8c7ef8d810026 0xf8632483e08dc7 0x1b8e3cb8ad70dc5 0x4c20e85651911)))) (q (q (q (w 0x11f4619832b0dc6 0x4c2b286e3083a 0x16c4114447d8656 0x1b8e23e8a31110a) (w 0x2b763cb84d713a6 0x268c4d082ab15b5 0x268628f899f110a 0x268e485854b10d1)) (q (w 0x1b8c28f851707c1 0x22141148a3115ba 0x11f44cf80131346 0x3ae468a879709b2) (w 0x4c2b2832b08fa 0xcae677896c8027 0x8541458aa91671 0x180a23ec52918ba))) (q (q (w 0x14a462e847d1b5a 0x60c37846e39a02 0xed421a84ee8f2f 0x23fc2a688ee92db) (w 0x24845168d649553 0xe340094adb924a 0x1b1c20c8cfa8027 0x1bd256ec9c1010a)) (q (w 0x153c4ba8a3b0952 0x15540e683890052 0x176473989c10a52 0x28dc2b18cdb18ba) (w 0x26cc2948afb1a8a 0x2b744e0801317b6 0x33ec7948dd495bb 0x310e4e08bdb15f6))))) (q (q (q (q (w 0x326a56ec01315ba 0x155467d8ae51e52 0x3f3a644c9c117b6 0x326e26c84d109ae) (w 0x36b622b84c70a19 0x136426b855310a6 0x154c6d64dd59936 0x37560098dd5082e)) (q (w 0x375470fcad70aa9 0x326c0094dd595ba 0x2e744ba4e3395ba 0x35944d14b9d8712) (w 0x155426381cd061e 0x17c421c85631faa 0x135c5788a3115de 0x393628f84d909a2))) (q (q (w 0xf2c577843910f1 0xd7472648799faa 0x3754719851f173a 0x34da56ecadd0026) (w 0x33ec20b885307ea 0x2b761c68adc973b 0x278a5eac18317a9 0x2b741034dd586e2)) (q (w 0x104c0c48512840f 0x11ac53c8e089c67 0x22e253cc6a119c6 0x35947f3835d0aa2) (w 0x5e46b2ccf30c76 0x33cc3248a7882f3 0x17c42b18d810c36 0x2bc47e78aef0c76)))) (q (q (q (w 0x136451a84d109ae 0x81c75c8fdf0026 0x1524478401395ba 0xe340094207921e) (w 0x215c6d988688027 0x2aba30dc0290a9e 0x20c42e2814906b6 0x124466385570a22)) (q (w 0xfc739825b19b6 0x27046d783fb0026 0x186c371818e807f 0x25d424186c7007e) (w 0x21451b80290a9e 0x7344e089df0712 0x36bc3634a798aaa 0x29e457d840b0906))) (q (q (w 0x29e64ef89c1010a 0xaa45468a8112e9 0x2044ee85db0712 0x115c22e8e7307f6) (w 0x63c1db83cd166e 0x14a429385250a56 0x277c4e08a790a2e 0x12a42e14a798026)) (q (w 0x186c0c78c5d0bb2 0x3ca401f8e7304b6 0x153c6d7897507f6 0x28dc24180290d8e) (w 0x277c4e08389010a 0xfe53c8555039a 0x116c05e84830151 0x168457d84350c3e)))))) (q (q (q (q (q (w 0x2142aa803f179e 0x29e400989df1382 0xf347948456807f 0x149c29283b7195a) (w 0x270453c803f0a52 0xfe1c6801313be 0x159c1028f911841 0x2f41c68f9a8953)) (q (w 0x12a44be85551f32 0x2bc4692840b1a7a 0x117403584d909ae 0x4c04289cf07ae) (w 0x12345564975807e 0x25f253cce330c42 0x2a3624584c70ace 0x338c557cc1f0d29))) (q (q (w 0x29245fe8bb895bb 0x261c0ba872d1aca 0x14341fd84130c42 0x2b7431d8a790a22) (w 0x2145788555039a 0x25d401f8a3509a2 0x22e42a8885697fb 0x36045468bfc9843)) (q (w 0xfc26b8deb0026 0x34440bc4bfd92ea 0x2b9c6d7848b0c42 0x2ff41c484110bbe) (w 0x134426b8af1039a 0x25d451a803f0aaa 0x2dac5a64179810a 0xfc56b817896d7)))) (q (q (q (w 0x5e601f84d9071a 0x23a439f82570411 0x11943ff4bfd919a 0x19345fe4d658a92) (w 0x3acc0fc854914e6 0x19e414d82971f0e 0x19ec2cc859b1e5a 0x1fea5fecfa90d42)) (q (w 0x5e47724e4d9fda 0x1524420417992ea 0x179c6104549907a 0x354c31d86490712) (w 0x73426c8a3519e6 0xfc0bc8af10aaa 0x12a22f3c975071a 0x2dac5dc8d370afe))) (q (q (w 0x122c5738add0a1a 0x7342688af10bce 0xfc26c8555146a 0xe3475c81790026) (w 0x3ae456b808512ea 0x4e01f8975071a 0xfe3fd85510fe1 0x2165a6841d0a19)) (q (w 0x5e645d854f10ad 0x4c42a85511145 0x28d40e68db28953 0x18ec4ef84d90aaa) (w 0x185c01580c28aa3 0x160c2c5803f087a 0xf7401983291816 0x1cdc2a88c2114f2))))) (q (q (q (q (w 0x18ec32486790f9e 0x2bc467986a11aa6 0x136451a8555039a 0x20c2015c56713be) (w 0x5d47508367020a 0x2dac53c86211842 0x25f454683dd15da 0x1f3c38d8af109ae)) (q (w 0x19e43e389fd0d16 0x12a44ef84db0d86 0x1a846f58d810bb6 0xfe31d8a350c92) (w 0xfc6268a8d19c5 0x134467985670056 0x277c26c8af109ae 0x155c63d8d268057))) (q (q (w 0x19e43e287e10c5a 0x18ec23584c70c92 0x1a840158d1115ce 0x2bc426b84d119e6) (w 0xae4ef84d9146a 0x382423588530a19 0x192433c87c50fc2 0x135c3508d530c76)) (q (w 0x277c26c8a3515e2 0xfe7ef8cf31b02 0x110c24e88e51a31 0xf8453b8a4b07d2) (w 0x2bc421284b51a76 0x1e142bc8ba1004e 0x163c4ef8ad30f8a 0x10f66798d810ab2)))) (q (q (q (w 0x11141f4856f1f61 0x11ac2df860f1c12 0x1d046268e5d0bb2 0xee4013843d0c76) (w 0x1f845218ba10af2 0x1f143e687851492 0xfc6f5858f15a6 0x33cc3508d810ab2)) (q (w 0x2bc421284d1096a 0x3f7c4ef84d9146a 0xd3c1b640278056 0x1f8453f82c91842) (w 0x11ac6f58ad30f8a 0x2b9c2ef8c7b0c76 0x3f7c2b280271a22 0x134426b8af10056))) (q (q (w 0x136451a84a919e6 0x2a5c42a402793be 0x36b2015c0130a9e 0x186a01fc0271fc6) (w 0x153c452443d839a 0x21a2221c01310aa 0x3c340fa44458a9e 0x2eba2a8c6c71886)) (q (w 0x12dc03345e78ace 0x15444ee85e71366 0x2d6c363843d1cda 0x63c6808afb146e) (w 0x289c2aa803f1ce6 0x10f628683fb004e 0x5e42a7802b10d1 0x10f2015c0130212))))))) (q (q (q (q (q (q (w 0x28dc0c7802b155a 0xfc0138d0115f6 0xfbc6568d268057 0x27742a78066887b) (w 0x10f44d98b9d0092 0x129427784f107f6 0x2bec51b8b5b0056 0x159c0c780271a02)) (q (w 0x33d2015c03f1ce6 0x359a024c0271e52 0x3c7d6837f06ee 0xc42c385a30b4a) (w 0x2972033ca4d07b6 0x2ce44348a3b0c8e 0x5e40cf854f158e 0x110c0098d670212))) (q (q (w 0x2842578fba887b 0x39b41a181f51672 0x2d6c03389b3087a 0x1b8c2aa847d0ace) (w 0x340457d80490056 0x19e2888027007e 0x1a644e38355151d 0x12e418386470e26)) (q (w 0x153c56388690592 0x1b1c556810902f2 0x4c288814900ce 0x120c51b8b5b0886) (w 0x340457d80490056 0x2882033c027007e 0x29040bcc45d017a 0x125c278800d07de)))) (q (q (q (w 0x1b8c2aa8067094a 0x2d6c57d80490056 0x9e013803f1a02 0x63c73b86490889) (w 0x1ff42a787f08057 0x10d46ab861c807f 0x273c6ff8e1517ca 0x21542a588a68093)) (q (w 0xee454540678026 0x1241148fd50ab2 0x1a8433c87c50f0a 0x19c75c89c10026) (w 0x267c4d18a310c92 0x205221ec567004e 0x22143248eb90656 0x3e544d182290ab2))) (q (q (w 0x28c475c89c1087a 0xcae2b38027133e 0x2bc221ec40d15e1 0x273c57784458be2) (w 0x273a25bc4d7087a 0x88c51944b9887a 0x1f141dc87850a97 0x270421e8bd108ae)) (q (w 0x12e41148eb900ce 0x3ae44e084b7110a 0xcac4d18a310c92 0x2702195c0270a3e) (w 0x1364195454f95e2 0x3e52195c0271382 0x3172024c5670092 0x2f9c22b8551886a))))) (q (q (q (q (w 0x1f143c28ba10772 0x156464d888515a6 0x270400980490452 0x267c1958eb91346) (w 0x270426c80271462 0x135c68845e7804e 0xcac2f384d909a2 0x302a013c0271382)) (q (w 0x3ec611432b839a 0xaf407383070c42 0x252c33c86470c82 0x1a843cf879b0e36) (w 0xcac2aa44a98952 0xfec254876d1bd6 0x122c288850d00de 0x2ee42ab8563004e))) (q (q (w 0x18ec5a683b519c6 0x9c2458d81146a 0x9c245850d1fc6 0x1f1452485be8953) (w 0x16346d2867b0aae 0x338c1fd8d37076e 0x179e2ec86a10a1a 0x12441db84490d8d)) (q (w 0x32b419585e7090a 0x277c24185551ce6 0x3c2c1c745e7804e 0x2d4c22e80310d8e) (w 0x120c00984f107de 0xc1a307c02713be 0x1e7c084871b158e 0x19042df82bd069a)))) (q (q (q (w 0x183c6d284af0aae 0x14341fd840b16b6 0x277c01380130a22 0x11245ad461b8886) (w 0x1214248860f0d8e 0x179c4ee85db0c36 0x39cc4ef80270906 0x179e254818f146e)) (q (w 0x176c4ee81cd1539 0x179c4d98b9d13ba 0x28dc73989df0aaa 0x1b1a254c4a9031e) (w 0x277c2418daf171e 0xc2455b85be8bcf 0x2d4c2c182190aae 0x3072310c3f507de))) (q (q (w 0x155434a869b039a 0x12a451a8b4d19c6 0x14347f180270916 0x186a31dc0270916) (w 0x183c19584850bb2 0x186e51b8555004e 0x2f40408a5b007d 0xedc1f78a4108ba)) (q (w 0x186c4d985631b4a 0x9c2f3840b16b6 0x734739844313be 0x338230dc63b0aaa) (w 0x4c28886451fae 0x284581803e8d87 0x158c36184910d8e 0x117430780811366)))))) (q (q (q (q (q (w 0x2d6c20c89dd0886 0xedc1f7896f0cc2 0x28dc2f3840b17da 0x9c30d863b13be) (w 0x2b1c3a6403f8952 0x277c39485e68953 0x9a01fc03f09b2 0x179a307c03f1f86)) (q (w 0xfe01f860f1e52 0xcae4e784350655 0x326c7ea84c7061d 0x134426c832b0ac6) (w 0x2d9a187c55515e2 0x7fc184848f01f6 0x16342c482190062 0x1e6c38d894b0cf6))) (q (q (w 0xcae1eb86a10f3e 0xcac3b68aaf0a3d 0xfec21a840f0aae 0x273c1eb8e151a4e) (w 0x28c457880271d72 0x73403389c109b2 0xcae01f88850aaa 0x3ae422b83b90a95)) (q (w 0x28c456987c50f0a 0xfc03389c109b2 0x21f46e689a08a97 0x103c2688bb9091e) (w 0xcac11485630a96 0x28c41878885133e 0x2704578802709b2 0x10d4557803f1d72)))) (q (q (q (w 0x15540e68af10a96 0xc3c1958229110a 0x270475c84d91462 0x9e01f899f004e) (w 0xee42c782231b71 0x10f44e784570452 0x221451880670d42 0x3ae426c8027096e)) (q (w 0x2b5c013c03f1382 0x2d4c64489dc807f 0xc2434482190bb6 0x1f3c3e3871b13fa) (w 0x12a459b8e730cf2 0x1a842a98b5b07de 0x63c22185170026 0x149c1db89df0a52))) (q (q (w 0x19e01f80270a4a 0xfc01385290056 0xac57d8a368057 0xae013803f0a4e) (w 0xfbc59b8cad1739 0x115c1fd86208657 0x1acc31f454b87de 0x152c4d9856315a6)) (q (w 0x39cc19589dd0bb6 0x19c2548b370c8e 0x110c0098b5b07de 0xedc4ef8529031e) (w 0xac01385250a4e 0x115a015c03f146e 0x158c1f88bb90a0a 0x149c2948cad17d2))))) (q (q (q (q (w 0x2bec015403f8a4a 0x2f92015c0270a4e 0x21e4033c9cf0866 0x3ae44e08027031f) (w 0xf8411444438056 0x159c22188851f2a 0x268c5188517133e 0x3ae426b89d30a3e)) (q (w 0xf8601580271382 0x10cc21c89cf15dd 0x10e4683444395e2 0xac75c8027076a) (w 0xf8425c856515e2 0xac4e08eb909ae 0x273c2638fda87c3 0x154c5788d2517a6))) (q (q (w 0x27041f08eb9095a 0x147e015802713a6 0x147a2a5c6a114c1 0xac75c89c11a8e) (w 0x2ee46a48c328a3f 0x154c01345e79666 0xee44b58ba08c1f 0x3ae4518854f17a6)) (q (w 0x155c2b082290056 0x183c22188850bce 0xf844e0802713a6 0x135c0158eb90a3e) (w 0x270426c802b1382 0x5fc6fd40278056 0x18742d282b9041a 0x143421a84131a6e)))) (q (q (q (w 0x4c6f884cb098e 0x159c013855503d6 0x9a015caf11aa6 0x302c45942298386) (w 0x3e9453343e18026 0x9c0f581cd044e 0x302c113c8c91256 0x144c1c5843507c2)) (q (w 0xf742c582190452 0x9c2aa81cd0056 0xae5788d530ace 0x248a1f0ce2d113d) (w 0x8a4289451f95b6 0x22b41f087f48a9f 0x7ac0e68013116a 0x214c2a743e1804e))) (q (q (w 0x2bc46a985550056 0x1fd404583e08057 0x9c0f580131146 0x211455c892487c3) (w 0x8a46fd454f9242 0x292c3a545e7951a 0x1df400b875d139a 0x5e1fd84130ef2)) (q (w 0x7ac0e6822309b9 0x3b1c11344dd804e 0x4c1f0851f09ba 0xe2c01381e5039a) (w 0x278a113c0270bce 0x7940e68e891d82 0x10d428943e1804e 0x9c1138c5d0386))))))))) (q (q (q (q (q (q (q (q (w 0x349c00b422795e2 0x6fc2658dcf0a1e 0x89c095812f0992 0xac5788567004e) (w 0x8a457c40178aaa 0x5e2aa80170916 0xae10380b91ba9 0x73405cc5fb1815)) (q (w 0x2a8c45c41bf8aaa 0x1ee030807a844f 0x10942c2821917f9 0x1cb44ab82b30ace) (w 0x19ec2c68ad30e02 0x3ea44a987311296 0x7942a4802b037e 0x7ac72681cd15e2))) (q (q (w 0x155400b8b0f0d42 0xe2c7db41bf804e 0x255c0138f851326 0x152428e8b4f0e5a) (w 0xa7c347851d120e 0xdc4605861f0bb2 0x19ec2c6872f13fa 0x81c5a787311296)) (q (w 0x32da114c6a10a92 0x73411485fb183e 0x9c2aa81eb03ca 0x1a3c6b28fc68453) (w 0x1792265c6a10c26 0x194c32a84cb0bb6 0x132e72682b306e2 0x13d44ff8ca90b7d)))) (q (q (q (w 0x46fe44dd8942 0x55c60085be8003 0x1d4000807309f2 0x21ec47188e909ba) (w 0xd543098d65119a 0x81c5e386990bb2 0x166c2cc86470996 0x2b4c33d86791e5a)) (q (w 0x27f44a586d31486 0x1cc43998a490db6 0xacc4a9872d0e5e 0x6fc31182291f52) (w 0x2c4c7268af1084a 0x5c5888b0f0a92 0x15540e681e503d6 0x136c01380130d42))) (q (q (w 0x1ce1c588ca802f 0x302a03ac1dd0fd9 0x177c5784157888a 0x34420dfc0270386) (w 0x1552114c4d11f86 0x25520dfc017037e 0x13440158c67098e 0x1c047d3802b961e)) (q (w 0x19e4569858d0c8e 0x37dc398894b0cf6 0x152472681571f52 0x15540e681e503d6) (w 0x2bc400b80270d42 0x6fc58784db1626 0x16340158700802f 0x1cc44a5867b15a6))))) (q (q (q (q (w 0x2c4c35081db169e 0xae1038b0f09b6 0x6fe0098b791145 0x11163508eff1199) (w 0x132e6648ad51115 0x11142658c0b1f51 0x278c32a86530872 0x145c39789fd0d1e)) (q (w 0x1cc44a5867b06e2 0x14f42a481db169e 0x1a844e9820715e2 0x136c3d98ad7161e) (w 0x55c7d44207802e 0x2c3c0ed82070056 0x15244e984db0f66 0x5c56b8af10a7a))) (q (q (w 0xae1608304802f 0x55e1da84851699 0x2c5c5728bdd004d 0x2dcc5324207802e) (w 0x2c7c2888149030a 0x7940f58485095e 0x2b940138555040e 0x23c2222c017162e)) (q (w 0xed46bd44cb8a9a 0x5c58b8ae5040e 0x228c113883c840f 0x614084854d11da) (w 0x7340f285110292 0x9c0098555094a 0x81c64c83b7162e 0x5c58b8ae5088a)))) (q (q (q (w 0x76c0ef87ee802f 0x80c1078d62840f 0x131c5988459014e 0x158c1288bb9091e) (w 0x2f147538027139e 0x2d3a113c0170aa6 0x274c1134251839a 0x111600b830f044f)) (q (w 0x137601381c71c29 0x13d64578ac3123d 0x247442283711655 0xaf427a8c09120a) (w 0x252c33c86470c7e 0x1cbc39889e113fa 0x158c568839d0e5a 0x5c350844509ba))) (q (q (w 0x15540f581e5039a 0x11160098227004e 0x252c33d84dd1c61 0xc3c49989530e62) (w 0x5c3508445101a 0x9c2aa81eb039a 0xe2c7bd430f844e 0x2134128872d0e3a)) (q (w 0x15540f2830f1272 0xb8a187c227004e 0x18fc17b848f0716 0x9c00986990c7a) (w 0x11162aa84dd0ac6 0x3b1c14b838b1509 0x252c22286470cf2 0xe74396873112ae)))))) (q (q (q (q (q (w 0xc3c26e8c9b15a2 0x89c2aa81cd03d6 0x5c01380130d42 0x24a44df890a844f) (w 0xc9c3248e471d12 0x176c2c7854a861f 0xdc47608847108a 0x2c12187c30f14ae)) (q (w 0xc9e013801710a6 0x153c1938c0907c1 0x4c0e681e50092 0xc9e1138017004e) (w 0x9c58680a31b6d 0xf84103830e87c3 0x1ecc28b85450876 0x24940ed8c08861f))) (q (q (w 0x1ecc187884f1266 0x1240c78d251b36 0xc9c5e2855509b6 0xc3e11380170026) (w 0x1a3c2ec804915dd 0x26fc397893113fa 0x3a2c405837104a2 0x1a840f281eb109a)) (q (w 0x24341138017004e 0xc3c49589390026 0x7641558c4684a3 0x24c442683e11016) (w 0x34943d98d9b0876 0x155426d8af1031e 0x243449c892b04a2 0x11620c7c017061e)))) (q (q (q (w 0xca4040872d1c02 0x22bc350822314b6 0x247c2ac85510026 0x7344978927100e) (w 0x766013855503d6 0x193439f82790411 0x24842cc859b14e6 0x211446a88871006)) (q (w 0x19e45698f2d0cf6 0xe7439787311296 0x2472128c6a115a2 0x29ba128c2511812) (w 0x15e407f82c10b22 0x15646f08297060a 0x202c4918ec70002 0x24ac49a882d109a))) (q (q (w 0x22cc44b88dd1232 0x255c4f087850da6 0xe74396873104a2 0x109464d81d915a2) (w 0x7340f281eb0092 0x274c2aa84db15e2 0x5c01380130d42 0x203a000c18f044e)) (q (w 0x77c414404980ea 0x81c1ce4075900e 0x94c14c89570e5a 0x110c21c8ad10ba6) (w 0x71c2aa8e410f66 0x2bc422d80810146 0x5c26d86a1087a 0x35fc3f7418f804e))))) (q (q (q (q (w 0x20ecce47101a 0x8343794001831e 0x131c0e08458831f 0x1554013850d0a26) (w 0x400b8fe315ca 0x5e1c581088003 0x9c0098001007a 0x4241c580268383)) (q (w 0x702113c03d0026 0x7a427884a517de 0x2b9400080270aaa 0x37e410240018382) (w 0x135c00041c18ac6 0x9c009801704a3 0x3a243464279807a 0x63a187c9331d82))) (q (q (w 0x60c643418f840a 0xc9e26589008307 0xf8641f854d1079 0x3aa2221cdbf1d51) (w 0x207471f82190b12 0x4242a682a71146 0x2c7c1fa83ef0716 0x9c00981e903d6)) (q (w 0x1cba222c2510002 0x2d445a78b211c36 0x13ac3d983f503b6 0x145c58e83270002) (w 0x94413c852b07c2 0x31c142807e8997 0x1534476407f8182 0x110c47644dd91fa)))) (q (q (q (w 0xdc454b89e70996 0x153408683e11172 0x4243d981bf0a56 0xc9c1c584eb0aaa) (w 0x41d880270026 0x11141288aa904f2 0x6fe13c844513da 0x1172221c1c704c5)) (q (w 0x6fc00083ef038e 0x37e46f84445804e 0x40138013079a 0x2b4c2a744cb837e) (w 0x2046e88b5289f3 0x81c1ce872d12ae 0xfc568852b0f66 0x7040bf84910a22))) (q (q (w 0x2cdc26584570832 0x41e6845d0146 0x9c13c86a1037e 0xfc2758000807f) (w 0x1554294832a807f 0x9440df82790002 0x14147ed432b888a 0xecc1f78cfb166e)) (q (w 0xfc12881bf0002 0x11142aa403f84f2 0x132c294803e8997 0x13e4187403f84f2) (w 0x8644fe894b0b0e 0xe74528872f0e62 0x159c1038ad103b2 0x117459b80810146))))))) (q (q (q (q (q (q (w 0x9c35083f507de 0xcac0df82790002 0x9e42958517007e 0x11a41c588c883b3) (w 0x22cc49a884d021a 0x9c00981d911fe 0x9e4295803f04a2 0x76622285550f66)) (q (w 0x9440df86e304f1 0x76201fc03f0656 0x6000803f09d6 0xfe00084d9162d) (w 0x43434086d301e5 0x22e458e872d0e62 0x233443d88a3103a 0x1094208839b11ca))) (q (q (w 0x2bec1b8854d054e 0xf8458f83270212 0x70c2a984d90a26 0x400986a10716) (w 0x7ac0f481e5039a 0x228a01fc03f004e 0x3ce00988a50a9a 0x6fe40e854d103d)) (q (w 0x4c01e84d9002d 0x3f7200bc001004e 0xfc00b85530386 0x3ac201ec001004e) (w 0x290c17d86110b1a 0xacc0c2873319be 0xd5459085130732 0x2bec2ec85fb086a)))) (q (q (q (w 0x2ec479e8b17163e 0x734350855309b2 0x401381eb03ca 0xbdc502403f807a) (w 0x36bc0c281c119be 0x110c3cb87291fba 0x154c26c8f3d044e 0x794000803d007e)) (q (w 0x1684661403d804e 0x43423488b8807f 0x3cc00981090a9a 0xf840df84dd0716) (w 0x7a40f2800109b2 0x3362009c03d004e 0x18742e786190492 0x23140cc88ca804f))) (q (q (w 0x1f62079c8391186 0x3abc2d08585047e 0x4c39484ee837f 0x42a984e309b2) (w 0x5a009c017007a 0x4c2aa84e915ca 0x6043bc40018002 0xe2c462401382fa)) (q (w 0xf65728156802f 0x2a4a0bec41115e1 0xe943c9418187b6 0x126103804883b3) (w 0x81e40c81db1071 0x24ca113c00112c5 0x243a128c6ab0d4a 0x9e649688f11cd6))))) (q (q (q (q (w 0xe6217dcfb5121d 0x1dd439682790d52 0x9e619d87250e3a 0x1fba187c0011849) (w 0x13fa193c1d703a2 0x3cc2195c00102c6 0x1cb439789c313fa 0x366c7878279198a)) (q (w 0x238c26b835d0d52 0x428b88e911e2 0xf860008c4484f3 0x20f2221cb9b1989) (w 0x135c6cd881d03b6 0x44ae444589b6 0x20840ed884088d3 0x217c0e888408997))) (q (q (w 0x13e60e8884689bb 0x2712287c1d5101d 0x147e000815906ce 0x152600089651099) (w 0x2b522a5c3ff0a3d 0x1f542e18e6b0666 0x256c4b1879d0eea 0x42ed86a71d96)) (q (w 0x47808e948667 0x10e459985448a9b 0x15322a7cc910ac2 0x191c607454d82b2) (w 0xd9c6628a570e5a 0x38e22a8c0010d52 0x27a460645878002 0x411185208bcb)))) (q (q (q (w 0x1cbc38e85e48a43 0x17cc52745e58e5a 0x179e30f861d0b5a 0xcca307c43915dd) (w 0x4366433387fe 0x15361b3854c8c37 0xc222f2c0010bc9 0x3df42a5421f843e)) (q (w 0x188619689271092 0x179213cc44504f1 0xd742a4855f02b2 0x2d441ea858d053e) (w 0x11162a786a90a2e 0x26f42f285db1f5d 0x18841ae82a90e72 0x13643548517088a))) (q (q (w 0x161a13cc54f04f2 0x9e4410884103b6 0x1f4213cce8309b6 0x5642a8444589ae) (w 0x1546414884903b6 0x179600082a91b15 0x136c2a886218d52 0x143e0e8850e8aa3)) (q (w 0x110a222c4450aa1 0x1114410884103b6 0x12b428b85450872 0x413c86a909b6) (w 0xffc3b642799d06 0x1cc45648c0e8887 0x1ab40ed83990e5a 0x213c48785171456)))))) (q (q (q (q (q (w 0x24e4417800105f6 0x9e426c84db1d06 0x216c0eb87fa84f3 0x154635688ee888b) (w 0x298a31dc6ad1219 0xaa41cb468186b6 0x9e675282788d13 0x24e2350c0010fbd)) (q (w 0x2fe2359c6a90d5a 0x1b0e0008a1d053e 0x21344958b6310d5 0x1cb45fc89c311de) (w 0x1b1e0008517073a 0xa7c3508bf91e8d 0x1b3600086b3143a 0x1b0e46482070d85))) (q (q (w 0x143c2a481db1021 0xe2c5a886cd0b1a 0x136c2a286c30d66 0x110a2a4c279095a) (w 0x11ac5248bb90aae 0xdc4079861b0faa 0x230c4658839118a 0x1b1a079c6b31172)) (q (w 0xe2c1878ec10552 0x3d5c7a344438d66 0x3ca30dc0011d82 0x152428b82790886) (w 0x20440ed88308887 0x1b1e287838b0d87 0x110a361c50f0d85 0x9e42a480f30d8e)))) (q (q (q (w 0x1c8c47840f38a2e 0x134426d80f28887 0x15263078af081e7 0x4363cb890d45) (w 0x81a369c8390d9b 0x9e446586d309b6 0x186c1cc46d38d66 0x435986a30e6e)) (q (w 0x393c079854f0a92 0x15260e8884e81e7 0xe2c2a7c4db0d85 0x1b1a079c6d301e6) (w 0x3cc420890f0d66 0xe2c42f461b8002 0x9e445e861b03a2 0x243a079c0f31082))) (q (q (w 0x2f3442d42798d52 0x2f34432461b907a 0x13f430d83ff108e 0x264290461b8002) (w 0x200c11187f48d8f 0x3ce26c80f28da7 0x3ca371ccad1b35 0xaf456140f39d06)) (q (w 0x20a40828bc08de7 0x1c0600088af10ce 0x1c4e1118ebf10c5 0x174c38ec29f1da5) (w 0x1c8e2198439143a 0x1c9648f8223115d 0x247c45786c710cd 0x155c2c68dd28d8f))))) (q (q (q (q (w 0x1c8c2e686190e06 0x1f92391c4330872 0x27ac5e047338002 0x3a9407947398002) (w 0x224159873481e7 0x45fc47418002 0x20c40ee87f08e9b 0x1e4e0008b448f0b)) (q (w 0x1e123cbc5ef1895 0x2b2c4774327864e 0x6de00081b68f0b 0x12f20ddc0010375) (w 0x40dc44bd8002 0x6f600081bc8373 0x13fa280c0010a01 0x427e44ff8002))) (q (q (w 0x130e00084c289fb 0x12fa262c0010989 0x428144bf8002 0x113e000844e8a07) (w 0x1132228c00108a1 0x4229444d8002 0x1ece000896088a7 0x251239ac0010e69)) (q (w 0x45a147c78002 0x1f3e0008b648f9b 0x2e2a3e8c0011311 0x44b847df8002) (w 0x1f96000888c8fc3 0x1f8a351c0010d45 0x44ad47e38002 0x1f9e00087e6902b)))) (q (q (q (w 0x2e1a40fc00113e5 0x45ba48798002 0x2216000888890fb 0x12aa441c0011105) (w 0x41a844ab8002 0x22260008cd086a3 0x25da446c0011b09 0x44dc48bb8002)) (q (w 0x254e0008b84928b 0x2e0a4adc0011d59 0x438f495d8002 0x25860008eca8e3f) (w 0x1eba3c4c0010f11 0x47a047af8002 0x25ae0008cbe92c7 0x27d24b8c0011c21))) (q (q (w 0x43f549758002 0x25de0008b808fd7 0x3b72375c0010dd5 0x479149898002) (w 0x26860008f56933f 0x3cfa4d1c00117e1 0x472949b38002 0x26fe0008a5e9373)) (q (w 0x3e4a37fc0010dfd 0x47c749c18002 0x25960008964938b 0x26c2390c0010e41) (w 0x44f849b18002 0x277e0008b7e93bb 0x2a7a4f1c0011781 0x11a45fa40018002)))))))) (q (q (q (q (q (q (w 0x10d461444698d52 0x24da4f3c61d1732 0x2f3c5cc49e98d52 0x41c4ee49eb8872) (w 0x27a652289e893bb 0x187c7518245160d 0x17c42b185a11e3a 0x4343c542458bfe)) (q (w 0x20bc70388b5124a 0x3f023c5c6a91202 0x92c0d486c30d52 0xe2416f80f7071a) (w 0xa0c14287150f16 0x13b426c8e851b76 0x92e2b184e919d6 0x1e2a4f8c7690985))) (q (q (w 0x13b426c824b05ae 0x2b9c5db84e919d6 0x18642b1858d0b5a 0x2bec122861d179e) (w 0x13a426c86410c7a 0x12a442a424589da 0x1aa4480424b9d7a 0x24943e184bc8953)) (q (w 0x12a4354878b9c0e 0x158c6d88bb70b1a 0x1f0e2ab84e909b2 0x7340e18b3f10d9) (w 0x9e428985550292 0x1b9c3ce85bf07fe 0x43425f876b0ece 0x24b441788b511e2)))) (q (q (q (w 0x2f452a49f38d52 0x12a44f9845b0aaa 0x17fc21a861f1d46 0x168478e85610bb2) (w 0x155c57d87c3179e 0x13a467584ed09b2 0x7fa3e1c24508d6 0x16142c1848307b6)) (q (w 0xfe26c85a1007e 0x8ca4f9c4d9173d 0x7ac1c742338622 0x27d644882b905b2) (w 0x6a44ffc38b03e9 0xa0c15a82e301ee 0xe24fac9f5042a 0xc4c6dd80ad009e))) (q (q (w 0x8cc4fa82d7071a 0x104c30e85ad0406 0x10d421b8d370a16 0xf7c0758ceb09da) (w 0x155427484d913e6 0x67403d403995f6 0x187421f80bf050a 0x1ee18689a4809f)) (q (w 0x1dac37381b7136d 0xb5c084824b097e 0x1ec34185ad1122 0xd340e1804f0bfe) (w 0x31ec01c85130292 0x13b42aa8afb039a 0xfc23584e919d6 0x266c122863f01d6))))) (q (q (q (q (w 0x22d201cc4d90f86 0x1aa4417403f8d52 0x1ee3548924809f 0x22d2056c51d0a3d) (w 0x130c07d810d0632 0xee42e0879b0eca 0x162412d85570c6e 0x232c44e823f0b0a)) (q (w 0x1aa4254892d105e 0x19fc32e84ed09b2 0x17642748ceb0c3e 0x67601c867d0c32) (w 0xbb401d80cf14dd 0x4fc09e83070b82 0x1b5c38d879d072a 0x130c3b587670e6e))) (q (q (w 0xee401f81df021a 0x16241c4880d0aae 0x8d411f82b70b0a 0x246c496882f113a) (w 0xa7c35484a911be 0x18642ec819d0c3e 0x19f432e84ed09b2 0x28f42748ceb0072)) (q (w 0xee01c867d15f6 0x43411189f90985 0x3f041c688b4819f 0x203404581df019e) (w 0x22744788e07056e 0x1aa4254807b105e 0x18642ff8cfb053e 0x136457d861f1a6e)))) (q (q (q (w 0x334c25e419d89da 0xbfc3b2814905f6 0x232c14c8a2b0e06 0x2892119c92d1f2e) (w 0x23c4703886d0132 0x33ac01d819c848b 0xe433e865d09d2 0xe601c867d1b62)) (q (w 0xee4cd865d1eed 0x6761e0875108a5 0x1872186c6a911e1 0xe2189c5f30e2a) (w 0xfa01cc9e909c6 0x1ec06782330712 0x22c2e986a9053e 0x1ec1e0880d19b2))) (q (q (w 0x88c39142338d52 0xec1c68563007e 0x76c12282330e8e 0x16b418686a9109e) (w 0x1ec1ea861919f6 0x366c0278439179e 0x13a42768d2515f6 0xe44f484a909c6)) (q (w 0x27bc262403f89b2 0x8ce2748ae480f7 0x230201fc039007e 0xfa122c84506ce) (w 0x6ea01cc0391ada 0x25040dc43df8112 0x24ba209c14d1be6 0x142e14f82a90c3e)))))) (q (q (q (q (q (w 0x6e228fc09d08b9 0xcf40dd45ff829a 0x2c0088136867b 0x127406c873a826f) (w 0x1b5e2468b668cff 0x2d5238ac5fd1b85 0xe72143cbcf050e 0x3340db47238e6e)) (q (w 0xe5a066c0fd027a 0x96435e820906ae 0xa6410d822104aa 0x1cee39b87090536) (w 0x15523a8c6e70d45 0x3b9c425479b8a7e 0x157a3e1c80903ba 0x231a44ec6a30e6e))) (q (q (w 0x744434838b0bca 0x24dc3548db51096 0x3be22f2c7c31e6e 0x187430c829f0b1a) (w 0x13b449a8b5b0872 0x3cdc49b86a906e2 0x17944978db51096 0x89c39645e58f86)) (q (w 0x1f8a4d2c3970f87 0x17942aa49f593fa 0x3d4449749f9839a 0x754434829f0552) (w 0x27e441581df1012 0x157c1c588c6943b 0x75443482270e5a 0x28c635489f91056)))) (q (q (q (w 0x734518879b126d 0x27e441581db1096 0x96c43c49f9943a 0x63568000943b) (w 0x12b4271893513f2 0x1b844dd8ecc9463 0x28de1f78b36946b 0x144a49fc2ab127d)) (q (w 0x1dbc2814185830a 0x28f623987929477 0xed465c85a51f9d 0x3b3c4d54a4b8762) (w 0x295e3b480ae94a3 0x21aa52dc4730a05 0x15644954a5d948a 0x41c6bb8b3e94bf))) (q (q (w 0x2986276882f03aa 0x16846d885671985 0x13b426c8fc114c7 0xee40408a2494cb) (w 0x24f2533c45708b6 0x2043b3845d12e6 0x284c5bb8bab0ab2 0x24b469b82790b1a)) (q (w 0x2994533840d0e52 0x7340f2886d020e 0x188c3048f55180a 0x13c26c84a9007e) (w 0x1d643598afb09da 0x9e40a78a608ecf 0x12a401f8a670e52 0x213c0ed875909b2))))) (q (q (q (w 0x1acc276804f0ece 0x1d9c17d807294c3 0x1acc3948a61136e 0x4041778a6e80e7) (w 0x2eac3168633043a 0x1d943dc85790b8a 0x1dc41e289730f3a 0x1cc2818a0d0ee6)) (q (w 0x163450984730ab2 0x1ca44968d3704f2 0x182401f83fb081a 0x13b402784d90952) (w 0x246c46f86b315f6 0x84c337404f8eb2 0x2d5452a82b90d06 0x13c5cc85a1050e))) (q (q (w 0xfc311855316fa 0x1d6435984e909b2 0x27aa027ca61136e 0x136402785550866) (w 0x1d643598afb09d2 0x15642e6892c809f 0x24942b2858d0f16 0x9e45e7861908e6)) (w 0xfc3118ae50872 0x2bec26c84a909d2 0x1ce02787590d66 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139102985855008),(1,5821333838919515698717910599196686),(4,14794586003383372562438),(7,98967590600839),(9,8855279415932480438384),(10,626446022704158281875865084041),(11,131952066560058),(19,1085497268340801680),(20,14362820694),(21,1396179110094872614),(25,127008760782983),(28,136905371951218),(29,616567590146571189319584022696),(30,8966171582546465898696),(31,1135044011469316210),(36,85772108693537),(37,455612715245090992391564951686),(39,138552357691516),(47,118211393167499),(49,126458200121478),(51,8634116679520659103951),(52,13892935819),(54,1094495120404078731),(57,1135028615689281660),(58,1080947483117223969),(59,1139531116342124698),(61,1292580927314640918),(62,111611974123661),(63,61661120461090940959932552),(66,8117553796213143863435),(86,4612095886679368613917),(87,1540294300586926150),(92,1139543210634190880),(102,10552798635651793887251),(103,31133049903827740417794062),(119,1099011914909573335),(120,990912328102273181),(121,1094496220117393614),(132,117660227911766),(145,1139537714150498503),(146,8523328107792261324935),(155,963857191877664907),(156,963870386017198219),(162,1058472370967855311),(169,136905372827849),(171,8966171583096624423118),(178,122407096840672632358789126),(179,113813011087375),(181,1825580289944514897476308764278790),(188,7637843856559558606982),(190,129207314866379),(192,8671010166567827783815),(193,1058466873409265803),(194,990912328102273183),(198,981886983952629915),(199,9298240006262598221958),(201,981886983952621703),(203,8892398125847945208020),(204,14020088508102268911645),(206,31435871780660140250316814),(218,14765203601),(219,1288047087694594070),(220,1288047087694594062),(221,1288047087694561294),(222,1288046537603203086),(223,1121528813870399670),(224,8634098657421608239242),(231,8855148809893817745441),(236,32040297801453765893636102),(255,91819019944070),(256,94018043199622),(257,98416089710726),(258,124804368777350),(259,837755302798901281),(260,14905419600110310195234),(261,92918531571846),(262,95117554827398),(263,99515601338502),(267,194621209362531),(271,1396172513025007638),(275,3383424),(276,9335169523211935867080),(280,100066833784966),(281,16711917787),(284,7302553858654636807934968194465862),(290,8486340029207381065789),(293,963870386419859479),(294,16108036281),(296,138554572284025),(303,10994736881380184383498),(305,129207314800782),(307,102266125508746),(308,128654404575370),(316,138553095888986),(323,136905372786861),(324,5111711970866114490478215791067284),(338,1657391190910009385),(343,1441222252254461969),(359,11289668611578937106450),(360,11289920813158069854226),(361,11289920815357093109778),(366,1099011913835569335),(369,837769598330101906),(370,1089973376620331187),(371,1089971177462849682),(372,1089973376486105234),(380,139102986346675),(382,1135043461982617785),(383,3947873480190300733454),(390,138552290582606),(391,8590426144),(393,132506923385005),(401,9187577560622870315190),(402,9335174031210683621558),(403,86871888756769),(404,175930450640913),(405,12765561280206010277919),(409,37783101309053563839307835),(414,1771076599854733115406),(418,65894353330339971014918343),(421,86871082917903),(424,4722884455657577693222),(432,11585118260682304167978),(433,960671695881713977011655163933),(438,129207784546474),(441,2515266397298923014271456770277404),(448,3948013091777675517969),(450,11585037213481465954335),(457,1360130521396756497),(468,1062978719843827884),(471,282270278373146871828672757766),(483,12027664488512367419398),(484,12027736550504451858438),(487,113812943519879),(490,16175046832),(495,10551893412126692392977),(496,68723436552224),(498,113260302041103),(505,9187577560622870315189),(510,2028466291749516073564784185065478),(513,12765628834200420605963),(514,12175256455500821782538),(515,262466865186225991416331452422),(516,12175328519691929477130),(521,316930483483928229463072055310),(528,599233709292125307270466224332),(542,129207046365387),(545,1135020366264647741),(546,927828394321231905),(548,120410416455815),(549,16980582433),(550,1504246261309063238),(551,1504246261309063182),(552,1504246261309030414),(553,1504245711217672206),(564,4612167953620597465117),(572,12470404365078758055954),(573,12470512451469814947858),(574,1139547061408719021),(577,120960977592459),(580,76171477315281166639202503),(588,11585690271164783878194),(593,1049465171377447046),(596,138552827453526),(597,4722780864068108902429),(601,1103480874954039442),(603,1117025214511374543),(604,129208120172751),(606,188022327492678),(607,188022327492630),(608,12322888959833724805134),(609,188022327394326),(610,1540278906820018198),(613,981870490875019297),(617,16711868620),(622,981871590655082529),(623,14430077081),(627,16711778457),(631,8929215044004330766538),(634,11438062316066542846002),(635,16711409821),(636,1053928081825472543),(638,1558296054712647754),(639,1558296054712647706),(640,1558296054712582170),(641,1558295504352788506),(645,133056477151281),(647,85772107784223),(655,113812742217867),(656,576517380843585550),(668,13624737952),(673,139103053611165),(675,856757874586225719177164103711),(676,1134992876326101023),(677,309517351981630540618521722909),(678,73446966471072129072193565),(679,118208104464417),(680,136353267327054),(685,194620672491619),(686,194621209395299),(687,175930249535536),(689,15705358563),(690,16242229475),(691,16242262243),(704,8523418197380820164758),(707,8389091360),(715,108208195993507317894889510),(718,2271889873848535090615370251567138),(719,13282196226605859799080),(728,120954400153703),(729,576504185160458262),(730,8892393622246237094026),(746,1540278906819895327),(751,129207314784410),(753,1094503917571178700),(754,1089992616127119393),(755,75264524660099074420359198),(756,5801279234161443803774831741747232),(757,14905473674646081077292),(758,13429788193594314162220),(764,100616858067082),(767,10551803340134145040398),(770,13356375013869389955087),(775,9150670554528803823816),(781,7018293141067373108565363972071506),(784,8389533755),(792,1878064824006098994),(796,9298212923638247186507),(797,136354072633434),(801,9335147000265996673211),(808,127558852329543),(811,921139219441970303187357696050),(817,1646745),(818,132506654736553),(821,9335169527061367193780),(822,626472622208523650349258932396),(831,16617236416925606785221221818539524102),(832,1855553419180507165),(836,175930451304508),(840,1058472916629209118),(848,70372771102752),(849,3539072),(856,14351864145614343323654),(857,16913465473),(858,14499438098204019736582),(859,14647012050793696149510),(860,14315123789751604543522),(861,2312442300355490579888528234397714),(862,14942159955973048975366),(863,15089733908562725388294),(864,15089887040847405711394),(865,86871888822305),(866,1094502817254269082),(867,594280738806936855076787576874),(868,3514655),(869,3547451),(870,70377133047837),(871,8855274911783164182555),(873,1035927979517337616),(874,3514649),(875,8523382168583599734931),(877,3416349),(878,3383583),(879,76472306623941944652587035),(881,9298244509318174711965),(882,819743103380324406),(883,3547423),(884,981871590654828571),(885,576493739732811793),(886,3187043),(887,3186987),(888,990912328437547147),(889,170436315635767),(890,1630362445917470779),(891,14647165200672710262850),(894,3285347),(895,1549697656571709014030),(896,708174244735740890134583304224),(898,1085496717980573866),(900,3547439),(901,3186995),(904,75264229273503114548084790),(905,8486213926214093299735),(906,139104395698349),(909,3547447),(910,166038135463974),(911,576493741612089370),(912,188030850195478),(913,238052857741344),(914,1080990366620844071),(915,14020088512500852293692),(916,136903896195275),(917,80273610948675),(921,3440768),(922,4722582673246025596942),(923,3547457),(924,2914833282518483197974),(925,71947061667895796344796043814839140366),(926,3318099),(927,14942313105852063088706),(928,38689795547630756778131473),(929,15052993570294320398402),(931,1121528812594897041),(933,1035908187906162790),(934,8120565792),(935,12359895052267089952816),(936,2351232),(937,4722776353871411855374),(938,3514703),(940,16913399937),(942,1089951383434608754),(944,9298244509316563935374),(946,3449175),(947,138549002248316),(948,3514711),(950,13356005721448725102666),(951,3416411),(954,3514715),(956,1080944184179867760),(957,702641815480746012),(958,1116972981198831736),(959,10551929453568162258970),(962,9298276038911934242894),(964,576519580202524722),(965,623991300635076561630015447122),(969,576511335945879578),(971,1139543212648104124),(972,13577366650333239574576),(973,16979853469),(974,3481963),(978,15089999657227509891106),(980,1090000867430719627),(983,563012083009585200),(984,576508585757302815),(985,576478346570022926),(986,8929210537655118545042),(987,3416435),(988,3449203),(993,2629760),(995,68722698223645),(996,170427993702441),(997,13893189703),(998,8389599347),(999,10551803340134145040406),(1000,70372435574806),(1001,316940156329556390618482655263),(1003,8634058125027780444298),(1004,136905372336297),(1007,576508584750628889),(1008,8590925940),(1009,3408000),(1010,68727597858920),(1011,3473536),(1012,4722884453457749270607),(1013,31133049948876931300982798),(1034,3506304),(1039,38690090862199362336251929),(1050,100949254004974105169363023),(1065,76171477306278366437531848),(1080,819735405792378934),(1082,837749804301860922),(1084,576493191252230170),(1086,576478346570055702),(1088,963869287847886934),(1089,68723436568618),(1090,7708172398800220013494626989596701),(1092,576524531696156754),(1094,576493191117930525),(1096,98968060395688),(1098,1089970077414260850),(1100,1441222253462421533),(1102,70377133269040),(1117,66528239034471),(1181,196819561537603),(1182,1612398074985767010),(1183,1360149212691685393),(1184,2629919),(1185,247724370334760974),(1186,2951834876849242325006),(1187,1292603465826435104),(1188,86441553801713007995387935),(1189,3449209),(1190,3088705),(1191,4722911482203211169824),(1192,3088753),(1193,576529479565672540),(1194,1094503917638443206),(1195,3383599),(1196,13872528070710125273191),(1197,86446239585456102966550542),(1198,563016481593065532),(1199,13208332681419566997559),(1200,28455182449),(1201,68727060520992),(1202,8590925928),(1203,1360145915297710094),(1204,1414189110893436978),(1205,4722884455657577725994),(1206,8929291605748087439565),(1207,9335151511563212128460),(1208,70371965747238),(1209,3481959),(1210,576517380843634702),(1211,576493741612023834),(1212,1855553423341944936),(1213,120410953302163),(1214,9150666051479267770566),(1215,111834973429824961750253650),(1216,954876934080757899),(1217,1360143716006101034),(1218,1139539913106628796),(1219,21475762208),(1220,70370824732689),(1221,10552181672741024563231),(1222,1080949679992578107),(1223,13892116495),(1224,10551947470165694996494),(1225,1360145915297792014),(1226,166033839439910),(1227,1094477525801844870),(1228,131953677172766),(1229,9003105606939157643476),(1230,76473745650166568704188588),(1231,562999985160060959),(1232,8121098272),(1233,7583793184),(1234,8590426160),(1235,14698152093),(1236,38687840102695747849551898),(1237,139104396075240),(1238,1139547611231568050),(1239,1139543212648317130),(1240,8590196753),(1241,4722884429816101527578),(1242,3481935),(1243,138549069357086),(1244,76171477310785264599171193),(1245,3449143),(1246,563009333223710768),(1247,70376865276007),(1248,5801363422547628973613459480379424),(1249,3383643),(1250,86446239720610821031845910),(1251,3416379),(1252,2580767),(1253,927841589400092687),(1254,1134987379708313724),(1255,127008023109834),(1256,16979853465),(1257,16980353224),(1258,1139531116141191322),(1259,837768498281513018),(1260,3481903),(1261,4036603679599397980529884507149926254457978914),(1262,3210048738393644548121),(1263,4722776342873476685846),(1264,3383607),(1265,1288072926284996630),(1266,133055739748507),(1267,596757829582484924594896044208),(1268,1121529364296507506),(1270,16980336800),(1271,2810143),(1272,235851083202582),(1273,136904634491087),(1274,3121280),(1275,1053941280395296874),(1276,16241279009),(1277,139103053766856),(1278,3416445),(1279,842261651474546832),(1280,100066228912182),(1281,117570471193471488694116358),(1282,1139547611231699122),(1283,1094504467595583658),(1284,4722636725238116909070),(1285,3383631),(1286,3357699279667662995482),(1287,1134993976173994014),(1288,136350046101534),(1290,136353804197974),(1291,9187528005075795230806),(1292,139104395829424),(1293,8892371088853662244999),(1294,576519580135342106),(1295,1139544311555612853),(1296,932353985121222790),(1297,954876933879414944),(1298,3210048738393644539918),(1299,990912328639307915),(1300,8486484121853924925523),(1301,138548934582331),(1302,1035930179346415677),(1303,1089973374874959933),(1304,139104463003762),(1305,13208413754460270542886),(1306,1292580925502439455),(1307,129207314800841),(1308,8633787858466026315806),(1309,1878051077896093722),(1310,4722884447410435317786),(1311,16174620839),(1312,16174882992),(1313,3481969),(1314,16980582641),(1315,1139539913106604205),(1316,3383659),(1317,9335169526511544410281),(1318,127007485706375),(1319,810742502202261534),(1320,9335137998014074421417),(1321,8634062630277010899082),(1323,1932107468168159302),(1324,1035947773277192231),(1325,12765664862997775466522),(1326,1139543207480066078),(1327,9150638968851158327395),(1329,9187568552323835412686),(1332,2029367051181713702926),(1333,2028404386284037923462673126735878),(1334,2028404384168011861222355525255174),(1335,264949393987766173110248816646),(1336,9335147005214604058805),(1338,9298275992726473170974),(1341,4722636725238385344526),(1342,10551947481162623221791),(1343,13651153631026661179442),(1344,3984978645767281836046),(1345,136905372278929),(1346,1117021362931564587),(1347,990912328639144095),(1348,307042983687456028022492430370),(1349,1612345298024710199),(1351,11585073225236054728730),(1352,129207784136843),(1354,1139545409590984885),(1356,1693423836756582503),(1357,1139543212648317098),(1360,1139543212648267957),(1362,13651108582383788974135),(1363,1139531116342493384),(1365,9298276039463032791218),(1366,990912328639144083),(1368,139104060407989),(1369,3984978645767349035034),(1370,3416427),(1373,13429788193594314154028),(1374,66195662330929307807113371),(1375,134702188298408),(1376,132506990731465),(1378,16175136877),(1379,711652309847171095),(1382,1058466323049865370),(1383,1139547609218121885),(1384,16107307057),(1386,14020088508102268911676),(1387,14832853207),(1388,127007486189710),(1391,3449191),(1392,8523413693231168536710),(1393,113813010735243),(1394,14832853192),(1395,129207314825421),(1396,118211594215559),(1397,14832730312),(1398,120410617782426),(1399,1117025214578606280),(1400,1761484),(1401,851282596235452572),(1402,968389382498336903),(1403,14765252765),(1404,120410617741466),(1405,2040012),(1406,16711393425),(1407,136351858401432),(1408,139104932962539),(1412,1914089222441615402),(1413,233649442471950),(1418,74962034874235885305725080),(1420,139104060407869),(1421,16980476117),(1425,1094503917571063974),(1426,247607957051781775102520213519),(1427,1094503917638443174),(1428,98967590625448),(1430,1860043827621675046),(1431,117661570228358),(1433,133605831188693),(1434,1094498968963555482),(1435,129207314800838),(1437,118211594494102),(1438,6973675491067398676618),(1439,10551929440923711389721),(1440,1094498968359362743),(1443,4722848418613416312911),(1444,2028466290842674116885172300431366),(1445,1099011915513651410),(1446,8634067138824709456076),(1447,175930249314333),(1448,1135039612953886941),(1449,127007486189734),(1450,136905372786864),(1451,2028466291749516060052333485178886),(1452,9335169526511208865992),(1453,1671321),(1454,16174678121),(1455,16174096433),(1456,1693529397925978144),(1459,1040449725517127830),(1460,932353985725317264),(1461,8634067138824709456011),(1462,1139539913509396685),(1463,1139539913509298381),(1464,1099011914909311159),(1467,34759975013172765759053838),(1469,1085494518957400233),(1470,14765252753),(1478,5940563244597837381766),(1479,13893189767),(1480,968389382498762887),(1481,2454431560583041301546289728946210),(1482,1802273),(1483,1950088878576943126),(1484,1035945575932575944),(1487,1121522765751042255),(1488,13208413754460270772294),(1489,1121523315976364201),(1490,1121529913046130869),(1491,1441220604195110944),(1492,73450914556265487358607560),(1493,1540294300586926102),(1494,1040455772629557383),(1496,1139547611231781084),(1497,1139547611097522381),(1498,1058472370632253645),(1499,8671005660219757420744),(1500,9298276039463033012434),(1501,1058466323049701515),(1502,1396163716932059167),(1503,8707921672962785788108),(1505,139104530301141),(1506,1745056),(1507,139104597409992),(1508,10551929466762301792281),(1509,103915862712458),(1510,12765709898993713274909),(1511,136905372827879),(1512,1693419988130340967),(1513,113813212414112),(1514,990912328303370379),(1515,11585118260681968443421),(1516,1414162721943052317),(1517,1035948325181448397),(1519,133605831123122),(1520,34760417753075173089165338),(1521,13577380161132188794897),(1522,8634116677871190270156),(1523,1053962173465329862),(1524,1135039612953886924),(1525,76473745650166570851860680),(1526,9335147007963584700620),(1529,16617114724944771795730637837180223498),(1530,104576695564619044209549341),(1531,14020102025498287898653),(1533,12618090917005437362255),(1535,34760602292582301121044559),(1537,14765236369),(1538,13758603409),(1539,76473745663672971553325268),(1540,66528037625888),(1541,132506989830176),(1544,127000640020519),(1545,16617195862012035674647215093927985158),(1546,12618090908207934595091),(1547,9298280541963685781725),(1548,1139531665762771132),(1549,9335137995815588044944),(1555,8486466158039729242251),(1556,579425459663930110101102878920),(1557,70730646931632093518201032),(1558,157788509012000),(1559,37783396492986987569217565),(1560,1139544860908806301),(1561,9298240006267967611082),(1562,76171292834334579537576138),(1563,9298240006267967471818),(1564,995415378779332754),(1565,76473450479738995181469900),(1566,8670960626971927077021),(1567,10551929440373620023313),(1568,1139539912234213546),(1572,1441220608355901472),(1573,139104060244156),(1575,3039579),(1576,118211594018951),(1577,1062978719844114637),(1578,7383693401798483610300883088785451),(1579,720663361620238351),(1580,1666456664415027250),(1581,132506654941360),(1582,1139547061408858332),(1583,114852565094406983399596124),(1584,1085494518957547718),(1585,1085494518957662409),(1586,132506990485703),(1587,76171477315286115515269330),(1588,12619077196526933065735),(1589,1094504467595583690),(1590,1139544311555875029),(1591,1044962120432017577),(1592,1139544311555596466),(1593,76473450488742895968469198),(1594,127558852821063),(1595,916177787583101432530488442964),(1596,222108463186019),(1597,1085496717980950733),(1598,1040449725516931207),(1599,1630361895557636173),(1600,13318999609771288756258),(1601,1139545412074275037),(1602,8892371093253520957623),(1605,1058470172011749515),(1606,127008761258150),(1607,1135043461982617789),(1608,73450951463264434129682638),(1609,139104396075209),(1610,226507985649696),(1611,9335110971468507898056),(1612,1090000317138518221),(1613,139104396034263),(1614,777500098112323837167787278395),(1615,1441220607819079721),(1616,133606435250377),(1617,10551929453568162258958),(1618,132506721845357),(1619,29922832695026112912244742),(1621,517282369375258677201055587897399556145186),(1622,1135039612953878729),(1623,16174882865),(1624,1414224295265525810),(1625,121510733349021),(1626,1044962122311057576),(1627,1139544862318362829),(1628,132506923630797),(1629,1657391190910009447),(1630,1085496717980852429),(1632,1121523315976560841),(1633,1044962122311319758),(1634,1441222257891827744),(1635,1094495670428213395),(1637,1139547610493149365),(1638,1139539913106481325),(1639,1139547609687875765),(1642,1612416766616059942),(1643,1139540462862180509),(1645,1094498968963309715),(1646,9335174031210750632136),(1649,130306826453197),(1650,1139547611231641815),(1651,1139544862318100653),(1652,1914087023150121030),(1653,76473745663681218024734920),(1654,76473745663681217957617864),(1655,13892149319),(1656,15237942913235048685655),(1659,1085496717041270960),(1660,1044962122311327951),(1661,126458200187082),(1662,129207314849999),(1663,103915392950410),(1664,1089991520709894349),(1665,1058462474557808840),(1666,1058470170803519626),(1667,8707921672962383143112),(1668,15089945614031377539106),(1669,8929215044004330725581),(1670,986399382491603098),(1671,13651153627726985224245),(1672,9335169527061300281544),(1673,1058470171139195019),(1674,129207784562827),(1675,127007486197961),(1677,13208413748962376736809),(1678,2535600817311215543840439949131810),(1679,13892698187),(1680,255045873673483131460744527882),(1681,100066833784975),(1682,14832722120),(1683,1117024664487215302),(1684,127006881923177),(1685,136905439797450),(1686,13893189647),(1687,1121529913046376658),(1688,8929206034605582499975),(1689,1094495119531794579),(1690,129206509478030),(1691,1135039612953886923),(1692,9187564043225576104141),(1694,129206509478086),(1695,9298280541963685626060),(1696,73753441168080973772538068),(1697,139104060276936),(1698,139104396075212),(1701,1338782651207984607975840436797446),(1702,1044962121035997319),(1703,133055538421906),(1704,1044962120431968425),(1705,9335169527061703000269),(1706,6863017555619065610390),(1707,100067437764751),(1708,1121530463137489065),(1709,130306021105862),(1710,1121483178768482438),(1711,1441220604194979857),(1712,5903674262249538740366),(1713,9298276039463032750258),(1716,76171182140359338062487722),(1717,1139543211507310793),(1718,16980582621),(1719,16980582560),(1720,1010267275345448851108805279782),(1721,238047958712342),(1722,1085495068377907400),(1724,1139547611097432269),(1726,9335151511563211866289),(1729,74962367014719950362837190),(1731,1080963969751326737),(1732,262471398731836522570574807046),(1734,114852675792881974466011165),(1735,118211392684167),(1736,13208386729564038815782),(1737,13208337187767973437495),(1738,1747451634491203618),(1739,224308023345251),(1740,122407096840658888262115334),(1741,14832697501),(1742,13429788193594314203180),(1743,1441222253462593568),(1744,1819509228529131554),(1745,819754099772031030),(1746,16309305557),(1747,133606435250389),(1748,71032730817082908377956486),(1749,262466865186225991416331493382),(1751,120960977551507),(1752,136905372819688),(1753,563016481592795168),(1754,10537345169),(1755,7342524800849396482188),(1757,1085466478256726161),(1758,1139539913509134509),(1759,8966176092743230144716),(1760,1121529913046163637),(1762,11585118287072999202845),(1763,708167595791297950662873317407),(1764,1040448076048335047),(1765,76473081472792229632860314),(1766,118211392708743),(1767,1139531116342476954),(1768,166037463367694),(1771,797222905616375946),(1772,16616688732437931716369072554770653190),(1773,8523328117690885980304),(1774,13355929156955920539687),(1775,238047488983054),(1776,4722614207239980056598),(1777,98416425255046),(1778,8966135548799832473746),(1779,114852675792886373519163437),(1780,1094498968963571890),(1782,411077715929231053555777610326019267510278),(1783,73450582456316567458594962),(1784,1040455772025569414),(1785,11806492700365230940177),(1786,1089990971020664967),(1789,986406529988247702),(1791,1040455773166624934),(1793,8523413693780991590534),(1794,1058470171944542378),(1795,9298194954321929101383),(1797,129206173646957),(1798,129204025663563),(1799,11031603344631304355874),(1801,1396179110363324454),(1802,127008023109774),(1803,118211661652110),(1804,136905372819687),(1806,1044962121573064870),(1807,14698602656),(1808,487304290122605574901487157182466651111458),(1809,11584825526706189508647),(1810,8855139785649448001595),(1811,9150666051479267508390),(1812,1053967121804583059),(1813,71032730763035317487394954),(1815,132505379897520),(1816,9298276032309361516649),(1817,990912328303599755),(1818,9298240006267967209642),(1819,1121528813870399654),(1821,37783396502000237560561704),(1822,73450730012249808406995078),(1824,13758627997),(1825,10738704537),(1826,15906562251),(1828,1139547611231781052),(1829,8486321992267675230262),(1832,1135026966354985116),(1834,13577348635934797389872),(1835,9150639029324163661929),(1836,1085494518957547689),(1837,8892141388778314014750),(1839,1121528814205984944),(1840,7490215850328657715346),(1841,1139547610761617589),(1842,139104932995292),(1843,1139544862318485692),(1844,38689869460746877604061239),(1845,12765628834750780792858),(1846,990912328639144093),(1847,1139544860908757149),(1848,136355549880488),(1850,1116991675178483832),(1851,9298249001915302977622),(1852,13355924648408021327914),(1853,128103306305670),(1854,130302598029450),(1855,13651113095330339184727),(1856,9335169527061702738093),(1857,14832820381),(1858,124806650757288),(1859,98967590600871),(1860,9298249016208954138736),(1862,9150404784419448447030),(1863,995413729243398294),(1864,4722722300228375150609),(1865,1080950781651591198),(1867,8486430102296889712670),(1868,8671005662968670707912),(1869,1094501713648107550),(1870,1040418382992457758),(1871,62476251402708055010567875212901515298),(1873,1121521114201645228),(1874,16980353239),(1876,1035941176207327271),(1877,981870484633411611),(1879,9187564043226314096808),(1882,963853886832238615),(1883,711654509138894875),(1885,7896044219949998620695),(1886,963870386016215063),(1888,1135039057962598461),(1889,1035926881885814886),(1890,8855419025868774957083),(1891,1117019163639873575),(1892,1094495120403939478),(1894,1396163716931960863),(1896,1139544311555645621),(1898,1441222257086529568),(1899,1441222253529522201),(1900,11437247068317056942099),(1901,138554573168781),(1903,11807051242930184871984),(1904,117570471175457090184601610),(1905,16644964481),(1907,14832345241),(1908,8855211862487154671756),(1909,1035914785915191329),(1910,1117027412125221016),(1911,13466420430076284846086),(1912,1067448230181216398),(1913,10994736881380184383515),(1914,1711436585126035516),(1915,122406174435901208373977103),(1917,91284894117785883143143462),(1918,9298240006267967209515),(1921,7627097173532180577970737516093488),(1922,16175169585),(1923,9335016375533689962582),(1924,13893156879),(1925,1094495670428459155),(1926,127007485730951),(1928,1914089222441812010),(1929,1058466873409659027),(1930,129207314800775),(1931,120410415939723),(1932,120410415964299),(1933,14698127505),(1934,1121530463808970936),(1935,138555110105268),(1936,133055269986450),(1938,1085496716705767594),(1939,1085496717511073962),(1941,117653515804703),(1942,206716776947813),(1943,8966135553199758000274),(1945,11142108172536653242382),(1946,8043744286519219970071),(1947,16980353177),(1949,136905372541104),(1950,1139547611231649980),(1953,136128068440738034159215693611858126782470),(1954,1612416773058781222),(1956,175930249977915),(1957,73451135930705171090948302),(1958,66498483964537087903039633),(1959,16174678176),(1960,132502963609745),(1961,16711917725),(1962,16711418013),(1964,4125806661722910743014263376384913609589063714),(1965,132506654679185),(1966,549957784193497929607120731413282958934050),(1967,13208332681419566997542),(1968,14942159955973921456143),(1969,950361788171845811),(1970,1139544311153205436),(1971,139104396075184),(1972,1598832846787977250),(1973,1080962878159519856),(1974,111829881506892948957519927),(1975,175929980878865),(1976,98967926169768),(1977,128105185681579),(1978,13208386729564038815799),(1980,8966099522201434030248),(1982,1080992565912535083),(1983,708177872841491411418101317646),(1984,927843788423381007),(1985,9150269673679834308631),(1988,8670987648569691291786),(1989,9335137998015013798060),(1990,9298140900131283918875),(1992,1022435325195247754),(1994,9150666051479267893455),(1995,1135035761441079339),(1996,72846414748459278966317232),(1998,8043618171433854951451),(1999,11326598117526849339407),(2000,1040455771018895529),(2001,8670987639219748421766),(2002,1117005966950203407),(2003,139104597401805),(2005,130304208887976),(2006,626472622208528145703354466485),(2009,1117010368755138712),(2012,9297843626821280489496),(2014,8486484144393913065499),(2017,133606435152087),(2018,1094495670428688586),(2020,55616380669045303061651592),(2021,92487031332919954129707026),(2022,203417369329699),(2023,9335169526511208923336),(2024,76473708765689471985008826),(2025,74962367019223544285446278),(2026,74962293200719308108980422),(2027,133605830647955),(2028,8117553796213210980506),(2032,927825091356794911),(2033,120410953343179),(2034,1089999760335003691),(2036,66499000599488434212601996)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16b414280bf0571 0x155430c861d087e 0x2fe3ac86b315f6 0x24b45ff8d2b04f1) (w 0x249405f85d90be2 0x1364254803f0c46 0x2bec039804f061a 0x188c53187590d66)) (q (w 0x1acc26c8759007e 0x3bbc2f64073809e 0x17141388055017f 0x1da455a8c690b7e) (w 0x11dc3c687870eaa 0x16343c58577033a 0xfc49685590c32 0x237c44d84250c12))) (q (q (w 0x381c49283fb061a 0x2bec0398435179e 0x1acc26c84a90eb2 0x2df4013419d809e) (w 0x9e45f0814f136e 0x24942b2819d1932 0xfec21a8d25179e 0x213c027830d00e6)) (q (w 0x13a401f86230ece 0x1acc57d84d90952 0x107a013c6a90eb2 0x19473e403f8866) (w 0xeda027c45b0186 0x135c7e789d31836 0x9c26c8ee309a2 0x67635688c880e7)))) (q (q (q (w 0x24ba138c6ad1269 0x48c5f342798d5e 0xedc5e78bb48247 0x16ac615428582a6) (w 0x18745aa861f0bf6 0x13a477142fb9ece 0x11740e381f4861b 0x9c294855507de)) (q (w 0x1ab449544a989d6 0x6741be8fe88aa7 0x84c00680f71502 0xa7c01382b90152) (w 0x1ab473a466f8102 0x2bdc33785528d07 0x13a429484eb0952 0x17641d9845d1482))) (q (q (w 0x10641fd83ef166e 0xfd430c85fd00fa 0x115c6b5830d004e 0x12a601383ef061a) (w 0x2d6c0cf81c303e9 0x9c25786990aaa 0x27ec1db84a51b9e 0x70e20580270952)) (q (w 0x7041c182f90c7d 0x18040fa818517aa 0x196479e8fa7033e 0x13bc1db855519ba) (w 0x14a427185131b5e 0x12a40398ee309da 0x125a0cfc1c3004e 0x2a9c6d784a519da))))) (q (q (q (q (w 0x9c254807313f6 0x1a0a0cfc19f0386 0x706106820b041e 0x14a45c784831b5e) (w 0x67e01381c3033e 0x28940e1c6ad1059 0x7d434c837d0052 0x28441db8b5b095e)) (q (w 0x20403980a51836 0x9c4e98555039a 0x71c43544838952 0x204272882d144a) (w 0x1872300c6ad039a 0x17ec21f81ef1bae 0x10fe4e983b709e2 0x10fc356860111fd))) (q (q (w 0xee40398b990906 0x274c2aa845b08ae 0xeda21fc4a9004e 0x10fc2718b991766) (w 0x10fe2548073004e 0x20451281c710cd 0x73422b845b0772 0x35bc35788fb1052)) (q (w 0x9c21f8ee309da 0x9405f443f80e6 0x10c412b825d0202 0x17145d580af09fa) (w 0x1e743b487750b7e 0x2fe23987bb0f7a 0x35141db84e31dc5 0x10fc2548027081a)))) (q (q (q (w 0x4045ac8c288203 0x12a403980271dc6 0x35e2241c43f033e 0x9c25486019a4a) (w 0x19be21f848315f6 0x223c34280bf12fd 0x1564239892711b2 0x247c414892704f2)) (q (w 0x2ec433788fb1212 0x34940808afb086a 0x67c2548073004e 0x13b4357843f07f6) (w 0x1ab442640bf8906 0x5640b18a1103ca 0x19be1be89fe8907 0x2832359c0270d32))) (q (q (w 0xa40ce84730906 0x120c55947598d66 0x17642a98767833a 0x9c434c83551786) (w 0x1ac22e83b90eb2 0x18ec1da8423178a 0xfec2728101033e 0x9c2718073087e)) (q (w 0x1a6419f84af095a 0xee43ac82710c82 0x18ec035845d178a 0x138c27281010846) (w 0xed425784ad094a 0xfec0cf8073004e 0x306c013406b887e 0x13c45ad8d251dc6)))))) (q (q (q (q (q (w 0x2fc21f84a900e6 0x1abc462406b80d6 0x1dce35788488eb3 0x1e1e23981591419) (w 0x219a3c5c6af1211 0x58c57b87bb8d5e 0x11cc3c38a0d0ee6 0xee433780290eb2)) (q (w 0x159c13c867d0b06 0x1e2c5d886950d36 0x40457d8bb3086a 0x1ac2768d250aaa) (w 0x67c21f83fb017e 0x1ae01380730952 0x1e2a039c6af1051 0x9c0a4814f13aa))) (q (q (w 0x40635788fa817f 0x1e2c5d88b7704f1 0x117420584350102 0x4044ee83b908ae) (w 0x1dcc3dd8073017e 0x9c26c8afb1766 0x7cc0f881eb039a 0x38520cfc06b0aaa)) (q (w 0x17ec30e84f1017a 0x350a21fc3b1076a 0x2f422e44a99582 0xedc62d83ef0cdf) (w 0x14341fd8ab28f0f 0x27740e147bd8bb2 0x1b7c3de8be70772 0xd541bb8029033a)))) (q (q (q (w 0xecc25784a50d32 0x12a42fe86830f0e 0x10fc5788d450aa6 0x67c7718a111eb6) (w 0x7c40f581cd004e 0x67e035855503e6 0x154c58d87bd0339 0x524257869906aa)) (q (w 0x33ec61384231b9e 0xed46a2819f1936 0x3b8c01384a50766 0x10c15b804e8387) (w 0xddc0e086830142 0x17f421181c3155a 0x2c6c6138d450d32 0xecc1da84af094a))) (q (q (w 0x326c67d806b03e2 0x67c2aa8ee3004e 0xfbc3378a408087 0x3b8c64d804309e2) (w 0x1ac2aa81f3004e 0x11cc13c4043833e 0x2f6c21a878b1762 0x1d9425f802719f6)) (q (w 0x2fc0e68b3f0dc2 0x138c1db81f10ee6 0x7cc039810709d2 0x40403581eb0f76) (w 0x67c0218e6509b2 0x274a021c0270aaa 0x10c294804f9ad6 0xc341db406b804e))))) (q (q (q (q (w 0x10c29b853b00d6 0x2bec2a94043804e 0x10c57d855080d7 0x67e4f48270817f) (w 0x7063568afb1245 0x1b2c0ce84830671 0x155c2df879f067e 0x18ec1ff8bc51b4a)) (q (w 0x1ac05f8043169a 0x1a641aa8bc30bb2 0x12bc32082bd095a 0x138c01383b51a8a) (w 0x43445941c3894a 0x1aca138c6ad105a 0x7042d2861f056e 0x17f41bb8bff0d06))) (q (q (w 0x67462e86990bb2 0x1d8c3b785030906 0xffc5e284e5095e 0x67c239806b017e) (w 0x18ec2688a150386 0xed42528d45169a 0x138c0138043095a 0xd541c48766887f)) (q (w 0x12bc62e86990bb2 0x9c403583ff178a 0x2fc21f84e51756 0x70c0cf84d1142a) (w 0x12946a28b4d0c76 0x138c0138043095a 0xfd466140bf876a 0x10820e1c3b715e2)))) (q (q (q (w 0x145c27e443f8a52 0x1d8c2ec876f18ba 0xffc5fd8bff08e6 0x70450a843f0c76) (w 0x10c2a8802715e2 0x14ec6a9443f8aa6 0x154e35688b28907 0x351421f85670385)) (q (w 0x2fc02180270906 0x10fe57d819f833e 0x9c21f853b1af1 0x15c47e7419f833e) (w 0x188c01c80bf004e 0x248a21fc3f5033e 0x1c5434146b38d5a 0xe421f86b30b4a))) (q (q (w 0x67c34d8ab10c46 0x33a21fc619004e 0x8644a140cf8782 0x154406781c10b12) (w 0xedc1f783f50086 0x28541388553017e 0x188c01c8b5b15e2 0x2df450840cf833e)) (q (w 0x10c2a88fa50132 0xedc65780ce8383 0x7045ad882d017e 0x33e0cf86230072) (w 0x9c605f8caf076d 0x41c19e83891509 0x2d6c4168af1142a 0xcf60cf86230072))))))) (q (q (q (q (q (q (w 0x9c419e838d1421 0x15540e681c1019e 0xe4013843f0bf6 0x33e356819f0c46) (w 0x169434d82831651 0x26ac7b38a071542 0x33c6498fcf0bde 0x188c01c8027017e)) (q (w 0xe2c0ce40cf833e 0xa5c04c825b1422 0x16fc3cf87090536 0x17642ab829f0432) (w 0x12a40e18a410b12 0xffc1f783f5017e 0x14ec03585290c76 0x9c06789d31926))) (q (q (w 0x67c31180390aa2 0x320c4cd406b8086 0x324c1fa806b0ac6 0x33c4e985291d4a) (w 0x1ae01380bf033e 0x22ba05fc6af123d 0x1eec35780cf871a 0x13b40398107021a)) (q (w 0x1ac77184d90202 0x1eec0ea8700833b 0x13b4039838b0712 0x40425f876b0dce) (w 0x1abc0358ee309b2 0x11cc0ce825b0eb2 0x1ac77184d90202 0x7060ea8bc8833f)))) (q (q (q (w 0x2df45688393100d 0x67c35781c10f76 0x12fc3b587090dce 0x13640808473033a) (w 0xedc29d84ed00e6 0x1ac1868ee309c6 0xd541ca419d804e 0x35bc0e68f3d033f)) (q (w 0x138c1db80270a76 0x1ac5688ee3061a 0x1b9c5e487bb16fa 0x16fc0e6879f0e6e) (w 0x301c2ec85571ade 0x4040ce82791762 0x14ec276807309b2 0xc3477184e3076e))) (q (q (w 0xffc279802700d6 0x5241aa82fe833b 0x6142898f3d0eb2 0x2df456884d909de) (w 0xc341db80270a76 0x6160358ee309c6 0x1d543d08c690d61 0x1c0c3838d9d0eca)) (q (w 0x2514135815102aa 0xe0c17f8a811326 0x9c34287591efa 0x16e477184d90202) (w 0x1ac3b988d9111e 0x2ac434d838b06aa 0x6141fd843515ee 0x6743c58ad10116))))) (q (q (q (q (w 0x9c29d8b7d100e 0x3b8c271830d076e 0x6da0c2c6af00d6 0x11ac0a484bf13de) (w 0x70e21a8ce30a26 0x156405fc583017d 0x1d8c59787b70c5a 0x11ac24b84bf001a)) (q (w 0x2ec42b382790086 0x1a5433e86470b72 0x1cc08381d50386 0x4040c287bb09da) (w 0x14ec0ce878b09b2 0x9c18684e3076e 0x2fa138c06b1dc6 0x5244ee83b90782))) (q (q (w 0x159c33e827115da 0x7540e18bb10d2a 0x4040c287bb020e 0x14ec276807309b2) (w 0xc3477184e3076e 0x1ac0ce878b0b72 0x1abc47540bf804e 0x2645bb40438086)) (q (w 0x1cdc1ca418583aa 0x434067419d8ed6 0x2b4403a819d1756 0x1e2c0c287bb16fa) (w 0x1a6c13c8c9906aa 0x1abc49385f51762 0x13b403984d90202 0x3b8c27183b70a76)))) (q (q (q (w 0x10c05f8027061a 0x313c27f402780d6 0x1ae2fe8cd68087 0x6e2039c2271929) (w 0x10cc5c740bf810e 0x61601387b28203 0x89a0cec027061d 0xd540ce41c3804e)) (q (w 0x9e6113868084e3 0xa0e08281d51bc1 0xbfe30a82270f55 0x12fa186c3bf0aed) (w 0x1da440a433d820e 0xe5628e854c8727 0x1f8a1dfc02710f1 0x125e3b7843f804e))) (q (q (w 0x18cc254c7b7087d 0x1536013881489ff 0xb242a8c0270fa1 0x15de0ea8b3e8aa7) (w 0x1a8a31dc7690989 0x27d434546818e36 0x1ace01388888d07 0x20f236fc7690a99)) (q (w 0x12ec22946e183a2 0x1ca380c755037a 0x18c43f147078552 0x140c2018f428c63) (w 0xeec3b7851b0a32 0x1f4c3f18b470786 0x15a4444440387fe 0x7f42e247598ade)))))) (q (q (q (q (q (w 0xe7c201476383f2 0x1d8c23987d30eb2 0x100e1ff87e3156a 0x140c0de84470989) (w 0x1d8e01386a08eb3 0x21723b3c9b50fcd 0x1dae79580290716 0x3d323b9cb090fcd)) (q (w 0x1b242a647878a7a 0x1d323cfc1b70f17 0x1e743f347bb853e 0x176c35386828f7b) (w 0x1f4e4b987e68d07 0x2742141c2a90505 0x9c4ba494383d2 0x25fe3b58072928b))) (q (q (w 0x275615489b7804e 0x116c22e840b1b91 0x27a6013870693bb 0x1aea4f5cf370369) (w 0xbb435d49ef81a6 0x267610a899c93ff 0x274a506c64717a1 0x8f42ce4a1198b6)) (q (w 0x284e0f78e428b3b 0x16344bcc22712f1 0x22042d289aa942b 0x17bc34b837706f6) (w 0xa7c2c6894e944b 0x187430c88ff129f 0x28943238bcf14ab 0x4242b2876b004e)))) (q (q (q (w 0x275447d85670bde 0x18744a78618944b 0x22043338a54929f 0x1a5c32380270ed6) (w 0xddc4ea88fb0bde 0x2852333c1091102 0xa7c4bf4a15804e 0x2854530c61f14ab)) (q (w 0x275447d88ff1cee 0xe7250ac027144a 0xa7c30f4a258ed6 0x28542d089b7936e) (w 0x28564ea88fb0aca 0x199a531ccb31879 0x3d9c4d582610492 0x275447d81091536))) (q (q (w 0x39dc4bc4667942a 0x329c165830494cb 0x24404b82a30542 0x148417582970af2) (w 0x16b450b88810446 0x22942c68a6511fe 0x1c2447e89d511f6 0x1f9c4b986a30e36)) (q (w 0x984533ca6111c2 0x275447d810904a6 0x199c5334a738cce 0x29cc4ea88fb0e0a) (w 0x189c1824a67942a 0x113c39f842d12a6 0x1a8c38d82911b42 0xef44bf88150eaa))))) (q (q (q (q (w 0xbac2bd85790936 0x16ac4408223076e 0x299447f85ad142e 0x233c43f88f50b1a) (w 0x23f44ea88fb114a 0xef648087e712e6 0x126e30f829f0e45 0x199c3b58a67077a)) (q (w 0x23ec38288e10d46 0x175c1fd836d13aa 0x285453985cf0bb2 0x16ae14f8072877b) (w 0xffc5a386250b7d 0x3eb434c88f30a2e 0xedc4bc83770cd2 0x19942d188ff1102))) (q (q (w 0x17f47ba88f7142e 0x18742c685d90bf6 0x22940848a550c3e 0x23e447e89d511f6) (w 0xef43f3879d12e6 0x285c47f462591c2 0x22942c68a651eea 0x1f9c4b988fd13aa)) (q (w 0x23e435186250936 0x275447d876b077a 0x275453088fa877b 0x39dc78386968937) (w 0x18963b5894f0c8e 0xddc3348a110d31 0x185c53285fd1102 0x16942c681090c4a)))) (q (q (q (w 0x23ec24d85a111fe 0x17ec532461793aa 0x23fc30b83b70c4a 0x4242d285a30b42) (w 0x126c2c689d511f6 0x23e43e98f748c2f 0x1c7454d462591fa 0x3c244ba46679ece)) (q (w 0x28c22e4669914a 0x148477981b88e3b 0x366408781b68e7f 0x217439f80931ec2) (w 0x36846ca86ef0e3a 0x1ff42f9888105d6 0xa7c15382a10c3a 0x299447f85ad0cd2))) (q (q (w 0x1dac467887f11ea 0x1b9c2dc8109065a 0x15ec1dc8b3711e6 0x199c1de87e712e6) (w 0x163431286a30e12 0x23dc45282230936 0x275447d8a150c2e 0xffc3b943bd804e)) (q (w 0x17ce3b5894e8937 0x185e1db85af14c1 0x23fa312c6810609 0x339c72486470be6) (w 0x275447d837b0bfa 0x199e0848027077a 0x23fc2f985fb0c2d 0x198432c865f1102)))))))) (q (q (q (q (q (q (q (w 0xef44ea88fb0c8e 0x12522f9c667004e 0x3a6253850701d2 0x9a400885290929) (w 0x190425380e906a6 0x17bc1de86990cce 0x23ec08485f30d2e 0x26dc47d40e993aa)) (q (w 0x1a644e985af13aa 0x22044ea88fb0be6 0xef408480e905b2 0x3a63b582710cce) (w 0xb4c2ae86fd0e19 0xc14184857901a6 0x1dac36642698446 0x9c60748901004e))) (q (q (w 0x36d43fe87c31edd 0x9c3b58271107e 0x1ecc77b87d084e3 0x31241ce8da110fa) (w 0x7c32a83ae892b 0xc1c184867700a6 0x27844a581b70376 0x125439687310dba)) (q (w 0xe2c42e82710496 0x1dac467887f11ea 0xef4311832d114a 0x4240748901004e) (w 0x6e2138c8ff0b1a 0x36541ce43af8ea2 0xb4c3c7870b0e6e 0xc2418280d304d2)))) (q (q (q (w 0x155c59642698446 0xe6413087050e5a 0x1dac175836b1102 0x3da42ae42d3804e) (w 0x25cc3968579073a 0xb4c134871713c2 0xcb43b5887f11ea 0x9a62dc8223004e)) (q (w 0x285a078c41101e1 0x163413885ad04d2 0xef431180e91202 0x42445289d511f6) (w 0x9a615e830481d3 0xb4e1de88a50c7e 0x289415387470ff9 0x23ec01385ad1102))) (q (q (w 0xe2c125449593aa 0xb4c32d8494894f 0x3704351872d0e36 0x88c0748563044e) (w 0x42401383bd114a 0x9c450b88fb0b42 0x9c52a40e993aa 0x9c601386a28213)) (q (w 0x23ea169c2a70e45 0x42407489d50c3e 0x426507886a81d3 0x17521dec3ff0a05) (w 0x125623987710eca 0x115a283c9f50d1d 0xd3432045af8866 0x185e7528c5c8be7))))) (q (q (q (q (w 0x22cc3558a991155 0x19a63b388348ccf 0x19de39687c516c1 0x1a060ac835b12ed) (w 0x77437ec35b0ec5 0xf044f888148e7f 0x1dce01387328ee3 0x6c13982f114d9)) (q (w 0xe74066813d0476 0x141a00dc1bb027e 0x19244a940cd86ba 0x4fe5ab84bc827b) (w 0x116c22e83ef1a49 0xbc62ac891e8477 0x1442114c4d70451 0x2262283c50d1cc2))) (q (q (w 0x6c1cc47c383a2 0x4b409987788037 0x1ef63de85c48fa7 0x2bc2618f3510bd) (w 0x20d63a6886a8ffb 0x1b9441b83710d41 0x1ec441a46e5804e 0x1ca372c6e5004e)) (q (w 0x13b4372483f804e 0x83410582ba8dcb 0xaee2758538841b 0x14e60da84eb15c9) (w 0x1b943b487fd13f1 0x1b9626d8027102a 0x17423fec1d1185d 0xad465c82670afe)))) (q (q (q (w 0x86406e83188ba3 0x1c2408f829b028e 0x174410686a30dca 0x31ac013829f0052) (w 0x2852106c3b909b6 0x83468383890dca 0x2ed46358d3d0772 0x36d429c82bb053e)) (q (w 0x10e426d8bc509d6 0x28404081b516b6 0x2ee05180bb013a 0x24ac42387fd1251) (w 0x836483892d10ca 0x21ac43685bb0279 0x1dac239854709fa 0xa6441f84dd0bca))) (q (q (w 0x2054384876f0ed2 0x9c10686a30fc6 0xdc44d2413d8a2e 0x16ee013820d9062) (w 0x175411083eb16ad 0xe2441b89650f62 0x20543b481d11072 0x1ccc4a58f2d03ee)) (q (w 0x264c12e81d1109a 0x1a8c384829b0532 0x74442645d1804e 0x13e62e884f88dcb) (w 0x1daa2ddc5bb10d9 0x20fc27cc4dd09f2 0x2ec27684db0b76 0x36d429c829f13a2)))))) (q (q (q (q (q (w 0x28c0408b5b084a 0x211c0e8883e8177 0x3df416e88ae8b77 0x974235813f0b32) (w 0x130c30c81f70046 0x163414d8299097a 0x259438487690ade 0x1ec435188150fc2)) (q (w 0x20fc26e876b0dca 0x136c01384570772 0x136c09e85bb09da 0x1da42a3413d89da) (w 0x13742f2876b0ede 0x31ac41f87e3102a 0x136c013813d176a 0x4f621c84250a2e))) (q (q (w 0xbf409e820d10d9 0x274404080a30176 0x36d429c82bb053e 0x2d6c2768bc5004e) (w 0x2ee15d845b036a 0x4f648481631189 0x1a8a09fc5170199 0x9c3de420d972e)) (q (w 0x1e2216ec25b0577 0xb2443c45bb804e 0x17964e48bd68ba3 0xe841d285bf11ad) (w 0x1ff601389648f13 0x31473d81e7071d 0x25c243fc61f0186 0x21fc14f8881804e)))) (q (q (q (w 0x24da43fc8b10446 0x21a4452c99f1462 0x242c1db887f071a 0x27e478c840f00ca) (w 0x231c1e583d908b6 0x103e22e83d71242 0x170c2ec85ab0c39 0x22941db487f84b6)) (q (w 0x24a47c48cbd1216 0x9c21f8ab510fe 0xfec4fc838d10d2 0x231c2b283cb08b6) (w 0x187a43fc45d07ae 0x2b7c2bd858d0b56 0x22c411180270e66 0x24841dc89f910fe))) (q (q (w 0x103a43fc45d07ae 0x159443f8d151fca 0x103e463845d07ae 0x2f441db8acf1269) (w 0x1a6434d8647086a 0xd5451789370a86 0x1ccc4d189631296 0x103c49788c7004e)) (q (w 0x24844fc845b0796 0xa12207c45d07ae 0x163428542858be2 0x9c4fc874d12ca) (w 0x79413c884a8a17 0xe2c46389f91ade 0x9e62858935004e 0x20242ec813f16f9))))) (q (q (q (q (w 0xf8414f82a70c3a 0x231c4fc8279126e 0x1ca09fc0270716 0xaa413cc02713f2) (w 0x4fe09f892f0a17 0x21fe34d827d0b9d 0x242a452c3570411 0x4fc434816304c6)) (q (w 0xb447cf899091e7 0x21e4373811106ae 0x96c35189df12ee 0x351243cc163004e) (w 0x23f443c89291a6a 0xc0444988db081e 0x24bc4cf8937071e 0x4fc43488c70a16))) (q (q (w 0x1d444c8440f93f2 0x27e420780810ea3 0x9c463813f10d2 0x24dc28b89bc881f) (w 0x26ac6d7829f0bb2 0x15fc3ae861f0c32 0x2cdc20b85650142 0x3c644638f8904c6)) (q (w 0x280c6cf8d948ebb 0x1ecc14e81b90046 0x89c396825b1326 0x9c35186e70e12) (w 0x24dc6598ab08047 0x22341f088951096 0x319414f82b7056a 0xfec2e185d90c3a)))) (q (q (q (w 0x8c040845b08ba 0x24a412d87e3156a 0x236c207890b0eba 0x21a44fc8893122e) (w 0x24bc01388c7027e 0x21c01142b78a16 0x224c48b88db1252 0x231c09f886913f2)) (q (w 0x1a3a207c2b71012 0x319449b85d906ba 0x343428b853508ae 0x53420b884b0a26) (w 0x26440dc890b0292 0x9c09f886913f2 0x1cbc4fe872d0dba 0x1d7609f8869010e))) (q (q (w 0xebc09f808710d1 0x4fc43489f911e6 0xadc404840f004e 0x15947e84879918e) (w 0x1a6c2a181531582 0x24dc42583550bde 0xa9c6af84130736 0x231c09f886913f2)) (q (w 0x1d7443c8081004e 0x231c15b8809081e 0x14420a9c50b125e 0x290467b8cb3094a) (w 0x242c0a4814d1096 0x1c8c53e81b9053e 0x27e404c86a30dce 0x24bc013813f10d2))))))) (q (q (q (q (q (q (w 0x26401142b791da 0x54c47682b71252 0x224c48b88db0a16 0x231c09f886913f2) (w 0x54e20b8d128047 0xade7b382491355 0x103e29f81ef0aa9 0x104e0a383f715d5)) (q (w 0x142e27284eb1a21 0x1dc23aec09908a5 0x9c2d94879804e 0x1e661548798911b) (w 0x211440183710dd5 0x153244ac027124a 0xaa449948c793e2 0x23de04c886291e7))) (q (q (w 0xe0b180030371 0xc6e18d865d1e39 0x80247cc10d0985 0x17943e7420181ce) (w 0x27b402785548bcb 0x1f3e23584bc809f 0x216a47fc0271349 0x9c61649019fc2)) (q (w 0x2486383892e9217 0x158a49ac5311a15 0x16066f4848b0b02 0x254e32f84850c81) (w 0x18f228fc51f1441 0x98438249758cb2 0x25fe1da8bec8e0b 0x33124c8c5311aa5)))) (q (q (q (w 0x1abc76a49a58d52 0x26f629f8af6936f 0x25b23c3c1f10f0d 0x289c5b5496d8872) (w 0x21651380849393 0x2ea2a5c51d0a95 0x1ab415740bb83e6 0x73e0e789c0855f)) (q (w 0x1d02307c3b10c1d 0x15ac2ce47418d5e 0xa0e35782828b3b 0x147a285c4ed0a15) (w 0xe8c33f451f8016 0x27063558f028cff 0x253a128c2511371 0x28c22d46ad8d5a))) (q (q (w 0xe6e013839a929f 0x1d024dcc6ab137d 0x1aa4066474183ae 0x8a626c8228819b) (w 0x6e2128c67304a1 0x1aa604382a7128e 0x251e0b580531945 0x26fe1bd83771d09)) (q (w 0x275634c84391c91 0x1442501c2a10b39 0x38521a1c3430d26 0x379a019ce030066) (w 0x3914289436586ca 0x6ea30bc5290c2e 0x22c4034a0f81f6 0x285e36481ce942b))))) (q (q (q (q (w 0x18624fac9f50d19 0xdb42f8861d1ee6 0x208408288a6944b 0xa2614481a4944f) (w 0x216c47181631171 0xef60b183bc945f 0x256e4ad8f9d0371 0x28c624782e10c89)) (q (w 0x21aa31cc639121d 0x30ea4acc86312b2 0x88c3124a55944a 0x23aa312c825102e) (w 0x3b2530c8670132 0xdc446541218242 0x39ba515ca2b1072 0x19dc4994a658cc2))) (q (q (w 0x1244170864094cf 0x29b61e084bc85c3 0x175a539c079034d 0x2bba53bc5cd1f56) (w 0x9c2e84a7989ae 0x22ac08c88629503 0x12b62568d74951b 0x12fc455810d1049)) (q (w 0x11ac25f4a6d94da 0xfce32e83f29527 0x2b44350465d94ee 0x2a661be86c2952f) (w 0x1dc254ece3b0b81 0x15523b8c85d0496 0x2bc254fc4eb15ca 0x1b7c5d54aa3980a)))) (q (q (q (w 0xe601c81089553 0x219c0cc89fd087d 0x20c44e9886d0a2e 0x168425641099b36) (w 0x2abe1b8895c8333 0x1a3c1cb85d91e09 0x10fc11389fd0e5a 0x145c1b88109004e)) (q (w 0x366c41889d310da 0x13b436141099d36 0x274c1b8886c8d1f 0x1a22559cd9b1062) (w 0x1a9c1138ab30e5a 0x1a9e4e9886d10ce 0x21ac28b895d10d1 0x21b435381090332))) (q (q (w 0x11cc40f410993a6 0x21b41b881088333 0x4266cd883113a6 0x20c44368517155d) (w 0x21a44e9886b1b36 0x1fa467d885a903f 0x217c26c8d2510ba 0x21a4084886315ca)) (q (w 0x1f9a40fc027103e 0x3a5c559c55719d2 0x32e45db85cd0b1a 0xed421c84331a82) (w 0x274c01c886315ca 0x136442e881f0c46 0x27d255bcafb0212 0x145c55b864706e2)))))) (q (q (q (q (q (w 0xe46cd883110da 0x27d640f862313a6 0x20c457785d917ed 0xe44fa82270faa) (w 0x21b4084881f0c46 0xe628b8d9b13a6 0x1d3c26041098d4e 0xaac3f546a78b1e)) (q (w 0x9c51e474f8116 0x207e01387e68fd7 0x207a255c0270955 0xffc22749f592e6) (w 0xf042ac8ba0947b 0x53c75b8838956f 0x2b0255cceab117a 0xd6c41e4ac38bfa))) (q (q (w 0x1c0636487009593 0x2942565c25b12ed 0x1ffa528c5ef1786 0x75c3914acf83ae) (w 0x2b4e0138ad1100e 0x21121ccc0270731 0x2b6e424884d1176 0x21ac4338bd110c5)) (q (w 0x1ccc4a58adb03a2 0x219c0e8884895b7 0x1b1e01386c695bb 0x10fc2a687011475) (w 0x2f8a380c09907fe 0x32e45784a3b88ca 0x20b44f5880a95d7 0x2c160ed81dd1607)))) (q (q (q (w 0x1482583c00d1c79 0x3b62584c2590122 0x33bc25e4b0d8226 0x1ccc3b787650a06) (w 0x10bc2df4b0f8fc6 0x17dc43f442f884e 0xa161da82848bef 0x3f5a43fcf3b076d)) (q (w 0x15047b24b118ac2 0x10cc4e780f29627 0x2c5e2fd869b0a62 0x8c258ecbe501e5) (w 0x2c742458ae9190a 0x28fc74286610d32 0x168c6318ac30b12 0x2c5c1db8d4507a2))) (q (q (w 0x230c2ac88c0947f 0x2ba672588ac9587 0x351258bc25b1305 0x28dc1db4b1d9322) (w 0x366c57b4b1f99fa 0x1e563ca859e9643 0xae2595c0270ecd 0x257a15bcf67056e)) (q (w 0x148439985bd15be 0x1d9e1e0876708a6 0x6e2596c6fb04bd 0x3142597c1490f16) (w 0x1b9c2ff4b318916 0x6f259cc0270d46 0x314c61d4b438f16 0x8fc7574b458bde))))) (q (q (q (q (w 0x219a5abce371cbe 0x1fb25b0c80703ae 0x2d8e0ea81d71426 0xcae23984950655) (w 0x24f224acda70bc5 0x58c28145e38b1a 0x14425b2c473127b 0x21125b5c52b1e42)) (q (w 0x23d25b9c92506e2 0x15a448189171cfe 0x2b3c42f48f58ade 0x2b3e53a89589207) (w 0x2dd6403808710cd 0x21aa5bbcad100e5 0x25c25bcc82d03aa 0x27525bfc253053e))) (q (q (w 0x103468249d58cb2 0x2e0e44189329703 0x219c09e85771051 0x367c6ec8b3e970b) (w 0x223c43382a30542 0x1a8441488d9122a 0x2e1e35187371346 0x12fa5c4c5a11a99)) (q (w 0x112457d4b8b8ed2 0x6a41aa8a968893 0x9c18c82d701ee 0x138c22483890326) (w 0x2f4c0fa81cd0202 0x345c4824d071a 0x2e3c21b8f0d09da 0x35341ed822f15f6)))) (q (q (q (w 0x2bea017ca4d005e 0x2eb401785671a7a 0x2bf44e2402f87b6 0x153443e86c91572) (w 0x3e3459f40f7804e 0x2eda0c9c82f10da 0x3cec4f3824d89c6 0xd745d38b87053e)) (q (w 0x1cdc2a686c90032 0x2bea224c0270d46 0x18065c784e90c02 0x13a457d8d251831) (w 0x18045c38355171e 0x153436484490326 0xa401780270032 0x3dc42b401989da))) (q (q (w 0x6627680191d76 0x3de0e68f550d85 0x13641c684ed0032 0x640178b9e8033) (w 0x241200cc4d90712 0x2bd2017c863133e 0x1a42e941338266 0x13ac36140698836)) (q (w 0x29fc55c80428893 0x2c3a021c2bd05b6 0x3240a080ed08d6 0x10ec26e8ab9031a) (w 0xb7c2248b5b15ca 0x1dac0e680270712 0xc9c05d811f0a9e 0xe240c646018d86))))))))) (q (q (q (q (q (q (q (q (w 0x11cc0a0804301da 0x124c37284dd0192 0x13942768ae50876 0x1dac0e6844916b6) (w 0x152405d811f0a9e 0x145c19386c313d6 0x1b0c0da860113f2 0x7443bd4043864e)) (q (w 0x10405d80c6823f 0x19422d40418142 0x47c04e80bb018a 0x1b0c0e680430082) (w 0x10ec5ad4043864e 0x87468e411f836a 0x13045198cbb08c6 0x211456d88490782))) (q (q (w 0x20ec4198c6b15de 0x5063f389731486 0x5843ae8c691825 0x211c30d8e6b07fe) (w 0x1dd42a389f90282 0x2642a687550ed2 0x20f44198843004e 0x1b0c27686e509d6)) (q (w 0x21041c98baa8283 0x6364fc81cd153e 0x8c427c8b271089 0x11404089b91ce2) (w 0x31437284250552 0x47c2768b5b0192 0x73402084b5153e 0x10c28783270176)))) (q (q (q (w 0x63441e88310c12 0x1abc02188370232 0x63641e88310a1e 0x16da10ec2b300e5) (w 0x1f82127c3f9049e 0xe5c3d287430ca6 0x18442cc82270e5a 0x1a2a159c2270f56)) (q (w 0x21321c9c3970c1a 0x35a42e743f98f9a 0x5bc04d81ca8877 0x37c42668de48137) (w 0x3a1c7428e3682df 0x380c6918d8e8893 0x328469244639bfe 0x3cc1eb845700ce))) (q (q (w 0x133618982668927 0x2d9a272cf25081a 0x294102848f0256 0x26a27cce15014e) (w 0x75c10e409b83c6 0x11b45a3421d804e 0x8cc2aa450f8a32 0x54e0a98f888467)) (q (w 0x1f9c3d9879d0c09 0x180608289e28a9f 0xdee1bd85fd0d35 0x8e45883890045) (w 0x26c2302c2a300e5 0x1abe0ef861b804e 0x1cb23bdc8091056 0x1b3442547a58386))))) (q (q (q (q (w 0x3d9c49b8f4f03e2 0x27e40138279053e 0x27e401389210ef6 0x36541b4830e84f3) (w 0x2a8c425814b0d62 0x6e407e810311fa 0x2642d981c10e46 0x21a416988090dce)) (q (w 0x224c46d8917027e 0x20ac4fc80270d46 0x1ecc148854e8b67 0x1b3408280228d9b) (w 0x24bc14f861d0bb2 0x16cc476870700e6 0x9e4494813f10d2 0x8e013882b13f2))) (q (q (w 0x24dc1b88db51095 0xca4187880913d6 0x9c113872d0046 0x2ec1ea402393f2) (w 0x3542814073836a 0x20543ba815d10fa 0xadc38a8e80827f 0xade013897684f3)) (q (w 0xf5623a81110eb1 0x35422d9c5170001 0xcc43e846cd8492 0xc3e013887d061e) (w 0xf7a198c3b116b1 0x58c0de43df83a6 0xb142388632837b 0x1e843d186b10dee)))) (q (q (q (w 0x8f430685ed1512 0xfac02b802104ea 0x1c246c8829d12e2 0x1edc3f389730d46) (w 0x15643de842b0fc6 0xb164a381b684eb 0x11c66888fb91175 0x2ee22f6c82d0c46)) (q (w 0x33fa306c6851566 0x1a6c52385d300d2 0x183441789d30bea 0x20942c785ed0046) (w 0x34f44e783b9098e 0x134457884d7081a 0x207426c882d0d56 0x2f1c2638d5a8bdb))) (q (q (w 0x2bc445d86470c7a 0x326c41484d70ac6 0x209426c882d103a 0x13644dc882c8c1b) (w 0x1bdc57788288def 0x2bc426b84d9086a 0x134424446f7904a 0x183437b845709b2)) (q (w 0x2e82244c563103a 0x1aac3f389730f96 0x183626c882d103a 0x20b45ac87cd105d) (w 0x10d462e882e8d57 0x22ec30686490866 0x8c2ac86ab1052 0x20b426b88250912)))))) (q (q (q (q (q (w 0x12264138af109b2 0x355c05e838d1441 0x3e546ff8f990aaa 0x136431185671bea) (w 0x102c70a843307ae 0x2bc440e8489139e 0xa7c0e687228c1b 0x1a8c2198f990aaa)) (q (w 0x207424489cf0816 0x283c5b346ab95e2 0x2f1c5118635039a 0x13e43b68811105e) (w 0x1aac4148d270aae 0x1a8c3f386e70f3a 0xf5c41384d709b2 0x3854040843507f6))) (q (q (w 0x20742688489139e 0x9c306802315e2 0x12dc2f688288913 0x122626c881d0912) (w 0x3cc26c85b11059 0x20947e184890882 0x20b4238802289f3 0x209426884d709f2)) (q (w 0x17c453c447189b2 0x2bc426c84711052 0x15540e687ba88e3 0x17c430e84d9105a) (w 0x19244bc44f995e2 0x20bc24986a50046 0x163427c89d315ca 0x20b457884d71972)))) (q (q (q (w 0x8a27cc47109b2 0x20bc4078c91155e 0x274c6cd8ae50872 0x1f3401145b18a2e) (w 0x319a2f6c4d9105a 0x1a142f68d83098e 0x11c426884d709b2 0x105467f44f989f2)) (q (w 0x15842e68a070bee 0x20bc68885f50d36 0x11c42d884d109f2 0x136441684890882) (w 0x220ac4d715e2 0x191c4e986991532 0x11c63e687e1105e 0x43238a990d31))) (q (q (w 0x9c4e984f98fc2 0x135c26c882d0716 0x122c2f98a528b63 0x2d8c16945cd9c66) (w 0x11a44078aa30fda 0x20bc351838b1022 0x122420a88270b62 0x2b942e645b1804e)) (q (w 0x1f8432385b11042 0xe2c01384710046 0x13644168af109ae 0x11c624484150882) (w 0x20a22d8c48b1939 0x1a0c345858d158a 0x16c401145cd8cea 0x20b42e686470c92))))) (q (q (q (q (w 0x135c572881909b2 0x1f543e286a30d96 0x10544138471044e 0x16c6238881906ba) (w 0x136430b848b1b9d 0x28ec3f645cd89ae 0x17642fd8aa31052 0xd541ad869b101e)) (q (w 0x2bc411387ab1596 0x11c440c8489104e 0x52426b8ae5082a 0x9c2d8882f0b9a) (w 0x2e54000882c8b63 0x173626b89d309b2 0x3a444078aa30fd9 0x209c244825b0a96))) (q (q (w 0x136441686a5082a 0x11c440c854b86ba 0x173441785b11042 0x25722f6c555039a) (w 0x124c407802306ce 0x135c2f685171b36 0x11c440c84d9105a 0x11c62e6882f0b62)) (q (w 0x1a6a2d8c6490d05 0x26e44144347868e 0x209426c882d0bdb 0x127434645f388e2) (w 0x18bc1618b9306ba 0x1f543dc867506ca 0x89c39988890f8a 0xcc441786a50c92)))) (q (q (q (w 0x206c40980230ab2 0xd964168825084a 0xd7434585d914f1 0x89c3ea85f30d4a) (w 0x20b423888190d4a 0x7342a5460d89b2 0x3bc41080f30aaa 0x1104417860d0c8e)) (q (w 0x17cc40c83650ac6 0x1054413848908e2 0x2bc419884d915e2 0x3be2f984d908e2) (w 0x20b441786a50fc1 0x18921b2c4d90b9a 0x8c5b8863f057a 0x1a941b286470c92))) (q (q (w 0x158c07785cd105e 0x1364416841508e2 0xd9615387ec81df 0x17bc6498b1b09e1) (w 0x11c624b8e6a882b 0x25c2244cb230045 0x26a24bc9770722 0x2754011409b8272)) (q (w 0x117403c8db68a97 0xb247118e128b9b 0x3362ec80cc8be7 0x228a306cde90045) (w 0x22ba044c7f50112 0x48a30bc829021a 0x3a942aa41238a52 0x1a8e08280ee8c4b))))))) (q (q (q (q (q (q (w 0x17ec62546a58496 0x14a428846ab8762 0x191632280228def 0x191201ec03d0045) (w 0x18ae23585570c56 0x8a383cc910045 0x2640de4759935a 0x1dee3518eb4837b)) (q (w 0x9c23a7c4650e9d 0x2c1c01147a38e36 0x48e29d81228f67 0x23144c68add0d41) (w 0x4240da46a1804e 0x1ef627583270f77 0x16644b247cb8d86 0x1a1c1594599804e))) (q (q (w 0xe444e087e10b36 0x89c3d587331296 0x9c1cb459b804e 0x342432a87e0872f) (w 0x32ac28c8743072e 0x1cb43ea85990b36 0x20cc41d8843044e 0x137401381d115ba)) (q (w 0x2d6c2a48425153e 0x7343e586e513d6 0x89e34786c3064e 0x5022cdc6630f75) (w 0x109421c861d0176 0x6d428b8d2516b6 0x213c26e876b0cc6 0x7444f58a9f09b6)))) (q (q (q (w 0x89c36181cd0f96 0x2641d74141864e 0x267c45c43af804e 0x200a331c8f111c6) (w 0x157c42b473383ae 0x9c34447bb90da 0xbfe01382fe8d13 0x1f463f881d50fd9)) (q (w 0x1f440ef81d71021 0x7ec0fb8a688fa3 0x395c49347e383f2 0x11cc32488888fcf) (w 0x10042814809804e 0x5741ea481582c2 0xb2414a820c87ab 0x3aa2106c0270ba2))) (q (q (w 0x23aa2e8c6d30116 0x281c011482b942a 0xfce2b083f29097 0xba2245c48b0045) (w 0xb5c01142e98c46 0xb6616c802285af 0x8a330c6610045 0x18f4011463f8c7e)) (q (w 0x190632080228c7b 0x8a2b0c5610045 0x188c2b34869932e 0x18de31b80228acf) (w 0xe7231ac6350045 0x188c173439d804e 0x196632c802285cf 0x19e232fc65f0045))))) (q (q (q (q (w 0x9c33d4679804e 0x19d601386748cf7 0x8a240c4810045 0x12440114485890a) (w 0x123e24780228923 0x1842309c0270c25 0x9c3454611804e 0x1a36013868c8d17)) (q (w 0x8a172c62305c9 0xb7c011465b8cb6 0x1856013861485bf 0x1ea239ac0270e69) (w 0x188c2b247a98c46 0x21f65a080228acb 0x8a444cb350045 0x2ec401148939772))) (q (q (w 0x1f7e01387de9163 0x1ec245dcbc30045 0x25fc01147b1804e 0x238e633802291b7) (w 0x8a476cc6d0045 0x9c3f048fd92aa 0x245e59980228fc3 0x2212490cbdf0045)) (q (w 0x31ac0114885804e 0x108631184209253 0x13ba497cce50045 0x266c01144ef8c46) (w 0x251e6998022926f 0x1fa24aac6231931 0x188c62e47e9804e 0x25c66c1802292cb)))) (q (q (q (w 0x8a4bbcda50045 0x9c6cf49799b4e 0x190e321802292ff 0x29ea4cbccc70045) (w 0x37bc011499b804e 0xc8e1918022935b 0x8a4d8cc350045 0x9c6f949c19b82)) (q (w 0x27566df8022938b 0xd424f2c62313c9 0x32840114351804e 0x27e6555802293cf) (w 0x8a502ca050045 0x2ea40114a079ac6 0x28563118e88941f 0x8a510cb710045))) (q (q (w 0x31c40114a239c92 0x19ae311866a9467 0x8a336c6230cd9 0x1b40114a4d9bca) (w 0x1c7e013871e80db 0x8a529c0271dad 0x3b2401146c58d8a 0x29e6768802294d3)) (q (w 0x8a3a9c0270ea5 0x287c0114a7194e2 0x29ee5d28022943f 0x8a53fcf2f0045) (w 0x188c6804325864a 0x2a6678580229513 0x3cb24b5c02712d5 0x9c1944aab804e)))))) (q (q (q (q (q (w 0x1bae01386ea8653 0x39a24c4c0271311 0x9c5044ab3804e 0x26ce01389b29413) (w 0x8a128c62304a1 0x3f0c0114ac59696 0x2bd60138d8c95b7 0x3f42583ccdb0045)) (q (w 0x9c4ef4b0f8c46 0x25b6311896c93bf 0x37d24c8c6231321 0x3f4c0114b1b8c46) (w 0x2cce3118d309647 0x8a23ec62308f9 0x3cc0114b359fae 0x1486013852081e7))) (q (q (w 0x8a0abc1570045 0x9c3c94b419f8a 0x8c01383948f27 0x1e163118784872b) (w 0x1c8a241c6230905 0x3de40114723804e 0x1cee013873a968f 0x8a5a5cc070045)) (q (w 0x25d4011403b8076 0x2d66675802292eb 0x22623e1c0270f85 0x9c00d4899804e) (w 0x2c9e59380228037 0x126a201c0270805 0x188c685449b804e 0x19a6013866896e3)))) (q (q (q (w 0x24d218dc31b0045 0x188c6a749358c46 0x16062c08022970f 0x18c2285c6230a15) (w 0x254c0114631804e 0x1aa601386a892a7 0x1ed25c4cd2f0045 0x294401147b58c46)) (q (w 0x2996532802294a3 0x1a0254bc027152d 0x9c3b84681804e 0x1a9e01386a68ee3) (w 0x287251dc0271475 0x9c4ac4a1d804e 0x1d46013875092b3 0x8a0ccc0270331))) (q (q (w 0xb840114a319462 0x197632e802285c3 0x8a584c0271611 0x28fc01144938926) (w 0x16ae01385aa947f 0x1812589cb130045 0x9c5654605804e 0x2c4658880229597)) (q (w 0x2dda24ac4950045 0x9c3b34b77804e 0x9e631182788ecf 0x8a47ac62311e9) (w 0x188c5b5416f82de 0x2dfe0138b7e96d7 0xe4a567c027159d 0x9c1694393804e))))) (q (q (q (q (w 0xace01382b285a7 0x143a44ec0271139 0x188c58e450f804e 0x153e013854e8c47) (w 0x4fa58ecb310045 0x9c4d4413f804e 0x9d601382749353 0x8a27cc02709f1)) (q (w 0x9c24b4b319e96 0x8e1f98022804f 0x6721f9c98d1189 0x1474238449786b6) (w 0x2636324867488e3 0x2a525c7ca2b0339 0x2a5634d86990bf6 0x2e5e40f85591e21))) (q (q (w 0x22f25ccc70904e1 0x29ea24dc8b90936 0x23025cdc31b0ac6 0x18c25cec8c306a2) (w 0x1b2c161896905e6 0x3dd444f496984e2 0x22ba5d2c8c31182 0xb2450e4ba98aa6)) (q (w 0x2ec632387e0975f 0x1f3445a4bb98c82 0x2abc45a4bc19166 0x145c26c88b31d4a) (w 0x1f344594aaf906e 0x2f0c00088b49787 0x20dc26d80ef03b6 0x2abe26c88b3155e)))) (q (q (q (w 0x10825e3c2530575 0x13ba210cb4d094a 0x2f461da84110a62 0x205c5e9c9eb0fe9) (w 0x228a5eac1db03ba 0x176421a8a3b08ae 0x1fd42418965115e 0x13ac5ad89eb13a6)) (q (w 0xee40e187ab09da 0x3a42a68769015e 0x2eac2538aaf114e 0x3a4453854d0ed2) (w 0x226444f44a7955e 0x2f540e1872d094e 0x129427744a7906e 0x445944ef8a1a))) (q (q (w 0xe6a286c4a70a52 0xd543fa8bcf1b0e 0x228c34d81eb14da 0x13b4394896d0496) (w 0x15540e6850d15f6 0x1cb4253852909de 0x3a42a687690386 0x2abc07484bb155e)) (q (w 0x20dc0ed850c9477 0x25944b68b5b102e 0x14362538aaf0a52 0xd543fa80b50735) (w 0x7340f5844d08a6 0x27b412588a30d36 0x2bec276872912da 0x1cb43aa8a3b0a1a)))))))) (q (q (q (q (q (q (q (w 0x13bc1fd81c30a9a 0x2d655784a70a52 0x19f44638c751155 0x228c34a856710f2) (w 0x2bec394896d17a2 0x14a427780b50a1a 0x2d655780e9094e 0x22bc37e897f1a11)) (q (w 0x1d0c5438bcf113e 0x21e41dd88551156 0x2dc40a488a30f3e 0x21bc454851112da) (w 0x231c0e1872d1142 0x109425f846f08d6 0x149c276881703b6 0x1da45d588a715f6))) (q (q (w 0x20dc55780e90a9a 0x1fd415387c6894f 0x20dc2938b7d03b6 0x229c4428a0089df) (w 0x13b440b824b09de 0x1f5441b84a715f6 0x1b2c2a687750386 0x2abc05a88b504e2)) (q (w 0x2d605a88b51786 0x228a253c38b10a9 0x30fc1ef81491fb2 0x229c2358afd0fea) (w 0x1b243b48bab097e 0x3af429e88170a9a 0x136457d84ed01d2 0x215405a87cd1166)))) (q (q (q (w 0x20422e808887bf 0x215446381850772 0x136407480b515fa 0x2bf475e87f503a6) (w 0x205c05a885509b2 0x14440a485768113 0xcf45d5846b114e 0x3af42a686c90ed2)) (q (w 0x205c29f885501d2 0x13be05a83df116a 0x22cc286c53f0001 0x2a8c3fa81d30112) (w 0x2d41ef88b509de 0x22d4207881710aa 0x269a044c0b507be 0x2bdc04441d383ca))) (q (q (w 0x3d545e043df816a 0x2240f283df0a7e 0x76c41b4089816a 0x2f4a05ac8170a7e) (w 0x20da05ac0b503ba 0x2d65ca80b50a7e 0xe2c44f80890729 0x205c29c88a7116a)) (q (w 0x2d40e8885503b6 0xf7e41b81dd0fea 0x1902207c78716b5 0x1e45ad44ef81ce) (w 0x1e1e2af8a008e53 0x25965ca8ee707bd 0x2152500c2bd0c81 0x205c1ef81d515ee))))) (q (q (q (q (w 0x1e1c45a4a3b92ca 0x205c0ea8855016a 0x3294457478792ca 0xa7c1c88cab1dea) (w 0x228443788a90f0e 0x1f5445980b5116a 0xfd427481c30e5a 0x28ec28b8d9b07ce)) (q (w 0x58400d40b587be 0x21bc4548107167e 0x129c1efc0b51142 0x114c62b850087eb) (w 0x11d407d810b1692 0xf0443c885508da 0x21bc45483df14da 0x70c368872d102e))) (q (q (w 0x1dd43b487550d92 0x612085c8ab0a9a 0x1c7404088550496 0x125408588a308ba) (w 0x277a1efc0e9016a 0x11b605a88550496 0x42c1998cad115d 0x26c211894f1146)) (q (w 0xf7c45680e908da 0x14ac453853f116a 0x145c7d983e707de 0x2bf460280890aaa) (w 0x26e0f88db51546 0x1cb407483f5102d 0x153436481c30da2 0x2a8c2aa852b114e)))) (q (q (q (w 0x26c44f81f11b6a 0x42e0a4879e8137 0x26c3fa80b50c35 0xcce2088b408137) (w 0xf7e39789fd0d15 0x1f841facb051099 0x1a6c34b86470a7e 0x11b622587150bfa)) (q (w 0x2512253cc6518c1 0x4643cf4715810e 0x20f424b88b88f0f 0x17f42d5861c892f) (w 0xa8c710446d88da 0x28ee27080e892cb 0x202a536c29f0ec5 0x53c1d74aaf8c36))) (q (q (w 0x8345a14af783a2 0x2c161c680b4841b 0x20725b8c3910be5 0x192c27e88131692) (w 0x44c08d810d0ad6 0x2aa43fe87e10eea 0x72a27ec4730a9a 0x1fc060813900c2)) (q (w 0x18405184fc80c3 0x19cc7d983e70602 0x73457d83f507ee 0x2c143b580490d86) (w 0x274c2658af10d86 0x14fc28b85290a76 0x38c53440619e6e 0x1fe4d6860d166a)))))) (q (q (q (q (q (w 0x149c671834715d9 0x122c26c8af11126 0x1fc09cc9770c1a 0xf7456d8562868f) (w 0xd1c24584cf07cf 0x4bc3cf88548997 0x52426580fb016a 0x19d2265c48b0a22)) (q (w 0x252c22685bf0c16 0x1cb43988a0b1492 0x22bc26c88b31132 0xf8c456857f0c32) (w 0x338c20584111146 0xfbc32384af076e 0x133c41b86410772 0x3844cb80e7113e))) (q (q (w 0x1bc26588711532 0x2d45a0851107f6 0xd1e1a385570916 0xd1a1f1c6471401) (w 0x5341d7434795ae 0x227c05a809b106e 0x132e0068df0889b 0x11be23784a10d65)) (q (w 0x1082186c3ed0619 0xbdc17243ed98c6 0x13f631d854c8843 0x39b2305c5db172d) (w 0xd5447f463b8a56 0xaae15587148c97 0x1c563b98765097d 0x260422b487188d6)))) (q (q (q (w 0x7540c2405f80be 0x26b656982709303 0xa2500c9e91189 0x11ac07d83890e2a) (w 0x2b441cd4a0b8992 0x3ec38a80e89493 0x24fa505ca0b08d6 0x219a59ac9331f2e)) (q (w 0x13245054b4993d2 0x2f062828c389417 0x377a37ec2a70df9 0x174644082710ba2) (w 0x16ec358835f06c5 0x2ebc164815502a2 0xc220a8c21b0442 0x14c457d4155821a))) (q (q (w 0xd8e263806286bf 0x14c646781190e41 0x22dc1d283a105b9 0x1c861c5885885bb) (w 0x2f3a5e1cd3909a5 0x10fc55a87890bb2 0x16343fe4bd18b72 0x17645e888dd0c32)) (q (w 0x16e421f8ab50f12 0x2f5608c84fc97a3 0x2f5e65981750349 0x2f761ce829f1ecd) (w 0x2a961d183a51549 0x2f7e2b08cbd0929 0x1d725f0c3d7166d 0xe8449e4be39656))))) (q (q (q (q (w 0x12a4552493d8746 0xe841cf8be28953 0xe8c1cf8bd4954b 0x2f5425c88ce97ab) (w 0x23325eacbd111ae 0x2f565ea8be3954a 0x2b441d4be58e42 0x245c44481a911a2)) (q (w 0xedc17180dd01ce 0x9fc5128a0711be 0x94c10a846d04fa 0x212c2538b570752) (w 0x22dc2b083010742 0x2b65e888d717ca 0x235c05685f10929 0x22da056c4a917a2))) (q (q (w 0x2f5442c80ad0716 0xe9432486b2815b 0x2cac229427d8746 0x129e25488b684ff) (w 0xe7c11189f50af9 0x2b441dc8d5074a 0x196e32d83b6815b 0x245e1d2839f1515)) (q (w 0xdf44d1838b044d 0x89e46c8a2306aa 0xa6c18481b10e41 0x1c8605688d90552) (w 0x7543fc89eb1035 0xe2c42c881b83ae 0x237c11388dd1342 0x1e742df876d0bb2)))) (q (q (q (w 0x23641d283a1103e 0x192c34b4227815a 0x16fc3b685d911be 0x1acc40f86470f3a) (w 0xe8c1d283a1044e 0x89e05688d90552 0x268432380610d31 0x23641d183a50d66)) (q (w 0x237c32588dd015a 0x236415488dd04fa 0x1364298464b815a 0xe2c42c87730eca) (w 0x1c844c345318c96 0x1e3c39b87090e36 0xe941cf82231742 0x19d2325c0ad11b2))) (q (q (w 0x1634179861112a2 0x86410d8b270d72 0x2b446c887711a6 0x8fc12080c685e7) (w 0x16343fc8b27196a 0x290c30986110166 0x1c8414d87170102 0x2b446c82a90602)) (q (w 0x212c2ec81cd0ac2 0x27fa120c64b11aa 0x26ec3d58305054a 0xbcc120870312ae) (w 0x212c12f85d90dde 0x21dc469825304de 0xaa41968007000a 0x192c46a80ad11b2))))))) (q (q (q (w 0x191c33c400591ae 0x158418282bd0c7e 0x19ea003c9bb1296 0x1c10c8b270b1a) (w 0x90638180079296 0x1fe2179c94b0cf5 0x1eb430a80b3018e 0x1634127824905e6)) (q (w 0x8640408b271c4e 0x1412082970532 0x158405688d90552 0x235c46e864b11aa) (w 0x1c3984005839a 0x23641548005072e 0x237432588d5015a 0x236433989a111ae))) (q (w 0x9845944005815a 0x16a430885d91096 0x1e2b089c10b1a 0x8641088efd1101) (w 0xc940038b27196a 0x70c3d5800511ba 0x2b446c82a90602 0x2c8d70ac2))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139102985855008),(1,2312459644815663473045341129138190),(2,8523237997863408001079),(4,14794586003383372562438),(7,98967590600839),(9,8855279415932480438384),(10,626446022704158281875865084041),(11,131952066560058),(12,136903090692231),(13,435608955238972840954431149745904334061578),(17,1121525515335147634),(19,265735470309449754),(20,14362820694),(21,1396179110094872614),(23,69521278119894782356971552),(25,1040455773166624950),(28,1085489019654225950),(29,616562451916671906465533198450),(30,8634062631926278717554),(31,995415378242396298),(32,932333094064758919),(33,7637776292119451017247),(36,85772108693537),(37,455612715245090992391564951686),(39,139104395845792),(47,968390482010357899),(48,139103052914721),(49,126458200121478),(51,8634116679520659103951),(52,129758144356491),(53,1139543211641249949),(54,986406527370879090),(57,132505043935377),(58,1080947483117223969),(59,1139531116342124698),(61,1292580927314640918),(62,111611974123661),(63,8338914727845095194738),(66,990912328639283339),(68,12214755382),(77,12215099446),(86,16173785143),(87,1540294300586926150),(90,12214255649),(92,1139543210634190880),(93,113811332997265),(95,1288047087694594065),(102,130300517253179),(103,131952066560054),(116,14362787926),(119,14429650968),(120,8670960626971792859293),(121,995415378846400626),(123,136899802103841),(128,121509928083591),(132,121509457936414),(133,85214298890262),(143,10268844173),(144,64987511238522682488291475),(145,1139539364089143503),(146,8523328107792261324935),(153,968389382498607239),(155,963857191877664907),(156,1017933926738911346),(158,8855419042361449373723),(159,409868250168680467),(160,10604478497),(162,1058472370967855311),(168,2332742053813929896458838541090845),(169,1058470171944542394),(170,1396163716931960857),(171,8634067138824910782578),(178,122407096840672632358789126),(179,113813011087375),(181,1825580289944514897476308764278790),(183,4685796232327918672635962653196402),(188,7637843856559558606982),(190,129207314866379),(192,8671010166567827783815),(193,1058466873409265803),(194,17594266599438),(198,47758325767883441664434204),(199,9298240006262598221958),(201,5801393134317497642352485331558432),(203,8892398125847945208020),(204,36574286205931623916429337),(206,491552),(207,175934544412704),(218,14765203601),(219,1288047087694594070),(220,1288047087694594062),(221,1288047087694561294),(222,10551947481162623213590),(223,1121528813870399670),(224,1288077327485624345),(225,413),(231,708174245916458614943049252976),(233,14698143901),(236,32040297801453765893636102),(255,91819019944070),(256,806238351946498182),(257,98416089710726),(258,124804368777350),(259,837755302798901281),(260,14905419600110310195234),(261,92918531571846),(262,4243016879569862082582),(263,99515601338502),(267,194621209362531),(270,7583555601),(271,1396172513025007638),(275,102811518394423),(276,139103993290967),(280,100066833784966),(281,16711901344),(284,7302553858654636807934968194465862),(285,14832754830),(290,8486340029207381065789),(293,963870386419859479),(294,9187537021077988958408),(296,1135039062928728179),(303,10994736881380184383498),(305,129207314800782),(307,102266125508746),(308,170436315242534),(312,432),(314,168799163856272483143475468785030770507810),(316,9335169526511543910515),(318,68727597850691),(319,43435675926542),(321,508936997013020697),(322,9187564045424532250829),(323,136905372786861),(324,623988277582909994478114914452),(338,1657391190910009385),(341,508963386432938001),(343,1441218403963764753),(345,20771641885508445931559944649900884002),(347,32989308600346),(349,58830449360938),(354,26125345419253054536899987026500122338348176130054),(359,11289668611578937106450),(360,11289920813158069854226),(361,29058400273),(363,100617462112370),(364,102816485367922),(366,12483125315),(367,100617327632498),(368,1098998718152204402),(369,837769598330101906),(370,837769598330101875),(371,819754100241612915),(372,837768498751094899),(376,8855473046524315656291),(380,139102986346675),(381,76473745654661373983580336),(382,1135043461982617785),(383,62129386946608),(390,13208332681419567013961),(391,265742616732360726),(393,132506923385005),(397,9187564043223428407410),(401,9187577556224219463794),(402,9335174026812368273522),(403,86871888756769),(404,21475098641),(405,34760011924705550136696863),(408,1139547061341700301),(409,8670960626972464095346),(414,1540278906819698713),(417,9335156003616356540603),(418,65894353330339971014918343),(419,986406528108871734),(421,86871082917903),(424,517972787932479526),(431,139104932831451),(432,11585118260682304167978),(433,126457998794886),(434,83572547788824),(438,129207784546474),(441,2515266397298923014271456770277404),(445,1139543211641364653),(448,3948013091777675517969),(450,11585037213481465954335),(457,114859759342610678390005820),(458,563012631691485213),(459,21475328048),(460,21475328032),(461,175925887369248),(462,21475229728),(468,1062978719843827884),(471,43432857034778),(478,104576031409769848825667615),(479,32438948806682),(483,12027664488512367419398),(484,12027736550504451858438),(487,113812943519879),(490,856757880895007686586643243027),(495,1445724207648178236),(496,68723436552224),(497,115456573587507),(498,113260302041103),(499,8375808215993386328178),(502,40047740028864455738314098913498964083),(505,1080966175620202557),(506,1139547055636545569),(508,1116978477884399644),(510,2028466291749516073564784185065478),(513,37783175096029308653264927),(514,12175256455500821782538),(515,262466865186225991416331452422),(516,12175328519691929477130),(519,707149814161375377),(521,66800678634040638034854036),(522,9335169526511544483992),(528,851282596369686643),(535,1630361895557537869),(541,9298240006267967348906),(542,129207046365387),(543,416),(545,1135020366264647741),(546,927828394321231905),(548,9187564043223227007144),(549,16980582433),(550,837769591551082527),(551,1504246261309063182),(552,1504246261309030414),(553,1504245711217672206),(561,8523413693780991590568),(564,4612167953620597465117),(566,16980517037),(567,517967839459205205),(568,4612167953620597448730),(572,12470404365078758055954),(573,12470512451469814947858),(574,1139547059864838259),(576,118211795902578),(577,1139547061341495411),(578,120410819158130),(580,1058472919313989746),(581,120410953375858),(583,118211661160562),(584,120410684416114),(585,1040453024588947570),(586,129208120082546),(587,927843788289327136),(588,11585690271164783878194),(589,65894058065284569856688170),(593,1049465171377447046),(595,102262299451447),(596,63226415374391),(597,414381198463688733),(598,132506722214088),(601,1103480874954039442),(603,1117025214511374543),(604,129208120172751),(606,188022327492678),(607,188022327492630),(608,12322888959833724805134),(609,188022327394326),(610,1540278906820018198),(613,1040455772025569427),(614,8892389100503594000522),(617,16711868620),(622,981871590655082529),(623,14430077081),(626,8892389103253648261258),(627,16711778457),(631,1098993768202395762),(634,11438062316066542846002),(635,16711409821),(636,9335043396029996269689),(638,47834259308566),(639,63228495937586),(640,1558296054712582170),(641,1558295504352788506),(643,66499000698567076326113426),(645,139103992750195),(646,139098757996576),(647,4612167953621134778447),(655,113812742324363),(656,56628540162062),(664,102812055265335),(668,14698094737),(673,139103053611165),(675,856757874586225719177164103711),(676,1134992876326101023),(677,1139547608681250930),(678,428),(679,62565896143685233074757654),(680,3691397142),(681,63225878470678),(685,194620672491619),(686,194621209395299),(687,175930249535536),(688,129208120270962),(689,15705358563),(690,15436898419),(691,15705333875),(699,1288077324264357913),(704,70730241089731879131857010),(707,8389091360),(715,108208195993507317894889510),(716,8121098313),(717,86871687438366),(718,277330306866150144393750085666),(719,13282196226605859799080),(725,1450016),(727,121509928083654),(728,4612231017211802509372),(729,139096341848096),(730,8892393622246237094026),(733,58827899101234),(742,62569475050789542951002254),(744,8486430115494854262826),(746,1540278906819895327),(751,129207314784410),(753,1612416773058781282),(754,37781108803955435071840278),(755,75264524660099074420359198),(756,5801279234161443803774831741747232),(757,14905473674646081077292),(758,1080947481573646360),(761,94912114339021036592750641),(763,1139539913509404845),(764,100616858067082),(767,10551803340134145040398),(768,10551893424771143295001),(770,335904),(773,4612203994514123972650),(774,1017933926738837618),(775,1117025214175879373),(776,1657386792527921200),(779,8855256894083166822423),(781,262161),(784,8389533755),(785,9335169526511544524915),(786,16980304032),(789,97863179329587),(792,63779392602162),(794,134705409843314),(795,134705409581170),(796,9298212975317508284491),(797,120410617634973),(798,134155586912370),(799,134155586650226),(800,134154512908402),(801,9335070435223637811314),(802,124258908258418),(808,127558852329543),(811,921139219441970303187357696050),(812,139104933027954),(813,1121531011081502834),(814,9187537018878160076914),(815,139104664330354),(816,139104664068210),(817,76170370343981558425452575),(818,132506654736553),(819,13873068562593222631478),(820,3948067152569081397327),(821,9335169523759611019379),(822,626472622134709627167352127603),(823,932353986396430481),(826,206716307144808),(827,226515569549344),(828,25233924212),(829,25233924200),(831,2028471242300489109506482273075206),(832,50031738830877),(833,563013732679901244),(836,21475762236),(837,1711436585663037500),(838,1711436585662906428),(839,136899802136609),(840,1058472916629209118),(848,8855274911783164182576),(849,968357486459609111),(850,6715326495137976279063),(851,299615645461887276137289482254),(852,270233571908861969),(853,139104395829436),(854,1085497260689489952),(855,204817),(856,14351864145614343323654),(857,63779392733266),(858,14499438098204019736582),(859,14647012050793696149510),(860,14315123789751604543522),(861,2312442300355490579888528234397714),(862,14942159955973048975366),(863,15089733908562725388294),(864,15089887040847405711394),(865,86871888822305),(866,1049459124130234482),(867,72544035498893657992978474),(868,3514655),(869,3547451),(870,127006882013353),(871,8855274911783164182555),(873,1035927979517337616),(874,3514649),(875,8523382168583599734931),(877,3416349),(878,3383583),(879,343),(880,927827290380050463),(881,9298244509318174711965),(882,1116978477548183583),(883,3547423),(884,981871590654828571),(885,32987429388305),(886,3187043),(887,3186987),(888,990912328437547147),(889,170436315635767),(890,1630362445917470779),(891,139102919475354),(894,32437740740625),(895,1549697656571709014030),(896,3948013107173992423450),(898,1085496717980688557),(899,71335294367430789385797746),(900,3547439),(901,3186995),(904,75264229273503114548084790),(905,8486213926214093299735),(906,5839142934),(909,3547447),(910,113812742332561),(911,32989308665882),(913,29058531360),(914,1080990366620844071),(915,14020088512500852293692),(916,86321931624589),(917,80273610948675),(921,1035907085977788447),(922,216190376380383246),(923,3547457),(924,2914833282518483197974),(925,8782530966338483356790588807725070),(926,3318099),(927,32438814482449),(928,508950190682718225),(929,15052993570294320398402),(931,1121528812594897041),(933,1035908187906162790),(934,8120565792),(935,4169428079254035685393),(936,409860003831472142),(937,409871001766641678),(938,3514703),(940,1139547609016713330),(942,1504245711217672223),(944,9298244509316563935374),(945,4026925088),(946,3449175),(947,3948067150369521065998),(948,3514711),(949,14362001441),(950,13356005721448725102666),(951,3416411),(952,64684246675877802044678174),(953,420),(954,3514715),(956,1080944184179867760),(957,83566574952471),(958,1116972981198831736),(959,10551929453568162258970),(962,9298276019114752237646),(963,391843406298734618),(964,199027308986435),(965,287),(969,50583642456090),(970,15053083657681976754216),(971,1139543212648104124),(972,1657393389933256784),(973,16979853469),(974,3481963),(975,17594266632214),(977,311),(978,321),(980,1062974317032202355),(983,563012083009585200),(984,47833453879327),(985,8486470661086043594866),(986,8080637785666051260531),(987,3416435),(988,3449203),(989,11807051216545395376158),(990,711654513299431454),(993,175925820121117),(995,68722698223645),(996,170427993702441),(997,86871887847454),(998,8389599347),(999,188030649032774),(1000,86871620321313),(1001,8855405529915917942896),(1003,8634058125027780444298),(1004,136905372336297),(1007,47832447205401),(1008,991348),(1009,30238918754318),(1010,68727597858920),(1011,9150666053128802877545),(1012,517970588104056911),(1013,517964540790104090),(1022,991336),(1028,4612231017210795745367),(1034,12765556771658379026443),(1037,139092717477919),(1039,424),(1045,1080977169931173903),(1050,1116979572227964958),(1053,15435587639),(1055,393248),(1065,76171477306278366437531848),(1076,842271545871089778),(1080,14160683030),(1082,837749804301860922),(1084,56630687948822),(1086,1017928977057505394),(1087,1121528812595151024),(1088,3221569574),(1089,68723436568618),(1090,940939013525403965817992208413),(1092,1017933926604423282),(1094,43432857034774),(1096,98968060395688),(1097,9298276030116244635762),(1098,76170812840636257952587798),(1100,175925820129309),(1102,8389091376),(1106,122105197404644304371384354),(1112,1139547610761887858),(1117,139104060350578),(1123,5839044630),(1133,1139542662825287794),(1137,76171477279255118197964914),(1142,1139534964968824946),(1145,138554572242993),(1146,1666451723256750181),(1147,1035914782559559695),(1148,1540278906014588953),(1150,1058473471284658290),(1151,491568),(1152,927828394858102817),(1153,981871589849776161),(1157,19260735520),(1163,196819494133815),(1168,124259109585010),(1172,1062978720179503218),(1175,1139547609620996210),(1178,9335038907277064642675),(1179,9003029041347177382002),(1181,196819561537603),(1182,1558295503346032671),(1183,1360149212691685393),(1184,2629919),(1185,16979845273),(1186,56628540211214),(1187,986399381619105906),(1188,86441553801713007995387935),(1189,3449209),(1190,3088705),(1191,113813010768017),(1193,1139531116543623282),(1194,1058466323318284403),(1195,3383599),(1196,113648177664750485859344414),(1197,86446239720617418101612558),(1198,563016481593065532),(1199,13208332681419566997559),(1200,28455182449),(1201,68727060520992),(1202,487304290122605574901487157185215698616354),(1203,1360145915297710094),(1204,517972786523103285),(1205,517972787932512298),(1206,1067473522573025395),(1207,9335151511563212128460),(1208,74962256311735308865028210),(1209,3481959),(1210,1139547610090717298),(1211,15168348274),(1212,129208120156274),(1213,120410953302163),(1214,9150666051479267770566),(1215,175925820301344),(1216,17044108132366),(1217,1360143716006101034),(1218,1139539913106628796),(1219,21475762208),(1220,2080555025),(1221,10552181672741024563231),(1222,1693422187489157224),(1223,13892116495),(1224,9335169526510470668403),(1225,1360145915297792014),(1226,166033839439910),(1227,990912325082046578),(1228,131953677172766),(1229,270242368740130830),(1230,9335174029561348718773),(1231,562999985160060959),(1232,8121098272),(1233,7583793184),(1234,175930249535520),(1235,14698152093),(1236,2213875027614258954266),(1237,139104396075240),(1238,131951059927071),(1239,1139543212648317130),(1240,76171182131349938308202610),(1241,517946946456313882),(1242,3481935),(1243,175929444237344),(1244,8121098343),(1245,3449143),(1246,16979845277),(1247,1139535512979595432),(1249,3383643),(1250,1441184319573041169),(1251,3416379),(1252,1053963273782313099),(1253,927841589400092687),(1254,1134987379708313724),(1255,127008023109834),(1256,16979853465),(1257,16980353224),(1258,8671010163818982113394),(1259,837768498281513018),(1260,3481903),(1261,4036603679599397980529884507149926254457978914),(1262,1040451924674601102),(1263,409860003831472150),(1264,3383607),(1265,1288072926284996630),(1266,121510196109427),(1267,129208120057970),(1268,925728),(1269,16979796113),(1270,16980336800),(1271,2312442300355490579888528234397719),(1272,235851083202582),(1273,136904634491087),(1274,359),(1275,1053941280395296874),(1276,9298276030114432434290),(1277,139103053766856),(1278,3416445),(1279,2312442301262406305528384630046738),(1280,131953878056992),(1281,33853797224871843798065186),(1282,1139547610090455154),(1283,9298276030114096889970),(1284,270242368471695374),(1285,1728663),(1286,1693488158186807399),(1287,71032952232058840738758770),(1288,1139543212379840688),(1289,1286297),(1290,9298239943588489093232),(1291,1062225097152077373564198781040),(1292,139104395829424),(1293,8892371088853662244999),(1294,58827831918618),(1295,1139534962821079154),(1296,1099002566443196530),(1297,1139547610761625714),(1298,1085496717980836020),(1299,8043600154838469697559),(1300,8486484121853924925523),(1301,138550948626493),(1302,1035930179346415677),(1303,8043708259925788049435),(1304,1017931725836279922),(1305,1139534962686836850),(1306,1292580925502439455),(1307,129207314800841),(1308,8633787858466026315806),(1309,136901412724822),(1310,12322906976431257542670),(1311,76473450461718548955234418),(1312,16174882992),(1314,16980582641),(1315,1139539913106604205),(1316,1441283831818059808),(1317,9335169526511544410281),(1318,8338874179505261527154),(1319,810742502202261534),(1320,9335137998013537263730),(1321,175925887229977),(1322,76473450479738995181469876),(1323,1932107468168159302),(1324,1035947773277192231),(1325,12765664862997775466522),(1326,1139543207480066078),(1327,9150638968851158327395),(1328,1080977170870697999),(1329,8670956116774760177821),(1330,1139531664151781490),(1331,15201252092020609908768),(1332,986406526230118514),(1333,2028404386284037923462673126735878),(1334,11878760480),(1335,264949393987766173110248816646),(1336,9335110974215340597362),(1337,66498484090639526938230929),(1338,9298275992726473170974),(1339,1058470170803470504),(1340,1139534963089514610),(1341,1121520564311597170),(1342,10551947481162623221791),(1343,8338910223695174844530),(1344,517946396431958042),(1345,136905372278929),(1346,1117021362931564587),(1347,990912328639144095),(1348,986405980031524979),(1349,1612345298024710199),(1350,8486322015906839584791),(1351,11585073225236054728730),(1352,129207784136843),(1353,188030649032726),(1354,9335137989766931775669),(1355,131951059501088),(1356,990912327095312498),(1357,1139543212648317098),(1358,60150102410084754279964678472482504744),(1359,14698152089),(1360,1139543212648267957),(1361,14429692049),(1362,5302149151),(1363,1139531116342493384),(1364,63228026216470),(1365,25233924197),(1366,990912328639144083),(1367,136349106503712),(1368,139104060407989),(1369,4243233078744013463607),(1370,3416427),(1371,886401642377635721902182555727),(1372,8043618172539943247899),(1373,13429788193594314154028),(1374,66195662330929307807113371),(1375,134702188298408),(1376,132506990731465),(1377,8634112156672665083962),(1378,1099007517198532722),(1379,711652309847171095),(1380,927827290380279867),(1381,58827899101210),(1382,1058466323049865370),(1383,931007081019862663705517760542),(1384,16107307057),(1385,1950190589711351839),(1386,14020088508102268911676),(1387,14832853207),(1388,127007486189710),(1389,129207314866290),(1390,1080950782457413665),(1391,3449191),(1392,8523413693231168536710),(1393,113813010735243),(1394,14832853192),(1395,129207314825421),(1396,8634112154473641828406),(1397,132506923630807),(1398,120410617782426),(1399,1117025214578606280),(1400,1761484),(1401,851282596235452572),(1402,14020088505352482938909),(1403,50033080918045),(1404,120410617741466),(1405,2040012),(1406,16711393425),(1407,136351858401432),(1408,139104932962539),(1409,1139547053219840016),(1410,10670751777),(1411,1017933924591100018),(1412,463914196288331787),(1413,233649442471950),(1414,11437373171306787553299),(1415,76473708761182573218447475),(1416,1058472916428152946),(1417,1139527816330846322),(1418,74962034874235885305725080),(1419,11142315362309506523184),(1420,139104060407869),(1421,981902925864427635),(1422,986406525491798130),(1423,129207314800844),(1424,13423075485),(1425,74962293205176722878677106),(1426,247607957051781775102520213519),(1427,1058473471284396146),(1428,98967590625448),(1430,14905446625006609326090),(1431,85214298890254),(1432,72846451641947976074117234),(1433,8043748803866770071667),(1434,747791954910496507633370128401),(1435,129207314800838),(1436,265729972281516046),(1437,118211594494102),(1438,6973675491067398676618),(1439,10551929440923711389721),(1440,990912328974811250),(1441,17044175241230),(1442,76473450479738995382894798),(1443,8043744285425212391538),(1444,131951998795806),(1445,76473745587107379573063794),(1446,8634067138824709456076),(1447,175930249314333),(1448,1135039612953886941),(1449,127007486189734),(1450,136905372786864),(1452,76473745654662473360932978),(1453,1671321),(1454,16174678121),(1455,16174096433),(1456,1080950781652107297),(1457,86321326727199),(1458,104576326557677776622018591),(1459,1040449725517127830),(1460,932353985725317264),(1461,8080637760927039635571),(1462,1139539913509396685),(1463,1139539913509298381),(1464,94912114339020486568452129),(1465,1135033560404377661),(1466,1080950781652107279),(1467,16107307040),(1468,1116979579208007713),(1469,1085494518957400233),(1470,14765252753),(1471,11879669798),(1472,8670987641972487307402),(1473,9298239938636793921578),(1474,708174246064032567532456902743),(1475,119860928594035),(1476,1121520566325100658),(1477,235851083300886),(1478,5940563244597837381766),(1479,138550948626464),(1480,968389382498762887),(1481,2454431560583041301546289728946210),(1482,1802273),(1483,517973337956999210),(1484,303),(1485,9187564044872695849074),(1486,70730646787462470421659686),(1487,1121522765751042255),(1488,13208413754460270772294),(1489,1121523315976364201),(1490,886435798775119776134854410298),(1491,1441220604195110944),(1492,8855256873742201479190),(1493,1540294300586926102),(1494,1040455772629557383),(1495,517972784979566618),(1496,2007161),(1497,1139547611097522381),(1498,1058472370632253645),(1499,8671005660219757420744),(1500,115460667285618),(1501,1058466323049701515),(1502,1396163716932059167),(1503,8707921672962785788108),(1504,995413179554685074),(1505,1121528813870309583),(1506,1745056),(1507,94015425626186),(1508,10551929466762301792281),(1509,103915862712458),(1510,12765709898993713274909),(1511,136905372827879),(1513,1139510771550961680),(1515,66196068168295132548989075),(1516,1414162721943052317),(1517,1035948325181448397),(1518,1441290985154633760),(1519,1085496718316396658),(1520,1058472920723677391),(1521,13824974879),(1523,1053962173465329862),(1524,1135039612953886924),(1525,76473745650166570851860680),(1529,16617114724944771795730637837180223498),(1530,104576695564619044209549341),(1537,14765236369),(1538,13758603409),(1540,66528037625888),(1541,132506989830176),(1544,127000640020519),(1546,12618090908207934595091),(1547,9298280541963685781725),(1549,9335137995815588044944),(1560,1139544860908806301),(1561,9298240006267967611082),(1563,9298240006267967471818),(1568,1139539912234213546),(1572,1441220608355901472),(1576,118211594018951),(1578,7383693401798483610300883088785451),(1580,1666456664415027250),(1581,132506654941360),(1583,114852565094406983399596124),(1585,1085494518957662409),(1586,132506990485703),(1591,1044962120432017577),(1593,76473450488742895968469198),(1595,916177787583101432530488442964),(1596,222108463186019),(1597,1085496717980950733),(1598,1040449725516931207),(1599,1630361895557636173),(1600,13318999609771288756258),(1605,1058470172011749515),(1606,127008761258150),(1607,1135043461982617789),(1609,139104396075209),(1611,9335110971468507898056),(1615,1441220607819079721),(1617,10551929453568162258958),(1618,132506721845357),(1619,29922832695026112912244742),(1622,1135039612953878729),(1624,1414224295265525810),(1625,121510733349021),(1626,1044962122311057576),(1627,1139544862318362829),(1629,1657391190910009447),(1630,1085496717980852429),(1632,1121523315976560841),(1633,1044962122311319758),(1637,1139547610493149365),(1638,1139539913106481325),(1639,1139547609687875765),(1642,1612416766616059942),(1649,130306826453197),(1656,15237942913235048685655),(1660,1044962122311327951),(1661,126458200187082),(1665,1058462474557808840),(1666,1058470170803519626),(1668,15089945614031377539106),(1670,986399382491603098),(1671,13651153627726985224245),(1674,129207784562827),(1675,127007486197961),(1677,13208413748962376736809),(1679,13892698187),(1680,255045873673483131460744527882),(1683,1117024664487215302),(1684,127006881923177),(1686,13893189647),(1690,129206509478030),(1691,1135039612953886923),(1694,129206509478086),(1695,9298280541963685626060),(1698,139104396075212),(1701,1338782651207984607975840436797446),(1706,6863017555619065610390),(1708,1121530463137489065),(1710,1121483178768482438),(1711,1441220604194979857),(1712,5903674262249538740366),(1717,1139543211507310793),(1718,16980582621),(1719,16980582560),(1720,1010267275345448851108805279782),(1721,238047958712342),(1726,9335151511563211866289),(1732,262471398731836522570574807046),(1735,118211392684167),(1736,13208386729564038815782),(1737,13208337187767973437495),(1738,1747451634491203618),(1739,224308023345251),(1740,122407096840658888262115334),(1744,1819509228529131554),(1745,819754099772031030),(1748,71032730817082908377956486),(1749,262466865186225991416331493382),(1751,120960977551507),(1752,136905372819688),(1753,563016481592795168),(1754,10537345169),(1757,1085466478256726161),(1758,1139539913509134509),(1762,11585118287072999202845),(1763,708167595791297950662873317407),(1765,76473081472792229632860314),(1766,118211392708743),(1767,1139531116342476954),(1768,166037463367694),(1773,8523328117690885980304),(1774,13355929156955920539687),(1777,98416425255046),(1782,411077715929231053555777610326019267510278),(1784,1040455772025569414),(1789,986406529988247702),(1791,1040455773166624934),(1793,8523413693780991590534),(1794,1058470171944542378),(1797,129206173646957),(1798,129204025663563),(1799,11031603344631304355874),(1801,1396179110363324454),(1802,127008023109774),(1803,118211661652110),(1804,136905372819687),(1806,1044962121573064870),(1807,14698602656),(1808,487304290122605574901487157182466651111458),(1810,8855139785649448001595),(1811,9150666051479267508390),(1812,1053967121804583059),(1813,71032730763035317487394954),(1815,132505379897520),(1816,9298276032309361516649),(1818,9298240006267967209642),(1819,1121528813870399654),(1821,37783396502000237560561704),(1824,13758627997),(1825,10738704537),(1832,1135026966354985116),(1834,13577348635934797389872),(1836,1085494518957547689),(1837,8892141388778314014750),(1841,1139547610761617589),(1843,1139544862318485692),(1845,12765628834750780792858),(1850,1116991675178483832),(1852,13355924648408021327914),(1853,128103306305670),(1857,14832820381),(1858,124806650757288),(1859,98967590600871),(1862,9150404784419448447030),(1863,995413729243398294),(1865,1080950781651591198),(1867,8486430102296889712670),(1868,8671005662968670707912),(1870,1040418382992457758),(1871,62476251402708055010567875212901515298),(1873,1121521114201645228),(1876,1035941176207327271),(1885,7896044219949998620695),(1886,963870386016215063),(1888,1135039057962598461),(1889,1035926881885814886),(1890,8855419025868774957083),(1891,1117019163639873575),(1894,1396163716931960863),(1901,138554573168781),(1903,11807051242930184871984),(1904,117570471175457090184601610),(1908,8855211862487154671756),(1909,1035914785915191329),(1910,1117027412125221016),(1912,1067448230181216398),(1914,1711436585126035516),(1917,91284894117785883143143462),(1924,13893156879),(1926,127007485730951),(1929,1058466873409659027),(1930,129207314800775),(1931,120410415939723),(1933,14698127505),(1935,138555110105268),(1938,1085496716705767594),(1939,1085496717511073962),(1945,11142108172536653242382),(1946,8043744286519219970071),(1954,1612416773058781222),(1956,175930249977915),(1959,16174678176),(1960,132502963609745),(1961,16711917725),(1962,16711418013),(1964,4125806661722910743014263376384913609589063714),(1965,132506654679185),(1966,549957784193497929607120731413282958934050),(1967,13208332681419566997542),(1968,14942159955973921456143),(1969,950361788171845811),(1971,139104396075184),(1973,1080962878159519856),(1974,111829881506892948957519927),(1975,175929980878865),(1976,98967926169768),(1978,13208386729564038815799),(1982,1080992565912535083),(1983,708177872841491411418101317646),(1984,927843788423381007),(1985,9150269673679834308631),(1988,8670987648569691291786),(1989,9335137998015013798060),(1990,9298140900131283918875),(1992,1022435325195247754),(1994,9150666051479267893455),(1995,1135035761441079339),(1996,72846414748459278966317232),(2000,1040455771018895529),(2001,8670987639219748421766),(2003,139104597401805),(2005,130304208887976),(2009,1117010368755138712),(2014,8486484144393913065499),(2020,55616380669045303061651592),(2021,92487031332919954129707026),(2022,203417369329699),(2023,9335169526511208923336),(2026,74962293200719308108980422),(2033,120410953343179)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ea003c22d0911 0x161138531000a 0x89e3fc81eb13d9 0x114c0458b7d0ff1) (w 0x207c55289b510b2 0x11041d0839f01e6 0x216404582268483 0x25843ae845311be)) (q (w 0x245c3c689730eaa 0x90403f856111aa 0x236418083a1073e 0x1416e88d7015a) (w 0x22e00288b70952 0x12f2056c005094d 0xe8c1cf87730eca 0x22c120c8cf044f))) (q (q (w 0x9262b081528117 0x20ec127c5610065 0x2b404588cd0602 0x1600282dd11ae) (w 0x1b7c00284bd119d 0x1c7a002c3a3073e 0xedc32f88df06ba 0x524395822f191a)) (q (w 0x144404288b7057a 0x2b14573887d0c8a 0x144508561160e 0xedc2088d04810b) (w 0x1cac1178c8d0712 0x144508561160e 0x2142428c8b0117 0x33449440858ac2)))) (q (q (q (w 0x22c1c4841d116e 0x145c294852511be 0x21600288a1010a 0x14450838905b9) (w 0x216042808b91ae 0xe3442c8e9917c5 0x21604280051142 0x2145528a371199)) (q (w 0x22841c68859096a 0x2b6c4674085800a 0x2cc2042c08b010a 0x3dc47b3408b97be) (w 0x15845bd8a711536 0x33610a85f8815b 0x24f410ac38d10b1 0x228404288d1116e))) (q (q (w 0x15343ba8389000a 0x134a042c0051142 0x13fa16ec659196e 0xbce04283a3074a) (w 0x27a43fe82ef1405 0x237417986b3107e 0xe9411388cf09b2 0x2141d383a310ee)) (q (w 0x206c10a42278ae2 0x2372002c0051142 0x237c13e821589b2 0x9041138085000a) (w 0x17645758788800b 0x2e8410a40858c32 0x24ec2c6808511b2 0x10fc3b98ab515be))))) (q (q (q (q (w 0x1446a83a5073e 0x2dfc30e40058482 0xedc4b8836d032e 0x23f410c897913ce) (w 0xc8a042c4890ac2 0x23f42b080850cfa 0x8561b68494810b 0x69c0d481ef0965)) (q (w 0x6a62b08214834f 0x65c2db83b11361 0xb5c53d8a1f1242 0x6a4038892914ee) (w 0x122447e82430ac2 0x15846934227810a 0xc4433e863e8483 0x33450342438ac2))) (q (q (w 0x90c1208311015a 0x21447e84890ac2 0x2162b08215044e 0xdc0ff841b141d) (w 0x181c1088e270b6e 0x17d424a40cd8ac2 0x89e2638344842b 0x85445d8bbf0762)) (q (w 0x340a120c561010a 0x2f2c3224243879a 0x90c38382410d36 0x85445d892900e2) (w 0x1c60d480850ac2 0x238c26c867d141d 0x2142b082270c7a 0x2efc1d8821580e2)))) (q (q (q (w 0x24a404285610486 0x852113c56112ee 0x44133421592f2 0x2afc65a8a7f0712) (w 0x26c430f8937047e 0xec464683f107a2 0x172403880850ac2 0x25e40d482270502)) (q (w 0x1a4412586fe847f 0x13b42aa81c7039a 0xe2411882130ce2 0x1c412982191702) (w 0xedc68a83db0872 0x2042b083d7126e 0x21411f821508b6 0x25e40d482270b92))) (q (q (w 0x84c2d48670838f 0x8c401d8e268463 0xf5c0e389370b0a 0x8fc1db8215197a) (w 0x1c4113828112f2 0xee2b080850352 0x1c604781610371 0x1a72042c0f305b9)) (q (w 0x6da0d4c4af0a82 0x15dc47041c79216 0x25041ce4215903a 0x250452942278372) (w 0x37ea118c1d50c02 0x36bc0c5423f891a 0x23dc754418b8a26 0x1b0c55187d08483)))))) (q (q (q (q (q (w 0x99e38d8ecc8487 0xee41eb87b101d1 0xb5e09686d684fb 0x281a179c00d1c06) (w 0x76c44c43238ac2 0xe7e0ef8328868b 0xe862b08b6d0929 0xf74267848b0075)) (q (w 0x24cc4d288c48747 0x29a4100860c874b 0x12541b6803b00da 0x23aa036c5610746) (w 0x244358420193d2 0x3b821d3c005012e 0xf4600283af00b2 0xf4420ec38b10cd))) (q (q (w 0xe9c14e832f118a 0x1d3406982ed1b2a 0x1c944988309060a 0x27a448a888f115e) (w 0x27643b989bb0402 0x5a1e8c19d103e 0xe2c1f94439865e 0x24242d98500894f)) (q (w 0xe2c0e583a502e2 0x15c02984a703c6 0x10e4290801d0d62 0x1dbc5bb891f0146) (w 0x34c0e1872d087e 0x3654392830901f6 0x1dcc4dd84f505da 0x22bc3a68915033a)))) (q (q (q (w 0x10e6002888f1262 0x3d8414e80590371 0x368421c8b491dc2 0xc2406982ed1b2a) (w 0x26ec4ec86c909ea 0x207c2a6819d0e9a 0x223c48a87250ee6 0x10e60028931115e)) (q (w 0x2843bc8d3d1c51 0x38541eb84df013a 0x3a45b38f951052 0x61465180fb020a) (w 0x12a62a686c9115e 0xc1477082ed0d71 0x12a4149808d0612 0x26ec1508ad10546))) (q (q (w 0x24543b9819d0e9a 0x10e449888af111e 0x38540744439800a 0x78e0f18d608953) (w 0x12be41481d50839 0x9c441f829304cd 0x2aa2133c119030a 0x164c33a44b38232)) (q (w 0x13d65a28aa0897b 0x221a132c2651535 0x13fe0fb81fd1ebe 0x2fca27ac4f514a9) (w 0xf742444531800a 0x1ff201ac3a3006a 0x136449883a39a52 0x41420e454187ba))))) (q (q (q (q (w 0x20a4138871b0612 0x150410c88af09b6 0x2d3c49945418712 0x6e436e872d1092) (w 0x6243bc459390ce 0x1af42f54189830e 0x74215805704ee 0x14040cd8ef501aa)) (q (w 0x1b6c4fe81b7179a 0x1cb439786dd1386 0x2d3c0cdc0050a3a 0x223c4998ec10b26) (w 0x242442488670b72 0x9de4f58806836f 0x17fa28ec3f30339 0xadc36485b38522))) (q (q (w 0x2314433854d0d42 0x52456e83f31092 0x5d60ba817f030e 0x158a0bfcadd0a39) (w 0x38430687b304c6 0x1cdc1cc40e181ce 0x17ae56b8510830f 0x1bda2fcc0771265)) (q (w 0x201a303c49102ea 0x76c0ee88290a72 0x1244288852b1092 0x24cc1ae819d02ea) (w 0x20a2303c8c50c0e 0xd0c647823109ce 0x12c4433835306aa 0xb841c585cb11d6)))) (q (q (q (w 0x22bc2888aed159a 0x3443486450712 0x5d424885150c0e 0x2f1c1a942318022) (w 0x13a464742e18aae 0x12c41db82e10d26 0x191411889270c82 0x14441fd860710d2)) (q (w 0x440068aed0a2a 0x24c2118c49102ea 0x14cc209895d063e 0x24cc144835d0a2e) (w 0x2f64424807703da 0x10fc13889c715a6 0x37415e817510ce 0x3ac00680111bc6))) (q (q (w 0xe3416a8231118a 0x7b42f288488513 0x2b742f242d5839a 0x51c0238bd71092) (w 0x378c06e82bd05aa 0xb56433800d0022 0x2b744998015028d 0x4644f182d5039a)) (q (w 0x378c06e817510ce 0x2be200ac00d0022 0x540f38147008e 0x446f180dd02ea) (w 0x5647580eb001a 0x78456889c51091 0x12c0e68ca310ce 0x1b2400a88071056))))))) (q (q (q (q (q (q (w 0xbd40e1854d0e5a 0x22bc21082e50426 0x446f180dd0512 0x23ec11888c5001a) (w 0x231430b8ba8802b 0x12e00a88fb0462 0x1444295838d039d 0x3ac0ba854d0d92)) (q (w 0x37ea00ac04b002a 0x5d46fd404b9bc6 0x446f18015028f 0x25aa00ac0eb001a) (w 0x2b34493891f1efa 0x220c2fc83f2839f 0x249c4628f7d0b76 0x5d400a8acd057a))) (q (q (w 0x18ec56e401581d6 0x1dcc4dd8bbc8513 0xe2c14442d5883a 0xb5474788fa85c3) (w 0x340088de3057a 0xb6c4578aed155a 0x560ba80eb002a 0x2984075c1190309)) (q (w 0x262c22e42d590ce 0x1b24433863b15ba 0x219c08c89f085b7 0xb6a172c8fb115e) (w 0x22bc47d82e50772 0xb6c23585d485b7 0x23ec45788670ed2 0xf3459b42db8716)))) (q (q (q (w 0xd9c3658cb085cb 0x25b449987bf0ba6 0xedc4fd86331092 0x3e2417285571a1a) (w 0x11ac11888c50022 0xb960ba8505090e 0x14d42e186871265 0x544653884900b6)) (q (w 0x18cc139821b0442 0x1e743db899312ce 0x10fc318896913b2 0x3df45d785bb103e) (w 0x116c04082e5124e 0x223c065846b0a0a 0x8c446282c9122a 0x159c2654151800a))) (q (q (w 0x145422a8231159a 0xe2446242f582ea 0xbd42c5821912ce 0x249c28a808108aa) (w 0x2b3440f89d90ace 0x1a3217ac23102ea 0x24cc51584990c4e 0x231428b852d0a5e)) (q (w 0xaec3ea89c713ba 0xbd47be81c3087e 0x249c28a83fb0a22 0x5d456683890462) (w 0x8c40ba81ce863f 0x14541fd8389063e 0x389449941cf82ea 0xbd456c8dcf1966))))) (q (q (q (q (w 0xbd646281750a22 0x1764343869f1265 0x144c32383fb0b86 0xbd423581510c62) (w 0xbcc40f83550f3a 0x249c2b38f7d0b76 0x8c446282c902ea 0x2b344e782e482a3)) (q (w 0x5d40a88f13082e 0x54611888c50592 0xb961c589ad10cd 0x4640c2898f09f9) (w 0x103c25742f388d6 0xe2c43382f315ba 0x123447d80df02ea 0xb961728389115e))) (q (q (w 0x1c947c48f7d1101 0x22bc56881510aca 0x8c41728011071a 0x264a17acb7505e7) (w 0x2a218fc9271732 0x2b4418f826305e6 0xb944628011001a 0x2c9444042f385ea)) (q (w 0x1440f89d912ce 0xe3478d817e85eb 0x18ca1a1c2e505e6 0x22bc164815105e2) (w 0x249c21f87b70686 0x8c417288c508d6 0x2b74367859282a3 0x15946e583cd1a1a)))) (q (q (q (w 0x3e2459b80810146 0xbcc0a8841704c6 0x5d4008848705ca 0x73e0e781518462) (w 0x5d40a880771705 0x22bc16485bb07e6 0x249c1188f7d039e 0x23140ba8151159a)) (q (w 0x24c450a867880ef 0x1dc1c482da839f 0x294c43342db8a9a 0x70c39683550716) (w 0x1dc57684df1052 0xb9616d815102ea 0x94c172804b06a5 0x380c48f85590576))) (q (q (w 0xe2428a83fb05b6 0x2b34493856700ee 0x5d4008800d02a2 0xa2416a404b8462) (w 0xe2c1c488af0096 0x14ac0d2407791f6 0xb541c581cd15ba 0x22bc47d807701be)) (q (w 0x12c0ba838b0712 0xa2407d888c80ef 0x219c03b848d1bf6 0x12c47581750716) (w 0x37e1c488ae80ef 0x3ec0a388fb0232 0x12c4758867111a 0x37a0a3c2e10716)))))) (q (q (q (q (q (w 0xdf406fcadd05aa 0x2b74651415191f6 0xc840e74289915e 0x84c11883871f92) (w 0x3940a880450422 0x9c456981c30f8a 0x219c03b81c11052 0x1b240a3848d11f6)) (q (w 0x11602588eb0a9a 0x1dc1c483750511 0x1b240a3848d11f6 0x12c53088670a9a) (w 0x3dac1bc80de82a3 0x1dc025804502a2 0xe2c0a3848d11f6 0x1de2ac8926808b))) (q (q (w 0x20a408381d51119 0x219c02588fb11d6 0x2b4c39481a28097 0x9c407a81ef0a56) (w 0x1140ba804b02fe 0x1f4c6fd404b90ce 0x12c24681750022 0x20a40828ba881bf)) (q (w 0x5fa0a3c8af10ce 0x37c0a3812101ea 0x8c402288c502ea 0x56025848d002a) (w 0x72c0408b710e75 0x692025c005039a 0x3d40f089330a6a 0x67428e89a506aa)))) (q (q (q (w 0x11446281c30e5a 0x32c0258175002a 0x23141388915111e 0x1dcc4dd843f138e) (w 0x5408e8231008a 0x33e00a80cf02ea 0x23ea00ac38d0029 0x2ea407d8617047e)) (q (w 0x23140ba80cf002a 0x24ca00ac231008a 0x21240f489d1072a 0xe2c46280151212) (w 0x15847158df0819f 0x2b4418f8945123e 0x22bc008800d0146 0x72a06fc081118a))) (q (q (w 0x212207ac1e70146 0x70c39689c51c86 0x2b44403838b118a 0x3d60f4811d01ea) (w 0x79c0f084a71491 0x5645474121839a 0x242442483f3019e 0x36d446288af002a)) (q (w 0x72c055843f138e 0x70c39681210716 0x474008800d01ea 0x7a42aa40cf871a) (w 0x382c57a40f58a2e 0x94c7be87d507f6 0x242415b81c30956 0x23141b380150292))))) (q (q (q (q (w 0x4c0f489d11266 0x33c0b68849001a 0x4ac036401381ea 0x28c11d8b7c819f) (w 0x380c2358c5881eb 0x1c94709411d96ce 0xb24006811d0243 0x10fc3db82710e36)) (q (w 0x212208ec38d115e 0xe7c1a2880703c6 0xe340e1872d01be 0xcb40098829023a) (w 0xc043928308823b 0x20a41a28848828f 0x5460e1872d0026 0xe7c06f81e3100d))) (q (q (w 0x185c19688291752 0xe340e1872d0026 0x37e0a8811d11f6 0x24c208ec1cd16ed) (w 0x19e43eb85cd0cb6 0x21243238561100e 0xd143208645073e 0x7140a381c91752)) (q (w 0x9c439687c50e36 0x39407188af0386 0x4406f80fb0252 0x37e00a80131052) (w 0x2bf40728bb91261 0x1abc15e880703c6 0x23ec30b8ba90aa2 0x4c414838d115e)))) (q (q (q (w 0x72c0f1811c81c7 0x38e0b680e30256 0x19ec1dd82bf0b39 0x185c26188790fbe) (w 0x2a8c57e88fb1262 0x1f144578829111e 0xa842a687690386 0x20405582710e76)) (q (w 0xe34457815101c6 0x223c0658011001a 0x37c4758013122a 0x88c0aa4013800a) (w 0x4e009801681bf 0x99c5bb8aa311f5 0x5e009886703aa 0x20a2071c4db11f5))) (q (q (w 0x31200bc0171c86 0x71a072c0bb0e52 0x24cc47d835d020e 0x7542aa853f1d06) (w 0x22bc1c4813d118a 0x540098867002e 0x89a00bce431052 0x4f44038ad1010e)) (q (w 0x73400a801310ce 0x4761c4801703e2 0x1dec0f88989100d 0x5c0f7811d115e) (w 0x2d8200bc01310ce 0x4760ea88291b6a 0x219c00b8ec50f3d 0x5c56e80150026)))))))) (q (q (q (q (q (q (q (w 0x38c3bd41298026 0x4c43381290232 0xe24009817e81c7 0x4e00b80e3115e) (w 0x5e1ff8c551cf1 0x20a2094c2910ec5 0x14537412b89c2 0x54600286b6828f)) (q (w 0x1af2004c0050011 0x1435f4159800a 0x5d6002874282db 0x1ad20d1c0050d61) (w 0x146cc41a5800a 0x71e0028d20838b 0x3a7a0e4c0051725 0x146f641cf800a))) (q (q (w 0x78e0028f6083c3 0x29aa0f3c0051dc1 0x140b54227800a 0x596002816482d7) (w 0x6a118c0050e75 0x14159401b800a 0xa260028d4a847f 0xb1213ac00504e9)) (q (w 0x35cc1384005800a 0xb1645787250567 0x29a216ac6dd0371 0x122c2f541898312) (w 0x21240e8810b05b7 0x42e07d848b0c76 0x42c4338ad7150d 0xf9c09c410b8916)))) (q (q (q (w 0x122c0858189099e 0x18fc37988ae8217 0x1f844dd86471442 0x4e648f85630ee6) (w 0x6264338ec5036d 0x1954329836f0391 0x24cc3fe87e1033a 0x1b448f838b09f2)) (q (w 0x24c45788425111e 0x6de26d84af09b2 0x22ba09cc1391261 0x1cdc00d8389020a) (w 0x153413886d50d92 0x1074028888f122a 0x4c09c85410ef2 0x136c257882909b2))) (q (q (w 0x14ec29e818880a3 0x12bc02881b70716 0x14608584db15e2 0xe2402880fb0589) (w 0x1f8433e89308217 0x190410c86471c3a 0x15444dd82bd0612 0x14450580fb0ee6)) (q (w 0x42e0858389115e 0x13243f083e30aa1 0x14426c893101f6 0x29844c04139915e) (w 0x49c098882910ce 0x14407d810b0272 0x42e0d58ab880a3 0x1a92021c1ab0085))))) (q (q (q (q (w 0x28ac4d141278356 0x4e630d87ee8263 0x2ce40c4c61b0fed 0x1bf441841b78272) (w 0x5040db87f110ae 0x726799839a836f 0x1b2439b87090372 0x285a170c54d04e2)) (q (w 0x147a172c54d1346 0x1aa440242f1879a 0x2d8c19342f390ca 0xc860a682b6863f) (w 0x1ee08c807b0efd 0xd0e49689a51185 0x2b921b3c1cd134d 0xd8c22b42f185e2))) (q (q (w 0x2c37882f10832 0x106428a8f17014a 0xbc6165830a814b 0x29620c8ae30149) (w 0x8140528f131f45 0x14421bacdaf014a 0x27d46c843798916 0x17c403484e4870f)) (q (w 0x15343148b8a80d3 0xe7e08687e10aa2 0xc1e33c8629060d 0x2a7a1ddc23b0aa9) (w 0x1d4443641e983d2 0x21c3a843e3921e 0xe2448788cb03ae 0x232a1f3c86d116a)))) (q (q (q (w 0x7541c4890f0ea2 0x103e4368073105e 0x2041dd81f1171d 0x20bc0ea8389081e) (w 0x20ba207c86d00e6 0x7542a484139426 0x21b4465809907c6 0x203420788f10712)) (q (w 0xf8e1c6830107ce 0x21ac3fe8b5f0abd 0x20621f3c1c30e5a 0x103e45c88570382) (w 0x2a5c0f9c1f30081 0xb966c7814105ca 0x20405380a1036d 0x2bbc2e389768143))) (q (q (w 0x116c1e7803b176e 0x363c1c682e504c6 0xce2050c0190142 0x2b720dbc33700b2) (w 0x1ae208ec867023a 0x105c1ba42e58346 0x293220ecf150833 0x3a1453b44218ac2)) (q (w 0x9d613a8b96884b 0x13f213fc3c104fd 0x1384408445589f6 0xdfc2a18a94891b) (w 0x1266176839886ff 0x194422844a7859e 0x153417f87550b1a 0x95412c822685ff)))))) (q (q (q (q (q (w 0x9c43658339056e 0x11460f182088673 0x1d12255c5611969 0xfe442741a5834a) (w 0x12be07d830887f3 0x3ca199ccb30665 0x13ba055c0ab163a 0x80c50344c3891e)) (q (w 0x2e1c26744c9840a 0x72c4f285548997 0x77c40544e5839a 0x3bc26c858d0ffa) (w 0x139404f80310b12 0x4bc1ee84cf09b6 0x7347208af08063 0x2c1c5800d0322))) (q (q (w 0xc41ee84cf0916 0x2ac2aa43dd825e 0xf740e5809f014e 0x4bc00581cd0062) (w 0x2bc42938b1a8063 0x387a04fc1cd0aaa 0x387c0c840a7839a 0x2ae006800b1546)) (q (w 0x5c459083d30995 0x136c024812f001a 0x734097809f0396 0x27c0e5838b0156) (w 0x1fda04fc12f039a 0x77c1cb8305065e 0x77c36940ab852a 0x2d42e880ab0536)))) (q (q (q (w 0x1c6c38481c30e5a 0x40407940ab84e2 0x73404f8af10aaa 0x13442b188928203) (w 0x4042458adb09b2 0x734018809f0c4a 0x27e26d82428063 0x14e419340318062)) (q (w 0x91c02641018d86 0xeda026c0c1018a 0x390402440c19676 0x4be57881cd09b6) (w 0x15520b8c1df0fed 0x213a0c8c1cd01e6 0x28ac0ed884d12ba 0x18945ca85171d06))) (q (q (w 0x3bc0c884d9039a 0x10dc026419189b6 0xc40e684d715e2 0x136c0c880a3129e) (w 0x26ca018c12f014e 0x74442b40a78dd2 0x2a8c0a0412f9072 0x38c3bc41918062)) (q (w 0x3a740eb880481c7 0x64426d87d083bf 0x284c19340318062 0xb9c1a941918fa2) (w 0x91e1c986748487 0xc6018838b013d 0x133a04fc20f0991 0x2a4c28842e79c2e))))) (q (q (q (q (w 0x5443a48408864f 0xe5e1aa83988727 0xd421e9c15d0f3d 0xaea010c01f0042) (w 0x18aa1eec05900b6 0x88c4af830b057a 0x10de5d5890c8813 0xc32264c56109e9)) (q (w 0xc361fe816d1b2e 0x26ec3b28307097d 0x12145c443079296 0xb2423988bc87fb) (w 0x10da265c62f0c5a 0x1de2183c765060e 0x2a345544437802a 0x22d44a488ca899f))) (q (q (w 0x295c2a644e5921e 0x7e40fb829c89df 0x13ee04d883689f3 0x113608c844d1145) (w 0x21b2282ca351945 0x5b43c145158b0e 0x2aac48c45278aba 0x51c01287528a5b)) (q (w 0x275c24d83ff05d6 0x19942ec85fd1186 0x22fc220861d1ece 0x1c8c151815d053e) (w 0x9c404c83af111a 0x232c3e688c88937 0x1dea24dc49b0a5f 0x58c1d7453393d6)))) (q (q (q (w 0x145c2a3449b8936 0x15342aa876f0ed2 0x734018876b087e 0x2ac4579449b8936) (w 0x306c2fd8aa31432 0x14f62688a3f15e2 0x1fdc5098aa31d75 0x264446861b12b6)) (q (w 0x29f40d5854d0d92 0x1b8a2a0c54d0d92 0x7340a085550a7e 0x6ac24d803b0a82) (w 0x15060f88f4e8937 0x151e3ff8543853e 0x13740ea8a131041 0x151c4ad45498356))) (q (q (w 0x9c404c861b0e46 0x126c2a4854d0d92 0x296c7e68d888937 0xa423987eb0222) (w 0x20404680931c2a 0x277c3a887750f6e 0x151e0b1854d087e 0x20fa241c4831a89)) (q (w 0xb0c2aec1e31b42 0x1d443658385059a 0x21ec45c88e904e2 0x19da161c49b11ca) (w 0xe1646482cd8386 0xf5c7cc80bd16d1 0x296a2c9ce151bfe 0x1dbc2cec0811a3e))))))) (q (q (q (q (q (q (w 0x164c014843f0ea2 0xb0c027838502c6 0xb0e0d584830ace 0x20622e5c49b0cc5) (w 0x186c19e87f700e6 0x151c2e8c54d0ed2 0x16e425c802908e6 0x151e16185cb0936)) (q (w 0x19e2c980670aa9 0x17440b1859d0ea1 0xa4239843f0ede 0x172c2a3856700ce) (w 0x19ba033c2c30356 0x26ac7b382790afe 0xd644524279961e 0xabe0ac8399055e))) (q (q (w 0x137a161c99f1259 0x3a122a3c82f1a7a 0x14f22bfc06b14ca 0x1c3a2c9c06701e6) (w 0xb4617682d103c6 0x1d4450e8acb0222 0xc042c9802913be 0x6ac51788b910f6)) (q (w 0x126c03384c911d2 0x2c4c51f80288993 0x67418783550232 0x19c26488a3092e) (w 0x2bc224bc49b1172 0x169463740b98172 0x124e249853c8993 0x2d1a29ec5af17cd)))) (q (q (q (w 0x306c30e8ab1056a 0x13262648be70bf6 0x1a022c9c0011099 0x1d442c9835b0252) (w 0x125c1c280ad0246 0x96c179412980ce 0xedc58983551352 0x3d6c3328c1b053e)) (q (w 0x4a41bf806b168e 0x58c09184c9079a 0x2b40d583850926 0xe3a056c067092e) (w 0x2b605681298356 0x126c45c899f11e1 0xb4456542f3815a 0x58c44d8a1d027e))) (q (q (w 0x20422d83fb133e 0xb0c2b883010006 0x2b41798bdf070a 0x10d4605400380ce) (w 0x4a2033c45717ce 0x9e402740038006 0x8640408966815b 0x243213cc58b08ba)) (q (w 0x19d2001c003059a 0xa7c2c68ba7129a 0xb0e324861d0c32 0x1f6c2c6894b0ce9) (w 0x17642e3868b0b06 0x2d7c33a42d18c92 0x1cdc4a58ba705e7 0x176434587dd0fb6))))) (q (q (q (q (w 0xb0e324835d0586 0x6ac4808a130dc1 0xe140e6804e870b 0x2062249c0030936) (w 0xb4422b44979426 0x3ecc1ae83cd1582 0x284c5bc882f162a 0x7340ea8493092e)) (q (w 0xe1402181ab0062 0x2c52168c0030936 0xc40e68bdf1426 0xc1c282d10086) (w 0x145c19542d18936 0x75403985551032 0x1524018876b039a 0x126c1c281ab063e))) (q (q (w 0xb4600182d1016a 0xcae01d80731629 0xc7c24d838505a2 0xc0d581cd0062) (w 0xb460f386b88007 0x2802249c1f10f35 0x124c5ba449b8006 0x24cc0d5875102fe)) (q (w 0x124c42644c9933e 0x27a426445839016 0x1ffa264c0030936 0x284c24988210d5e) (w 0xd741ad890f1082 0x24241388737136e 0x126e001849b0992 0xc264c1ab0239)))) (q (q (q (w 0x4642a9458b8936 0x5641e180ae8b27 0xf5440a855b0f02 0x1da43ba84031012) (w 0x9c42a688cb0dce 0x23243fb881913d6 0x2be23988731172 0x156c404846f0a45)) (q (w 0x68c0b687770f06 0x20540de81170787 0x111440583d5077a 0x1da413886e70ae2) (w 0x6ac21f87b71f9a 0x15343ba85030852 0xc43b587eb08e6 0x36d45bc41bd82c6))) (q (q (w 0xf0a1dec1ab0dca 0x44414c899300ba 0xaa455481b1022e 0x3f3421481bd077a) (w 0x1c243ba87b70a06 0x9c42a6843f0fd6 0x2bc0b1847303a2 0x1dac0eb81d50b16)) (q (w 0x2be2b8849b0062 0x6f64818db51041 0x6ac05783bd89ba 0x101a057c49b03aa) (w 0x4444c9829900ba 0xaa455481b1022e 0x1c243ba85030852 0x11cc138854d0fd6)))))) (q (q (q (q (q (w 0x1de21e1c0310ed6 0x20a40728125013a 0x4960e68b610026 0xee4064804712f9) (w 0x202427785570e52 0x20644f580bb1196 0x1dac0e688c90fee 0xf0a05dc0430062)) (q (w 0x110421f87b71f9a 0x58c018876b08e6 0x6ac02181250176 0x126c0eb81d5015e) (w 0x27407140bb8006 0x2b7441480e50082 0x2062020c1cd16c2 0x83204ec7f71b6a))) (q (q (w 0x1040c6809d02c6 0x6ac05d80b50232 0x7440eb876b0006 0x110424d803103aa) (w 0x126c0ea83bd015e 0x15b430840418356 0x10401d40af8ad6 0x27604e81408177)) (q (w 0x126c0ea81d70356 0x77c6da88268193 0x38e0ea81ab0282 0x11141ae89eb11e1) (w 0x38c3808acb1202 0x1dac06481630076 0x126c02081ab0062 0x7540d58141037a)))) (q (q (q (w 0x75c04e40c98936 0x6ac0c8409d83aa 0x6363cd8ede81c7 0xf3402680650845) (w 0x117407285cd08b6 0x1c240c689930102 0x3c3415482710e6e 0x2ec092849701c6)) (q (w 0x6ac0a081cd0006 0x136064849b03aa 0xdbc5a1815d0d75 0x86c17688cb0102) (w 0x3b34344879b01ca 0x21cc3fb88190aa2 0x1cdc08c88bd117e 0x264a032c2710e36))) (q (q (w 0x86c1ac891b08a2 0x3b7c0fd82c7057e 0x154476686890abe 0x1c6c15480650f36) (w 0x73413887370e12 0x7540eb81ab0282 0xc43b580b50232 0x32402680bb0992)) (q (w 0xe00180410936 0x1b9c0d583e50bfd 0xa4415b404184e2 0x1bea026c35d07c2) (w 0x5241d7406582b2 0x2c9c54886c48177 0xd430683151bc6 0x16d2064c56100da))))) (q (q (q (q (w 0x38e05284170bde 0x31ec79387a90999 0x13445788513032e 0xb52092cad715d6) (w 0xd744db872d0132 0x8a428989390292 0x5f4092893115ae 0x49600188ef1192)) (q (w 0x14a4515895d1195 0x144a0aec5170a56 0x2ee45c815d0176 0x23c20c6cad70005) (w 0x5241148db3075e 0x49405d818d0a26 0x2ee001817d0006 0x2abc44685391f05))) (q (q (w 0x187a092c02911de 0x14a42d18a2b14da 0x1fda0becae50a56 0x223430d8ebb036a) (w 0x22e40ae818d8356 0x57600180bb024a 0xa7c28884a51c5d 0x2641d782e10292)) (q (w 0x188c16188f0832f 0x4940ae817d032e 0x49600180bb12aa 0xaa4424801516d5) (w 0xebc1708149029a 0xc09280bb0132 0x124c478401582ba 0x268c4b187fb1592)))) (q (q (q (w 0x57400a88eb0c36 0x3240454015824a 0x238a05dc003002a 0x15842928c331782) (w 0x33410883a8824b 0x8bc2448c8d1c4e 0x324682818f0822 0x4946458561160e)) (q (w 0x32458380bb0742 0x2ee00a85610006 0x22242428b110841 0x1fc04540c98ac2) (w 0x3c6c515408b8ac2 0x23143a087f7033a 0x26a066c0031172 0xe840668b8f061e))) (q (q (w 0x1fc014844d0116 0xc00a80bb0ac2 0x22e68b8ae4802b 0x2ee25c8a89163d) (w 0x5420b808b0839 0xd9c08040158006 0x540d58003019b 0x3c23f8ae0802b)) (q (w 0xfb41bf83b71d0e 0x159c4c8806b169a 0x176458c8aca801f 0xfec6e785c30292) (w 0x27ec1db8daf090e 0x24d45428279079a 0x9c4384892b1192 0x159c5d6877d05ae))))))))) (q (q (q (q (q (q (q (q (w 0x269449c406b814a 0x10fc3968ab500d6 0x5446480030386 0x33e42d2846280d7) (w 0x5745de802882bb 0x22cc3b982c91376 0x542b388c900d6 0x37fc16b81fe80d7)) (q (w 0x2d9a0aecbad014a 0x294245815d1f22 0x2c1c5d6877c82fb 0x1cb43e14197814a) (w 0x81444941b58386 0x77e0ab89971392 0x272410182050c19 0x8362458535132e))) (q (q (w 0x18fa0ddc1150375 0x265444742298aae 0x40c446422f83ee 0x25fc1f08da102b2) (w 0x284c007882d1272 0x57c0ad884d0a56 0x232447783af029a 0x70c3968919112e)) (q (w 0x54166856716f6 0x27a4498400f8006 0x56e29480008207 0x57e001800f0206) (w 0x298404c896311e1 0x269447942798356 0x57c13c81b90392 0x1b24384800f1402)))) (q (q (q (w 0x70c2a682710e5a 0x160457f8318801f 0x141c59e8383025a 0x834558869b09b6) (w 0x2d3463e89c919c6 0x4b6294848b06f2 0x130c2c082fd0631 0x224c2838f9105be)) (q (w 0x55c1bc89c903be 0x55e2458c7d15ae 0x2abc0e089eb1059 0x63445c415f91de) (w 0x1b24000815e831b 0x4b401485290a9a 0xc00780150356 0x2b444f58828825b))) (q (q (w 0x27ac10a415f8552 0x14e402081388383 0x2b940c684f11426 0x6ac0ab8cad007a) (w 0x1061ae8186807b 0x280413c82e111e6 0x540968271007a 0x8fa007c003001e)) (q (w 0x1e6401ec461054a 0x231446585db0552 0x22fc45c88c91186 0x3a096c1c30f56) (w 0x3e0d58003019a 0x14a4007800100d5 0x11f430141578006 0x14a44d183550d36))))) (q (q (q (q (w 0x57449a8157086e 0x159c5d68003014a 0x299a0abc00f002a 0x18245f4858d131a) (w 0x2e3422d41878f8a 0x2941da840b09e2 0x70c0c3806a831b 0x5745728555031a)) (q (w 0x159c5d68157195a 0x6ac001800f002a 0x258c59a880c80d7 0x3c6c13887090312) (w 0x10dc0ab89a31456 0x159c00180a5175a 0x1ae0358015001e 0x10e0e689a70085))) (q (q (w 0x1ae007800300d6 0x254c71780bd13b9 0x7d4786820505be 0x2940c5840b16b6) (w 0x8120abc9ed0a52 0x55c4cb857f1436 0x65a0abc529014a 0x6ac29481570002)) (q (w 0x55e001800f00d6 0x5242bb80bf0fd9 0x3c6c27884850a22 0x15343648b8f1426) (w 0x32b4572817d0052 0xc035801502ae 0xf346ed4157801e 0x5765098f1b09e2)))) (q (q (q (w 0x7fc31a8b2f01d9 0x349c18b83110102 0xf345a98ad91e1a 0xedc33081f501f2) (w 0x62c205896f16b6 0x14a44f688db02ba 0x6ac0be80a5002a 0x55c001806b001e)) (q (w 0x2314020893280d7 0x70c396898704e2 0x10c03581570083 0x6ac1c78003001e) (w 0x2b5c7f18b408007 0x19041098f1e801f 0x17542c4846b0b6e 0x3b3410c8b5304fa))) (q (q (w 0x15443b489bb057a 0x10e08c854d0ee6 0x2c3a035c35b0641 0x2f72076c0030aca) (w 0x10a46d540f98f4a 0x743f58b650222 0x5760e382f482af 0xcbc2e08abb0575)) (q (w 0x1b043d387c10cae 0x1dcc3dc835706b2 0x8f411b838682fb 0x15640ce883f02fa) (w 0x24ac21f8ab502fb 0x225c48c86090906 0x24e446480031246 0x87444c8582830f)))))) (q (q (q (q (q (w 0x24c40e1872d1192 0x20320c3c939030e 0xa7c30d818b8a82 0x6360ce8a2b107e) (w 0xa3c5cb40ed81da 0x18742c685d9070e 0x20fc0cbc29f0c3e 0x6220e4c8c11186)) (q (w 0x3b40e441df93d6 0x96c4ed41c98006 0x20cc42181ff8ab2 0x7fa106c847108a) (w 0x201440187f31002 0xa8c106853f1806 0xd5c1ac883f054e 0x2ad4076860906b6))) (q (q (w 0x3b60e48003087e 0x6720e4c5b300d5 0xfca076c18d01da 0x70c396850d130e) (w 0x153436481c8831b 0x6360c6819c8393 0x4e20ffc0ed030e 0x9440c3420d93d6)) (q (w 0x3b607681ff0006 0x24342958c03155d 0xf840e4884d133e 0x1f3407641879192) (w 0x1062076c0ed030e 0xf7c1cc41878a56 0x7fe5258a508393 0x629f80011191)))) (q (q (q (w 0x8561aa8a0d0d31 0x67c680010215 0x14fc601861b0ffd 0x3e34085800102c6) (w 0x232c0ad88c88003 0x1fc5ee856282b7 0x836106880e843b 0x83211bc61b0fd9)) (q (w 0x7bc11b420d829a 0xcf410689a70926 0x11ac076848b0052 0x15343b481490dee) (w 0x21e20f7c00102b6 0xeda106c27f0366 0x834478840b09d6 0xfec014833d105e))) (q (q (w 0x144c1bc846b090a 0x2494427852b0a22 0x5342a6876903de 0x3b4001800102b6) (w 0x1cc75d40018292 0x12743ad847b096a 0x4fc28085030012 0x2343fb845b07f6)) (q (w 0x21cc0d580bf1f02 0x6e400e80810eea 0x5363cf854d0d92 0x67426b89d30429) (w 0x70c3e288cb1182 0x232445e814d118a 0x5340ef8eba829b 0x3b43cf88cb0356))))) (q (q (q (q (w 0x23ba0a6c0030002 0x1a46a241df875e 0x3f541e58fce83df 0x7bc10ac56311da) (w 0x2c0a0efc1df046f 0xa43cf861b020e 0xc49c810303be 0x2bba0efc00101da)) (q (w 0x57213cc5ef1926 0x2341ab835901a6 0x6e412d8acb143a 0x239c47488e510f6) (w 0x15343cf83af0d92 0x27ac401415d84f2 0xfc4577427d904a 0x2042f789ab08ba))) (q (q (w 0x96c0358138856f 0x1ae40287ed1426 0x128c53f8dbb0c3d 0x116c211800b0022) (w 0x287c0358fd50662 0x2fc04082b70ac6 0x1e7c36481070372 0x57411b80290a9a)) (q (w 0x2e00180ed0252 0x2982008c083055d 0x70c39681ab130e 0x20e3c581b900d7) (w 0x41e000814d0016 0x4a64578533100d 0x4e6040843d08b5 0xedc0bf8c0516e9)))) (q (q (q (w 0x158c47689e909ae 0x4413b415d8272 0x6ac4478915170a 0x740e1872d13d2) (w 0x6e40ae80290222 0x1e7c0d5854d0d92 0x77c00580ed0006 0x2e0838001029a)) (q (w 0x1d7a083c9e90871 0x24ca0aec47b02da 0x2c1f1823793d2 0x1e402383b684ef) (w 0x13540f680c5018e 0x213c008882f101a 0x43c082829f0052 0x22d43a684e5036a))) (q (q (w 0x7439686c904ee 0x70c2a6879f0102 0x246c44d890f0ea2 0x53400081df0016) (w 0x197c1e78fce8017 0x3840998874808f 0x2a03cc0a50916 0x31cc57740c582b6)) (q (w 0x7042458b3b13f6 0x1b2407d81b907ca 0x6ac2a6879f075e 0x4cc101860c829b) (w 0x56e58380a50916 0x2874565870f1f95 0x11c10141c183c6 0x1f3c023c6450c7a))))))) (q (q (q (q (q (q (w 0x6e4040845d0772 0xa42a686c90ed2 0x38c2b18b0702b6 0x56a071c14d014a) (w 0x1bc0418133040a 0x29a459d80e1154e 0x2043cf80fb0916 0x1be2a686c90372)) (q (w 0x98a041c0e30105 0x70449341338102 0x20c09989e9111e 0x6e403780290222) (w 0x38c2a6879f0d92 0x27e418c406f8602 0x28744e682bd006e 0x11742b1892d160e))) (q (q (w 0x26447880a504c6 0x1b2407d81b90102 0x314037854d0f3e 0x2c00080ed0006) (w 0x8744dc88c4806f 0x230444f81190052 0x1be07680031192 0x2d0406084110ac5)) (q (w 0x14d426a848b00fe 0x4144268029105a 0x3ec45981b50232 0x21bc0088bd28107) (w 0x92c3bf81111152 0x6a406040118052 0xd5428384110b8e 0xe642b189fb154e)))) (q (q (q (w 0x1fc5348b3b01c2 0x1bc04180110916 0x1cb4076800b0356 0x7404080fb0386) (w 0x1e7c2a686c90372 0x460008003006e 0x2cec2b1833309bd 0xa4417848b00fe)) (q (w 0x6d408c8105109e 0x3ec00888cb116a 0x3b400180370f3e 0x2322000c00b0002) (w 0x622005c0010b0e 0x3cc08580119806 0x4f201bc5870882 0x28bc25b806f93d2))) (q (q (w 0xebc01bc1ab006e 0x6e203fc0ed0002 0x22e42a686c90272 0x403f8587006e) (w 0xdbc3b1403781da 0x70c33b806e80ff 0x1cc6e3400b8016 0xebc45c8a011426)) (q (w 0x153436481ab1d76 0x2c0dc804d0f3e 0x401b854d0d92 0x42c74180108017) (w 0x140c28c815c8023 0x23c1ff8e6b027e 0x1b240dc801d0eea 0x116a01bc79f0a9a))))) (q (q (q (q (w 0x176c65d404d90a6 0x134041c8c500df 0x20401b88b909ae 0x1eac36480110372) (w 0x22f446181c30a9a 0xc43988c91182 0x3b400580010d0a 0x460008587096a)) (q (w 0x1eac33b806f0279 0x20e201bc1c31192 0x2cfc40c84711426 0x1363b0804c80df) (w 0x20403788b90106 0x22f446180370372 0x1eac01488c91182 0x1a142a686c90386))) (q (q (w 0x400180110b0e 0x14ac5c7400b8016 0x2d3c0b5401186f2 0x21e402d80d1022e) (w 0x70c39684f3041a 0x21d451580a0806f 0x2b3428984910a56 0x1fda037c0a5082e)) (q (w 0xcf430d881903e6 0x222443a889308d6 0x2940378563160e 0x4401480371172) (w 0x2c00086850292 0x1da4460887301da 0x3e02008c0030a9a 0xde0408a6900f2)))) (q (q (q (w 0x70c3968c490ab9 0xdc014811100df 0x443cf81b901f6 0x3b4000854d0d92) (w 0x21cc45f81ab0016 0xe6a008c0031192 0x16c1c940379b42 0x45c2608453084e)) (q (w 0x15bc2b6868a80f3 0x42c380108107 0x3b416d800a8023 0x87c4ff400b8292) (w 0x15444dd836f01ae 0xa408c8773033a 0x22fc07680010016 0x227c00188c110e6))) (q (q (w 0x23e3cf800b8022 0x23c08284db1031 0xa2047c011113e 0x227c005808f0f0e) (w 0x600085870022 0x3baa005c3cb1a05 0x1ccc42280119b6a 0x4047c1ab03a2)) (q (w 0x75424b40a18006 0x58c2a440c18216 0x2e52060c0010182 0xc43b587eb0a2e) (w 0x30600080c10a92 0x3162808e0d1de9 0x1dac13f81b110f1 0x91a070c3ff0062)))))) (q (q (q (q (q (w 0x4439940e38caa 0x7540b184968023 0x3b600081ab0282 0x6c408b830d0981) (w 0x13fc07088790802 0x1dcc56f854d0eaa 0x386018876b08ea 0xfec0708cfb0709)) (q (w 0x145c3c985010a5a 0x6ac0a0831f1806 0x15343ba81c30f8a 0x27ac46540e18062) (w 0x382085c7f71032 0x405080c101da 0x5040ea81bd0006 0x402001c0010356))) (q (q (w 0xc9a008c1ab0022 0xc43b58149035a 0x6ac06640a18a56 0x1252000c0030002) (w 0x18dc6aa4003944a 0x386158839c8183 0x22c204ac0950375 0x9ec7b340ed8bde)) (q (w 0x2492080ca9b1f16 0x8b474341119106 0x4ce10c83a2822f 0x4e62d18e590955) (w 0x18bc48786491219 0x5361cf8818827b 0x27520adc1af1e65 0x158409c415d8822)))) (q (q (q (w 0x32463d83b68273 0x127c23c41638ac2 0x25aa0b5c6330c5e 0x3aa4185418987f6) (w 0x7f429341a9911a 0x43c0d283c6835b 0x9d20d8c119022a 0xb040a341b58c16)) (q (w 0x61418580930596 0x51a0ddc7731376 0xb2c16081b5078a 0x2e941858b9d0b22) (w 0x230443988bf0446 0x2b7c4dd88c3113e 0x88c18441b58ee6 0x9b40ac8b2c837b))) (q (q (w 0x6cc290894500b2 0x6f20e0c10f022a 0x55440c41bd8e36 0x1d3c3fb41df8446) (w 0x23220f9c8c11172 0x2304106c8c51372 0x46c0ec8f6c843b 0x3db40b28c7883b3)) (q (w 0xee469b845682cb 0x2e944608a8b0b1a 0x94c062421f9586 0x23041228fbd0676) (w 0x3db409e40c5920a 0x102427e413d8592 0x2c2458681ad0236 0x16e411183c112be))))) (q (q (q (q (w 0x1dcc56f82710e36 0x28147b18974845b 0x91e33d88c8848b 0x23e40aa85750ff9) (w 0x51656d814484ef 0x232445c858f1b25 0x22e213dc8c51182 0x422157c8bd0fd2)) (q (w 0x3d542aa82331ca2 0xac61428afa8213 0xa40a6c14d1191 0xafe018876a856f) (w 0x2ce05b80b30535 0xb6063802d0945 0x158205bc3951089 0x552161c5571eda))) (q (q (w 0x206412388f91822 0x4ce1dc8132848f 0x191c25f846b0c81 0x1f7c33c810d057a) (w 0x1da40e187c501d2 0x219a086c8270a9a 0x6b44af42c79372 0x1dcc38d8adf161a)) (q (w 0x20429041ad84e2 0x72e0a483350396 0x1aec1b782a111fd 0x1954182830901a6) (w 0x1f343f0871b0b2a 0x230411182710ffa 0xce2166c873117e 0x3ec08d82d58396)))) (q (q (q (w 0x1c6c11183050612 0xb5e47f82a304e2 0xa8c16a42db86ba 0x23fc18280fb0236) (w 0xb56138871b0612 0x145443180f9058d 0x219a163c00110ae 0xbd643189b904f2)) (q (w 0x3d3a17ec9b910c5 0xc3e47f830d853e 0x219c188c35d039a 0xb1c17a886d05fa) (w 0x632163c00110ae 0x6360e1872d17ba 0x203217acf510fed 0xa7c17a89a51ea2))) (q (q (w 0x26841d2861b0e9a 0x63416381c30e5a 0x183c58f8544831b 0x9f218ac555178a) (w 0x17b218bc1dd03b6 0x9c438d80df1286 0xc7e163818d057e 0xd5429f8bb10d31)) (q (w 0x247c18b8689108a 0x6340e1872d063e 0x324c4e98554862f 0xc5e0c681cd062e) (w 0x384c09e85730ff9 0x1dcc38d87b9055e 0x9dc40e413d84e2 0x15343b482710e36)))))))) (q (q (q (q (q (q (w 0x23fc197829684ef 0xc143848ad1041a 0x836138871b0446 0xcbc0d6868911d5) (w 0x9ec0e5802704b2 0x3ec08d820d01ea 0xb1c11183050612 0x1c6c0e1872d039a)) (q (w 0x9443b98adf04e2 0x63415f83170b72 0x247c7a48924841b 0x70c396820d1182) (w 0xc5409e420d862e 0x384c40c8a1303d2 0x83418b81cd058e 0x9c438d80df0446))) (q (q (w 0x77a09ec18d057e 0x284c209829f0abe 0xc5c0e683151e9e 0x63415f80df041a) (w 0x94616688ca83d3 0xcbc0d688e505ad 0x9440e5802704b2 0x3ec08d813d03d2)) (q (w 0x1cb438d83050612 0x16e411181c304e2 0x63415f81cd058e 0xd741874027862e) (w 0x9c460813d924a 0x83418b818d039a 0x6364de83f4804f 0x443582a9073a)))) (q (q (q (w 0x9c0e1872d1262 0x6b47a48938835b 0x24c446481c30e5a 0x155c2cb41ad804e) (w 0xafa0f4c9230202 0xd744d281cd05aa 0x1cb456f81e91272 0xc0476381c30ee6)) (q (w 0x2464000886b1192 0x9e0d680271246 0x6b62b28b6f09a5 0x18ba0f4c301071d) (w 0x192106c56f0ad2 0x7e4137825f01a6 0xc141848055003a 0x88c4a289831c26))) (q (q (w 0xd5c10d8f5880ab 0x221c16483591c26 0xaa434480551182 0xaa402a868884a3) (w 0x9ee5b78afa84b3 0x2bea14bc4ed01ed 0x482163c6591f4e 0x1c6c1808a0113d2)) (q (w 0x112c013412184e2 0x83412843158242 0xc5416342518592 0x30cc1ba4315804e) (w 0x21b218bc4171e2a 0x24ca18fc86712c6 0x1c240e1872d04a2 0x1dcc3dc82710e36))))) (q (q (q (q (w 0x3ec089804a8643 0xc9e365871b057e 0x4bc0eb8afd0fed 0x164c436412f90ae) (w 0x3d4c5ca41d7857e 0x75e0eb835d014e 0xcbe018895515f5 0x942199c3150081)) (q (w 0x16e408e812f0c42 0x1c240e1872d0ce6 0x1dcc3dc82710e36 0x2312128c333004e) (w 0x70c39688c104b2 0xcd6138871b0e12 0x154219cc4ed1049 0x26cc0fc8149064e))) (q (q (w 0x834190835d1106 0xccc12883350592 0x16e413887730f72 0x94618a80270ce6) (w 0xc864b1899f1211 0xcd6492822d11e1 0xcee15f81cd05ad 0x932103c4ed040d)) (q (w 0xa5c27b8b9f1ca2 0xccc01881cd062a 0x13b43e8424d804e 0x7cc57e8206867b) (w 0xccc12682bf118a 0x76c19c41f3804e 0x74e0e9833b108a 0x13b440e822d1049)))) (q (q (q (w 0x7cc57e8ad10156 0xccc15f8301049a 0x2412055c02704a2 0x74c055833b016e) (w 0x7cc19a835d0106 0x70c3ea824d052e 0xccc15f8251062a 0x88c70940ab804e)) (q (w 0x1c6c0e9c925016f 0x1a457d41f384e2 0x8b601380ab00d3 0x70c39689a503a5) (w 0x22e20e9c2710e36 0x672126c8c112be 0x25460a800506e2 0x1da413886e70232))) (q (q (w 0x1627988730a9a 0x1442b81e5171d 0x22f2002c8cb0466 0x3a41e080050fd2) (w 0xc0446088b909b2 0x8b42b280ab0202 0x4040e94005804e 0x1600285650156)) (q (w 0x36c204acd6d01d9 0x13640748d930b1a 0x230445c877315be 0xc0401380ab045a) (w 0x3a42c3833481db 0x1404a80ed09b2 0x8b405580270602 0x74e15788c0800b)))))) (q (q (q (q (w 0x3ef419382230615 0x23d4138871b014e 0xb2401887730f72 0x7e47aa89b30292) (w 0xb240f9835d1106 0x8b42b284f503a6 0x140e68233057e 0xcea053c0270156)) (q (w 0x3b419a80c50106 0x15343ea86cb0eea 0x50428b81c304e2 0x2547aa85551456) (w 0x73415f8233014e 0x9c055822d000a 0x9e0458374800b 0x1ef2045c7cd10d9))) (q (q (w 0x14c54040959426 0x8c4104829502b2 0xd641ab8e130f92 0x23fc38d811b0226) (w 0xb241388551057e 0x214443089e90552 0xe92053c86710ae 0x70c28e872d137a)) (q (w 0x1400a80a71342 0xa5411840ab8206 0x52438f8a810722 0x384c10681f70096) (w 0x1b2c3dc80fb0226 0x9c43b985510e36 0x14ba025c2c9057e 0x31601882b70a16)))) (w 0xed8156 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16644522015),(1,8892389116449197031538),(2,129208052826167),(3,8671010155020405497970),(4,1805962143481282566),(5,8670938105125499658439),(7,120410953343090),(8,1035948317663830047),(9,16107331696),(10,1117021915707818015),(11,7383693401798483610300884095459404),(12,136903090692231),(13,53174921293819925693719580242392301578),(16,517972787932028935),(17,1121525515335147634),(19,8671010166567828275334),(20,14362820694),(21,1396179110094872614),(22,576949579437717825921834164366),(23,69521278119894782356971552),(24,1761313),(25,1040455773166624950),(26,1058472920454586482),(27,122113314147677672334180384),(28,1085489019654225950),(29,129208120197234),(30,61147023406922232258791382398603231266),(31,995415378242396298),(32,138554572750880),(33,41875712499087597571572102429506199583),(34,1080984319642722416),(35,344406966280489292627176340900462405435506),(36,85772108693537),(37,716135566630379553),(38,76171477306278366437564558),(39,139104395845792),(40,1080982120619196528),(42,767614102499545250082788401200),(47,968390482010357899),(48,139103052914721),(49,126458200121478),(50,1346594981489491974),(51,72846414689906435354992672),(52,1121528814138679482),(53,1080977162414317583),(54,1058472920454709362),(55,309521583516890365980823404559),(56,10551947481160811274251),(57,132505043935377),(58,1080947483117223969),(59,8855491060922825105507),(60,30510028758989411291672900727860142936095195283470),(61,26297162157928485549760538),(62,111611974123661),(63,68722698330144),(65,208915598712892),(66,76473745654661374050680946),(68,12214755382),(69,1134993975637073950),(71,126450682568735),(74,86871686520862),(77,12215099446),(78,837756396002091039),(79,9298275986130812846194),(80,12618559321049605070875),(82,14698537099),(83,8855274911780412252190),(85,74962256311710564147978272),(86,626472622171607642555710652531),(87,202317723639856),(89,1360131620237221905),(90,12214255649),(91,1396179113316147255),(92,1139543211305279520),(93,1058472920723611763),(95,1288047087694594065),(96,606659232653117013927694352498),(98,74962071623554408823316513),(100,71032915284526946693070962),(102,14698135585),(103,8671010164365583343730),(111,1396172515172605977),(112,175929444081696),(113,940948080690412007721328410677),(114,7637672708778065272974),(116,14362787926),(117,391843406298734606),(118,74962256311710564148002871),(119,14429650968),(120,8670960626971792859293),(121,995415378846400626),(122,13892837521),(123,136899802103841),(124,139104396075040),(128,1139543212648317114),(131,9150666038282174070815),(132,1135044006033735710),(133,837737704304345104),(134,579420622632206807815378780215),(136,9298194897142962077738),(139,1040430481513177223),(142,131951999451169),(143,10268844173),(144,8855473085557179342880),(145,1139539364089143503),(146,41875712499088807383011130715090862194),(147,819738698756382743),(148,76473413347497382798090256),(149,1121528263039909912),(150,623996742056138876513560248354),(151,1121498572400312353),(152,1135009371148656672),(153,127001713762343),(155,963857191877664907),(156,8892389116447519326322),(158,9298244507114385752123),(159,409868250168680467),(160,10604478497),(162,1058472370967797874),(163,32342455257716895141478406),(166,74960263689512799902842935),(168,1787947744971800582),(169,1058470171944542394),(170,1396163716931960857),(171,3858185466848698294028083097479201133080797199),(172,1823976541990764550),(173,91276150149420263764385819),(174,71032915284527497791234162),(175,139104327442456),(177,596758131850837812301245366386),(178,503637012845616319352831089184252593659910),(179,113813011087375),(181,916177787546131378791088799762),(182,1841990940500246534),(183,4685796232327918672635962653196402),(184,837748699420696601),(186,1837523629186318408),(188,7637843856559558606982),(190,492749472769627473792103545274663564492832),(191,1080966175754780784),(192,8671010166567827783815),(193,1058466873409265803),(194,17594266599438),(195,1058466322848129158),(196,914293953456300074),(197,9298244477427370655760),(198,1139547055837872161),(199,9298240006262598221958),(200,10604380193),(201,5801393134317497642352485331558432),(203,1085430739296378929),(204,36574286205931623916429337),(205,3579439764158967585178246059538173872339894287),(206,491552),(207,175934544412704),(209,1751918947952836614),(210,1472695771055865862),(211,606657117106701645274896547980),(212,6288116491816483679071803713773590),(214,76473745627646373356232819),(216,193140409412957761349448032266),(218,4746653355894327899029282692218902),(219,1414163272303001611),(220,1288047087694594062),(221,19109822904840388575423500195379535894),(222,238051180077078),(223,1121528813870399670),(224,262474420308425724203454652439),(225,413),(226,14942272545964605792262),(227,31133529438102815655477258),(228,563013732343971872),(229,396188872907138494791183392795),(231,7626495532557135621407211329585186),(235,623997043475594717319651581985),(236,4125794409231288888138392282597397246993645578),(239,93698613893532955041022007),(240,50180385232885341968700090921890496518),(241,1823976542863245327),(243,14351814606019314769930),(244,12483543095),(247,1139543212648161466),(255,9335169526511544115314),(256,131955220398112),(257,98416089710726),(258,124804368777350),(259,1121498572266094625),(260,14905419600110310195234),(261,92918531571846),(262,203417369485362),(263,99515601338502),(266,5132063720829772909830683879923826),(267,194621209362531),(270,1117024664419778618),(271,487326225001291244468859455561918526734391),(275,247605841542286926641138581510),(276,134152364900451),(279,166042362265635),(281,16711901344),(283,138554572242976),(284,7302553858654636807934968194465862),(285,14832754830),(287,2535600816102105216254874847871010),(288,69520835506141546326319119),(289,465521978768795551508016021619),(290,76473745587089785239273586),(291,62480653153573281178749314392631230519),(292,8671010166567828144242),(293,963870386419859479),(294,886434588963856399786253434935),(295,8671010164368804855922),(300,792375328036014906303717367863),(303,10994736881380184383498),(305,129207314800782),(306,9335137998015013806219),(307,47832447057951),(308,170436315242534),(312,432),(314,2515303549404408924402198767779874),(315,62265288065343995800830007),(316,1139547061341741286),(317,1139547610694828239),(318,1139537156407230480),(319,463918595677175822),(321,508936997013020697),(322,9187564045424532250829),(323,136905372786861),(324,143617366974359995321851920390),(331,16711401505),(338,1657391190910009385),(341,508963386432938001),(344,1121528814138736847),(345,3691298838),(349,58830449360938),(351,704545),(353,916146661986501892092209881143),(354,1080990366620844054),(355,139104932946034),(358,8486340012164682039351),(359,11289668611578937106450),(360,2028377149487147582856308617043978),(361,29058400273),(362,3245579232650289614496578176213030),(363,396188871173131056457101828151),(364,102816485367922),(365,396188871984801313647841730615),(366,9335174030110165229682),(367,100617327632498),(368,265738768441663502),(369,837769598330101906),(370,247603725516224686323537100806),(371,968387732626915470),(372,837768498751094899),(376,11437499269896189689875),(377,1693485959163576369),(378,8892168409826388819984),(380,139102986346675),(381,76473745654661373983580336),(382,1035914783834906654),(383,69821590910728050070388750),(387,127248593081348227099713558),(390,16174546993),(391,16174547004),(392,132499540238369),(393,132506923385005),(395,9298240006267967594703),(397,9187564043223428407410),(399,9298239963925561212958),(400,8855419008822787964959),(401,76171477279255116050219122),(402,9335174026812368273522),(403,71947690556305844643341567367108108311),(404,21475098641),(405,5030634338628059645476522349961330),(407,1121525514529300513),(408,1139547061341700301),(413,48058601809353645907959841),(414,136899802038305),(417,11807051242935553966112),(418,175925820104729),(419,986406528108871734),(421,86871082917903),(424,517972787932479526),(431,139104932831451),(432,11585118260682304167978),(433,126457998794886),(434,83572547788824),(438,129207784546474),(441,2515266397298923014271456770277404),(442,8670960626971927199878),(445,1139543211641364653),(448,3948013091777675517969),(450,113254932422687),(451,517972787999858726),(459,21476384800),(460,21475328032),(461,175925887369248),(462,21475229728),(464,1139539913844940914),(467,1751943688038268943),(468,1062978719843827884),(471,43432857034778),(477,13892845710),(479,32438948806682),(484,12027736550504451858438),(488,9150666050928169631776),(489,409845160357314579),(494,58830448975883),(496,68723436552224),(497,1135039611879743612),(498,113260302041103),(499,9150670514939941576734),(506,1139547055636545569),(508,1135043456009134108),(510,1121520566727778418),(514,12175256455500821782538),(516,886458763679773548575596142614),(519,86445796998760756637524026),(522,9335169526511544483992),(530,1058456975187476648),(535,1630361895557537869),(539,1080984316354281584),(540,74962256185607575356833823),(541,9298240006267967348906),(543,416),(545,1135020366264647741),(548,9187564043223227007144),(551,1504246261309063182),(553,1504245711217672206),(554,3357699275819103510550),(564,4612167953620597465117),(566,16980517037),(576,118211795902578),(577,1139547061341741171),(581,120410953375858),(582,1121514515318685720),(583,118211661160562),(584,120410684416114),(585,16979828881),(586,129208120082546),(588,175925417631776),(595,96725355237781912846336018),(596,1040445325591035990),(598,132506722214088),(599,170434436194342),(601,517963990765592607),(604,129208120172751),(606,1693419988130259017),(607,188022327492630),(610,1540278906820018198),(613,916141522391061676920597569591),(615,69519949954315977711378519),(617,16711868620),(623,14430077081),(627,16711778457),(634,9335137998015014060238),(635,16711409821),(636,20267163662),(637,12214255644),(642,3209981187697836023822),(646,139098757996576),(647,4612167953621134778447),(650,1134993971475644446),(655,113812742324363),(656,56628540162062),(663,1135043458022400058),(664,2028456387322359838346022978994186),(668,14698094737),(670,1053963823470993606),(673,132501688426545),(675,76170997573824014122450968),(676,119852807495711),(677,1139547608681250930),(678,428),(679,62565896143685233074757654),(680,3691397142),(681,63225878470678),(685,194620672491619),(687,175930249535536),(688,129208120270962),(689,15705358563),(690,15436898419),(691,15705333875),(707,8389091360),(716,8121098313),(717,86871687438366),(719,13282196226605859799080),(725,1450016),(728,4612231017211802509372),(733,58827899101234),(751,129207314784410),(753,1612416773058781282),(755,75264524660099074420359198),(756,5801279234161443803774831741747232),(761,94912114339021036592750641),(763,1139539913509404845),(767,10551803340134145040398),(768,10551893424771143295001),(770,335904),(773,4612203994514123972650),(774,1017933926738837618),(779,8855256894083166822423),(781,262161),(786,16980304032),(796,9298212975317508284491),(799,134155586650226),(800,134154512908402),(801,9335070435223637811314),(812,139104933027954),(814,9187537018878160076914),(819,13873068562593222631478),(820,3948067152569081397327),(821,9335169523759611019379),(822,626472622134709627167352127603),(826,206716307144808),(827,226515569549344),(828,25233924212),(831,2028471242300489109506482273075206),(833,563013732679901244),(836,21475762236),(837,1711436585663037500),(839,136899802136609),(840,1058472916629209118),(849,968357486459609111),(851,299615645461887276137289482254),(852,270233571908861969),(853,139104395829436),(854,1085497260689489952),(855,204817),(857,63779392733266),(860,14315123789751604543522),(864,15089887040847405711394),(865,86871888822305),(867,72544035498893657992978474),(868,3514655),(869,3547451),(870,127006882013353),(873,1035927979517337616),(878,3383583),(883,3547423),(885,32987429388305),(886,3187043),(887,3186987),(890,1630362445917470779),(898,1085496717980688557),(900,3547439),(901,3186995),(904,75264229273503114548084790),(905,8486213926214093299735),(906,5839142934),(909,3547447),(910,113812742332561),(911,32989308665882),(913,29058531360),(914,1080990366620844071),(915,14020088512500852293692),(922,216190376380383246),(923,3547457),(924,2914833282518483197974),(926,3318099),(927,32438814482449),(931,1121528812594897041),(933,1035908187906162790),(934,8120565792),(938,3514703),(940,1139547609016713330),(942,1504245711217672223),(945,4026925088),(947,3948067150369521065998),(948,3514711),(950,13356005721448725102666),(951,3416411),(952,64684246675877802044678174),(953,420),(954,3514715),(956,1080944184179867760),(958,1116972981198831736),(959,10551929453568162258970),(962,9298276019114752237646),(970,15053083657681976754216),(971,1139543212648104124),(972,1657393389933256784),(973,16979853469),(974,3481963),(975,17594266632214),(977,311),(978,321),(983,563012083009585200),(986,8080637785666051260531),(987,3416435),(988,3449203),(989,11807051216545395376158),(995,68722698223645),(996,170427993702441),(997,86871887847454),(998,8389599347),(1000,86871620321313),(1004,136905372336297),(1007,47832447205401),(1008,991348),(1009,30238918754318),(1010,68727597858920),(1011,9150666053128802877545),(1022,991336),(1039,424),(1050,1116979572227964958),(1055,393248),(1076,842271545871089778),(1080,14160683030),(1087,1121528812595151024),(1088,3221569574),(1089,68723436568618),(1090,940939013525403965817992208413),(1092,1017933926604423282),(1094,43432857034774),(1096,98968060395688),(1098,76170812840636257952587798),(1100,175925820129309),(1102,8389091376),(1123,5839044630),(1133,1139542662825287794),(1137,76171477279255118197964914),(1145,138554572242993),(1148,1540278906014588953),(1151,491568),(1152,927828394858102817),(1168,124259109585010),(1175,1139547609620996210),(1178,9335038907277064642675),(1183,1360149212691685393),(1185,16979845273),(1186,56628540211214),(1187,986399381619105906),(1189,3449209),(1195,3383599),(1196,113648177664750485859344414),(1198,563016481593065532),(1201,68727060520992),(1202,487304290122605574901487157185215698616354),(1209,3481959),(1210,1139547610090717298),(1211,15168348274),(1213,120410953302163),(1217,1360143716006101034),(1218,1139539913106628796),(1219,21475762208),(1220,2080555025),(1222,1693422187489157224),(1225,1360145915297792014),(1226,166033839439910),(1227,990912325082046578),(1228,131953677172766),(1229,270242368740130830),(1230,9335174029561348718773),(1231,562999985160060959),(1232,8121098272),(1233,7583793184),(1234,175930249535520),(1239,1139543212648317130),(1243,175929444237344),(1245,3449143),(1246,16979845277),(1247,1139535512979595432),(1253,927841589400092687),(1255,127008023109834),(1256,16979853465),(1257,16980353224),(1259,837768498281513018),(1260,3481903),(1264,3383607),(1265,1288072926284996630),(1268,925728),(1269,16979796113),(1270,16980336800),(1271,2312442300355490579888528234397719),(1272,235851083202582),(1273,136904634491087),(1275,1053941280395296874),(1277,139103053766856),(1278,3416445),(1279,2312442301262406305528384630046738),(1280,131953878056992),(1282,1139547610090455154),(1284,270242368471695374),(1287,71032952232058840738758770),(1288,1139543212379840688),(1289,1286297),(1297,1139547610761625714),(1298,1085496717980836020),(1299,8043600154838469697559),(1300,8486484121853924925523),(1301,138550948626493),(1302,1035930179346415677),(1304,1017931725836279922),(1305,1139534962686836850),(1308,8633787858466026315806),(1309,136901412724822),(1310,12322906976431257542670),(1312,16174882992),(1314,16980582641),(1315,1139539913106604205),(1319,810742502202261534),(1324,1035947773277192231),(1325,12765664862997775466522),(1326,1139543207480066078),(1327,9150638968851158327395),(1328,1080977170870697999),(1329,8670956116774760177821),(1330,1139531664151781490),(1337,66498484090639526938230929),(1338,9298275992726473170974),(1340,1139534963089514610),(1344,517946396431958042),(1345,136905372278929),(1349,1612345298024710199),(1350,8486322015906839584791),(1352,129207784136843),(1353,188030649032726),(1354,9335137989766931775669),(1356,990912327095312498),(1357,1139543212648317098),(1358,60150102410084754279964678472482504744),(1361,14429692049),(1364,63228026216470),(1368,139104060407989),(1369,4243233078744013463607),(1370,3416427),(1371,886401642377635721902182555727),(1374,66195662330929307807113371),(1376,132506990731465),(1377,8634112156672665083962),(1379,711652309847171095),(1381,58827899101210),(1383,931007081019862663705517760542),(1384,16107307057),(1385,1950190589711351839),(1386,14020088508102268911676),(1389,129207314866290),(1391,3449191),(1396,8634112154473641828406),(1398,120410617782426),(1400,1761484),(1403,50033080918045),(1405,2040012),(1406,16711393425),(1408,139104932962539),(1410,10670751777),(1412,463914196288331787),(1413,233649442471950),(1419,11142315362309506523184),(1422,986406525491798130),(1424,13423075485),(1425,74962293205176722878677106),(1428,98967590625448),(1431,85214298890254),(1433,8043748803866770071667),(1441,17044175241230),(1444,131951998795806),(1445,76473745587107379573063794),(1447,175930249314333),(1448,1135039612953886941),(1450,136905372786864),(1452,76473745654662473360932978),(1453,1671321),(1454,16174678121),(1459,1040449725517127830),(1463,1139539913509298381),(1464,94912114339020486568452129),(1465,1135033560404377661),(1468,1116979579208007713),(1469,1085494518957400233),(1470,14765252753),(1480,968389382498762887),(1483,517973337956999210),(1485,9187564044872695849074),(1487,1121522765751042255),(1489,1121523315976364201),(1490,886435798775119776134854410298),(1495,517972784979566618),(1497,1139547611097522381),(1498,1058472370632253645),(1500,115460667285618),(1501,1058466323049701515),(1505,1121528813870309583),(1508,10551929466762301792281),(1511,136905372827879),(1517,1035948325181448397),(1518,1441290985154633760),(1520,1058472920723677391),(1525,76473745650166570851860680),(1530,104576695564619044209549341),(1537,14765236369),(1540,66528037625888),(1547,9298280541963685781725),(1549,9335137995815588044944),(1560,1139544860908806301),(1563,9298240006267967471818),(1568,1139539912234213546),(1572,1441220608355901472),(1576,118211594018951),(1581,132506654941360),(1583,114852565094406983399596124),(1585,1085494518957662409),(1586,132506990485703),(1595,916177787583101432530488442964),(1597,1085496717980950733),(1599,1630361895557636173),(1600,13318999609771288756258),(1606,127008761258150),(1611,9335110971468507898056),(1615,1441220607819079721),(1617,10551929453568162258958),(1618,132506721845357),(1619,29922832695026112912244742),(1622,1135039612953878729),(1625,121510733349021),(1626,1044962122311057576),(1627,1139544862318362829),(1629,1657391190910009447),(1630,1085496717980852429),(1632,1121523315976560841),(1633,1044962122311319758),(1637,1139547610493149365),(1638,1139539913106481325),(1639,1139547609687875765),(1642,1612416766616059942),(1656,15237942913235048685655),(1661,126458200187082),(1666,1058470170803519626),(1668,15089945614031377539106),(1671,13651153627726985224245),(1674,129207784562827),(1675,127007486197961),(1677,13208413748962376736809),(1686,13893189647),(1690,129206509478030),(1691,1135039612953886923),(1694,129206509478086),(1695,9298280541963685626060),(1698,139104396075212),(1708,1121530463137489065),(1710,1121483178768482438),(1711,1441220604194979857),(1717,1139543211507310793),(1718,16980582621),(1719,16980582560),(1720,1010267275345448851108805279782),(1726,9335151511563211866289),(1738,1747451634491203618),(1744,1819509228529131554),(1745,819754099772031030),(1748,71032730817082908377956486),(1754,10537345169),(1758,1139539913509134509),(1762,11585118287072999202845),(1766,118211392708743),(1768,166037463367694),(1774,13355929156955920539687),(1784,1040455772025569414),(1793,8523413693780991590534),(1794,1058470171944542378),(1799,11031603344631304355874),(1801,1396179110363324454),(1802,127008023109774),(1804,136905372819687),(1808,487304290122605574901487157182466651111458),(1811,9150666051479267508390),(1815,132505379897520),(1816,9298276032309361516649),(1818,9298240006267967209642),(1819,1121528813870399654),(1821,37783396502000237560561704),(1834,13577348635934797389872),(1837,8892141388778314014750),(1841,1139547610761617589),(1843,1139544862318485692),(1850,1116991675178483832),(1853,128103306305670),(1859,98967590600871),(1862,9150404784419448447030),(1865,1080950781651591198),(1867,8486430102296889712670),(1870,1040418382992457758),(1873,1121521114201645228),(1876,1035941176207327271),(1886,963870386016215063),(1889,1035926881885814886),(1891,1117019163639873575),(1894,1396163716931960863),(1901,138554573168781),(1903,11807051242930184871984),(1908,8855211862487154671756),(1909,1035914785915191329),(1910,1117027412125221016),(1912,1067448230181216398),(1917,91284894117785883143143462),(1924,13893156879),(1926,127007485730951),(1930,129207314800775),(1938,1085496716705767594),(1939,1085496717511073962),(1946,8043744286519219970071),(1954,1612416773058781222),(1959,16174678176),(1962,16711418013),(1965,132506654679185),(1966,549957784193497929607120731413282958934050),(1971,139104396075184),(1973,1080962878159519856),(1974,111829881506892948957519927),(1975,175929980878865),(1978,13208386729564038815799),(1982,1080992565912535083),(1983,708177872841491411418101317646),(1990,9298140900131283918875),(1995,1135035761441079339),(1996,72846414748459278966317232),(2000,1040455771018895529),(2003,139104597401805),(2005,130304208887976),(2009,1117010368755138712),(2014,8486484144393913065499),(2022,203417369329699),(2026,74962293200719308108980422),(2033,120410953343179)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c6c36585f30abd 0x3b2081c35d0e6e 0x1400a80a70096 0xa7c17a40a78156) (w 0x232442b874d0c36 0x2ae0538005002a 0x3dbc14f818b1455 0x1d345ee8399134a)) (q (w 0x2694241893881db 0x2ac0e1872d01da 0x88418540ab814e 0x1f247ae40ed8236) (w 0x1b640b4819507ea 0x954076815102b2 0x1c7c19b81b703f2 0x11dc3238e6706aa))) (q (q (w 0x83431982c30c5e 0x1dcc38d86cb0f72 0xafc2b885b904e2 0x40608085570592) (w 0x402062c0c50155 0x2ac0538005002a 0x40c43640a7818a 0x29c080c2710096)) (q (w 0x3140558005002a 0x1b4067816e814f 0xea055c561006a 0x29c00280c58742) (w 0x84c1718322819f 0x238c2d18491196a 0x58e2b080c902c6 0x4940c1815d1a09)))) (q (q (q (w 0x3240b188e30922 0x33c055803b0492 0x142b080150d22 0x330a00ac0a70602) (w 0x1ee426540a78b52 0x169c4e940ab8ee6 0x2bec2fa83a88193 0x17dc0648cb4819f)) (q (w 0x2ac2064c0cf0422 0x2af40f441259602 0x49457d85df130a 0x2bea0b1c0150a52) (w 0x14a40b18a470822 0x2bec00a4163802a 0x5be26c801482d3 0x58c2ab80ab01d1))) (q (q (w 0x14ec2fa86950c8e 0x1400a80c902d2 0x3a2055c16f0602 0x13dc10340c989a6) (w 0x2ac0204163825e 0x5a600a80051c32 0x54097832f03ad 0x58a097c0ab02d2)) (q (w 0x2ac09781ab0202 0x1972055c169002a 0x136418b80a702ba 0x542b083250076) (w 0x29e0558301000a 0x158405380230005 0xe00280150156 0x211a002c077123d))))) (q (q (q (q (w 0x29d200ac827068a 0x7ac31240238002 0x58c4e8814c80ef 0x249a053c2bf039a) (w 0x27a448f40ab93d2 0x18cc17786b28203 0x44c4ca84bb028e 0x88c54585910236)) (q (w 0x2e9446188c5036a 0xc0445f88c11586 0x1ee456f82710e12 0x2472097c0030ee6) (w 0x70c396892704b2 0xc138871b0e12 0x5241938a8c829b 0x2ebc05b8553045e))) (q (q (w 0xb24106814d04b6 0xc0409082bf025e 0x1ee4138871b0e12 0x2dc08841218ee6) (w 0x2faa05bc2c904b6 0x762088c93513f6 0x296c02e81130b7a 0x15343ba8a810aa6)) (q (w 0xafc2398fcd1eda 0x215a02ec7730f72 0x7e4117409d813a 0x5364c38926825f) (w 0x27a41ad89bd1091 0x7a400180ab0b76 0x24b2055ca010592 0x24ca0aec92712c6)))) (q (q (q (w 0x57412d8883130e 0x1cb450082c90156 0x29c055c0030386 0x44c10d82e4814f) (w 0x154c4ca835706b2 0x59402e405380a6 0xafc3b987b9120e 0x16ec029899280bb)) (q (w 0x27b402e825b175e 0x8340e687090552 0xb2407687730f72 0xafc00182710e36) (w 0x56c193886680a7 0x16ec2a981490722 0x8340298927175e 0x15c409780a70592))) (q (q (w 0x1ee413887090242 0x14e05580030ee6 0x317c152842d047d 0x1e642ed81631192) (w 0x230c46288cb0552 0x70c3ea87ab117e 0x1c2409780530156 0x3b7a02ec00304e2)) (q (w 0x14c00181c30e5a 0xc9c43640a780ba 0x22742a9814902b6 0x2ac0538baf0b76) (w 0x9c4384812f00a6 0x1ee402e82c9041a 0x2ac02e8b710ee6 0x14e138871b0d96)))))) (q (q (q (q (q (w 0x281412282f71339 0x87402980030602 0x232202ec0030ac6 0x176c3d58cbb02c6) (w 0x230402e88cb0386 0x231450080031186 0x2744a1824680bb 0x1c6c0e187c500ba)) (q (w 0xafc2a6876904e2 0x17650081631402 0x8fc23380f50fed 0x58c464812d054a) (w 0x70c2ed87af0f56 0xaa404e805d1196 0x22fc46188c51402 0xc2202ec00310e6))) (q (q (w 0x4cc47c40a78442 0x3b643887588157 0x27a456884931091 0x1cb40ce835b073a) (w 0x106020805d0386 0x3d640281dd108d 0x48640186690ff5 0x77441e86691089)) (q (w 0x5d2090c2bf0242 0x128471d8c7f0b32 0x15c415686831a12 0x327c1ae80e315aa) (w 0x218443682fd0f76 0x21ac433886510a2 0x27f455a805d0002 0x70c3e2872d087e)))) (q (q (q (w 0x35f4063412d8006 0x1f841aa80810c8e 0x5434483f71326 0x27ac24984f107ea) (w 0x70c3968031039a 0x236c15482710e12 0x250c4de8048818f 0x14c02e80c70322)) (q (w 0x7346b780030082 0x76c42440498082 0x31e4f584931052 0x31c08e894300e9) (w 0xefa024c0410092 0x89c0d1855101a2 0x1e0c10b82bb00ae 0x7c10d86c10d72))) (q (q (w 0x3e5c58b8993132a 0x3b7c1ab83591236 0x14c15486890abe 0x4bc0e1872d00ba) (w 0xc02482710e12 0x89c08d80a6803f 0x3654376821707ba 0xb5c56582a10546)) (q (w 0xd7444e83611106 0x245449989271efa 0x174029812d003e 0x4bc365871b039a) (w 0xafc02482710e12 0x2422029c0030082 0x76c6e288290a72 0x22745688afd1092))))) (q (q (q (q (w 0x14c00f8933124e 0x10402482710d96 0x1c7200fc00300ba 0xb6051861f005a) (w 0x1061c88b171459 0x16ec37a82bd0451 0x1a6434a83550bb2 0x37c03b80e88093)) (q (w 0xc04460810b0fee 0x89a029c1e90d0a 0x3a413b80970122 0x27ac0168521060a) (w 0x96c111807703d6 0x211c51688430fde 0x7a402988990a1a 0x70c396819d0c36))) (q (q (w 0xa8414f82710e36 0xc04001874d0546 0x28445be402d803e 0x1fba03ac7f700bb) (w 0x1d444c850d00ba 0x186c396829f005a 0x7c0f481c30e9a 0xd6c4de884c805b)) (q (w 0xb446481e9033a 0x284c0598120805b 0x22f402782230162 0x230c460805303be) (w 0xb40e689ed057e 0xc138871b0e12 0xd541874053803e 0x14fc3f086470d32)))) (q (q (q (w 0x3d44f5801480bb 0x88c25781ca80eb 0x1042dd8acb1f7a 0x7a4029805d00ea) (w 0x1cb401681cd13da 0x9c438d87090386 0x2062020c01f0006 0x14fc5098b7d02e2)) (q (w 0x76c0ee810a80a7 0x14e34280531072 0x14fc50980490219 0x17621f8ab50602) (w 0x1bd44e985d91581 0x155c02e80750092 0x1f842c686471986 0x104025804f0ffa))) (q (q (w 0x70c21f872d156a 0x14c01881cd0006 0x63400f81e9005a 0xdca016c1e9005a) (w 0x32042cf40418582 0x9cc15180408093 0x1c6c0ce883f060a 0xa844c1404184e2)) (q (w 0xda44b2405d84ae 0x2b0c0ce883f0082 0x19cc342801f0c12 0x2b7c11188bf10e6) (w 0x9c4384805d0ee6 0xc46188c1005a 0x1de497808480eb 0x67440184931459))))))) (q (q (q (q (q (q (w 0x1cb470983290446 0x1d4138871b0386 0x281417c824480eb 0xc042b180751ada) (w 0x2bea03ac02d0006 0xb400f80751766 0xa5c025805280eb 0x2d2a025c075005a)) (q (w 0x91425282f906be 0x158c0258975140a 0xc401680030602 0x12b465b405380ea) (w 0x12c32c8afb0762 0x7c01680530b42 0xd0c05b852f005b 0x9c438d81c30e5a))) (q (q (w 0x2592025c003005a 0x1cb41cc883f06d6 0x1743b98adf0386 0x2304465822300a7) (w 0x21cc45f88c31586 0x9c4384801f0c12 0x24b203ac003005a 0x1d4042c0b70206)) (q (w 0x9c438d804b0ce6 0x932025c003005a 0x7c1808ac3043e 0xc016877315be) (w 0x1c6c042804b057e 0x12e001802d04e2 0xb446582cd1191 0xdac15189ee80eb)))) (q (q (q (w 0xe6441f83050612 0x9c438d81c30e5a 0xee466a8d36810b 0x212051c45d08b6) (w 0x2304465822300ba 0x12c43988bf1186 0xc01682710e12 0xb400085148097)) (q (w 0x25c1138304814f 0x1c6c05188f11612 0x246c00f877315be 0x2c5c151805d0446) (w 0x9c4384804b125a 0x3e5c49285210102 0x34fa02ec003005a 0x269402e40b197b6))) (q (q (w 0x12e0e1872d0096 0x2c5c111839105a9 0xafc0e6891b124a 0x4188886c80bb) (w 0x12c04e801f005a 0x12c0e681411eaa 0x244c16d892c813b 0xd7404182d48167)) (q (w 0x73411180b300ba 0x70c3ea813d057e 0x1d40e682710e12 0x12c001802d003e) (w 0x13b400a4075813a 0x3ef200ac1cd1eaa 0x17456580830676 0x8cc5158163002a))))) (q (q (q (q (w 0x70c3ea872d1eaa 0xc01682710e12 0x12c0e68075013a 0x40538856802b) (w 0x1765908a2a8097 0x540258cad0732 0xb400f81c30e5a 0x2ac0aa404b8006)) (q (w 0x15343b482710e36 0x284c515830e80eb 0x70c3e28015048e 0x15343b482710e36) (w 0xafc0e6802d003e 0x17447f40838096 0x32b40e6886d061a 0x4025802d0006))) (q (q (w 0x157a02ec01f002a 0x1cb4041805d061a 0x7c02581cd0386 0x1762d5861e8097) (w 0x5402580838b42 0x305c2aa409d803e 0xc025809d039a 0xe00f8015005a)) (q (w 0x3e00783d700cd 0x203a00ac899106d 0xe42aa401f8bfe 0x27a4457402d995a) (w 0x12e00180b50073 0x12c1c680011691 0x27617e886a80cf 0x12c1c6800110ce)))) (q (q (q (w 0x433b886a8097 0x2ae02580a78386 0x1cb444f809b0029 0xe3400ac0030386) (w 0x21b2055c0ab0167 0x215c02780b787ce 0x2ac0e6804b0002 0x31e0018b048097)) (q (w 0x1a42025c0ab0096 0x2ae000804b015a 0x29e00080a71691 0x2b63e884930d85) (w 0x73a07ac1cd13a2 0x38c345895d0a32 0x3d4436802306ba 0x1f143ea80bb10be))) (q (q (w 0x215c43581c30e5a 0x12c34880a710a2 0x1f5439340238002 0x217c28b835d19e2) (w 0x2ac05d855510da 0x12c348802310ce 0x734000885710d6 0x1eea011c0a7057e)) (q (w 0x1cb443382a901ea 0x2ae00080a70386 0x8c055804f0059 0x12c00080a7039a) (w 0x8c58280b30047 0x258c45a40238006 0x20dc1ad89a2805b 0x134c014404b8136)))))) (q (q (q (q (q (w 0x2043cf81571a6a 0x3dfc44d8f8d121e 0x1534190876f0d92 0x16e40118441087e) (w 0x64a055c56502a6 0x34d4269802909ce 0xc843648f7f0102 0x2ce011831f0a9a)) (q (w 0x105c1ba8d1713f5 0x134c20689ce81c7 0x159413d80228207 0x1fdc57e8a2a8217) (w 0xaa413882d30ec6 0x2ac086c023118a 0x42c086831f0216 0x2ac16380228157))) (q (q (w 0x61c09884368157 0x8c1c78019014a 0x2ac086410b8156 0x2ae055810b0166) (w 0x3dac1158d5d0631 0x106c52380cf1d46 0x27a4009877905d2 0xe3c00c89d3024a)) (q (w 0x2ce01180ab09d2 0xe3c00c8417004d 0xc8411b40278046 0x9c059810d063e) (w 0x2ac013803b0156 0x1d62013c023052e 0x18fa055c2df0922 0x29405582050406)))) (q (q (q (w 0x5fa055c6590032 0x24241c0880715fa 0x4c4938779014a 0x8c1c78019118a) (w 0xa5c5a489e9004e 0x32f426940138046 0x5f449240278aca 0x8c339889b1236)) (q (w 0x33e1428d448167 0x38dc5d182871d0d 0x168466580cf0ace 0xa7c391410b9786) (w 0x46e0f78012821b 0x25dc1b1853d16b1 0x35ac08d856312ea 0x8c1c780190156))) (q (q (w 0x34dc22d40ab8026 0x34dc696899a8237 0x4762d08b55053e 0x116c090c0bd0571) (w 0x42c69b85671f42 0x16841438e1916aa 0x5e2092c23313e6 0x13c26c82fb00c6)) (q (w 0x4c01382b080c7 0x1f1c41c40278046 0x186c3fb8afd032e 0x18c46188c11196) (w 0xe3c00c8013024a 0x24b2096c0270046 0x65c48340b38166 0x2cc017899f07c2))))) (q (q (q (q (w 0x18c304843f156a 0xe3c00c8013024a 0x9e09680270046 0x3e8422d81210aa9) (w 0x42c69b8b510ace 0x16841438e1916aa 0x4c011838f004e 0x4c0348022804f)) (q (w 0x275c2718746805f 0x17430d85ad0fee 0x8c017838f1736 0xf8c2c38013004e) (w 0x8c1c780ab13e6 0x302017c0270026 0x8ac6ac80a9026e 0x155405e8b7b063a))) (q (q (w 0x2bec21a845b0892 0x2d5418d84ed095a 0x2f0c14384e9179e 0x64013802f0b42) (w 0x9e0098023071e 0x22143f88afd1061 0x1b2c4368d5f0ede 0x18c39687d5087e)) (q (w 0x4940e1827110be 0x2ac28a40198032 0x4c01388570032 0x47200cc023071e) (w 0x2194436825b06ba 0x215c00c8e19148a 0xa5c0098023004e 0x661c680138046)))) (q (q (q (w 0xc44f802d115d 0x1cfc44f40198032 0xe3441b87f515a2 0xc6b781e503d6) (w 0x6600c80130046 0xc44f804b115d 0x3d3c0f587f4804f 0xd6c3b1829f054e)) (q (w 0x13dc001889f106e 0xe3400c80130046 0xc0098b050026 0x1e143f288f08027) (w 0x207c4b9858f156e 0x5fc57e8ad28033 0x27a41c6827110ce 0x7a011c02700ce))) (q (q (w 0x27200fcbc90132 0x1e6c36140278002 0xaa43dd81cd13d6 0x401181c30e5a) (w 0xbfc4ec8dd0805b 0x3a4c01383e5103e 0x216c01687f108ca 0x2d41c680130002)) (q (w 0x2662013c0030046 0xc01180b50002 0x2bf43474027804e 0x8c19e8026805b) (w 0x31c0118027005a 0x3740d040238046 0x186c3f8402781ce 0x29c0008094805b)))))))) (q (q (q (q (q (q (q (w 0x300c29f80b6805f 0x8c01787d10d86 0x600080a710ae 0x1364000402f89da) (w 0xb8457e83648097 0x1b2404c801f1792 0x2bf43fd401f8a9a 0x103c00f85e90c36)) (q (w 0x4009854d0d92 0x4e017804b0052 0x4c42b8a450a29 0x2009c0010046) (w 0xe34000c013052e 0x40018b05002a 0x24e2001c32d0003 0x2632009c9230c16))) (q (q (w 0x1f14495892d0fce 0x4c49840158386 0x247c0c487b48027 0x21b200fc001008a) (w 0xb6400040238c16 0xbe1bb80008053 0x2022c2610001 0x5ec000404b90d2)) (q (w 0x19e0bb800080c7 0x2034c1730001 0xdf4000409586a6 0x29e001825e813b) (w 0x2054c003059d 0xe2c00040ab8712 0x2de1a680008167 0x2060c34f0001)))) (q (q (q (w 0xd0400040c7867e 0x39e1a4800081bb 0x2085c9470001 0x333c000411d999a) (w 0x4b63218000824b 0x2098ce630001 0xc77d41339776 0x4f653c8000826f)) (q (w 0xdca0a9ca990001 0x298c00041558006 0x56e4df800082af 0x20aecdbd0001) (w 0x28c400041638e0a 0x5a6618800082cb 0x20b7c0030511 0x3c4000417186f6))) (q (q (w 0x5ce132800081e3 0x2028c0510001 0xc25340018486 0x5de00181c082eb) (w 0x1020bcc00313fd 0xc04240418006 0x35457486328007 0x18b2042c10f01a6)) (q (w 0x34e57488b51d1a 0x22d20bdca5f1245 0x3cd20bec8ab0c16 0x15343cf877514b6) (w 0x1e4411c417f81d2 0x83a0c1c1e70362 0x1172033c06700d2 0x1a62ac811b0bc6))))) (q (q (q (q (w 0x8e431802310c9 0x20dc45a83710735 0x53c27d41878136 0x22d45fa88a2829f) (w 0x229c04d88ad106e 0x22b40be88ae8313 0x8e011886682fb 0x20c20c5c7a5030d)) (q (w 0x6720c6c86d169e 0x743cf41918886 0x64e2a686c90372 0x228c4538469106d) (w 0x65642a88ad116a 0x21ac49182ab1015 0x24b47188f74832f 0x15420d0c8b5124a))) (q (q (w 0x1dcc4dd83050e26 0x27a421c83d08347 0x3ba20dacb490357 0x260c0408eeb023e) (w 0x11412982a90532 0x2d40e6881f13b2 0x1c947664045836a 0x2d4022811f90ce)) (q (w 0x1dcc4dd81b5057e 0x19ac140866c808b 0x2d22022c04501ba 0x1c94369893f01ea) (w 0x2b4440f888113b2 0x902022c253008a 0xaa44ca82991306 0x3d436388ea81eb)))) (q (q (q (w 0x207c1e889d9016a 0x296207ac565062e 0xaa44ca8983099e 0x2d415f881f13b2) (w 0xafc05a811f036f 0x3d43b989bb036a 0x268421c40f584a6 0x54009802307a2)) (q (w 0x3bac6da8b728383 0x24fc30585b11006 0x4c011801f0342 0x207c4b989d9002a) (w 0xb12009c1c10062 0xafc08c8013036e 0x3d40be80230382 0x6e2009c04504a6))) (q (q (w 0x155200fc18502ee 0x6d40e6802380c2 0x40138094808b 0x9e2e7843b1db6) (w 0xd5407ac2bd0129 0x74401383f882ef 0x65a013c1cd0aca 0x39540408b7901ca)) (q (w 0x8fa072c1cd128a 0x317c15289050a36 0x27f407289230022 0x176c15480af087e) (w 0x23ba008c1c30f56 0x239a00ccab30032 0x4400c8923007a 0x540d085db0f32)))))) (q (q (q (q (q (w 0x2b3c0e8802707f2 0x47c154812f015e 0x26ec0da82bf016a 0x1eac3e289d912e6) (w 0x1140e1881f0ee6 0x383c09b40118026 0x5676680e88027 0x29845b7801989a6)) (q (w 0x1dcc36489bb003e 0x223c00885650a9a 0x1c9448f88af10ce 0x51a013c5b913d2) (w 0xa8c042811506d2 0x10441f82c5033a 0x10fc1a887b704ea 0x247c3928027124e))) (q (q (w 0x223c48a8867115e 0x61a013c68513d2 0x32c000403d8552 0x216a020c1e104a6) (w 0xdbc09b404582ce 0x78c37c8da10ec6 0x30dc1fd813f02a2 0x23418b8d351212)) (q (w 0x7c0408a610126 0x219c44789330b72 0x2be40f89d9122a 0x14e0028053124d) (w 0x27644dd802b015e 0x153440f87730d92 0x22bc48f89330e4a 0x9c4f4888f122a)))) (q (q (q (w 0xa5c00886730aca 0x37433540118022 0x1594013ca9b0bde 0x41413e40e58022) (w 0x3dbc3a68293030a 0x70c3968ec70446 0xc1416581e2823f 0x222c4898da102cf)) (q (w 0x9d422f887a82fb 0xaec1dc856b07f6 0x5f42ac8351070e 0x14844c180810132) (w 0x26ec015881f13b2 0x15ac0a3417d8ee6 0x21408a82a3070e 0x1b240c28945003e))) (q (q (w 0x26ec01587b90a9a 0x20fa0c3c1f90ee6 0x61e0c381978522 0x78c14e417d82fa) (w 0xb2c6d08115028e 0xc143a682350612 0x2444491891d1d86 0x47c015817d110e)) (q (w 0x207c4ec868508da 0x19aa08fc7731376 0x1cb45cb85d9072e 0xa3c39141a18386) (w 0x1c340ba862e836b 0x940a380090c9a 0x1cb41488185010a 0x21bc3b987b90386))))) (q (q (q (q (w 0x16542be88ad04ba 0x9c445481b50af2 0x22ac40f897315d2 0x22cc45681a10e46) (w 0x47e138811f1156 0xc141aa825301e9 0x21940ce82230342 0x26ec08f886310aa)) (q (w 0x39600880e50ee6 0x27da07aca251a89 0x187208fc8051506 0xa7c08f8b970bb2) (w 0x61c2908983010e 0x47e40f89d90446 0x200a0baca3b1049 0x3b0c16981879506))) (q (q (w 0x224138846d023e 0x39433980f514ba 0x3652072c0110aca 0xac184808d03ce) (w 0x226c48d874d003e 0x26ec2a686c91272 0x7a07ac2230ee6 0x27642a686c909f2)) (q (w 0xe5c04a401f903e 0x1ba08fcb291122 0x15ec2be856b03fa 0x3ec08782e70772) (w 0x204111881f12e6 0x88c2dc801f0612 0xc220d0c7731376 0xac3a68d9503ce)))) (q (q (q (w 0x1dcc4dd88e510f6 0x520dbc08d0132 0x1dcc4dd81b70342 0x7c07280f50446) (w 0x368403f40158b72 0x4fc2be81e3194e 0x116c22e83fb0772 0xac11a8263121a)) (q (w 0x246444b8e7511de 0x24c04c808d002a 0x88c07a801f0102 0x15940b185b901ca) (w 0x26ec40f89730022 0x1f3449240158ee6 0x39400a807f9246 0x6863e28678802b))) (q (q (w 0xa7c3e28b5d0ce9 0x29d4435874d0386 0x5600880e5002a 0x70645985730ce9) (w 0x72e14e8059014d 0x1c2c054862f0382 0x3441508d950dde 0x16e40c281b90e46)) (q (w 0x1b2413888a910de 0x27640e187c50a9a 0x2a63b987b9103e 0x229c22d83fb027d) (w 0x272c037813f84c6 0x1cb462480a90102 0x22d44598e8d0386 0x21bc45488ab10aa))))))) (q (q (q (q (q (q (w 0x6ea00ac0e5002a 0x9d412e825705a2 0x24b42ac83511a36 0x207c4b9889b1236) (w 0x1dcc4dd82230056 0x346c2b582088377 0x95c2ac8f7502b2 0x7c042811504ba)) (q (w 0x27640c284f90a42 0xac3dc881f12e6 0x7063b989bb0446 0x8f412e816d1ae1) (w 0x25142908085022a 0x15e43b987b9030a 0x73e40f89730446 0x214037856b0ce9))) (q (q (w 0x1dcc3dc81c30f8a 0xc140fd81c10c92 0x1dcc4dd81bb0612 0x117447741bb8446) (w 0x73c1dc80810132 0x225c0bd892b1516 0x207c4b986090376 0x6ee32481a082f7)) (q (w 0x70c0bd8923124a 0x178402b82e483a3 0x14845cb82bb0042 0x74e012830880af) (w 0xac1658057028e 0x88c68d8a8b0c5e 0x21ac432886d1472 0x2144430886314ea)))) (q (q (q (w 0x26ec40f897303a2 0x19fa02bc7730f72 0xbb44ae868b0862 0xd4206dc0db02de) (w 0xf7406d8225004a 0x153436481850372 0x1dcc3dc862f0faa 0x36e0e187c5097a)) (q (w 0x36c040804d1395 0x2ba44598e8d115a 0x22ac42a80d3116a 0x1ee402b886f1152) (w 0x39400880150ee6 0x32608c80c8802b 0x1dcc4dd82230616 0x1dcc4dd801882df))) (q (q (w 0x4140ba40198446 0x153436481851946 0x61e043818682eb 0x58c00c8ec302ea) (w 0x15940088015144a 0x251414f85e683a3 0xd5402041d790c6 0xac153839b1102)) (q (w 0x207c4ec81c30e5a 0x2a0c3f887731376 0x7411a886110a2 0x75c1118163149e) (w 0x4400a81d110c6 0x1dcc4dd83090aca 0x760e888630446 0x13e400f8559039d))))) (q (q (q (q (w 0x28a020c81f13b2 0x204111881f12e6 0xfac0c183088147 0x21ec2ac8f7506a2) (w 0x23405188e911ca 0x182411180410132 0x26ec40f89730ce6 0x60e0ba80a38ee6)) (q (w 0x30c00681431cf5 0x3eac1468ef10002 0xad408d861d0516 0x61c47388031d86) (w 0x60c0408099010e 0x95c02440018146 0x364a28521047a 0x219440f897300d1))) (q (q (w 0x16fa024c08110c6 0x216c72d8447194a 0x343c006804907ca 0x3dd4545858d07d6) (w 0x218c432886d1472 0x1ee4000885110c2 0x207c3b989730f3a 0x19cc0728609003a)) (q (w 0x172000c011002a 0x7630481630e22 0x71c32784990c5d 0x70c39688a904d6) (w 0x1f62024c7730f72 0x1e5202ecda3021a 0x941f5823d02da 0x30e1a883870536)))) (q (q (q (w 0xf74061804900b9 0x18240c281b9010a 0x9c445a886f0ce6 0x207c4ec854d0d92) (w 0x2ba445587730f72 0x1a44e54049915a 0x22b4024805d8102 0x215440f8973003a)) (q (w 0x39400a80011156 0xaca000c0110aca 0x88c15f80158232 0x23c000801d816a) (w 0x7404740498002 0x21ac013808a803b 0x291408440278aca 0x9d2013c1cd004e))) (q (q (w 0xc2408981470f9a 0x2184428802b1a36 0x1dcc4dd881f12e6 0x1a61118351078a) (w 0xac00680810775 0xd441f5885b00d2 0x219451c8f751566 0x1dcc4b989bb004e)) (q (w 0x21844318223103e 0xafc05a804910a2 0x443048001039a 0x4bc48c81e08003) (w 0x9e4c3891e8023 0x6ac09885f50032 0x660e1872d0002 0x15343648223015d)))))) (q (q (q (q (q (w 0x159400c89e9123e 0x219a00cc00105d6 0x70c3968019130e 0xfac0d840198112) (w 0xf444c384388093 0x70c396802f133a 0x70421c81b68117 0x2be11189e91262)) (q (w 0x223c48a80531265 0x22c057867313d2 0x9c40f89d90446 0x18ca029c1c30e5a) (w 0x51c165830b01aa 0xaa44ca89450042 0x28e41118f750b22 0x2184431886710ca))) (q (q (w 0x25cc4ec82eb00a6 0x1dcc3dc89bb103e 0x6600080190072 0x207a010c2231101) (w 0x7140b540539616 0x328c0dc810f0606 0x1cf41108293030a 0x1dcc3dc854d0d92)) (q (w 0x78c0f382f08117 0x26ec045829d011a 0x156c40f877313b2 0x20fc6d08d950dda) (w 0x221c2dc800105d6 0x612045c8631222 0x2094082883f0522 0x22c129836d09ce)))) (q (q (q (w 0x29a045c8630aca 0x248a02cc05900ca 0x22c03f40658e9a 0x399c32386ac80ff) (w 0x248c03f802f0bde 0x1fe00c80010116 0x5bc15e819f0129 0x1594010825306da)) (q (w 0x3c22045c1c30e5a 0x2a2a057c61f1e8a 0x5bc1dc82cb194e 0xbac2b28cbd1e12) (w 0xa8c04680930002 0x25cc2dc801f0542 0x6403f808b103e 0x79c16581a881ab))) (q (q (w 0x23946d08d9503c6 0xbac04580d510f6 0x2643b989bb0002 0x16e403f801f011a) (w 0x35608782f08117 0xee478481b711dd 0xa8406a8ca70afa 0x234045883f0546)) (q (w 0xbac00f80930132 0x25cc11185b90002 0x1fc3b989bb103e 0x6740bb81a28117) (w 0x3962b2836d09ce 0x43630e85c908b5 0x44c07f848d01d1 0x216c1d382cb0616))))) (q (q (q (q (w 0x94c2908081021a 0x20fc14f8d9501ca 0x88c00c800105d6 0x214403f87731376) (w 0x20d2072c08b10c2 0x3944358a7505e6 0x70c3e280190116 0x94c14f80208117)) (q (w 0x1fc0458a9b1ece 0x4da03fc0190aca 0xecc0ab408b8df6 0x9fc07440e590fe) (w 0x31ec07288a309a6 0x52c02d88a7106e 0x159411281c7038a 0x72c45588a910de))) (q (q (w 0x16e40c281b901a2 0x207c4ec854d0d92 0x272c14980ae81cb 0x365415086ef01ca) (w 0xbac0c5829f1b42 0x22a443780190002 0x22ac40f897310aa 0x4fc0f140af80fe)) (q (w 0x2a46d080811396 0x22d40578e8d0316 0x22a4437800105d6 0x2a603f88ab10aa) (w 0x2044e58c6508b9 0x94c14f82990f2e 0xbc54d85ef1ece 0x1fc40f89d90152)))) (q (q (q (w 0x1fe00c80010aca 0x95c12e821b05a1 0x2764029829b030a 0xa4c0b340a9903e) (w 0x20fc6d08175015f 0x6400082eb00ae 0x244444387731376 0x492072c07f10c6)) (q (w 0x26447380650476 0x221c17580a90102 0x5541cc40659222 0x6140dc81e70296) (w 0x365415182a1015e 0x39434280651b42 0x221c4888863123a 0x1534364800105d6))) (q (q (w 0x1dcc4dd81c30e5a 0x2d742bc406580fe 0x23415182a1194e 0xbac06a80410126) (w 0x26ec40f89730c12 0x10614f82230ee6 0x28e415182a11c41 0x20fc020885110c2)) (q (w 0x417580570ce6 0x207c4b980190c12 0x106032822300fe 0x8412982690129) (w 0xbc11187731376 0xb2c0128146805f 0xd44182830904ea 0x5f4428886110ca))))))))) (q (q (q (q (q (q (q (q (w 0x104342802f0546 0x417580650446 0xbe03f87731376 0x97412b8085038d) (w 0x2764029829b030a 0x1063b987b9103e 0x22b440f897300b9 0x30c15081c680af)) (q (w 0x21bc30482eb0ce6 0x3a3406d405d9152 0xf7402e88b301a6 0x6140dc8041010a) (w 0x1b2417588b500ae 0x1ee440f89d90a9a 0x22ac454886f0ee6 0x15e4568ae910aa))) (q (q (w 0xee42e281b506a1 0x272c22d845d07f6 0x9c417580410102 0x22ac454881f0f3a) (w 0x1064568ae910aa 0x5640e380250af9 0x6140dc808507ba 0x207c4b9854d0d92)) (q (w 0x15f202ec7730f72 0x174149829104ea 0x1a1402082a11b42 0x215457488ad00ae) (w 0xbc43788a91156 0x6403f881f12e6 0x1522000c00105d6 0xe141fd826314b6)))) (q (q (q (w 0x6bc04c87750bae 0x25142a682530102 0xafc2b2808f0042 0xbe0e681088033) (w 0x27644dd805511fd 0x64431881f0ee6 0x6600085b9016a 0x20404c83bb0709)) (q (w 0x1060e6808f128a 0x28e4034802f10d5 0xafc020886310ca 0x6600080b50032) (w 0x200ac2230029 0x166c125401d803a 0x1dcc3f889bb0612 0x744318223054e))) (q (q (w 0x6400080b50062 0x600081cd0046 0x28a403d4019965e 0x78c0cd8036803b) (w 0x19c065884516e6 0x740748dcd0e96 0x98c22e89050772 0x6404080871006)) (q (w 0x2a4430485b905d6 0x249448888870aca 0x40a483af11ce 0x61c3e689228033) (w 0x249400c8ec3165e 0x66000856502c6 0x1fcc400806f1015 0x1cc416401d810e))))) (q (q (q (q (w 0x2a2c0fe856900de 0x3d400e845d0772 0x7c0408cbd0192 0x41440f89730b72) (w 0x23ba00ec79f021e 0x207443d806f09c2 0x3a400e88f111ca 0x1e7c08c8105021e)) (q (w 0x5241d78019003e 0x662b285b90002 0x217c52d8af101d1 0x5242eb8e0507f6) (w 0x762b28cbd0002 0x148414f80810219 0x218c00e82530042 0x107c031818c803b))) (q (q (w 0x1484129836d0bae 0x1cb42b280011522 0x15343ba801d0386 0x131200fc01910c6) (w 0x166c56340218812 0x216c4318e970042 0x3041b684d28043 0xb2c0ac40238aca)) (q (w 0x8c41a8da1060a 0x24404b802101d2 0x7442d801f0696 0x1dd44b989bb0056) (w 0x153440f87730ed2 0x214443088630446 0x5fa00cc0010032 0x98c22d83fb15e2)))) (q (q (q (w 0x1b2465e81b90102 0x21541d7854d1146 0x40a485650032 0x7669a84d28033) (w 0x78c1b782a90115 0x3d4097819d0872 0x207c4ec85b9003a 0x6e4040879f021e)) (q (w 0x1534364877f01d2 0x78200ec2230292 0xac4db82a901c2 0x7453088e510f6) (w 0x6e408781010446 0x5241d7879f0326 0x1cb42a686c90002 0x26ec40f89d90386))) (q (q (w 0x4a00ec0190ee6 0x26dc15480e106de 0x21b443382230056 0x74428886110c6) (w 0x27640e1872d0b72 0x643b989bb103e 0x4c01e88ae8027 0x4e00c81c30e5a)) (q (w 0x319422e808100a5 0xfc258829f076e 0x1a5c7b385090866 0x26bc12980e70d36) (w 0x159454d85ef02e6 0xaa407080108033 0x10e40ce802b1342 0x64c0138223035a)))))) (q (q (q (q (q (w 0x207c4ec81c30e5a 0x3a408787731376 0x4c00c879f0232 0x29a008c0010292) (w 0x1bec4ca89b704de 0x3aa4530887b03c6 0x43c0dc808d0022 0x1e7c364872d13b2)) (q (w 0x642a681c3103e 0x16e40008149075e 0x2f7443340118026 0x440e1872d130e) (w 0x15e2008c0890026 0x223c0028a8b0092 0x16111881f12e6 0x9c40180731049))) (q (q (w 0xebc0e1872d11ce 0x4142a686c9017e 0x5ea009c1490f3e 0x400880130146) (w 0x644f480048033 0x1e7c0dc808d0026 0x1b240008149075e 0x51a002c0110a9a)) (q (w 0x192468d862f0596 0x1ee46878521001a 0x88c1a883eb0ee6 0x74c40f89731eea) (w 0x1dcc43088511376 0x1712006c22306a2 0x117442d8447032e 0x1e74304800d0102)))) (q (q (q (w 0xee440f886d1472 0x218c111886506a2 0xfec2238044801b 0x219c154876d128a) (w 0x88c1a883b9001a 0x218c4328a3910da 0x4440f879d000a 0x3613a8350800b)) (q (w 0x9f4111868502f9 0x5243cf80bf020a 0x32009c2710dce 0x56200cc223032e) (w 0xc1418482cb004a 0xac00c829b1b42 0x974138871b0e12 0x21941118351001a))) (q (q (w 0x4c431885110c2 0x4400080050d0a 0x261c47540018112 0x2043bf80e91c2a) (w 0x1b9c0e1872d0132 0xee422a400584e2 0xfec215845f080a 0x10fc55a82bb0b82)) (q (w 0x329c1608550801b 0x2040a88749001a 0x6cc04c8093011a 0x12fa006c21b052a) (w 0x153c2ee800d01b2 0x15343b482b3052a 0x6cc1388709025e 0x4445548908801b))))) (q (q (q (q (w 0x3a400684391982 0x6cc04085671c2a 0x1ac0a68001000a 0x12a2006c1c30e5a) (w 0x4613886e70efe 0x23bc0db82930e99 0xa4c18440138132 0x440d9839d0033)) (q (w 0x1c6c00681bf0026 0x40e182710e5a 0x4a2006c0810ace 0x70c396861b130e) (w 0xbac08f401d830a 0x17042e1805b194e 0x16142d2861d0bb2 0x5242368219051e))) (q (q (w 0x7e15182a1053e 0x1e843ad801718ed 0x15bc1d583ad11ca 0x51c0f38009194e) (w 0x7c14e802b04ba 0x1a1441f82a10546 0x1cb42b3801d0c12 0x1dcc3dc871b0386)) (q (w 0x454087843f156a 0x1b9c0dc870909f2 0x260c2811904e2 0x209c30d89eb1009) (w 0x5c0198008802f 0x614082811901d2 0x26000800d0ace 0x14dc54a400d9692)))) (q (q (q (w 0x1aac1db8f5b149e 0xd5414f87f118b6 0x29740ce88351ede 0x4006846d037e) (w 0x240e1872d0ace 0x3607c80098112 0x60407140179692 0x3400e8016803f)) (q (w 0x8607580e8803b 0x41441f82a90255 0x27a45304023830a 0x36006801d004b) (w 0x7c4f484b31211 0x3a406780210102 0x5c00080090206 0x41c00b401d801a))) (q (q (w 0x62006c01d001a 0x5e138883f0e36 0x22400480f90019 0x36842ad8d0e8013) (w 0x3a2006c1c50f02 0x24c200ec0eb0046 0x20fc47982a90376 0x2400e801f8386)) (q (w 0x9b402c40239692 0x18ca013c29b053a 0x94c235829d0606 0x31ec7938aed0aae) (w 0x1dcc3dc82710e12 0x20bc3e6882c8057 0x3d72015c02b09be 0x7141cc81550582))))))) (q (q (q (q (q (q (w 0x246c487893915ee 0x2464006890c805f 0xbc478400d8376 0xa84151802b001a) (w 0x6e441f84f90292 0x1b2439b87090f72 0x70c3b98105022a 0x15c40c2854d04e2)) (q (w 0x404180210b72 0x2006c0230012 0x21aa011c0230106 0x21b4011802b8f9a) (w 0x92006c009001a 0x8e000800d1c32 0xaa006c00d0026 0x24006886d0046))) (q (q (w 0x7c012801c801b 0x14e4417401d8012 0x6941e4401f820a 0x1d74227807107d2) (w 0x2032011c639121e 0x9c439b8f6f003e 0x1d542b889390046 0x9c438484f91946)) (q (w 0x1b240c28115021e 0x32cc539401f8a9a 0x2d3c1aa884d03da 0x137c1388737033a) (w 0xdac6d081c5121a 0x2464416880b033a 0x52408a810509f2 0xa9c2a686c90372)))) (q (q (q (w 0x9c43848185107e 0x6fc00f81c30376 0x1b2465180e918c6 0x23ba00fc5670a9a) (w 0x6fc00f88f10f9a 0x740df80130ace 0x342b380090002 0xaa00ecb490027)) (q (w 0x400e801f837e 0x24436800d0ace 0xc0c013400d8026 0x2d9c2ab846b0c66) (w 0x6e409780e90066 0x3ec0878119022a 0x61436487090f72 0x16e42a682710ee6))) (q (q (w 0x159c01980208027 0x6cc00b40138026 0x340098005003b 0x192441640058002) (w 0x155c69e86b309be 0x2ccc2a3846b1c06 0x2f841eb8bc316ce 0x3ec082811901d2)) (q (w 0x240068005030a 0x7400840058002 0x140408001001a 0x202c786877c800b) (w 0x4e00b81848023 0xcc00bc26701d1 0x400680050ace 0x3200ecb49000b))))) (q (q (q (q (w 0x2010c0010176 0x722006c00d0972 0x21ac35685d906e2 0x6644088a131062) (w 0x217470c8a7510d6 0x74010885f001a 0x14000800910da 0x159c00f801c801b)) (q (w 0x4002886d001a 0x186c3fa40018012 0x60008088800b 0x1e2004c0a70539) (w 0x22006c0d10782 0xa846ca81c70dde 0x2638484f90e46 0x334000c0ab0001))) (q (q (w 0xc1c14b8000803b 0x2d408c8773003a 0x760558001057e 0x21b4323806102d1) (w 0x70c3e287cd0cf2 0x7343e58f5510d6 0xc22000c01d0002 0x2cc000401d9d52)) (q (w 0x7e20b897a8003 0x4d2010c001058d 0xd42b0806d02ca 0x9600080c48047) (w 0x25643008ea90505 0x2bc43338fa70c8e 0x252c39686dd004a 0x3bc01889870e62)))) (q (q (q (w 0x56c34d40278042 0x1442f781ff09ea 0x456d80f3004e 0x26400e40278042) (w 0x1cb439a89e11396 0x1412015c9870552 0xac53088af0e4a 0x218c604886a805f)) (q (w 0x2b420a802f10ce 0x9401380e90496 0x802010c0ab0042 0x9e0008691111a) (w 0x50429580f10929 0x2242017c0010076 0xedc2d289210052 0x58c63d8139141e))) (q (q (w 0x92c01d802f004e 0x8e00085610046 0x20da014c1bd04e1 0xbe45a809b169e) (w 0x88c369854316e5 0xe6401787390e4a 0x262439a86dd0e5a 0xae04c89e30056)) (q (w 0xd1c41b8af7114d 0x49c75e80338136 0xa2015c0010056 0xac45188e7024e) (w 0xa014c0230042 0xde41f802b8542 0xf6431886d0446 0xa4428886110aa)))))) (q (q (q (q (q (w 0x8601180210002 0xf0418489f10e31 0x24041258eeb0446 0x8401882bf016a) (w 0x228a010c0ab0046 0x3a4125888d04ce 0xa6093888c8047 0xca01fcaf7106d)) (q (w 0x23ba019c0010052 0x27a402880770172 0x652019c0010066 0x642020c3470136) (w 0xa44c487fb1546 0x840008041024e 0x10ba011c0230066 0x114c3c08531042e))) (q (q (w 0xffc0e28a3d02c2 0x3b3441082210a1e 0x1c6c55a80d70142 0x2d0c2a887550ed2) (w 0x1534138843f0ece 0x754411882f104e 0x92c04c80ad0fc6 0xafc0a080b51202)) (q (w 0x8400080230062 0x291405c886a8047 0x21aa014c9e910ce 0x218a019ca4500ea) (w 0x27a443380330ee2 0x204442d802901d2 0x32b47d9402990aa 0x7c45518afd10c6)))) (q (q (q (w 0xdc400188310446 0x6743f888670542 0x21b435789e9107e 0x218442880010052) (w 0x2ee2014c8551022 0x153415e87691526 0x92c57e8b790fbe 0xc415f81410fa2)) (q (w 0x8c40888550052 0x2cc05580210002 0x27a430b82c48043 0x116c005845c8047) (w 0x94c6208af08017 0x134400580810532 0xaa44c3872d12ae 0x2e000802100a2))) (q (q (w 0xf3464681171be1 0x28cc490815d192e 0xa600080ab0ac2 0x12c44883db000d) (w 0xa409e8d1502ba 0x3a2003c0010ac2 0x1c055800b0046 0x374792400b8042)) (q (w 0x42f784d31446 0x1052003c00704f2 0x840058007019e 0x2e063854a800f) (w 0x8e00089e900a1 0x108c60d80bd1f31 0x117409186251fc6 0x1c1eb89cf0a3e))))) (q (q (q (q (w 0x14f2014c0230042 0xb744ba892f098e 0x314402540338002 0x294245860d008e) (w 0x158c0b28033042a 0x8400080230052 0x2c0764023800e 0x8c12580e915f6)) (q (w 0x2d22005c0010156 0xa6074803904ce 0x482019c0ab0046 0xf34520845d0d9a) (w 0x1a6406386408073 0xe42788eed094a 0x2c027812302e2 0x8401180070002))) (q (q (w 0x69c0b440398066 0x1f404e806314ca 0xfbc22e80bd03ea 0x13c40b88e2f02a6) (w 0x8c096852919f6 0x1c198804f0ac6 0x2c01c80210002 0xee446340418066)) (q (w 0xe400580411faa 0x8c074824b0066 0x2b401080ab000e 0x2e2b08316800f) (w 0x20c05584d90051 0xa62458b908047 0x105c0858f15031d 0xce01080a50002)))) (q (q (q (w 0x42c0c78029173d 0x1c0008417014a 0x116201cc0210046 0x134c1ec8b1d0816) (w 0x294000860d0096 0x22bc154818a8083 0x1040748b4904ce 0x8405580390ac6)) (q (w 0x109201cc023000e 0x42c78a820f0416 0x405284170626 0xff402080b0808b) (w 0x401c80450ac6 0xe601180070042 0xf2020c0ab002d 0x4020885110c2))) (q (q (w 0x229c0a7879e807b 0x1364125803d10aa 0x1c05580230072 0x17c00780108047) (w 0x3ec5b38481091e 0x186c0288f09030a 0x2ac12783d713d2 0x23400d400f8002)) (q (w 0x205c39686d10dce 0x9c40c2886f1152 0x3a412582670386 0x840558023001e) (w 0x1a1c71d8ddc801f 0xa840d08ab50006 0x67430281c3087e 0x3a74435886d106a)))))))) (q (q (q (q (q (w 0x3c428886110aa 0x2ac01180070ae2 0xa459140038002 0x29420b801f0066) (w 0x1ba007c0210002 0x22cc45a818507a6 0x4c43788a9114e 0x2ac0118007001e)) (q (w 0x2ac0938346801f 0x6e40b080088023 0x9c40ce86e706d6 0x22cc45a80fd00de) (w 0x21bc45488171156 0x3c0088a270d46 0x8c00180070b72 0x132004c0010156))) (q (q (w 0x27a421c81850102 0x204c0bc400f8156 0x41408781a31046 0xa8c007802f0002) (w 0x20fc0ce872d0542 0xc00380090386 0x2601080ab0046 0x1e7c38a80d900dd)) (q (w 0x22a445988b5030a 0x3a4125826710de 0x2ac01180070012 0x2144015874c8013) (w 0x3e42a800110c2 0x218c435886d0446 0x8c001800910aa 0x27a001c0070156)))) (q (q (q (w 0x4052852b132e 0x2419580428013 0xc40e680071e1a 0x1f4405a8141057e) (w 0x401080ab01ee 0x5477540078006 0xc05a82bf000e 0x1e8c06f40078156)) (q (w 0x1c40880751dd6 0xafc05a80f716f2 0xe05980ab0006 0x239a003c2051b51) (w 0x26138888d037a 0x183401a81330095 0x4600085610916 0x4e44480b71241))) (q (q (w 0x4c63d8139076d 0x1ce2009c0010ac2 0x219c47587250232 0x3a408c8008802b) (w 0x6e16987f48013 0x7200fc119004d 0x1cd4396809913c2 0xa00ec2a9130e)) (q (w 0xae430e402189da 0x27ac00085ef03fe 0x7400a40238006 0x40a240158232) (w 0x1194353401d804a 0x22ac3fa88af1146 0x741f280151166 0x474012802302be))))) (q (q (w 0x27ac56d852901d2 0x84001813b0002 0x389c1088e34802b 0x28244cd821904a6) (w 0x272c41b82a906e2 0x7c45a809b115e 0x4407480130016 0x5401080010ac2)) (w 0x17 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,115),(1,152),(2,100065222246432),(3,8670956116771135897734),(4,69521130762146307721396255),(5,71032915284509902382563359),(6,454634856566628982002629188409702001860622),(7,55011954526609396092633118),(10,76473229046728323345154079),(11,963870379506663455),(12,1396146124343132175),(13,1950158703873671200),(16,249),(22,86871082532894),(27,37783138170996169344565280),(29,129208120197234),(31,6715317454405227692063),(40,131955824672880),(57,132505043935377),(77,12215099446),(82,14698537099),(85,183),(89,159),(116,14362787926),(133,120410080436338),(160,10604478497),(194,17594266599438),(196,856730678146176996344949293087),(197,1135007165279764512),(206,491552),(208,27649843316),(225,413),(307,47832447057951),(312,432),(361,29058400273),(498,113260302041103),(540,74962256185607575356833823),(543,416),(642,3209981187697836023822),(668,14698094737),(840,1058472916629209118),(852,270233571908861969),(885,32987429388305),(934,8120565792),(951,3416411),(953,420),(1094,43432857034774),(1098,76170812840636257952587798),(1245,3449143),(1253,927841589400092687),(1268,925728),(1269,16979796113),(1289,1286297),(1358,60150102410084754279964678472482504744),(1370,3416427),(1453,1671321),(1498,1058472370632253645),(1930,129207314800775)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2568061 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x1412008c4db0005 0x14e41f288950446 0x4e00181191426 0x1bac35487570019) (w 0xdc429c87f505a6 0x22ac4e588a3106e 0x4c43788b50136 0x1a006c4f30006)) (q (w 0x105c052810b1e2a 0x2c00880e9001a 0x1e2dc8001002a 0x1c01d80110011) (w 0xfc45140098002 0x1c00488a70136 0xc5da8b5a8013 0x1c00480010076))) (q (q (w 0x27ac01640078022 0x21b2004c0070006 0x218c1118009006e 0x214443088550d22) (w 0x1e0558001000e 0x260a08a130005 0x14400b4007800e 0x1d32000c00113d2)) (q (w 0x22340c288ef0032 0x2a72005c7731376 0xa8455a81a10d0e 0x70c10d8223051e) (w 0x3c3a6819d087e 0x2194435885510da 0x4400b400d800e 0x1600189eb000a)))) (q (q (w 0x9c407482670035 0x27ac002802c801f 0x14e400140058006 0x2a009c011001e) (w 0xc000811900e6 0x6010801101d2 0x62415480730871 0x10fc3b780010316)) (q (w 0x4c00280070006 0x6008800f0042 0x1400080210019 0x5980ab0012) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h28 h32 h55 h59 h61 h95 h96 h97 h104 h108 h112 h114
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3910,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 (R u65 Z862 65) 82),Z1867,Z2799⟩,⟨⟨Z300,Z3996,Z300,Z300⟩,(R u82 Z1109 82),Z2093,(R u108 Z3117 108)⟩,⟨⟨Z516,Z4123,Z516,Z516⟩,Z1341,(R Z2300 u61 61),Z3538⟩,⟨Z658,Z1546,Z2636,Z3773⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3930,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u23 Z934 23),(R Z1901 u97 97),(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z333,Z4036,Z333,Z333⟩,(R u32 (R u23 Z1184 23) 32),(R u34 Z2134 34),(R u63 Z3235 63)⟩,⟨⟨Z542,Z4155,Z542,Z542⟩,Z1440,Z2349,Z3593⟩,⟨Z718,(R u34 (R u1 Z1666 1) 34),Z2678,Z3810⟩⟩,⟨⟨⟨Z172,Z3951,Z172,Z172⟩,(R u82 Z999 82),Z1958,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R Z401 u104 104),Z4059,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1239,(R (R Z2194 u44 44) u59 59),Z3328⟩,⟨(R u108 Z606 108),(R u95 Z1475 95),Z2374,Z3639⟩,⟨Z752,Z1763,(R (R Z2722 u55 55) u61 61),Z3849⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3973,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1058,Z2014,Z2998⟩,⟨⟨(R u65 Z443 65),Z4103,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1280,(R u108 Z2259 108),Z3463⟩,⟨Z633,Z1507,Z2525,Z3716⟩,⟨Z804,(R Z1794 u97 97),Z2762,Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3915,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 (R Z900 u2 2) 18),Z1877,Z2859⟩,⟨⟨Z309,Z4006,Z309,Z309⟩,(R u82 Z1119 82),Z2100,(R Z3198 u61 61)⟩,⟨⟨Z520,Z4129,Z520,Z520⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2311,Z3543⟩,⟨Z664,(R u127 (R u95 Z1592 95) 127),(R (R Z2645 u119 119) u123 123),Z3787⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3936,(R u65 Z115 65),(R u65 Z115 65)⟩,Z951,(R u34 Z1910 34),Z2922⟩,⟨⟨(R Z347 u87 87),Z4042,(R Z347 u87 87),(R Z347 u87 87)⟩,(R u32 (R u23 Z1191 23) 32),(R u98 Z2151 98),(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z550,Z4159,Z550,Z550⟩,(R Z1445 u96 96),(R u112 Z2358 112),Z3602⟩,⟨Z722,(R u34 Z1719 34),Z2682,Z3823⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3957,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u82 Z1009 82),Z1973,Z2966⟩,⟨⟨(R Z405 u104 104),Z4063,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1248,(R u108 Z2200 108),Z3337⟩,⟨Z618,Z1481,(R u63 Z2396 63),Z3665⟩,⟨(R u95 Z767 95),Z1770,Z2736,Z3860⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3978,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1072 u87 87),(R Z2032 u48 48),Z3010⟩,⟨⟨(R u65 Z450 65),Z4109,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1286,(R u112 (R u108 Z2266 108) 112),Z3488⟩,⟨Z640,(R u32 Z1512 32),(R u34 (R u18 Z2551 18) 34),Z3722⟩,⟨(R u112 Z810 112),(R u34 Z1800 34),Z2769,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3919,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z906 82),Z1886,(R Z2881 u55 55)⟩,⟨⟨(R u23 Z316 23),Z4010,(R u23 Z316 23),(R u23 Z316 23)⟩,(R u23 Z1132 23),Z2109,Z3220⟩,⟨⟨Z525,Z4141,Z525,Z525⟩,(R u95 Z1378 95),(R (R Z2325 u111 111) u125 125),Z3572⟩,⟨Z669,(R u32 Z1620 32),Z2654,Z3793⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3940,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z964 u87 87),(R u34 Z1922 34),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z353,Z4047,Z353,Z353⟩,(R u32 Z1200 32),(R u98 Z2160 98),Z3317⟩,⟨⟨Z557,Z4163,Z557,Z557⟩,Z1453,Z2363,Z3616⟩,⟨Z729,(R u98 Z1735 98),(R Z2694 u114 114),Z3830⟩⟩,⟨⟨⟨Z194,Z3961,Z194,Z194⟩,Z1021,(R Z1983 u55 55),Z2975⟩,⟨⟨(R u1 Z417 1),Z4083,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1259,(R u112 (R u108 Z2250 108) 112),Z3432⟩,⟨Z624,Z1490,(R u63 Z2402 63),Z3683⟩,⟨(R u32 Z780 32),Z1780,(R Z2749 u119 119),Z3866⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3984,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1083 18),Z2074,(R Z3017 u114 114)⟩,⟨⟨Z471,Z4113,Z471,Z471⟩,(R u18 Z1305 18),(R u108 Z2273 108),Z3496⟩,⟨Z648,(R u32 Z1516 32),Z2594,Z3737⟩,⟨(R u112 Z818 112),(R u98 Z1828 98),Z2782,Z3897⟩⟩⟩,⟨⟨⟨⟨Z88,Z3924,Z88,Z88⟩,Z917,Z1893,(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨(R u23 Z320 23),Z4014,(R u23 Z320 23),(R u23 Z320 23)⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),(R Z2115 u97 97),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z531,Z4149,Z531,Z531⟩,(R Z1391 u123 123),Z2335,Z3578⟩,⟨Z694,(R u32 (R (R Z1629 u28 28) u31 31) 32),Z2664,Z3803⟩⟩,⟨⟨⟨Z139,Z3945,Z139,Z139⟩,(R u18 Z974 18),(R u98 Z1948 98),Z2948⟩,⟨⟨Z377,Z4053,Z377,Z377⟩,(R (R Z1229 u87 87) u96 96),Z2183,Z3323⟩,⟨⟨Z562,Z4167,Z562,Z562⟩,(R (R Z1470 u31 31) u61 61),(R u112 Z2368 112),Z3620⟩,⟨(R Z748 u31 31),Z1746,Z2700,Z3837⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3967,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u23 Z1037 23),(R (R Z2006 u104 104) u111 111),Z2992⟩,⟨⟨(R u1 Z424 1),Z4095,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1268,(R u112 (R u108 Z2255 108) 112),Z3445⟩,⟨Z628,(R u32 Z1502 32),Z2499,Z3690⟩,⟨Z788,Z1790,Z2753,Z3875⟩⟩,⟨⟨⟨Z288,Z3991,Z288,Z288⟩,Z1100,Z2086,(R (R (R Z3094 u28 28) u44 44) u59 59)⟩,⟨⟨(R Z511 u66 66),Z4119,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u82 Z1323 82),Z2291,Z3521⟩,⟨Z653,Z1534,(R (R Z2616 u55 55) u59 59),Z3756⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1841 98),Z2789,Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3912,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 (R u65 Z864 65) 82),Z1872,(R Z2802 u114 114)⟩,⟨⟨Z302,Z3997,Z302,Z302⟩,(R u82 Z1113 82),Z2094,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z517,Z4125,Z517,Z517⟩,Z1355,(R Z2302 u61 61),Z3539⟩,⟨Z659,(R Z1547 u96 96),(R (R Z2641 u119 119) u123 123),Z3774⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3932,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u23 Z935 23),(R Z1903 u97 97),Z2912⟩,⟨⟨Z335,Z4038,Z335,Z335⟩,(R u32 (R u23 Z1187 23) 32),(R u34 Z2137 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z543,Z4156,Z543,Z543⟩,(R Z1441 u96 96),(R Z2355 u48 48),Z3594⟩,⟨Z719,(R u34 (R u1 Z1668 1) 34),Z2679,Z3813⟩⟩,⟨⟨⟨Z173,Z3953,Z173,Z173⟩,(R u82 Z1000 82),Z1959,(R Z2963 u125 125)⟩,⟨⟨(R Z402 u104 104),Z4060,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1242,(R (R Z2195 u44 44) u59 59),Z3331⟩,⟨(R u108 Z609 108),(R u95 Z1476 95),Z2375,Z3641⟩,⟨(R u95 Z753 95),Z1764,(R (R Z2724 u55 55) u61 61),Z3854⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3975,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1059,Z2017,Z3001⟩,⟨⟨(R u65 Z446 65),Z4104,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1282,(R u112 (R u108 Z2261 108) 112),Z3464⟩,⟨Z634,Z1508,(R (R Z2537 u97 97) u114 114),Z3718⟩,⟨Z805,(R Z1795 u97 97),Z2763,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3916,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z901 82),Z1880,Z2871⟩,⟨⟨(R u23 Z310 23),Z4007,(R u23 Z310 23),(R u23 Z310 23)⟩,(R u82 Z1120 82),Z2102,(R Z3199 u61 61)⟩,⟨⟨Z521,Z4130,Z521,Z521⟩,(R (R Z1367 u31 31) u59 59),Z2320,Z3553⟩,⟨Z665,(R u127 (R u95 Z1595 95) 127),(R (R Z2646 u119 119) u123 123),Z3789⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3937,(R u65 Z117 65),(R u65 Z117 65)⟩,Z952,(R u34 Z1911 34),Z2932⟩,⟨⟨(R Z349 u87 87),Z4044,(R Z349 u87 87),(R Z349 u87 87)⟩,(R u23 Z1192 23),(R u98 Z2152 98),(R u63 Z3269 63)⟩,⟨⟨Z551,Z4160,Z551,Z551⟩,(R Z1446 u96 96),(R u112 Z2359 112),Z3613⟩,⟨Z724,(R u34 Z1724 34),Z2690,Z3826⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3958,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1010 82),Z1976,Z2968⟩,⟨⟨Z406,Z4064,Z406,Z406⟩,Z1251,(R u108 Z2205 108),Z3339⟩,⟨Z620,(R u95 Z1484 95),(R u63 Z2398 63),Z3666⟩,⟨(R Z772 u111 111),Z1777,Z2745,Z3861⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3979,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1076,Z2064,(R Z3013 u114 114)⟩,⟨⟨(R u65 Z452 65),Z4110,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1288,(R u112 (R u108 Z2267 108) 112),Z3489⟩,⟨Z643,(R u32 Z1513 32),(R u34 (R u18 Z2557 18) 34),Z3724⟩,⟨(R u112 Z812 112),(R u34 Z1802 34),Z2776,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3920,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z907 82),Z1887,(R Z2883 u55 55)⟩,⟨⟨(R u23 Z317 23),Z4011,(R u23 Z317 23),(R u23 Z317 23)⟩,(R u23 Z1135 23),(R Z2111 u97 97),Z3222⟩,⟨⟨Z528,Z4143,Z528,Z528⟩,(R u95 Z1379 95),(R (R Z2326 u111 111) u125 125),Z3574⟩,⟨Z670,(R u32 Z1621 32),Z2655,Z3794⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3941,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z965 u87 87),(R u98 Z1936 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z362,Z4048,Z362,Z362⟩,(R u32 Z1202 32),(R u98 Z2163 98),Z3318⟩,⟨⟨Z558,Z4164,Z558,Z558⟩,Z1455,Z2364,Z3617⟩,⟨Z735,(R u98 Z1736 98),(R Z2696 u114 114),Z3832⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3962,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1023,(R Z1984 u55 55),Z2977⟩,⟨⟨(R u1 Z420 1),Z4087,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1260,(R u108 Z2252 108),Z3434⟩,⟨Z625,(R Z1498 u125 125),(R u112 (R u108 Z2474 108) 112),Z3684⟩,⟨Z782,Z1781,(R (R Z2750 u119 119) u125 125),Z3868⟩⟩,⟨⟨⟨Z249,Z3985,Z249,Z249⟩,(R u18 Z1087 18),Z2076,Z3071⟩,⟨⟨Z472,Z4114,Z472,Z472⟩,(R u18 Z1306 18),Z2276,Z3500⟩,⟨Z650,Z1525,Z2598,Z3738⟩,⟨(R u112 Z821 112),(R u98 Z1829 98),Z2783,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3926,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u23 Z922 23),Z1894,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z328,Z4015,Z328,Z328⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),Z2117,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z532,Z4151,Z532,Z532⟩,Z1424,Z2337,Z3579⟩,⟨Z695,(R u32 (R Z1630 u31 31) 32),Z2665,Z3805⟩⟩,⟨⟨⟨Z146,Z3947,Z146,Z146⟩,(R u18 Z982 18),(R u98 Z1949 98),Z2958⟩,⟨⟨Z385,Z4054,Z385,Z385⟩,(R (R Z1230 u87 87) u96 96),Z2185,Z3324⟩,⟨Z565,(R (R Z1471 u31 31) u61 61),(R u112 Z2369 112),Z3632⟩,⟨(R Z749 u31 31),Z1751,Z2710,Z3839⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3969,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u23 Z1038 23),(R (R (R Z2008 u104 104) u111 111) u119 119),Z2994⟩,⟨⟨(R u1 Z426 1),Z4097,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1273,(R u112 (R u108 Z2256 108) 112),Z3452⟩,⟨Z630,(R u32 Z1503 32),Z2511,Z3703⟩,⟨(R u32 Z789 32),Z1791,Z2755,Z3876⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3993,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u82 Z1103 82),Z2088,(R (R (R Z3096 u28 28) u44 44) u59 59)⟩,⟨⟨Z512,Z4120,Z512,Z512⟩,(R u82 Z1325 82),Z2294,Z3524⟩,⟨Z654,Z1535,(R (R Z2619 u55 55) u59 59),Z3763⟩,⟨(R u18 (R u1 Z838 1) 18),Z1852,Z2793,Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3913,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 (R u65 Z866 65) 82),Z1874,(R Z2804 u114 114)⟩,⟨⟨(R u23 Z303 23),Z3998,(R u23 Z303 23),(R u23 Z303 23)⟩,(R u82 Z1114 82),Z2096,Z3177⟩,⟨⟨Z518,Z4127,Z518,Z518⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2307,Z3540⟩,⟨Z660,(R Z1548 u96 96),(R (R Z2642 u119 119) u123 123),Z3784⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3934,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u23 Z936 23),Z1905,Z2920⟩,⟨⟨Z341,Z4039,Z341,Z341⟩,(R u23 Z1189 23),(R u108 (R u98 Z2145 98) 108),(R u63 Z3265 63)⟩,⟨⟨Z546,Z4157,Z546,Z546⟩,(R Z1442 u96 96),(R u112 Z2356 112),Z3595⟩,⟨Z720,(R u34 (R u1 Z1669 1) 34),Z2680,Z3816⟩⟩,⟨⟨⟨Z184,Z3955,Z184,Z184⟩,(R u82 Z1007 82),Z1969,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R Z403 u104 104),Z4061,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1245,(R Z2196 u59 59),Z3333⟩,⟨(R u108 Z611 108),Z1478,Z2380,Z3644⟩,⟨(R u95 Z756 95),Z1766,(R (R Z2726 u55 55) u61 61),Z3858⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3976,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1069,Z2021,Z3003⟩,⟨⟨(R u65 Z447 65),Z4106,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1283,(R u112 (R u108 Z2262 108) 112),Z3465⟩,⟨Z637,Z1509,(R (R Z2538 u97 97) u114 114),Z3719⟩,⟨(R u112 Z807 112),(R Z1796 u97 97),Z2767,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3917,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z902 82),Z1881,Z2872⟩,⟨⟨(R u23 Z314 23),Z4008,(R u23 Z314 23),(R u23 Z314 23)⟩,(R u82 Z1121 82),Z2103,(R Z3200 u61 61)⟩,⟨⟨Z522,Z4131,Z522,Z522⟩,(R u95 Z1368 95),(R (R Z2323 u111 111) u125 125),Z3559⟩,⟨Z667,(R u127 (R u95 Z1598 95) 127),Z2647,Z3791⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3938,(R u65 Z118 65),(R u65 Z118 65)⟩,Z953,(R u34 Z1916 34),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R Z350 u87 87),Z4045,(R Z350 u87 87),(R Z350 u87 87)⟩,(R u32 Z1197 32),(R u108 (R u98 Z2154 98) 108),(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z554,Z4161,Z554,Z554⟩,Z1447,Z2361,Z3614⟩,⟨Z725,(R u34 Z1726 34),Z2691,Z3828⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3959,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1011 82),(R Z1979 u55 55),Z2969⟩,⟨⟨(R u1 Z411 1),Z4079,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1254,Z2211,Z3341⟩,⟨Z621,(R u95 Z1485 95),(R u63 Z2399 63),Z3670⟩,⟨Z777,Z1778,(R (R Z2747 u119 119) u125 125),Z3862⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3980,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1077 18),Z2065,(R Z3015 u114 114)⟩,⟨⟨Z455,Z4111,Z455,Z455⟩,(R u18 Z1293 18),(R u112 (R u108 Z2268 108) 112),Z3493⟩,⟨Z645,(R u32 Z1514 32),(R u34 (R u18 Z2560 18) 34),Z3733⟩,⟨Z814,(R u34 Z1811 34),Z2779,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3921,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z910 82),Z1888,(R Z2884 u55 55)⟩,⟨⟨Z318,Z4012,Z318,Z318⟩,(R u23 Z1141 23),(R Z2112 u97 97),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z529,Z4145,Z529,Z529⟩,Z1381,(R (R Z2328 u111 111) u125 125),Z3575⟩,⟨Z671,(R u32 (R (R Z1627 u28 28) u31 31) 32),Z2656,Z3800⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3942,(R u65 Z128 65),(R u65 Z128 65)⟩,Z970,(R u98 Z1937 98),Z2946⟩,⟨⟨Z363,Z4049,Z363,Z363⟩,Z1224,Z2170,Z3319⟩,⟨⟨Z559,Z4165,Z559,Z559⟩,Z1464,Z2365,Z3618⟩,⟨Z739,(R u98 Z1739 98),(R Z2697 u114 114),Z3833⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3964,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u23 Z1025 23),Z1997,Z2978⟩,⟨⟨(R u1 Z421 1),Z4091,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1264,(R u108 Z2253 108),Z3437⟩,⟨Z626,Z1500,(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),Z3686⟩,⟨(R u32 Z783 32),Z1782,(R Z2751 u125 125),Z3873⟩⟩,⟨⟨⟨Z261,Z3986,Z261,Z261⟩,(R u18 Z1089 18),Z2077,(R (R Z3092 u44 44) u59 59)⟩,⟨⟨Z486,Z4116,Z486,Z486⟩,(R u82 Z1316 82),Z2278,Z3505⟩,⟨Z651,Z1532,Z2604,Z3739⟩,⟨(R Z824 u96 96),(R u108 (R u98 Z1839 98) 108),Z2787,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3928,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u23 Z924 23),Z1898,(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨Z330,Z4016,Z330,Z330⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),(R u34 Z2122 34),(R Z3228 u125 125)⟩,⟨⟨Z539,Z4153,Z539,Z539⟩,Z1429,Z2339,Z3589⟩,⟨Z699,(R u32 (R (R Z1631 u28 28) u31 31) 32),Z2670,Z3806⟩⟩,⟨⟨⟨Z158,Z3949,Z158,Z158⟩,(R u18 Z983 18),(R u98 Z1950 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z387,Z4055,Z387,Z387⟩,Z1235,(R (R Z2191 u44 44) u59 59),Z3325⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z1473 u31 31) u61 61),(R u112 Z2370 112),Z3633⟩,⟨(R Z750 u31 31),Z1752,Z2719,Z3840⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3970,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u23 Z1039 23),(R (R (R Z2009 u104 104) u111 111) u119 119),Z2995⟩,⟨⟨(R u65 Z440 65),Z4099,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1274,(R u108 Z2257 108),Z3460⟩,⟨Z631,(R u32 Z1504 32),Z2512,Z3704⟩,⟨(R u32 Z791 32),Z1792,Z2757,Z3879⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3994,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1107 82),Z2089,(R u108 Z3111 108)⟩,⟨⟨Z513,Z4121,Z513,Z513⟩,(R u82 Z1329 82),(R Z2297 u61 61),Z3528⟩,⟨Z656,Z1536,(R (R Z2620 u55 55) u59 59),Z3765⟩,⟨(R u18 (R u1 Z840 1) 18),Z1854,Z2794,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3914,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u18 Z891 18),Z1875,(R Z2805 u114 114)⟩,⟨⟨(R u23 Z308 23),Z4005,(R u23 Z308 23),(R u23 Z308 23)⟩,(R u82 Z1115 82),Z2097,Z3195⟩,⟨⟨Z519,Z4128,Z519,Z519⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2309,Z3542⟩,⟨Z663,(R Z1552 u96 96),(R Z2643 u119 119),Z3786⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3935,(R u1 Z104 1),(R u1 Z104 1)⟩,Z941,(R u34 Z1906 34),Z2921⟩,⟨⟨Z344,Z4040,Z344,Z344⟩,(R u32 (R u23 Z1190 23) 32),(R u98 Z2148 98),(R u63 Z3266 63)⟩,⟨⟨Z548,Z4158,Z548,Z548⟩,(R Z1443 u96 96),(R u112 Z2357 112),Z3596⟩,⟨Z721,(R u34 Z1714 34),Z2681,Z3817⟩⟩,⟨⟨⟨Z185,Z3956,Z185,Z185⟩,(R u82 Z1008 82),Z1971,Z2965⟩,⟨⟨(R Z404 u104 104),Z4062,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1247,(R u108 Z2198 108),Z3335⟩,⟨Z612,Z1479,(R u63 Z2394 63),Z3651⟩,⟨(R u95 Z758 95),Z1768,Z2732,Z3859⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3977,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1070 u87 87),Z2027,Z3004⟩,⟨⟨(R u65 Z449 65),Z4108,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1285,(R u108 Z2265 108),Z3467⟩,⟨Z638,Z1510,(R (R Z2539 u97 97) u114 114),Z3721⟩,⟨Z808,Z1799,Z2768,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3918,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z903 82),Z1882,(R Z2880 u55 55)⟩,⟨⟨Z315,Z4009,Z315,Z315⟩,(R u23 Z1130 23),Z2106,(R Z3201 u61 61)⟩,⟨⟨Z524,Z4132,Z524,Z524⟩,(R u95 Z1373 95),(R Z2324 u111 111),Z3560⟩,⟨Z668,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2652,Z3792⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3939,(R u65 Z125 65),(R u65 Z125 65)⟩,Z963,(R u34 Z1917 34),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R Z351 u87 87),Z4046,(R Z351 u87 87),(R Z351 u87 87)⟩,(R u32 Z1199 32),(R u108 (R u98 Z2157 98) 108),(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z556,Z4162,Z556,Z556⟩,Z1452,Z2362,Z3615⟩,⟨Z726,(R u34 (R Z1729 u2 2) 34),Z2692,Z3829⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3960,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1012 82),(R Z1982 u55 55),Z2972⟩,⟨⟨(R u1 Z414 1),Z4081,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1256,(R (R Z2222 u111 111) u123 123),Z3395⟩,⟨Z622,(R u95 Z1487 95),(R u63 Z2401 63),Z3680⟩,⟨Z778,Z1779,(R (R Z2748 u119 119) u125 125),Z3864⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3983,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1081 18),Z2067,(R Z3016 u114 114)⟩,⟨⟨Z460,Z4112,Z460,Z460⟩,(R u18 Z1297 18),(R u108 Z2269 108),Z3495⟩,⟨Z646,(R u32 Z1515 32),(R u34 (R u18 Z2561 18) 34),Z3735⟩,⟨(R u112 Z816 112),(R u108 (R u98 Z1827 98) 108),Z2781,Z3896⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3923,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),Z1892,Z2898⟩,⟨⟨(R u23 Z319 23),Z4013,(R u23 Z319 23),(R u23 Z319 23)⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),(R Z2114 u97 97),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z530,Z4147,Z530,Z530⟩,(R u95 Z1384 95),Z2329,Z3577⟩,⟨Z689,(R u32 (R (R Z1628 u28 28) u31 31) 32),Z2657,Z3801⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3944,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z971 18),(R u98 Z1938 98),Z2947⟩,⟨⟨Z373,Z4051,Z373,Z373⟩,Z1227,Z2181,Z3321⟩,⟨⟨Z560,Z4166,Z560,Z560⟩,(R (R Z1469 u31 31) u61 61),(R u112 Z2367 112),Z3619⟩,⟨(R Z747 u31 31),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2699 u114 114),Z3835⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3965,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u23 Z1027 23),(R (R (R Z2005 u104 104) u111 111) u119 119),Z2991⟩,⟨⟨(R u1 Z423 1),Z4093,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1265,(R u112 (R u108 Z2254 108) 112),Z3439⟩,⟨Z627,(R u32 Z1501 32),Z2488,Z3688⟩,⟨(R u32 Z785 32),Z1789,(R (R Z2752 u119 119) u125 125),Z3874⟩⟩,⟨⟨⟨Z287,Z3989,Z287,Z287⟩,(R u18 Z1095 18),Z2080,(R (R Z3093 u28 28) u59 59)⟩,⟨⟨(R Z509 u66 66),Z4118,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1319 82),Z2289,Z3517⟩,⟨Z652,Z1533,(R (R Z2615 u55 55) u59 59),Z3742⟩,⟨(R u18 (R u1 Z833 1) 18),(R u108 (R u98 Z1840 98) 108),Z2788,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3929,(R u1 Z100 1),(R u1 Z100 1)⟩,Z926,(R Z1900 u97 97),(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨Z331,Z4034,Z331,Z331⟩,Z1182,(R u34 Z2125 34),(R Z3229 u128 128)⟩,⟨⟨Z541,Z4154,Z541,Z541⟩,Z1430,Z2348,Z3591⟩,⟨Z700,(R u34 (R u1 Z1663 1) 34),Z2673,Z3809⟩⟩,⟨⟨⟨Z159,Z3950,Z159,Z159⟩,(R u82 Z997 82),(R Z1955 u104 104),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z393,Z4057,Z393,Z393⟩,Z1236,(R (R Z2193 u44 44) u59 59),Z3327⟩,⟨(R (R Z590 u28 28) u44 44),(R u95 Z1474 95),(R u112 Z2371 112),Z3635⟩,⟨Z751,Z1754,(R (R Z2721 u55 55) u61 61),Z3841⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3971,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1048,(R (R Z2010 u111 111) u119 119),Z2997⟩,⟨⟨(R u65 Z441 65),Z4101,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1277,(R u108 Z2258 108),Z3462⟩,⟨Z632,Z1506,Z2513,Z3706⟩,⟨(R u32 Z794 32),(R Z1793 u97 97),Z2761,Z3880⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3995,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1108 82),Z2091,(R u108 Z3113 108)⟩,⟨⟨Z515,Z4122,Z515,Z515⟩,(R u82 Z1332 82),(R Z2299 u61 61),Z3536⟩,⟨Z657,Z1545,Z2623,Z3771⟩,⟨(R u82 (R u65 Z859 65) 82),Z1866,Z2795,Z3908⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
