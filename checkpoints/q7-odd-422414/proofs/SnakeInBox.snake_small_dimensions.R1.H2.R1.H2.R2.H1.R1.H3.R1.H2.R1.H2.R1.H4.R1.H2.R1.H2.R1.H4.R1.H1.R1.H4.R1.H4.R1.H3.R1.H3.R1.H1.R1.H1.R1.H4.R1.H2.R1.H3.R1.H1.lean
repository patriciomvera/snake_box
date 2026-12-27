import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2574920 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 62125695688721) (lf 66526963769429) (lf 3244399)) (node (lf 113810124955787) (lf 66524279136297) (lf 1941733) (lf 126454441230366)) (node (lf 2080612379) (lf 1597507) (lf 132506990543024) (lf 15369453626)) (node (lf 127005875364007) (lf 4058707078566841499718) (lf 139104127525053) (lf 136355683172466))) (node (node (lf 4765048839) (lf 1080961228892078224) (lf 8255152155) (lf 117657408552976)) (node (lf 3422740499) (lf 33539064422427) (lf 66528037642343) (lf 14362632278)) (node (lf 1286173) (lf 1876181) (lf 112434676543674628493180980) (lf 15436636262)) (node (lf 8560118009301034123400) (lf 62127843434513) (lf 778303) (lf 8560118009301034123400))) (node (node (lf 5033287691) (lf 8929061900174174208146) (lf 139103053717661) (lf 117657945423896)) (node (lf 30238247673875) (lf 4094124077) (lf 15839346858) (lf 102266258800686)) (node (lf 10671562897) (lf 8486466154191170060422) (lf 1990871) (lf 138552290541646)) (node (lf 3020251149) (lf 5839167571) (lf 3326211) (lf 3020251149))) (node (node (lf 43432789811215) (lf 279253966913847318) (lf 576514084926357592) (lf 15369207836)) (node (lf 118208171548823) (lf 516155) (lf 7584210991) (lf 113261912113206)) (node (lf 1417385) (lf 13893214411) (lf 136905641238745) (lf 15436914790)) (node (lf 4058562945784431853582) (lf 16443416725) (lf 3227973) (lf 4058562945784431853582)))) (node (node (node (lf 1597575) (lf 7583703057) (lf 66526963769369) (lf 3252619)) (node (lf 113811198697607) (lf 101717107974297) (lf 495453140528414790) (lf 138549069316126)) (node (lf 3959676955) (lf 811075) (lf 67627817787443) (lf 136351925076026)) (node (lf 8486322024707295297670) (lf 114912858300615) (lf 139104060407996) (lf 8486322024707295297670))) (node (node (lf 11208351879) (lf 32439284424723) (lf 549490837760393242) (lf 131951059927056)) (node (lf 10403111059) (lf 4501284810151336165402) (lf 132506789404841) (lf 1876131)) (node (lf 121506572230797) (lf 56630687948871) (lf 139104664576181) (lf 16241942642)) (node (lf 10994466657705893576714) (lf 53331750363153) (lf 1056893) (lf 10994466657705893576714))) (node (node (lf 11476787339) (lf 4094107701) (lf 794719) (lf 133051108442136)) (node (lf 30238650327059) (lf 8389107765) (lf 68727060930605) (lf 117659421818926)) (node (lf 1335331) (lf 5973352521) (lf 1761463) (lf 126458199326806)) (node (lf 15906218155) (lf 118211795902611) (lf 3227941) (lf 15906218155))) (node (node (lf 43433863536651) (lf 12416639155) (lf 1859683) (lf 136349911810076)) (node (lf 100615985488019) (lf 4228341815) (lf 13503521126143398363182) (lf 15369420854)) (node (lf 1876141) (lf 7315497035) (lf 8389615675) (lf 16242221170)) (node (lf 97318524510351) (lf 423386749323591702) (lf 3211591) (lf 97318524510351)))) (node (node (node (lf 1335443) (lf 132503030849705) (lf 119311441666201) (lf 85771570872336)) (node (lf 1187857) (lf 136901614297241) (lf 15638257863) (lf 12215148598)) (node (lf 102815008792731) (lf 1859779) (lf 549502383035138098) (lf 14362001475)) (node (lf 11879653543) (lf 114363102478478) (lf 1056879) (lf 11879653543))) (node (node (lf 13356032135) (lf 100617462112403) (lf 6510321749) (lf 86871619387416)) (node (lf 14161240211) (lf 102816351084699) (lf 9150634525732254580904) (lf 16107462768)) (node (lf 423372451913875478) (lf 98530627489893313900199942) (lf 9298276040563618513108) (lf 16913031292)) (node (lf 102815948431499) (lf 132505178595529) (lf 8657969249) (lf 102815948431499))) (node (node (lf 13624500363) (lf 12148170901) (lf 778327) (lf 10940022812)) (node (lf 47830836371463) (lf 139100906021045) (lf 16175177901) (lf 126455514972206)) (node (lf 1368227) (lf 13490512009) (lf 576527280542384184) (lf 138552827412566)) (node (lf 1433647) (lf 7852433491) (lf 3162411) (lf 1433647))) (node (node (lf 96216999387275) (lf 12282388631) (lf 8929260084949279064226) (lf 100066161770526)) (node (lf 118209782210711) (lf 4228243487) (lf 62129856716849) (lf 136351656640566)) (node (lf 30239724216359) (lf 15906480331) (lf 2072701) (lf 16913309820)) (node (lf 96768768688270) (lf 14430036119) (lf 3318163) (lf 96768768688270)))) (node (node (node (lf 1543626759) (lf 797232803100295312) (lf 6241804363) (lf 100065222246416)) (node (lf 14027202705) (lf 1116994424628641944) (lf 127008828350631) (lf 1335363)) (node (lf 102815008776331) (lf 1679561) (lf 1099011914909499570) (lf 1876035)) (node (lf 12416589993) (lf 53331750412365) (lf 1007711) (lf 12416589993))) (node (node (lf 1138699) (lf 133603213631667) (lf 8389369885) (lf 102264782405656)) (node (lf 99516071190675) (lf 103366643761306) (lf 15235375275) (lf 16644333688)) (node (lf 10671579279) (lf 113812943986823) (lf 2040039) (lf 126457662455886)) (node (lf 11745452171) (lf 132505178546321) (lf 3187075) (lf 11745452171))) (node (node (lf 1171471) (lf 16443220149) (lf 6376054815) (lf 13087506460)) (node (lf 100615582834835) (lf 139100905971869) (lf 139104396091565) (lf 138550143057966)) (node (lf 10773348927599370633250) (lf 1663051) (lf 16712114393) (lf 16241279072)) (node (lf 61026184060943) (lf 14832836821) (lf 3309875) (lf 61026184060943))) (node (node (lf 96217938927759) (lf 3825655861) (lf 893029) (lf 113260301500446)) (node (lf 12416393367) (lf 70372905418808) (lf 132507057660081) (lf 113262180548666)) (node (lf 100617059377319) (lf 1695823) (lf 4722929499901061201980) (lf 138553901154406)) (node (lf 3288719405) (lf 53332287348809) (lf 3342691) (lf 3288719405))))) (node (node (node (node (lf 1138823) (lf 7583703085) (lf 53332287332377) (lf 3342703)) (node (lf 113811198697611) (lf 66524279136281) (lf 2007269) (lf 131951999451166)) (node (lf 3959660571) (lf 581699) (lf 132506722107568) (lf 126456320278586)) (node (lf 127005338427527) (lf 4058707078566841499662) (lf 139104597410012) (lf 138554706460786))) (node (node (lf 11208302727) (lf 1466419) (lf 8255004699) (lf 9664462864)) (node (lf 5570224147) (lf 67624059232283) (lf 66527500754985) (lf 1335392)) (node (lf 414364153013288972) (lf 1026937276964864194) (lf 112434676557187076642734132) (lf 16107044931)) (node (lf 1400875) (lf 62128917192781) (lf 576527829895462974) (lf 1400875))) (node (node (lf 2885902347) (lf 1482805) (lf 139103053652125) (lf 10201333784)) (node (lf 30238650343447) (lf 4094124061) (lf 15168258218) (lf 11677491246)) (node (lf 10537345169) (lf 1646665) (lf 1990839) (lf 14362083414)) (node (lf 7315365933) (lf 7718232147) (lf 3350935) (lf 7315365933))) (node (node (lf 43433863553039) (lf 279253416822489110) (lf 576514084926357584) (lf 126454307012636)) (node (lf 100615582834823) (lf 516151) (lf 7449927759) (lf 117659958689846)) (node (lf 1482921) (lf 13893197963) (lf 1121530463204868280) (lf 16107044965)) (node (lf 4058562945784431820814) (lf 1761367) (lf 3293509) (lf 4058562945784431820814)))) (node (node (node (lf 1204363) (lf 97318524526737) (lf 136903762043093) (lf 3187075)) (node (lf 113811198828687) (lf 136901614297269) (lf 495453140528414758) (lf 11677319203)) (node (lf 3959644171) (lf 1630403) (lf 549502933931933778) (lf 138550948364346)) (node (lf 1384489) (lf 114912858300559) (lf 1139544861982818492) (lf 1384489))) (node (node (lf 13355835527) (lf 63225878470707) (lf 549490837760327706) (lf 133050571571216)) (node (lf 12013723795) (lf 4501284809600976371738) (lf 136905372803273) (lf 15435874339)) (node (lf 8117414155484147122316) (lf 47834057990151) (lf 139104933028053) (lf 16643981379)) (node (lf 10994520700901422022666) (lf 62128917192721) (lf 8658034801) (lf 10994520700901422022666))) (node (node (lf 13624270987) (lf 7852204085) (lf 6510338135) (lf 136349643374616)) (node (lf 47830836371475) (lf 8389107757) (lf 13429734148748914294828) (lf 11677728814)) (node (lf 352291) (lf 14027399367) (lf 1117025763931635894) (lf 131955757547606)) (node (lf 12685025453) (lf 1089987672217763986) (lf 3260709) (lf 12685025453))) (node (node (lf 25840603750407) (lf 12416639143) (lf 13060754226330580041762) (lf 138548935098396)) (node (lf 118208171532435) (lf 4228341791) (lf 1974385) (lf 126456051843126)) (node (lf 1876149) (lf 7315529805) (lf 1007731) (lf 16643981413)) (node (lf 96218744414351) (lf 423386749323493398) (lf 3342663) (lf 96218744414351)))) (node (node (node (lf 1597587) (lf 132503030849681) (lf 136903762026649) (lf 86871082516496)) (node (lf 11879456911) (lf 136901614280857) (lf 15638257831) (lf 12482723875)) (node (lf 102814874558611) (lf 11953940565911115726914) (lf 16443662563) (lf 14362894422)) (node (lf 12416524455) (lf 114363102445710) (lf 1056863) (lf 12416524455))) (node (node (lf 7305658333200028598407) (lf 133603213615283) (lf 6510321741) (lf 10939990040)) (node (lf 14161436819) (lf 846779546229620890) (lf 9150666052578913616040) (lf 16241279011)) (node (lf 423372451913875470) (lf 98531217785703672605851654) (lf 9298276040563618513076) (lf 117661569302606)) (node (lf 12550774955) (lf 114912858284177) (lf 1056881) (lf 12550774955))) (node (node (lf 7453250302387237781643) (lf 16443154611) (lf 778319) (lf 95667980976156)) (node (lf 47832447049751) (lf 103916399599773) (lf 16980484301) (lf 131953073193006)) (node (lf 1400995) (lf 14564335817) (lf 576527280542253112) (lf 1876064)) (node (lf 26941189349415) (lf 7852499029) (lf 3244331) (lf 26941189349415))) (node (node (lf 113809185431691) (lf 12282290327) (lf 1876069) (lf 102265185058846)) (node (lf 7896026202252887867526) (lf 4228358201) (lf 62129722499121) (lf 138550679928886)) (node (lf 56628540153895) (lf 14832771277) (lf 68727732084797) (lf 131956831289446)) (node (lf 96768768655502) (lf 972895731106496662) (lf 3162467) (lf 96768768655502)))) (node (node (node (lf 4764852231) (lf 1080961229026328744) (lf 8255152211) (lf 102264245534736)) (node (lf 7674638247921714299016) (lf 1116994424494424216) (lf 15503777959) (lf 1597603)) (node (lf 711654513434574986) (lf 1745097) (lf 2007157) (lf 1597541)) (node (lf 11879653513) (lf 53331750412361) (lf 1007679) (lf 11879653513))) (node (node (lf 2885787659) (lf 133602945163411) (lf 68725987057749) (lf 10201096216)) (node (lf 117108257235091) (lf 102816283967642) (lf 15839543498) (lf 16912449571)) (node (lf 87421510402190) (lf 127008023109831) (lf 2040023) (lf 131955220676686)) (node (lf 12550758539) (lf 941365585509941392) (lf 3195139) (lf 12550758539))) (node (node (lf 17043571204107) (lf 1499191) (lf 6375989279) (lf 113260167282716)) (node (lf 118207768879251) (lf 139100905906333) (lf 9298240007367613317292) (lf 102266795671606)) (node (lf 1384611) (lf 5302231115) (lf 16712114361) (lf 16643981408)) (node (lf 61026049777679) (lf 16443449557) (lf 3350935) (lf 61026049777679))) (node (node (lf 113810124972175) (lf 3825655849) (lf 958565) (lf 117658348077086)) (node (lf 7969822186296669536392) (lf 70372905418800) (lf 132506789224625) (lf 117660227125306)) (node (lf 96218610196615) (lf 44535523139655) (lf 4722929499900524331068) (lf 133057014022256)) (node (lf 3288719401) (lf 66526963769431) (lf 3244397) (lf 3288719401))))) (node (node (node (node (lf 1204359) (lf 3288670225) (lf 66526963769417) (lf 3309941)) (node (lf 96217938911367) (lf 8120639529) (lf 1892455) (lf 133051511095326)) (node (lf 2080595987) (lf 614467) (lf 1085497268139327664) (lf 131953878499386)) (node (lf 8486285992611741450374) (lf 4058707078566841466894) (lf 139104597409980) (lf 138555109113976))) (node (node (lf 13355786375) (lf 32439284441139) (lf 549490837760393290) (lf 15369109520)) (node (lf 3422773267) (lf 4501284810151336230954) (lf 136905372803303) (lf 1876003)) (node (lf 12684861595) (lf 1630279) (lf 139104933028083) (lf 16107724912)) (node (lf 32438747504683) (lf 53331750395921) (lf 8658067577) (lf 32438747504683))) (node (node (lf 5033385995) (lf 3825639475) (lf 138553297895628) (lf 126454038577176)) (node (lf 47830836387863) (lf 8389107771) (lf 1941613) (lf 13087653934)) (node (lf 10604478608) (lf 5436416071) (lf 1892567) (lf 14362124374)) (node (lf 11879686315) (lf 5839151123) (lf 3162391) (lf 11879686315))) (node (node (lf 25840603750411) (lf 101717107957927) (lf 576514084926324816) (lf 131951865233436)) (node (lf 118207768879239) (lf 516143) (lf 7449927727) (lf 12214599734)) (node (lf 1876137) (lf 927853687049044106) (lf 8389615731) (lf 16108003440)) (node (lf 4058562945234340462606) (lf 48934106587159) (lf 3342661) (lf 4058562945234340462606)))) (node (node (node (lf 1335435) (lf 132503030849709) (lf 119311441764505) (lf 3219847)) (node (lf 7600770206283894702214) (lf 101717107875993) (lf 495452590436827174) (lf 11678277678)) (node (lf 87421711769747) (lf 1663171) (lf 549502933931933746) (lf 13825065027)) (node (lf 3288670247) (lf 113813078204559) (lf 1139544861982818492) (lf 3288670247))) (node (node (lf 11208417415) (lf 92487031319405306755432466) (lf 549490837089239066) (lf 136349106503696)) (node (lf 14161207443) (lf 103916399648923) (lf 136905372803241) (lf 15436374118)) (node (lf 1302559) (lf 56630151012359) (lf 139104933028021) (lf 16644595832)) (node (lf 102816082665643) (lf 132505178595533) (lf 8658034785) (lf 102816082665643))) (node (node (lf 11476885643) (lf 12416622771) (lf 6510338127) (lf 138548666662936)) (node (lf 47832446984211) (lf 8389107741) (lf 16980517101) (lf 11677769774)) (node (lf 417827) (lf 14564270279) (lf 2039929) (lf 133055269191766)) (node (lf 15906250925) (lf 1744981) (lf 3309861) (lf 15906250925))) (node (node (lf 43433863536647) (lf 100617327796375) (lf 13060808269526108487714) (lf 10940039198)) (node (lf 100615985488007) (lf 4228309039) (lf 62129856946257) (lf 131953610063926)) (node (lf 1026919682631073954) (lf 14027432139) (lf 8255332411) (lf 16644874360)) (node (lf 792729753094504590) (lf 423386199232135190) (lf 3162443) (lf 792729753094504590)))) (node (node (node (lf 873787397950750854) (lf 132503030833297) (lf 136903761928345) (lf 10939924496)) (node (lf 114910844559501) (lf 136901614182553) (lf 15504007367) (lf 12483584058)) (node (lf 102814874558603) (lf 1646787) (lf 134706483716275) (lf 786499)) (node (lf 11342766217) (lf 113813011087502) (lf 1056831) (lf 11342766217))) (node (node (lf 92919001391241) (lf 133602810945683) (lf 8389402717) (lf 95667712540696)) (node (lf 7748434236364146507923) (lf 103366643826858) (lf 15906660555) (lf 16241680498)) (node (lf 423372451913842702) (lf 118211393167559) (lf 9150688575524852891828) (lf 13825212494)) (node (lf 102816082649227) (lf 132505178595473) (lf 1056865) (lf 102816082649227))) (node (node (lf 42333143965709) (lf 12685090997) (lf 778271) (lf 100066027552796)) (node (lf 84023517438318590189256710) (lf 139100906021037) (lf 16980484269) (lf 133052584837166)) (node (lf 1466531) (lf 15638077641) (lf 576527279736946744) (lf 15435874400)) (node (lf 61026184060971) (lf 14564368595) (lf 3326251) (lf 61026184060971))) (node (node (lf 96216999387271) (lf 828762948696850582) (lf 827491) (lf 10603749406)) (node (lf 1253401) (lf 4094107697) (lf 132507057856721) (lf 12482797626)) (node (lf 30239724199943) (lf 15906513101) (lf 4722929499901061333084) (lf 133056342933606)) (node (lf 96218677297294) (lf 1777753) (lf 3228003) (lf 96218677297294)))) (node (node (node (lf 2617434119) (lf 1080961229026328720) (lf 6241804315) (lf 13087408144)) (node (lf 1204243) (lf 1531963) (lf 1044962122311188646) (lf 13825761358)) (node (lf 837755303000948874) (lf 1876169) (lf 68727597867123) (lf 1876163)) (node (lf 15637815465) (lf 62128917192783) (lf 909407) (lf 15637815465))) (node (node (lf 1812062219) (lf 133603213598867) (lf 68725987057741) (lf 13087473688)) (node (lf 99516339658901) (lf 1548349) (lf 15839543466) (lf 16912769148)) (node (lf 10671595673) (lf 118211393151111) (lf 2039991) (lf 133054732320846)) (node (lf 6862972516324592599178) (lf 1080978823225868432) (lf 3285391) (lf 6862972516324592599178))) (node (node (lf 43431850270727) (lf 279253966913945638) (lf 53332555800657) (lf 117658213859356)) (node (lf 87421443301511) (lf 851282596235411612) (lf 7584211047) (lf 12214362166)) (node (lf 1417379) (lf 5302214667) (lf 16712016089) (lf 16912449632)) (node (lf 2287612463763440320526) (lf 16443482325) (lf 3178821) (lf 2287612463763440320526))) (node (node (lf 113811198713999) (lf 3825655833) (lf 1876195) (lf 10603986974)) (node (lf 1269787) (lf 70372905386032) (lf 132506990739664) (lf 12483035194)) (node (lf 127005338443943) (lf 61028331806795) (lf 139104664527069) (lf 136355548954736)) (node (lf 3288719377) (lf 53332287348761) (lf 3309933) (lf 3288719377))))) (node (node (node (node (lf 1335431) (lf 7583703081) (lf 53332287234073) (lf 3342709)) (node (lf 113810124955783) (lf 8120639513) (lf 61029942616135) (lf 136350046027806)) (node (lf 2080595979) (lf 680003) (lf 1990771) (lf 133053390143546)) (node (lf 8486322021408760414342) (lf 4058707078016750108686) (lf 139104597278908) (lf 8486322021408760414342))) (node (node (lf 10134610055) (lf 63225610018867) (lf 423388948011237402) (lf 126453501706256)) (node (lf 12013707411) (lf 4501284810151336230938) (lf 132506789404873) (lf 1335397)) (node (lf 14832345243) (lf 56630687899719) (lf 139104664576213) (lf 16241279043)) (node (lf 32438747488267) (lf 62128917192777) (lf 8658067553) (lf 32438747488267))) (node (node (lf 10403045515) (lf 7852171315) (lf 121510263619740) (lf 131951596797976)) (node (lf 47832447000599) (lf 68723570860061) (lf 68727060930637) (lf 113261375242286)) (node (lf 10470228112) (lf 5973286983) (lf 1892535) (lf 15369683030)) (node (lf 12684992683) (lf 7718199315) (lf 3178789) (lf 12684992683))) (node (node (lf 43432789794827) (lf 101717107957911) (lf 576514084792107088) (lf 133051376877596)) (node (lf 118209782161559) (lf 516127) (lf 7449731119) (lf 12214640694)) (node (lf 1482925) (lf 5436448843) (lf 1024123) (lf 16241279077)) (node (lf 97318524510375) (lf 423386749323591750) (lf 3162439) (lf 97318524510375)))) (node (node (node (lf 1597579) (lf 97318524493969) (lf 136903762043081) (lf 83572547584016)) (node (lf 7600842263877932630150) (lf 136901614297257) (lf 128108608643239) (lf 12214255651)) (node (lf 87421711769739) (lf 1728707) (lf 549502933931802674) (lf 13826023502)) (node (lf 3825541159) (lf 114363102478534) (lf 1056891) (lf 3825541159))) (node (node (lf 13355901063) (lf 102816619602099) (lf 1810525) (lf 138548129792016)) (node (lf 12013756563) (lf 103916399583387) (lf 132506789159081) (lf 16107044899)) (node (lf 17044242358287) (lf 56630687883271) (lf 139104664330421) (lf 16912449603)) (node (lf 11745468587) (lf 114912858316945) (lf 1056889) (lf 11745468587))) (node (node (lf 13624369291) (lf 12685058227) (lf 6510338079) (lf 86871887822876)) (node (lf 30238650327047) (lf 103916399665309) (lf 16175177933) (lf 15369355310)) (node (lf 811043) (lf 15638012103) (lf 576527280542384216) (lf 136353804124246)) (node (lf 15906349229) (lf 5973385299) (lf 3326245) (lf 15906349229))) (node (node (lf 43433863667727) (lf 12282388647) (lf 16309346531) (lf 95668115193886)) (node (lf 118208171532423) (lf 4228309023) (lf 62129856913489) (lf 133053121708086)) (node (lf 1368103) (lf 14832738507) (lf 1007675) (lf 16912449637)) (node (lf 96768768688294) (lf 14564384967) (lf 3342667) (lf 96768768688294)))) (node (node (node (lf 1105927) (lf 132503030800529) (lf 1117012018962530504) (lf 95667175669776)) (node (lf 11879456905) (lf 1116994424628740248) (lf 15504007335) (lf 1597475)) (node (lf 102815008776339) (lf 1679555) (lf 16309313715) (lf 1597536)) (node (lf 15637749927) (lf 1712209) (lf 1007727) (lf 15637749927))) (node (node (lf 900812294652559497) (lf 102816619585683) (lf 6510321693) (lf 100065759117336)) (node (lf 86321931657363) (lf 103366643826842) (lf 15906463915) (lf 16643981347)) (node (lf 3468267126078467915790) (lf 127007486189767) (lf 2040051) (lf 15369617486)) (node (lf 12550791339) (lf 132505178579089) (lf 3162371) (lf 12550791339))) (node (node (lf 918828891648401546) (lf 16443187381) (lf 6376054863) (lf 102265050841116)) (node (lf 87421443301523) (lf 139100906021021) (lf 139104396091597) (lf 136351119769646)) (node (lf 1859747) (lf 15638143177) (lf 16712114409) (lf 16107044960)) (node (lf 61026184060967) (lf 14832804051) (lf 3277107) (lf 61026184060967))) (node (node (lf 113809185431687) (lf 1515577) (lf 860261) (lf 13087522846)) (node (lf 48932092846103) (lf 576494841190875184) (lf 132507057856689) (lf 13087752250)) (node (lf 56628540203047) (lf 15906611405) (lf 4722929499901061333052) (lf 136354877866086)) (node (lf 1450033) (lf 53332287348821) (lf 3309923) (lf 1450033)))) (node (node (node (lf 4764917767) (lf 1080961229026295952) (lf 6241738779) (lf 113259361976336)) (node (lf 1812127763) (lf 33539064487979) (lf 1908841) (lf 14362001443)) (node (lf 837756402512576650) (lf 1745101) (lf 112434528969722038816768052) (lf 15435874371)) (node (lf 15637881001) (lf 53331750412305) (lf 909375) (lf 15637881001))) (node (node (lf 2885804043) (lf 8929043885775664726162) (lf 68725987057693) (lf 113259898847256)) (node (lf 1237015) (lf 4094124085) (lf 129757540335786) (lf 100067235512366)) (node (lf 10671595665) (lf 127007486173319) (lf 1990887) (lf 136353267253326)) (node (lf 4094009387) (lf 1728595) (lf 3293443) (lf 4094009387))) (node (node (lf 25840603766799) (lf 279253966913945622) (lf 4722803383716721393744) (lf 10469769244)) (node (lf 100615985504407) (lf 1135011022027194524) (lf 7584211023) (lf 13087719478)) (node (lf 1482915) (lf 12175202411205714526218) (lf 16712016057) (lf 15435874405)) (node (lf 4058562945784431853606) (lf 14832803989) (lf 3195205) (lf 4058562945784431853606))) (node (node (lf 96217938911371) (lf 8120639543) (lf 1908965) (lf 15369224222)) (node (lf 32437673631771) (lf 70372771168304) (lf 132506990739632) (lf 12483076154)) (node (lf 100617059360903) (lf 61028331806735) (lf 139104664395965) (lf 138554572243056)) (node (lf 7583703087) (lf 66526426882073) (lf 3211631) (lf 7583703087))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e1e10481ff0c2d 0xe7426f844d0701 0x137426f87388f13 0x1e361a983228f17) (w 0xe423c7c3970721 0x1b423c8c3950696 0x1b4a3c9c77309c2 0x1e4e3c984dd09ca)) (q (w 0xbf23cac05f03c1 0x5dc246479783fa 0x1e6e20486448f33 0xb9c3cec1090261) (w 0x1d5c20486468f3f 0xebc1c847a18efa 0x1d523d2c07d0f47 0x1bf23cdc7770f36))) (q (q (w 0x104419147a78212 0xb9417186be8823 0x1eae17381348f53 0x1eb63b983ab0c4d) (w 0x1ebe34183ab0c25 0x9723d8c4dd0b45 0x12ea3d9c2e304fe 0x1e323dac30d0622)) (q (w 0xc8a3dbc39306da 0x7d21d7c3af0766 0x5dc0ef43b3836e 0x1eee0ff82fc8f73) (w 0x1e723dec4370cc9 0x19923dfc44b01a6 0xc941c947c18586 0x1f161d584648f87)))) (q (q (q (w 0x1f1e17082e30db5 0x1f2622484510e85 0xe523e5c1090265 0x115433e47b78f6e) (w 0xb8436047cd8892 0xfec23247cf85ca 0x55411e80148fa3 0x1f56078813a8fa7)) (q (w 0x13023ebc4a10aa9 0xbe23ecc1f10096 0x1f762d387db858a 0x12ea3efc4cd09f9) (w 0xb9c17d47e1899a 0x1c4c35080148fc7 0x1afc04586e08fcb 0x1fa617082fa8fcf))) (q (q (w 0x1c2a174c2e90ce5 0x16d437e47eb8ace 0x1fbe2d4875c8fdb 0x1cc635e87310029) (w 0x1fc635187170029 0x1a5637b86950029 0x173c18985c30bc9 0x103620684108fe7)) (q (w 0x10463f880810e69 0x1fd639a808b0d95 0x1d4a354c6a90029 0x120c2c147f78892) (w 0x1a4400a47f98902 0x9fc3a746918dbe 0xfec37847fb8dc6 0x1d6a3fec6e50dc6))))) (q (q (q (q (w 0x200637287ff84fe 0x15e2401c08b03e1 0x16f42eb48058aca 0x5b22dec5cb045a) (w 0xc4a2e5c7470d42 0x120c2c245d78bba 0x1af40b646a18902 0x9cc0fa46bd8ee2)) (q (w 0x5642e185ce900f 0x173e17186708b87 0x4ea404c1b703dd 0x203608c880b80fe) (w 0x203e08c81170029 0x1b92408c1b70981 0x22c09d481385c6 0x205e23784bc902b))) (q (q (w 0x10a240cc3350725 0x16bc3ad481b8786 0xc2c1a0481d8b6a 0x1c8426e8724903f) (w 0x1154228867a9043 0x20960c081f49047 0x209e34084e30cf1 0x19aa414c3c30ee9)) (q (w 0x168a415c2c50586 0xb0c331482d8aca 0xb0c383482f8e06 0x6d40fa48318cce) (w 0x194c16686d89067 0xb9c172866e906b 0x1a343628014906f 0x1ccc27187488d1b)))) (q (q (q (w 0x1c3c34e80149073 0x20ee080865e8d3b 0x78a41ec1b503e1 0x5440c2483f85e2) (w 0x13fc1aa84b0830b 0x8bc15a48418a02 0xd4c1ab85029087 0x211e02784c0908b)) (q (w 0x212636483fb0dad 0x212e32f84390eb9 0x21360e381cf0981 0xdd6240837509b5) (w 0xa5a427c33f0725 0x1e5a14bc29902c6 0xa9a14cc5a10b26 0x1408e48518456))) (q (q (w 0x21560cc821890a7 0x154a42bc33d0065 0x8ac28648598812 0x3bc075801490b7) (w 0x15142a0877490bb 0x1d2429f874c90bf 0x95415b485f90be 0x114c39a4861849a)) (q (w 0x219630585b690c7 0x219e0ac80010b8e 0x1a1a434c38b0a05 0x14e43a7486b8a3a) (w 0x217c3a887490a3a 0x21be0b7848c90db 0x21c62a4853b1001 0x1ddc439c5450e9d)))))) (q (q (q (q (q (w 0x14e429d874890eb 0x1a2243ac87510ef 0x14ec3a6486b90d6 0x15043a748798a6e) (w 0x21f643c878110f7 0x21fe37185430e99 0x21fc2a485410ddd 0x16e42db800090ff)) (q (w 0x16e61a5881e8b6f 0x2162440c22304c5 0xbc1c948598506 0x221628e850e9107) (w 0x982443c28304c1 0x16e41c8488984fa 0x68c15445b9872a 0x7dc17d488b83e2))) (q (q (w 0x16842c987da911b 0x223e15e82f88fb7 0x7d2448c1f705f9 0x192a449c15102a6) (w 0x1afa44ac27d04fe 0x1f6c37e489784fe 0x112443147db9002 0x2266141855290c7)) (q (w 0x79244dc3b10645 0x11f4238489d82ee 0x1ffc14c489f82ae 0x4ec03d87f50c46) (w 0xde429d87cd1143 0x1f242a486e510c6 0xd8c1ca48a38892 0x3bc075885d0822)))) (q (q (q (w 0xde4351871707e2 0x104602784c287e3 0x131425e48a5809a 0x228c08887da914f) (w 0x1d7429d87cd07e2 0x218c3e484490a92 0x228e16685788fb7 0x164c3ed884b0cbe)) (q (w 0x14ec3ad851d0b32 0x11242a087590eba 0x12c26147db8f92 0x5dc0f148a98092) (w 0x22b613f82fc9157 0x972457c4cd0979 0x2282458c6cb02ee 0x14ec2a486e507e2))) (q (q (w 0x112443183790f92 0x5bc0d181f49143 0x166412e82ab1167 0xb0c17c45998b42) (w 0x22de2d08593116b 0x22e62c483dd088d 0x215a45dc1b703e1 0x22c242bc1910336)) (q (w 0x16662d0822b0b32 0x5bc0bb83b30d95 0x1354168816c9163 0x22ec25e82b510ae) (w 0x1eec3ab4857836e 0x16842c984bd099a 0x22e42c245938fb6 0x1b2c2c984b7055e))))) (q (q (q (q (w 0x22c412e822310ae 0x166437e880f0222 0x227c3ed85a10272 0x1524372875301fa) (w 0x15043ac85450eaa 0x228402786a310ba 0xd843e6830d0f92 0x152437287ff10c6)) (q (w 0x9722c9c7c90a76 0x13342c145998456 0x164e22485928d47 0x1f6e372853d0eb5) (w 0x1ffe29e853b0dc5 0x1cb242bc05903c1 0x8ac288485d84fe 0x14e429b84709143))) (q (q (w 0x150c2a384709163 0x22f62a488009173 0x21c63e4844910e1 0x22fe0ab831108e1) (w 0x43437e88b70cbd 0xe5419e87f1101e 0x1f344388139009a 0x22fc261815310c6)) (q (w 0x1c5c2c987f70a8a 0x164e22487c90a82 0x1fd403d82990c45 0xde443885930276) (w 0x1f2443187cd07e2 0x30c12f42998892 0x103406d83f287e3 0x8ac12f440d8026)))) (q (q (q (w 0x162412c85828b27 0x7240e681f08f93 0x71c0e581f08f9b 0x1fde0c881f08feb) (w 0x7d40c8802d030d 0xec41c9480f83e2 0x21c625384fc90c7 0xbea233c3ab08cd)) (q (w 0x1ec0a348b7857a 0x23061ee8588917f 0x1d022f6c60b0bd9 0x22c34648c38a3a) (w 0xd3c0d048c5810e 0x7f431441a186a2 0x15423c3c7870da6 0x22c1c848c78942))) (q (q (w 0x232e0b382209193 0x13f4280819d0961 0x87c0b0821c919b 0x87e0dc81f4843b) (w 0x52467c08b0729 0x1772319c63d0c66 0x1776189800110ca 0x18f6112822910cd)) (q (w 0x1cca0adc15b0029 0xaea432c45308a2 0x1fcc0ac48d18472 0x234e1ed85828fe7) (w 0x1b2246ac1030cb9 0x96416f48d788a2 0xb0c3f448d98afe 0x166c2c782f891b7))))))) (q (q (q (q (q (q (w 0x237e29b86d691bb 0x91c28485bd02b1 0x11640628130848f 0x126624c889e8a13) (w 0x16f617582c5054d 0x238622485a70b45 0x11c62a0854508e1 0xd6e1ad835d0bb9)) (q (w 0x168a1aec5af05f1 0x146c2a748e38b66 0x42421548e5893e 0xf141e085dc91cf) (w 0x7dc24f85028bbb 0x23a614382fd0aaa 0x23ae12982590569 0x1552476c0610265))) (q (q (w 0x10aa477c4a10812 0x7d2478c567086a 0x11c1c847f78fee 0xa1c2aa48f3809e) (w 0x23de3c985a291eb 0x23e61b084d30975 0x4c247dc0c707d5 0xe7c1c148fd8202)) (q (w 0x2406030813491ff 0x1b4c481c4cd0db1 0x1182482c5ab0b4a 0x34c0984907886e) (w 0x6ec468490985de 0x24361cd84649217 0x1182487c40908c1 0x127c2444911886a)))) (q (q (q (w 0x24561cf84649227 0xfaa48bc42f08c1 0x10d42ba49198652 0x247621f84609237) (w 0x1b4448fc4e30b45 0x1b6416b86529243 0xc4a491c435086e 0x128424445e58bca)) (q (w 0xfc617783f0924b 0x118a493c0810275 0x159c2d14929872e 0x24b642486ca9257) (w 0x1f5e36988970fad 0x1b4448886d9099a 0x1b2c29b86d70a86 0x24c61ce8464925f))) (q (q (w 0x24be2a088d7125d 0x24ce1638103054d 0x14dc2a0892d125d 0x16f608485bc925f) (w 0xae1c8802b071d 0x1b4244cc3ff1131 0x14fc49747d78fae 0x24bc48288de925f)) (q (w 0xe3c015834091bf 0x24161ce845e8683 0x10a2497c2c50549 0xca41f349358212) (w 0x24e622a85a2926f 0xc4a49dc84908c1 0xd841a045e18bc2 0x178e2f18312927b))))) (q (q (q (q (w 0xbe249cc5671271 0x16ac2a7493f850e 0x16b422f49418942 0x239e2b788e69287) (w 0x25162b781030855 0xd924a3c0570255 0x252625e84bb00a2 0x1b624a5c5ad0d95)) (q (w 0x253621784350b06 0x1f5a4a7c3971286 0x1b2c42486d70a86 0x253a3ebc5410a6e) (w 0x150436b86cb1092 0x1b3c46f8537119a 0x225c2a947d78fae 0x1f5c28d86cb1092))) (q (q (w 0x235c29b86d70a86 0x14dc36b894b0a82 0x225e25284fc8faf 0xbf23ebc53f0fad) (w 0xaa436048d784fa 0x227e188889e9297 0x90224cc30b0931 0x5440c4424182aa)) (q (w 0x14c624185308313 0x8fa29ac4830a69 0xc3c1e5423f82aa 0x6f60a981bc861f) (w 0x61a1b2c30d06c9 0x120c299418782a2 0x12ce23f84b28797 0x12c226dc48109b5)))) (q (q (q (w 0x20446244b188fe 0x22c60ab88b08a67 0x11c245cc1571171 0x52c0d4447182ae) (w 0x148623d85208353 0x6aa1afc30506bd 0x11ec29141ab8296 0x147e23d851e8a47)) (q (w 0x132a116c14d0459 0xc0c19944cb88f2 0xcc618183308667 0x11b2235c14f08d5) (w 0x16b442c446d829e 0x1e7e22a879e90b3 0x23c210fc07f043d 0x16c43e248c58892))) (q (q (w 0x203e449880e8f8b 0x1efa227c44f0f95 0x159c47047bf85de 0x91e23d82469127) (w 0xfaa3eec2e70fb9 0xc141ad48e18896 0x23c62b3842486b7 0x11924a7c5b508c1)) (q (w 0x116c4764951889a 0x254e224891091db 0x10a22eec3070bb9 0x16a441649558892) (w 0x23be2d688ee905b 0x250a47dc3fd11f5 0x16c4233494387f6 0x16fe2df800088cf)))))) (q (q (q (q (q (w 0x22e0c5c10001 0x171c0ac40018b76 0x171e2e481588b77 0xc4a0acc5cd02b1) (w 0x180427443138bbe 0x17362ff84e88b93 0x17ca274c60309d1 0x182c2f345df8c16)) (q (w 0x171630585c48bcf 0x22e8c60b0ba1 0x183418940018c1a 0x17ce30485f48627) (w 0x17822e3c6090b8d 0x17c42df45e18c12 0x178e2f885e28b7f 0x17022eac5db0ba9))) (q (q (w 0x54400a45c18bb6 0x57e0af801482a3 0x520abc1570029 0x54c00a41498292) (w 0x5560aa801482a7 0x520aec15d0029 0x1a9c00a45db8d32 0x17d633680148be3)) (q (w 0x522ffc6ad0029 0x1ac400a46018d6a 0x182632880148c07 0x52305c6b90029) (w 0x1c0b640158c2a 0x36006816c800f 0x5b2008c01102d9 0xc24235416d8d36)))) (q (q (q (w 0x11b6184846c88d7 0x11b2235c47508d5 0x1c74354446d88ea 0x185618888b08c1b) (w 0x11c2328c3111171 0xc440ab44718622 0x52634b814882af 0x17c22edc3010bb5)) (q (w 0x1c740b645f18e36 0x17d633b85f482db 0x18022ffc7210bfd 0x1c9430146018e52) (w 0x182632c86088c07 0x52305c72d0c15 0x116448440158c3a 0x113e175844e8c3b))) (q (q (w 0x239a123c14d048d 0x134423465988aa 0x1a5e2d389528cdb 0x250a34cc5a71271) (w 0xc941c7445788ae 0x1a9e2fb846c8d37 0x1aa6006800702a9 0xada1bbc3770a01)) (q (w 0xb143f446ad8236 0x1ad608482a68d63 0x170a2ecc5bf0bb1 0x3a40ab46b98596) (w 0x2244280471b81da 0x44003868c8e43 0x22342814847801a 0x34c09a48b1894a))))) (q (q (q (q (w 0x17419683849173 0xf1c1ad405d89c6 0x114c2b584290856 0x239e0818428865b) (w 0x12c001881f0725 0x24e62b585a29213 0x14742b584391145 0x3b4074868c9147)) (q (w 0x255e26f85a29287 0x5424acc54511ed 0x146c285495b8052 0x25224afc46912bb) (w 0x178c2fe4961899a 0x1b422fec1c30996 0x24da4b1c91f0a8a 0x14744a049378786))) (q (q (w 0x259e02c839492cb 0x1fca4b4c56d0b45 0x142a263c4c9098e 0x17ac19944c98786) (w 0x134427f45eb8b82 0x25ae12c85888fe7 0x10924b6c2590a69 0x25b42c4496f8ad6)) (q (w 0xdbc25d496d8b06 0x13fc0fb87e892e3 0x211e367884692e7 0x1b0442384a912e5) (w 0x14a415e892305b6 0x10bc26b894d0b12 0x211a4a6c4370ca6 0x248c2c449738396)))) (q (q (q (w 0x24143694975885e 0x10941bd845e920b 0x25de1e1837b87ce 0x25e622084430645) (w 0xefc212497b8b12 0x1b542a0884892fb 0x26060e5858892ff 0x234a4c1c5410da9)) (q (w 0x70c26548d387b2 0xcb20e1c575100a 0x40409881330032 0x50c0a086530cde) (w 0x1b34231839f0c2e 0x1514466432d8d16 0x102419686348997 0x118436b84050802))) (q (q (w 0x261612982b6865b 0x70e2f085fb0385 0x113a2f0c4351205 0x1b0430b866f00c2) (w 0x1b644ba8143027a 0x18d421b8653086a 0xcb42f086d70812 0x185a2f0c9570da6)) (q (w 0x17ee232839f0286 0x18d4232839711d1 0x10dc32986d70bf6 0x17844ab86d3065a) (w 0x13f22f0c97f065b 0x13fa1a5c34f0696 0x260a2fdc50106aa 0xf41c3466f865a)))))))) (q (q (q (q (q (q (q (w 0x741ad85b70856 0x17dc23683eb091a 0x117c1cc85e30bae 0xca41bd83c1078a) (w 0x237c36a437b89c6 0x641c343c1865a 0x1b42195c32b07d6 0xd0c4a4837b08de)) (q (w 0x1b3436287d70632 0x1b541bc868b0d86 0xcb433786c90782 0x92c290437b8bc2) (w 0x1e22125c54f0aaa 0x1b421e0c3e70832 0xf0419486d50a7e 0x253423789608783))) (q (q (w 0x1b541bc86c50da2 0x258c36483c10da6 0x10d436c832d0bc2 0xaf44a545f786f6) (w 0xfc266858912ea 0xe041c3839b0bba 0xf9c20c841d0656 0x1b4c2fb84e30652)) (q (w 0x1b344b186c90782 0x1b64219842f0d16 0x1784196837b086a 0xcb642484648657) (w 0x25ca1bdc5130979 0x16242fd8529095e 0x1b4c26686a30fbe 0x25d422b8397073a)))) (q (q (q (w 0x106c22f43c1899a 0x14fc368832907ce 0x1f5c1e086d3073a 0x15ac36a856f0d82) (w 0xcac36b85670db2 0x16121e0c8490d92 0x1b1426689490a26 0x111c16b890506f2)) (q (w 0x21243eb83190636 0x15ac36a856f0d82 0x10bc19585670db2 0x93c11f43c18782) (w 0xaec20dc2b90833 0xd4c1ab87de8bc3 0xd5e14188ee86a7 0x92e2f186050495))) (q (q (w 0xcac2b589830781 0xf0608a82b88657 0x36c34645f78376 0xcac36540db81ca) (w 0x12ec0d984da81cb 0x135c4b6432b8986 0x19be21f84628c0b 0x6a2345c9291161)) (q (w 0x118a2e3c5c70ba6 0x133c25d45d3873a 0x103c20583229163 0x105420983228817) (w 0xf641b9878c881f 0x135416a858887b3 0x14b416885868827 0xae4057823e882b))))) (q (q (q (q (w 0xb6c2c4478d856a 0x14e407248df89aa 0x23a636a856b1242 0x211a481c1c50431) (w 0x194a482c2d905b6 0x2486217843711be 0x1612345c2c50d15 0x14dc474494989b2)) (q (w 0xd6434d40e581ca 0xf9a34dc3e7084a 0x118436548e98786 0x25361b083229297) (w 0x1a324abc1c90379 0xd7a4b0c07700e6 0x118a2f6c5d70bda 0x1142f649638756))) (q (q (w 0x109421483f907ee 0x1e4c49c40458d36 0x1141b384248bdb 0x1b1c36186cd08c6) (w 0x3ea022c6c901ca 0x9640f802f004a 0x1b241e1856b0089 0x1b2c36a89290a76)) (q (w 0xf9c00f8332808b 0xf0c34d492987d2 0x25ce02483908d37 0x105a4bfc3630986) (w 0x260e266835311a6 0x2d2458c3611161 0x147440240b58176 0x261e18d8446900b)))) (q (q (q (w 0x23324acc56b12b1 0xefc1f983350712 0x12ec1b180db084a 0x15d40e184c506d2) (w 0x13ac36186cd0d9e 0x1b1c36c86d70a3a 0x1514367847101ca 0xcd41c484ca8387)) (q (w 0xda44be83f286d3 0x12ec1ac836301b6 0x10141fa81c3099a 0x256420486350802) (w 0x1b5402286d71296 0x1b1c36784710d96 0x36e36a856b01ca 0x147422f84ed0ae9))) (q (q (w 0x117c1cb869a8387 0x1b2436a80e50d8e 0x1b2c02280db1092 0xe42022c6d50ad6) (w 0xd843d140db86c6 0x122c010833086d3 0xcc61d6889a8043 0xc8a1dfc3191279)) (q (w 0x1096266835311a6 0xaea22fc0d30f3d 0x14dc49d423d847a 0x11636580450a82) (w 0x153a276c4c50975 0x10d436c46cf8a3a 0x1b223d1c0450d96 0xd8c0de489b8a8a)))))) (q (q (q (q (q (w 0x24844ba84bb097a 0x227c2f688d3899a 0x1e8c36586d51136 0x17b607286c7008a) (w 0x227c44dc8d311ed 0x175c2f3892891ef 0xf0c07286c30d9a 0x24841d384649243)) (q (w 0x1b4c24284310866 0x1b2c02286d50bda 0x24f64af86a29243 0x15ac217892111a6) (w 0x17b41e186cb008a 0x1e8c07286c70daa 0x1e8c07286c711ee 0x1b5436580450ad6))) (q (q (w 0x181618f860491a7 0x15ac072889b0d8d 0x227c02286cb0f46 0xf8c46988490a72) (w 0x17b636a86cb0bda 0x1f5c25783b10fbd 0x10bc2668589120a 0x92a44dc4370ca6)) (q (w 0x1b4436b83430942 0x1b4c29f85370fae 0x1b1c36186cd1136 0x17b4283857101ca) (w 0x11421884330f46 0x8424440458d96 0x150429b88488043 0x1162f686cb008a)))) (q (q (q (w 0xfa2072c7c50c2d 0x13d42c144898786 0x1b361e1896e8bdb 0x11636585b50089) (w 0xae23d1c3fd0d91 0xb5c32a47d78376 0x212621a84370de6 0xae244dc437129d)) (q (w 0x43434848d3836a 0x241621f894e91ef 0x118a490c2870de1 0x6dc15d494b886e) (w 0x257e204869692b3 0x1f124b7c1a303e1 0x43c47b49758812 0xff4225846491ef))) (q (q (w 0x26260dd82ba92fb 0x186421b813f0ca9 0x18dc1fe86e29317 0x7c24c6c0d701d6) (w 0x7ec2dd498f911a 0x1f445d499183f2 0x7e40fd81589327 0x1e961b087a4932b)) (q (w 0xaea4cbc5b508c9 0x266e15c8999849e 0x1a424cec4f90725 0x267e3748011001a) (w 0x18624d0c39f0c31 0x21144d1c213122a 0x16742c883f50dca 0x139c35f84df0dda))))) (q (q (q (q (w 0x1f43e28618908b 0xfd437486df0f6e 0x2114370831b0b3a 0xd4c37684e10d7e) (w 0x1ede1a684350de6 0x16742c883f508c1 0x267a3dbc6e50f6e 0x25c43514845800e)) (q (w 0x10942528561113e 0x13f24d2c7df099a 0x1a6c370455d8aba 0x1b94371843512ee) (w 0x1bcc2ae84cf0816 0xfd437486df134a 0x1bbc2ce85970b22 0x165c2c8891a8abb))) (q (q (w 0x133437986e50a3a 0x1b3a34dc6ef098a 0x127c377859107ea 0x1574378869b09fa) (w 0x1bcc26589828d9f 0x1574378869b0d9e 0x1b82265c7b70dd2 0x65c0f7455d89c6)) (q (w 0x8d44cf82110a06 0x134425a84b70a32 0xf6c1ea8537119a 0xd8c04483230d22) (w 0x1b7c1c7839306c2 0x1b8426587b70dd2 0x1bac27286bf09c6 0x162211ac4cb0a7e)))) (q (q (q (w 0x1f1437243d585ae 0xfd41c9807d0c32 0x1b8427086bf0b3a 0x8d611a86ed09be) (w 0xae21edc21303e1 0x164423244b5836e 0x132e1fa83970b3a 0x130a11ac6e5046a)) (q (w 0x13e40f8469b913e 0x246e27d81f28d9f 0x246a4bbc20d03e1 0x61c0fa491b8926) (w 0x93c2c3499f8fee 0x269e24d81f4934b 0x8d419283f511d1 0x23324d4c6e30b3a))) (q (q (w 0x22c41d684cf0c2a 0x1ba437584dd0dda 0xc7c29c84169357 0x8d43db89ab0676) (w 0xfbc4d486ee882f 0x164423043ef846a 0x1bcc1fa84350b3a 0x1bac26e86ed084a)) (q (w 0x1b7c37483ef0a7e 0x12621f7c6e5082e 0x84c0f944178a0e 0xfd44d185028f6f) (w 0x137c376859d0b22 0xfbc37084e70d7e 0x1bac11a84910996 0x1b941f786e109c6))))))) (q (q (q (q (q (q (w 0xfbe0458392846b 0x132e08c81170d21 0x130c25e837106c9 0xbfe0fb82fe9347) (w 0x1bc2422c6e91089 0x26a620483fd0ffe 0xd3c1a0853b0961 0x126c0c344918922)) (q (w 0x26ae0e685888937 0x7ba4d6c197030d 0x2bc15a49af82fa 0x72c28049b18572) (w 0x1f9c03c89a09367 0x115409947e78d7e 0xe4a4dac1011343 0x16124dbc33d00ee))) (q (q (w 0x8fa4dcc2fb057a 0x127c24549bb84a6 0x2ac01381548917 0x5841068840937b) (w 0x27061b683ba937f 0xbe24e1c27d0c85 0x93c16f49c584fa 0x5524e4c1cb138f)) (q (w 0x6fc43349cb8156 0x27360da85e090cf 0x7d24e7c16f04c5 0x233a4e8c15302a2) (w 0x12ea4e9c30b061a 0xbf24abc4c312ae 0x17442dd49d58ff6 0x275e0ff88d68ba3)))) (q (q (q (w 0x1f924ecc1cf09b5 0x3ca4edc0ed01d2 0x77a079c0030016 0xce443149dd82de) (w 0x221e063888690c7 0xbea4efc087109d 0xd3c40f49e183fa 0x279625584fc93c7)) (q (w 0xdc625e83710985 0xae2268c4d10979 0x27661b884bd13b2 0x1c22497c569125d) (w 0x150c36a49e78a7a 0x34003860093d3 0x54c0f749eb8ed2 0x5440b6800d000e))) (q (q (w 0x1a524f6c00d000e 0x27be380800d000e 0x27b2174c2e90ce1 0x26c42fa49ed82da) (w 0x7c40f78029008e 0x16842ca846293e3 0x6b44f882b893e7 0x7bc023895a93e3)) (q (w 0xf0c4aa495b83e2 0x27de00889ee93eb 0x27b24fcc9b112b5 0x27e415c49ed8022) (w 0x173a4fdc1ad13f3 0xf5c18745cf85ce 0x1c00685f4861f 0xf5e33f80110cfe))))) (q (q (q (q (w 0x27f62c283dd0a69 0x9a415a49ff8b12 0x19cc0e281cb1403 0x9ac0f74a0387ae) (w 0x19cc1eb81ad1406 0xa34144883705c2 0x8344ad4a038b9e 0x280e1738a02940b)) (q (w 0xada503c0850fe9 0xe7c2314a09846e 0x283612a82b49417 0x283e0cc819303dd) (w 0xb5426a89fd0825 0x1f461cf87d093fb 0x1e32508c59b13e9 0x230429a4a1385aa))) (q (q (w 0x23060d781f48a6b 0x1be4194839f0709 0x1bec381861b0dfa 0x1d9250ac5a10b3e) (w 0x1fe427f842f08ce 0x1db4312875307f6 0x172c16f847f0902 0xaec0d681e90022)) (q (w 0x15240458a151412 0x189609d80590a8e 0x211c50481c70575 0x4f40a086250f9e) (w 0xb941708a0304d2 0x189614682910512 0x12f2504c4d9137d 0x285e0d78a1589aa)))) (q (q (q (w 0xae250cc0850275 0x1fc250dc1ad0fea 0x542a487e50fa2 0x1e4299869d0c16) (w 0x165409d808500fe 0xa441728a030b42 0x165419647d18c4a 0x1b2c1cf85490b42)) (q (w 0x50430b85330d8e 0xb943128a030522 0xcb6501813b0fa2 0x1f9c2d085951295) (w 0x195417182e51406 0xcb4501813b027a 0xb8c19686e505c6 0x93450640f981f2))) (q (q (w 0x1b6c0db87a8849b 0x1b6a196c2e305c2 0xcb417182e1049a 0x6640c981ec8c4b) (w 0x28144b186ec8fa3 0xcb431287d1108a 0x50430c8813086e 0x45c08880850caa)) (q (w 0x1ea436d86df0996 0xb8450185a10b2a 0xf2a196c0f905c6 0xeac39d43cb8a6a) (w 0x10dc3354535873e 0x5fc0fa4625886a 0x45c3f847d1865a 0x252a3f3c6fd0232)))))) (q (q (q (q (q (w 0x1c1430d86570756 0x16842ca8117021a 0x252c32b496385c2 0x186c34a83ab021e) (w 0xb842d085950e0a 0x9943f382b512c6 0x7d43fa820d0416 0x3e417087d103e2)) (q (w 0x3e409c8a03065a 0x152449d42659406 0x10dc14885a10b2a 0x444329832d0d96) (w 0xb9407c8a030f9e 0x42132c2650fa3 0x284249dc1170e02 0x1d4c3b48963886e))) (q (q (w 0x281600385430cc2 0xad44f682bd05fd 0x172c502860d02aa 0x27bc08c81110a92) (w 0x9940b688471276 0xb9417082770b2a 0xa3414480f901fa 0x2812132ca03065a)) (q (w 0x172c0a989ef0222 0x3f4170816d1276 0x6b43e842ff809a 0xa24146826505fe) (w 0x183650180f9065a 0x1f3c0bf808503e5 0xa3417f81c50c1a 0x280c07c832d0512)))) (q (q (q (w 0xfec483460d84ca 0x1c242d085950fce 0x195c19682910df6 0x1343068695021a) (w 0xb8407c8a0304ca 0x45c0d6868c8523 0x280c17f860d0522 0xcb4146828905ca)) (q (w 0x152407c8265009a 0xe841c240f9865a 0x16842ca891484cb 0x1b2c47786d28513) (w 0xa4636b86350da2 0x13fa17fc8ef0e09 0x14ec14b432d899a 0x1654483429781f2))) (q (q (w 0x152414b460d8b42 0x1f4621a8954852f 0x4ea423c2e5108d 0x1cf2047c9cb011e) (w 0x189423048c39186 0x18bc28e862a920f 0x24ee2ca8552922b 0x27be37182ed0d91)) (q (w 0xe12501c5250b09 0xb4415a4a0580c6 0x64e0c981f2941b 0x1baa508c1b71345) (w 0xb8c4224a1d85c6 0x28860db84c2943f 0x212a511c2e30c31 0x60c0f9484b8c4a))))) (q (q (q (q (w 0x84410683d6944b 0x25e41b98446944f 0x7344f84a2987ba 0x19fc32849f1839e) (w 0x28b60d784d09457 0x8ec1188011113e 0x8ee0cc84fe8463 0xf5a517c5670d11)) (q (w 0x1a8a518c215042e 0x16224b5c4cd12d6 0x13fa514c5851452 0x16d42314a33894a) (w 0x239e2b788e6946b 0x28de29682d10b09 0x253a51cc5b50b45 0x133451b4a3b8532))) (q (q (w 0x15f40cc8562947b 0x15f625684fd0a06 0x19f421783f51475 0x15f41cb8a34947f) (w 0x10bc14c867d147e 0x28d6256832c8afb 0x1f7c27c83d50289 0x15f42568a351462)) (q (w 0x28c62da82f88afb 0x15f651e857d07ad 0xcb40288a270379 0x185426684bd0976) (w 0x15f425681630cfe 0x158c0cc832c946b 0x18c40638592947b 0x19c4174867b0d0a)))) (q (q (q (w 0x14ec29b82770526 0x14b433985630a7a 0x29062668584947f 0x25e432783c311cd) (w 0x1a1433f8677085e 0x19ec33e844b0d46 0x28fc255853b0a6e 0x19cc51a83d70a5a)) (q (w 0xf0c2884a358afa 0x15862b086a2947f 0x15844bc889b0c9d 0x19dc25582990cfa) (w 0x158651a83f50cfe 0x19dc33f83d90fbd 0x235a1ecc561146a 0xba40fb8a438b6a))) (q (q (w 0x19f429e85030ce2 0x160c26b840f0c62 0xba62ac867f0cee 0xfd414c89970cf9) (w 0x28d42be82e9072e 0xc8a174c3d90ac2 0xb4452043d98772 0x15862da87ee8ab3)) (q (w 0x152436b83ff0d91 0x15f635f86350a7a 0x182a1aac3550965 0xca3f7c63307fe) (w 0xce04280ed02fe 0x265e1fd83ff0c85 0x265c32583fd0eb5 0x1d0c2048640932f))))))))) (q (q (q (q (q (q (q (q (w 0x239a4cbc9970e9e 0x15243f248e7886e 0x19241fe8758946b 0x12602481ee948b) (w 0x1f62523c17907ad 0x1240f947d98372 0x292629f86848093 0x65e0ce819703e5)) (q (w 0x8dc09d81eb0575 0x1fc41e4a4b81d2 0x293e19488e0949b 0x5440ab89d31421) (w 0x294609d8119022e 0x294e0a889d30d39 0xadc15c81b51395 0x295e17186e294ab))) (q (q (w 0x1b822eac5d50bdd 0x1b822f7c6ed073a 0x1942e04a5980de 0x14bc1914a5b8bca) (w 0x297e16182fa94bb 0x194230ac47d0c29 0x11f4238465188fa 0x2c6058830e88e3)) (q (w 0x276a187c07d12c1 0xc424d496181e2 0x276e2d486b08937 0x1aa24c6c0e91319) (w 0xec44f246a98022 0x20162d2880493cb 0x2822530c4510911 0x6bc4bb4a0982d2)))) (q (q (q (w 0x24ce2b3893292ef 0x24da22ac4550f95 0x116445c445388a6 0x1246185849088b3) (w 0x27f22e9c5b10ba5 0x112c47d47cb82ce 0x23ee17189d69173 0x228a49bc5a50b45)) (q (w 0x16a42bc48a38b4a 0x11e623c84c693af 0x10b2263c5ad127d 0x1124231493f88a2) (w 0x298e17281e093fb 0x24ba46bc2e311ad 0x16b4232492f85c2 0x290e1718a4294cb))) (q (q (w 0x70a533c2e50f75 0x16bc39041c38b3a 0x1a2e170868a8b3b 0xd92534c44908c1) (w 0x29ae25d84bd00a2 0x1152354c16d0d51 0x114447442eb85d6 0x1166177845888ab)) (q (w 0x226a2e9c44d0ba5 0x5a44df48e98892 0x273600589cc937f 0x19ba536c5b311f5) (w 0x16d4358466f8b4e 0x114622886cc8d63 0x70a366c5b314cd 0x16d434541c38b22))))) (q (q (q (q (w 0xca41cf8a048d17 0x1c044fb4a058896 0x299e16689d693ef 0x214a492c4dd1249) (w 0xe7c31748538006 0xdb41b24a6f8e82 0x11fc24084fe94e3 0x1d04194877894e7)) (q (w 0x58c2a3818494eb 0x6040bc8840830b 0x996194826494ef 0x254253cc0510b71) (w 0xd6449f4951873a 0x256a53ec39114f7 0xa243164a7f809a 0x24662d089188513))) (q (q (w 0x6f2540c5430ef5 0x12f4541c4bb00a2 0x2a1e0438862950b 0x2a2607480ed13a1) (w 0x2a2e31183a10e69 0x17d249fc3c3127d 0x220a546c0890106 0xdc426d4a8f8112)) (q (w 0x12843c044db897a 0x444e84a918eea 0x5fc07682749527 0x34008860a952b) (w 0x16e254bc76d000e 0x2a6e0018a9986c6 0x2a763ac8a610e85 0x1d42470c32511c1)))) (q (q (q (w 0x201a54fc74d0a3a 0x2a86544880780a2 0x7ba551c4f90975 0x11c0464aa5835e) (w 0x14041c584ba954f 0x2aae05482b69553 0x1622556c4391009 0xf2c4a44aaf89b2)) (q (w 0x15243644ab189b2 0x24661ff89189567 0x1dc255ac53d0dad 0x1dc63b687690a3a) (w 0x182c398851d13d5 0x1dc4003800d0022 0x2ade002811a8ee3 0x1c006801102ad))) (q (q (w 0x8bc3544ab988fa 0x2af600881509577 0x2afe3bf851d0ef5 0x27ca560c4390ccd) (w 0x13c08d49f38756 0x27e2561c9b10572 0xc5c1954ac5836e 0x174a195c311061a)) (q (w 0x209444f4ac7887e 0xb3c11782b29593 0x2b3603a81f49597 0x1182567c2390569) (w 0x5fc2fa4ad1932e 0x27c451584bc95a7 0x27c61708673036e 0x1a6a515c0470be9)))))) (q (q (q (q (q (w 0x1641c183590a8e 0x167c1d081b70766 0x173c0bc85430b42 0x84434182e10ce6) (w 0x26c454643a1906e 0xb8433981b70766 0x173c0bc83a10cf2 0x156434143a1906e)) (q (w 0x154c2aa886b0942 0x9dc17086730b2a 0x1a0434282570d0e 0x1a1c1ff85430a8e) (w 0x19ec07c86310a7a 0x19cc0d683d70a92 0x15662e7883705c2 0x20dc17088090ce5))) (q (q (w 0x9ae2ac826b0332 0x93414d8a0f106d 0x19cc2e7853d04d6 0xf5a135c0f905c2) (w 0x3c2fa429b85aa 0xf0c21643d78012 0x289c0f7455986b2 0x2b2e08a8aca8d37)) (q (w 0xa6a56ac53d0b9d 0x1a14556868905a2 0x9d4327854302f2 0xaec15e80a90226) (w 0x2b54343826b1362 0xb8433985cf046e 0x2b5e11b82b48537 0x20da14dc29b106d)))) (q (q (q (w 0xb84339811515a6 0x2ab43444ad38b9e 0x1a1415e8ad50d0e 0x2b4c32785cf0a86) (w 0xa6c17086730576 0xb4416a8a4695a7 0xb843398ad3106e 0x9c5154a478b9e)) (q (w 0x28ac0fa88369457 0x173c1358a4704ea 0xb8433982bb0536 0x28ae45483b284d7) (w 0x83c33c82650c25 0x1a0433d8059151a 0x151c2a481f503de 0x2aec0bc869b0d06))) (q (q (w 0x16842cf867f05aa 0x9ac2e7822f0536 0x2762132c2e10ce6 0x1a6c13282ad0ca2) (w 0x19cc2e7826b045e 0x27c455d426585c2 0x9ac33f826502f2 0x20dc17086730b9e)) (q (w 0xb8433982b504cb 0x136c0e684bc84d7 0x83c1d08612855b 0x19fc4f88abb12b6) (w 0xae414d83d70b9e 0x20dc13282e10ce6 0x6dc41b426584d6 0x99613282e10ce6))))) (q (q (q (q (w 0x1182135c4dd0d01 0x1594524429b87f6 0x9345078ab88743 0x167e16882b687af) (w 0x26c22d0c51d14cd 0x1c0a94613835a 0x1c34e467f8022 0x1a6e39b8011001a)) (q (w 0x11239bc2e10551 0x17c41f49f18f9e 0x299e2298702948f 0x1be2428c56d10a1) (w 0xff45304ad388a6 0x30c3204ad5818e 0x16b42314ad981a6 0x19242d6890e95b7))) (q (q (w 0x1fc2487c2990eb2 0x1fc256ec609086e 0x2b7e0068011000e 0x195a2ccc2e10b31) (w 0x3143714ae18202 0x2b7a56ccad90c6e 0x1c2ff4adf8ea6 0x2b8e3b0800d0022)) (q (w 0x1dda4f5c01113d5 0x140a572c6f102ee 0x116c1c34ae7876a 0x2ba6069826088b7) (w 0x1eca575c2e1054d 0x6cc50a4aed8446 0x116e194845a942b 0x1eaa577c177110d)))) (q (q (q (w 0xb9c1324af180be 0xbc6178826495e7 0x1f7a57ac2e10b45 0x168a298c5310662) (w 0x66410d4af78532 0x2bee2b7842a95f3 0x276a57ec17b03e5 0x1641754aff83ee)) (q (w 0x2c0e54f85509603 0x6aa35cc2c90d71 0x6ae0ef81e3007e 0x1f92486c4051219) (w 0x2a7c42d4b058226 0x216e3a885690e9a 0x7c2583c077109d 0x1c441e4b098372))) (q (q (w 0x2c2e04181f0907b 0x7ca4eec1a313b9 0xbe2586c08902fe 0xb142d48b0f85c2) (w 0x84410685ca9623 0x16a42b48af49627 0x2c561708af695eb 0x14dc3fd87dd0e85)) (q (w 0xb8435a47dd8cf6 0x1d3411582c50ad2 0x1f763ee867b0dc6 0x147a58bc5a905f1) (w 0x1f7437d451f8c0e 0x2c6629b87fa8fbb 0x3f440a4b1b9622 0xa9c58fc0bf163b))))))) (q (q (q (q (q (q (w 0x15a411582e10b26 0x4f446a4b21858a 0x2c8413e8641054e 0xb142b482e11072) (w 0xa9e371874d0456 0x15dc0d18469114d 0x21d443682a510b6 0x16a42b4857105c2)) (q (w 0x12143a6822b058a 0xa9e3718b1b054e 0x15de58c8b110df5 0x216e0d181f703e1) (w 0x21b6045892f13b6 0xb8443688650b45 0x8ac37d85a90ad2 0x219637186fb0e9a))) (q (q (w 0x2c42436c39f0c41 0x15dc43248a784fe 0xa9e3ee86fb054e 0x25ba2bbcad90f3d) (w 0xb8409982a900b2 0x2196170888a8fbb 0x154a445c53f0e91 0x2354575492f932e)) (q (w 0x25be06785b691ab 0xbe2575c9c50c81 0x2c861708b1b9632 0xbf2591c4a90659) (w 0xb840fb8b259632 0x2c82593c5b50df6 0x2ca62da86fb057a 0xa9c3a884cd0b11)))) (q (q (q (w 0x2cb626685fa9657 0x1d1c5958b2f92f2 0x2ca415387510e26 0x2c92593c743164e) (w 0x16d4593874b0412 0xb840a187430c42 0x126c1c94b258df6 0x1d3c2d788ac964f)) (q (w 0x1bec0fb82e10a6e 0x15bc3ee4b298dc6 0x197414c80ff0586 0xa44d647dd8cf6) (w 0x2cc626685009657 0x2ca437d8b250fb9 0x19741618b208fbb 0x2b643cf86fa9643))) (q (q (w 0xbf23eec7dd0cf6 0x16d452f4b258b66 0xf461e8852294bf 0x1d32594c5b50e85) (w 0x1b8c37d822b0fba 0xb842b786b48fbb 0xfc15546b58cf6 0x4cc06480cf0b6e)) (q (w 0x4242b782e10262 0x1c4413d85bb019f 0x4ce371869f0e8a 0x16ec10281430c41) (w 0x1a7c3a28711019e 0x1d0c2da813305fa 0xb0416182bf0cba 0x19ec37182e10d6a))))) (q (q (q (q (w 0x1bec3ee85771046 0x4ce09e80cf8cf6 0x1b8c37d82e115d6 0xb8444842059652) (w 0x190413e8b290aef 0x1494497874e8d6b 0xa9c3a885870a36 0x1d2c28d86a28fbb)) (q (w 0x1662411c4df0aa6 0x224604581f302de 0x1d3c4cb88230e66 0x20e2411c64104fa) (w 0x1d3441188910a72 0x1ad4320827d0fba 0x2ca40998205057a 0x1b8c1538751019e))) (q (q (w 0x15b458a46b58df6 0x1f743a686b51047 0x1b8c099864104fa 0x1bec10282bd1652) (w 0x16d40fb88da8267 0x1ad61708850840b 0x1f7637d81331641 0x1d342b6822b11a9)) (q (w 0x197416186e30fba 0x4ce59486fb0266 0xe5c14c84630e85 0x214621785010fbb) (w 0x21d4448c56d0f61 0x23562a682e110f2 0x15dc3a38713165d 0x1b8c09e864104fa)))) (q (q (q (w 0xa9c3a880cf0266 0xa6456845778df6 0x1374411492f8e86 0x24bc2a6887910ea) (w 0x1bec09e85770e96 0x33e099842f019e 0x1bec06788db0cb9 0xb0c587457783ee)) (q (w 0x1bec067865d11b7 0x133442840cf8ff6 0xa9c3a888d50e96 0x33c2bb86fb0266) (w 0xcb2067cb290532 0x16ac4634133833e 0x15b429b874c833f 0x15de29c8748854f))) (q (q (w 0xb842d5c4e50b45 0x1d2421a868a90a3 0x1a2e27084e50e96 0xb843a882c5162d) (w 0x11b424648c78df6 0x177c2e280d5003e 0x166411282291322 0xb840bb825d04c2)) (q (w 0x3563fd88c6803f 0x35457a868b0d91 0x33c37d82990e86 0x16643a640d58ea2) (w 0x8a6272888a844b 0xa922e2c1d70b31 0x3244b7468b85c2 0x16d414c88508193)))))) (q (q (q (q (q (w 0x1b2437d856f0e86 0x14fc1124851819e 0x18f2112c6e30df6 0x74c15282a90216) (w 0x1d1438882f703f2 0x16d437d82e10d3e 0x1b8c0b881750e86 0xbda0b8c0cf0d92)) (q (w 0x5c4112417583a6 0x1fec428856f0e92 0x14ac19841718df6 0x14341e8851083a7) (w 0x170c2ef860708d6 0x89613d82790b76 0x694112817504b9 0x14dc3a6822b054a))) (q (q (w 0x1bec170869f0e8a 0x15c406786c90dc6 0x15343a185b501aa 0x1bec4288171054e) (w 0x253c1e9852082e3 0x181c00f840910b2 0x7ec31e85c300ca 0xa7c0f281df0032)) (q (w 0x5dc3d982610b32 0xafc16082e109ca 0x1d3c3fd888b003f 0x15c414c874302e2) (w 0x1b8c06786c901aa 0x1c443a2869f0df6 0x25e4253853082eb 0x13342c485850882)))) (q (q (q (w 0x1384273874b0e66 0x5d42d187130e8e 0x1d14388801f0e92 0x1b2437182e10d3e) (w 0xa6406a8571019e 0x197415e87430b6a 0x1d3c37d81710586 0x7e37d856f0ff6)) (q (w 0x5d62078a430c81 0x143c29183d312a9 0xa8400c85bf0146 0x77c0f18607034e) (w 0x9ec17a81590b86 0x1d34115859904c6 0x1c4427281770a6e 0x15c4170869f0e8a))) (q (q (w 0x153415f82c10e86 0x5c400f856f0aee 0x33c36486e30df6 0x149c2c3401981aa) (w 0x28e56c867a803f 0x2012067c5430031 0xb143a680d5886a 0x1d4406786fb0e86)) (q (w 0xb1406a41598e9e 0x5c6162880481ab 0x6960e281cd0981 0x27020d3c3b707b1) (w 0x14f40ac41df8116 0x10bc32c41598032 0x1bec10885cb12d6 0x29dc1c581f283cb))))) (q (q (q (q (w 0x12ec1ac81e51662 0x19445048839099a 0x19ec00c87470a8e 0x89612a858483cb) (w 0x7ba099c2110265 0xa7e10681af14ee 0x172c112c2570449 0xa7e3a384cd053e)) (q (w 0xb840f2896910fd 0x16d414c825b0df6 0x7963a580190e86 0xa8628085fb1451) (w 0x4ce00c8133053d 0x4ec11881270239 0x79c0f4896b04ea 0x151c3a382111626))) (q (q (w 0x8c600c81b912c2 0x17ec0cb807903bd 0x8c4598832d1082 0x1d1c26688af0976) (w 0x4cc00c86510a8e 0x14f43a5815903ca 0x15bc2d141338032 0x16d414c86fb05c2)) (q (w 0x22443a441df8e86 0x1bec170854710fe 0x16d414c801904b6 0x3643f241e58e86) (w 0x1b240f281328463 0xb8429489b88267 0x22ba0f2c5b50df6 0x7dc0f2889f1506)))) (q (q (q (w 0x1d1c0b181671082 0x56426681d10e86 0x71c55841e58266 0x22bc25d8051037a) (w 0x7440f280cf113e 0x33e0ac84cd0266 0x620acc3b910e1 0x77a067c0cf0a8e)) (q (w 0x4cc067874b09c2 0x25ea067c0190a7a 0xb843d8413382b2 0x77e451865c82b3) (w 0xbe20f2c04b0349 0x9fc32a429f84fe 0x8b62ec822c854b 0x1162153c4350f09))) (q (q (w 0x8c07d42a980c2 0xbd60fe88ac8047 0x29821e0c1b50781 0x12a457343d1817e) (w 0xaec0e382de87b3 0xc1c1f644a7856e 0x29411644a98606 0x22451240a5829a)) (q (w 0x1a0c29f826a845b 0x143e04187f684d7 0x148621a85670af1 0x3ea291c3290f31) (w 0x18743794531806a 0x17660db8acc8aef 0x17ee0e781cb1465 0x1e0a117c22f05bd)))))))) (q (q (q (q (q (q (q (w 0x2240fa46078ad6 0x187c1ce86288c7b 0x159c30345358a6a 0x139c27287388c0f) (w 0xeac1fd877c8c3f 0x27ca320c46308c2 0x85c2814851887e 0x19c242cc3b5095a)) (q (w 0x248431b488b94b2 0x31c3184891912a 0x18d2463c3e315b2 0x3433f48d585ca) (w 0xf94214467f82da 0x44006811a9243 0x12ec186894c925f 0x15ac2fb8600929b))) (q (q (w 0xc8c26b8588929f 0xb4456f496992f2 0x1394455496f85aa 0xd9c0358a5a9157) (w 0x10ac4da83c7079e 0x118c23083490852 0xf1e2b58101086e 0x4c21e7c27f0f75)) (q (w 0xfa23ddc4611242 0x10762308131083a 0x1192490c76913d5 0x138439d497b8a6a) (w 0x9fc30c49b989ce 0xbe40fe89c18c5a 0xb9436549eb85f6 0x1a36172868c93e7)))) (q (q (q (w 0x1b1c36a84530da1 0x28ce21a89fc944b 0x18ba52cc4350efd 0xdcc1dd4a5b886a) (w 0x2a0e21a86888777 0xaea566c0470235 0x1d32575c6a90cfe 0xa7c3434af58aca)) (q (w 0x1ad43ac4b0f8ce2 0x29265248680962f 0x2aba590c9db0d11 0x11dc2a74aaf85b6) (w 0x68c531447788f6 0x15e41b585fc8a9f 0x1644da436b8aea 0x16d417382fc8bfb))) (q (q (w 0x118c1b3842a94c7 0xf1c32e43678866 0x1d3438887450d3e 0x2c1608a8b048d3f) (w 0x168a597c3fb0d2d 0xc55b4b338c0e 0x3455d859e956f 0xc002811e8b3f)) (q (w 0x2cde34b86f2966b 0x298a59cc1090db5 0x16bc1e74a6384fe 0x85e10b83d8879f) (w 0xf6608a81130fe1 0x155259dc9390f01 0x2cf62da827f07f6 0x19a259fc2cf0b95))))) (q (q (q (q (w 0x9fc39f42a5854a 0x9fc54b4b418dc2 0x443044b43908a 0x180a5a2c00d000e) (w 0x2d1e00680070022 0x168a5a4c22b147d 0xd9c2f24b4b8f9e 0x194035812f0b82)) (q (w 0x2d3e0e2867e969b 0x15bc3f54b51833a 0x2d4e2b786728fd7 0x2d562b685690f05) (w 0x2d5438585650e0d 0x2d5e2b386f296ab 0x1c1a5acc61d0cf9 0x19225adc56b0ade))) (q (q (w 0x15bc36d4b5d8ad6 0xff4062841c96bf 0x10763b28b46818b 0x1cfa5a3c3290ee5) (w 0x1c225b0c63f0812 0x10243074b638812 0x118c5b0839f0c5a 0x10243c24b6188c2)) (q (w 0x2d8c31c4b658c9a 0x2d9e21f866896c7 0x1194230843514dd 0x296c3e28a5896d3) (w 0x2d8421a8b6494b3 0x19341fe875096c3 0x2d9e5b3878496cb 0x20125b0cb6116d1)))) (q (q (q (w 0xff43224b6b9096 0x2dbe08882b896db 0x2a6a542c4cd1509 0x254c3bc4b719152) (w 0x2dce084870a92a7 0x2dd639e839f0c55 0x2af25bbc5d30ef5 0x2af6006816d000e)) (q (w 0x1c125bcc56f0df1 0xbfc3814b7b8ade 0x42438342ff8e12 0x2dfe129824096fb) (w 0x1af25c0cb550b45 0x19845a24b838aca 0x2d163c98b328cc3 0x1d2a5c2cac30985))) (q (q (w 0x1bea5c3c64707fa 0x20125c4c63907fa 0xbfc31c4b8b887e 0x2a360458a8c85ff) (w 0xaaa463c25b118d 0xb8449942ab85c2 0x239e22488e69267 0x2aaa18bc317077d)) (q (w 0x139c50243bf8156 0x271617189c4940b 0x1e5a226c44d1219 0x138c291479785ca) (w 0x210653988408a47 0x292a486c1671561 0x253c5ad4a4b822e 0xbd617282f4929f)))))) (q (q (q (q (q (w 0xf3a455c2ed1155 0x15ac5a443cf85da 0x154e2d685529557 0x22b2558c5a50aa1) (w 0x112447e48ad85c6 0x112e225864091fb 0x2c3a244c4490911 0x11dc125464184ca)) (q (w 0xf1e22483c68497 0x164a224c2ef15d1 0x16b4226459385c2 0x14862d38520889b) (w 0x70a17ac5af05e9 0xb8452f41c38b2e 0x16be2d788ac94bf 0x1c42456c2e71461))) (q (q (w 0x28c6181872708aa 0x19fa568c0df15a1 0x27d430041c98392 0x46407e8add0fca) (w 0xc641b988cc93eb 0x16242c283dd088e 0x114c39a4add82d6 0x2b7656e89fe95d3)) (q (w 0x186a587c56b0c55 0x151c3c94b498ade 0x2e3e1638aac971b 0x9d25c8c4390cad) (w 0x1d720c2c24f030a 0x2dae3ad875916d6 0x1c425c9c5470ee9 0x73c26d44a98952)))) (q (q (q (w 0x2e5e0818662972b 0x1ab25ccc23702a9 0x2afa356c27501b2 0x296449d891508ce) (w 0x186c3e286fc88cf 0x254a52cc2e10e0a 0xfec37e4b9b89ba 0xb8452c86fb8df6)) (q (w 0x1dcc271873a973b 0xcac4fc478b8f16 0x138c39a432b836e 0x138c3a04b9f8eaa) (w 0x2a6e0418a9a9743 0x5663bb81590e11 0xfec3a84ba38efa 0x7a41c84ba58eba))) (q (q (w 0x25d430d4ba78982 0x70a4bac6390dfa 0x8043ca41c3886a 0x1a6627186988403) (w 0x1c0a3cacba10ef1 0x1d525d0c70509ba 0x1a2a5d4c75709ba 0xfec56f4bab8346)) (q (w 0x1d5a5d6c5cb152e 0x2ebe3be874b07f6 0x1c225d8c56d0e11 0xc9449246fb8df6) (w 0x1df426e87769767 0x1c244ba8704976b 0x1c0c4b2870692eb 0x1225dbc70b0e0a))))) (q (q (q (q (w 0x1c4584404982f2 0x2ee60a984da9613 0x18ca5ddc2870d99 0xa1c1484bbd850e) (w 0xa465a288d505ca 0x88413682d30565 0x6d452687f703ea 0x4ec0a3811900fe)) (q (w 0x119c5de807f0232 0x52233c291132e 0x4fc4834a4d8f8a 0x119e5798467132e) (w 0x8dc0748a4b04e9 0x24543e28abe9497 0x9dc09d80790aa6 0x119c52580e9022e))) (q (q (w 0xa444cb82e704ca 0x227c0db89d888cf 0x6dc156895a922b 0x227c48a8b331042) (w 0x24560e789b09043 0x20840db84bd09b6 0xa46148889f08ce 0x99448e813f0cad)) (q (w 0xb84173870b12ea 0x1482233c291132e 0x1dfc55f8821858a 0x2edc2d18b9b123b) (w 0xa445aa899708ce 0xdd2148c5490a86 0x7c42608391039a 0xdd60dc83630106)))) (q (q (q (w 0x119e30184dd0bfd 0x194c36c88510da5 0x50409e82e50c2e 0x25943984617906e) (w 0x292c40686010bfe 0x185c57980f901be 0x292c406860290a3 0x3e4173826501be)) (q (w 0xa4430b885112cb 0x1524172892c8c2f 0x292c4068a3490a3 0x2144173826501be) (w 0xa4407c861707f6 0x27624bacb450c2f 0x185c2d149d9914a 0x276255fcb9b0c0e))) (q (q (w 0x245430149d9836a 0x27640db84bd09b6 0x245644f8975157e 0x152443f85651749) (w 0x13742a4874892eb 0x25d612d897493b3 0xfec4ba89d90b45 0x27662a48bae92eb)) (q (w 0x150c30b891512ea 0x5042a48b9c8c2f 0x1dd248ac2e704ca 0x168c26e87790386) (w 0xa4430b891516aa 0xa4630b8bb7123a 0x24561fd8549019d 0xa462a186170522))))))) (q (q (q (q (q (q (w 0x1b4425088f511a9 0x50441b461785ca 0x2144172861701ca 0xae416a859e81cb) (w 0xaec13681f48c2f 0x6d4406811900fe 0x24764e989d091eb 0x18cc5de88ef0bfd)) (q (w 0xb5c03c81468c67 0x25d608b82b70276 0x23d4319823701d2 0x20340a08a4c8c67) (w 0x18cc07c80df1496 0x1f92319c2e704ca 0x3e406f8a4b101a 0x18cc2a483fb132e))) (q (q (w 0xa4407282e704ca 0x18e414382fe81cb 0x50452c42ff85c2 0x394173826505fe) (w 0xb842a486fa85ff 0x7b2072c0e505fe 0xb5c1368147041e 0x1fc52a82bb0c2e)) (q (w 0x180c00781b50232 0x25d217fc76501d2 0xbfc4068603046e 0xb9c369826512ca) (w 0xb84072870505ca 0x1ec09d40e58522 0xa36146853085ff 0x6c630b81b10b3d)))) (q (q (q (w 0x1b341438b5d0b45 0x39402287930a86 0x198c1e387748a63 0x1aac38f875f0d02) (w 0x167e040897a878f 0x29322a7c54f0575 0x1642cf854f046e 0x1e4c06f813b0282)) (q (w 0x1a122a7c04503fe 0x22dc3eb459f9272 0x24e43ba461783fe 0x39430b80448c67) (w 0x8e453087288c2f 0xb5c15c82b702a6 0x17d4304c8fd0c12 0x2fc07380d90fca))) (q (q (w 0xe9c5a681e08da7 0x118453280cb07a6 0x18042b586091282 0x28d42f881490bb6) (w 0xae415b81a3046e 0x1140ff859f116e 0xf4e2a186330a86 0xae415b823702a5)) (q (w 0xf4a2edc8b70b3f 0xa443c9854f0c2e 0x10421e9c53101ca 0x150c0268411913e) (w 0x27d22f8c3d30a9f 0x4442a486010ad6 0x27743564609822e 0x7fc08d823715ae))))) (q (q (q (q (w 0x18cc089894e8c67 0x11436685a304ee 0x150c30488b70a86 0xf4c2f8804503fe) (w 0xf4e29880e50f26 0x8c2298c56b0e79 0x4c2ed40e781ce 0x1140ff8617146a)) (q (w 0x8c61e983fb01ca 0x15242edc69f0cf5 0x11408c81150a86 0x44c08b85da8be3) (w 0x17c42a18a350a92 0x1141e983fb0462 0x24e43bd423181ca 0x8c43c980e50a86))) (q (q (w 0xf4e3ce86808463 0x168c2edc54316b5 0x1cc06d45f18f26 0xe5c1d58b4900e7) (w 0x18262b7869481b7 0x8c607282310be1 0x1e2a2f8c10d0f79 0x12040d846179532)) (q (w 0x6d451584bd02f2 0x6d415d8239113e 0x134c04a83bc8473 0x7c41c8879100a6) (w 0x6e41b184c10106 0x36c5bc40538f16 0x168c48a8465073a 0x394148823900a6)))) (q (q (q (w 0x3942d140958462 0x11c2a4861681b7 0x2562a780948983 0x185e0db82370575) (w 0x137405f80e907a5 0x18ce2a1882887a7 0x113a34fca7b0b71 0x424319869f00b2)) (q (w 0x205434084dd0f16 0x13743c580cf07a6 0xbf21e9c6171742 0xf4a278c46509e2) (w 0x39406d84670a92 0x180206dc0950462 0x176a1e9c56b0a86 0x8c406d83d30c2e))) (q (q (w 0x119c2d140db812a 0x152414d87488d5b 0x44c3d88663086e 0x36c07280950d5a) (w 0x1f4319869e8537 0x299449887ad0e72 0x1d2406d891501fa 0x394118829b0f62)) (q (w 0x13c627885a28537 0x9d214dc5490535 0x12040088179141e 0x26c425e82d105aa) (w 0x2bc2a1889f036e 0xf4c2ed86338152 0xa4404a80db0536 0x14c2d140958462)))))) (q (q (q (q (q (w 0x36e16b859e80a7 0x1cea14dc4c10b45 0xc94194839707de 0x1d2c5d783eb14ca) (w 0x1fc09d87d5017e 0x276453243d38ee6 0x4ec40a80790a6a 0x8c41e9860301d2)) (q (w 0x69411043d3812a 0x191c0a0895b0fee 0x1c1433282c3098e 0x11c0268119021e) (w 0x1306007800b009e 0x45c2f8891508c1 0x2dea260c4c10c06 0x153e2a786030c66))) (q (q (w 0x8c407284c107a5 0x2ebc36943d3812a 0x5e42a4864704ea 0x22b420e8277050e) (w 0x8dc15e82d105aa 0x8c407282910b3e 0x25430180130d06 0x176e1e18a808983)) (q (w 0x176c2f8cb010d3d 0x1524084878b0e96 0x25438283d30d06 0x14c26085db8b46) (w 0xa44072823107a6 0x8e611c8b7a80a7 0x8e45bd86170c05 0x254118829100a6)))) (q (q (q (w 0x14c072829a80a7 0x44c3de84608473 0x8e430189d90bb6 0x153c04a80e500a6) (w 0x254118829100a6 0x1df417287b080a7 0x25602987770dae 0x1224072c5430f01)) (q (w 0x1d3c05f80df132e 0x1a1c2a4880d0463 0x1ddc26e8a3905ce 0x8e604a80530efa) (w 0x265c39f80790511 0x3a407c88150276 0xb9c34385491496 0x137411c860b0b46))) (q (q (w 0x254029877d0eee 0x1f5204ac0531746 0x3a440a428980fe 0x3962b580e48523) (w 0x1e0204ac09500a6 0x15bc2b587091216 0xf4e2b787088537 0x14c3be823902b1)) (q (w 0x15243dd874e82b3 0x1a1c33482e7086e 0x182c07e81170226 0x2e8c04a805302b2) (w 0x464305409580a6 0x39404a4159822e 0x2b4409d405380a6 0x50443640958102))))) (q (q (q (q (w 0x11841fd89970e66 0x1f0a04ac09515b6 0xe5c32d84550102 0x199c1fd8a6508a6) (w 0x25421b86630cba 0x22bc5b040958a86 0x4fc44f81bb16e2 0x14c2a18095027a)) (q (w 0x114c5b88678812b 0x1a0433d868507f6 0x15242a1889f012a 0xae4268822e812b) (w 0x227c0dd88af0576 0x53c28840e58a86 0x17942e0814d829a 0x115406880cb064e))) (q (q (w 0x168a117c3c314c2 0x11430f812d106e 0x7c211cc12d106e 0x120400682390422) (w 0x22a45b884d11596 0x14c07281bb097a 0x2562a1889f012a 0xf6a072c05112e5)) (q (w 0x152404a423980e2 0x6164308184812b 0x167c172892308c1 0xc9e346801310a2) (w 0x198a1edc0950b46 0x254c53480db086e 0x17fc3a4801307f6 0x1142a483db09ca)))) (q (q (q (w 0x552193c095064e 0x6dc15d84c3061a 0x227c19383db8c2e 0xfa204ac543012a) (w 0x1bec09d83c3017e 0x994144807f019e 0xb843e7870705ce 0x114c1178678864f)) (q (w 0xcbc1a285dc845f 0x29841f583e90d66 0x227c454813a865f 0x298419787748983) (w 0x153e46f8a84865f 0xf1a2edc7830cce 0x11541178a750a9e 0xe4260897f0bb6))) (q (q (w 0xcbc05f83fb113e 0x10cc1cb8a3108ee 0x29942178431086e 0x27c401c869708c2) (w 0xc9c2a480cf07f6 0x2da201cc053012a 0x8be06783fb1536 0x20c1c886cf097d)) (q (w 0x8ba193c1b906c6 0x6e445782390a92 0x254029889f0072 0x23943ef40398a86) (w 0x299421783970d46 0x844024422f88c2 0x22bc0e3890c8093 0x3543bc4239950a)))))))))) (q (q (q (q (q (w 0x13943818775065f 0x227c11c89f11696 0xf1e2a18053012a 0x147429082f31275) (w 0xbce17087070e16 0x2b4a23bc1090be1 0x1c1c17382650522 0xfec17087030d2a)) (q (w 0x180406a8730897f 0x244438540d58d2a 0x230c41044c187f6 0x11dc54145218e82) (w 0xa44230c3c308c2 0xfec06a84e30a42 0xf1c25f85a30982 0xcbc04a80cf0072))) (q (q (w 0xe604a80cf0982 0xfec01c89110f05 0x7ca01cc095019e 0xd9410881791552) (w 0x25ac3fc86050022 0xe2197c4cd0976 0x25406783fb045e 0x1a5c385403980a6)) (q (w 0x147416289d6812b 0x152401c422f886a 0x226c33340398a86 0x21fc0dd83fb01b6) (w 0x2d6c3038729115e 0x150c2b5825b113e 0x2a1201cc03900a6 0x167a06dc8af038e)))) (q (q (q (w 0x138c37c43c791a6 0x94c4d244778e06 0xd341a880fa897f 0xd461618736869b) (w 0x6c22a7caf50ea1 0x44c48340498092 0x176e21f89d68363 0x1cc43f283c30fa1)) (q (w 0x3f40d886070c02 0x1d320d8c89f114a 0x2e941fd8b0503be 0x6c601c85490362) (w 0x77e44f88a50071 0x1482179c2f31701 0x1de43c184e308c2 0x1304483810d0d2e))) (q (q (w 0x35417980cf16aa 0x152401c81b103be 0x54a06ac1b1122a 0x22bc45284bb061a) (w 0xabc56e41b1899a 0x44c44f84cd115e 0xe4029889f0362 0xfec48b41b181aa)) (q (w 0x15240a980cf065e 0x229425d89bf061a 0xe426688af0472 0x6c402980d5113e) (w 0x13c02385b88073 0x6c61a6881e81ab 0xd9201cc5430071 0xed403941df8716))))) (q (q (q (w 0x182c14d85a285e7 0x1ddc36b84e505ca 0x8c4405429b8072 0xe4305829b0512) (w 0x13941728b3a8463 0x150c01c87770dae 0xe141a3835a865f 0x119421888ff00ba)) (q (w 0x2743b586b708c6 0xe7c01c877709c6 0xa4403c873f0c5a 0x3a409d8059065e) (w 0x1cfa02ec0390462 0x1243c283270d32 0x15642dc40498eda 0xc9c30540798e9e))) (q (q (w 0x84c5844231913e 0x8c439f88ed0c5a 0x1ddc02487090212 0x182c02e868715e6) (w 0xe444f80530536 0x2bcc49c40498a86 0x1ddc36b84e500ba 0x8c62a180390f02)) (q (w 0x15ac227805900f1 0x1a1c1ed87090212 0x8c4024800b00ba 0x152401c8781113e) (w 0x93 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,117660227911766),(15,1139544311153205436),(16,807170154911494033511581073480),(17,65288783413194361027068039),(18,569517707961641409315949715604),(21,114363102478471),(25,7305734908138730094727),(28,614087779472288341232139903070),(34,95663820357678),(36,41210976781971462498902556613070823518),(41,614090803521052000414520320094),(46,5030607089437908545678114781143134),(57,114363102011531),(71,4178656753193337445729113929236614),(74,1135009367189028922),(81,7896026205551489368087),(82,282270278373146871828672757766),(88,133055739748507),(90,64383048328715367900954771),(98,38689205319404631133249561),(100,117570471175457090184601610),(103,14362820694),(106,8486466158036507517062),(109,9335137993064728445102),(114,114363102224523),(115,6752197464743073595478),(121,963870386017198219),(124,12416393279),(153,5132046388157954950503711359869073),(164,80273610948643),(166,67077927485475),(168,873790146729820294),(169,873792345753075846),(170,873796743799586950),(171,124804368777350),(172,9150427321111833264248),(173,873791246241448070),(174,873793445264703622),(175,873797843311214726),(182,107214464712872),(184,563016481593065531),(186,41376846295525801233337410424878325808),(194,467997858884264306003884032134),(195,1035927981128999046),(196,1035927981531652230),(201,833262699832221838),(203,128104850071694),(207,544999334170386488),(208,7416487435123968778406),(210,13557440685),(211,8892357580805304238225),(212,1342097980676988938),(213,737845511161783546451987890214),(216,569517102945257196904988704902),(222,837765199746654346),(225,37783396492999086425514072),(228,1067478468093370536),(233,626472924550663518751311913154),(239,941364485930737802),(242,97318390063243),(256,34156212967058508525854737),(258,97313289101341),(267,1085494517682217105),(270,131953275027600),(271,96218408804491),(274,139104060121269),(276,1094492364644991023),(278,1040445325188653191),(279,4612235524110098899003),(282,119309226336310),(284,76473708765689471380701358),(285,1085497268139139241),(286,1094477525197996179),(287,1089971177462849682),(288,1089973376486105234),(291,37178785752499914044407826),(293,21270163250965454503833656164096737346),(294,102816753819818),(306,10603716638),(309,1094506661450473502),(324,7932924206644854997131),(326,65288746528713412862705809),(331,14429921343),(332,95),(335,576527276918145079),(336,76473450484243692709707952),(338,1116992773615460380),(339,1135043453593067613),(340,391856601981771793),(341,549471593488007194),(342,1135039062660751530),(372,9335174030106943537182),(373,3959676942),(376,10603716655),(377,132505043869835),(378,66524144853009),(383,932332544376094865),(391,932325396946477102),(393,14499591248083033849922),(395,1035945575999725773),(405,9298239980426826743983),(406,139104396050608),(408,8892357580805304344770),(409,12027736546106405347334),(416,69521130771167260737863874),(421,132506990485703),(424,549471592951029786),(425,139104395927753),(426,1117024664621293736),(427,4464621029226963197977),(430,66524614721592),(431,1486230763086635018),(434,113263389532298),(435,4722915975356807225370),(436,113813211979918),(437,174245343525695840191992633337432903319618),(440,15168282794),(442,1135039061385666699),(443,1085489020191482032),(445,134706483789994),(464,1040418383730794526),(471,8412670175645416308881),(473,102816082608270),(477,995410430440046736),(479,103366643605651),(480,846779546028187787),(483,58639839069354977142194310),(485,9150688575525389566132),(487,66528037232687),(488,83020846137431),(489,136351925100664),(490,1139540462862295197),(491,8375664084311025746090),(492,842259452384034912),(493,68311208714765065155330182),(503,936862535235526815),(504,252231819058208793),(517,9187505488733838868674),(518,68916704763853643288092819),(519,9187505488733100589209),(520,1089997565070631051),(521,139102986395821),(522,1139547609687875765),(523,124807925784691),(524,1089975025887764626),(525,73146911988722182323912850),(526,1080962878159519856),(530,9335137994166119268546),(548,391843957598109727),(549,74962255829776474208657425),(550,66526963687497),(552,63228093325386),(553,517970587902730319),(554,63227824889926),(555,4464548965584940433487),(556,47832447049742),(557,33249260460538089728892942),(559,47832715681823),(563,8855473063568490938479),(565,23757373539),(566,23757471843),(568,1859799),(571,1035941176476033082),(572,2535581007851665260734022372622370),(580,517967289367846934),(581,1049399193229869094),(584,8597119600884155211944),(588,133056142303399),(589,109413622153383),(595,9298001285247925452954),(596,117654052954134),(600,1117020816129196200),(601,1117024664621220008),(602,103366643802266),(607,139102986346675),(611,544988885387018265),(612,549502933931933783),(613,6899902026121131114550),(616,132506319167658),(621,1135039062660710570),(628,15053047628335000698926),(630,15168258157),(632,316949526463956658069170536504),(644,391847254522282009),(647,932341341543014539),(655,15053083660431359901748),(657,3800470679781707800623),(664,133054732394574),(665,932332543839166510),(666,1080977169931051089),(679,1135040161366630486),(681,544999333096521784),(686,927841586246377526),(688,2064513),(699,9297978736457355091994),(702,783709904019308590),(713,517946396499173398),(716,517946396499173414),(718,8892393607397393285176),(719,58639839069354975732777094),(720,4612235524110098858013),(725,4722915978655341985839),(727,8120623152),(731,14351864145614343323654),(732,8486466158039661658246),(733,14315123789751604543522),(734,563017027590438943),(735,14942159955973048975366),(736,15089733908562725388294),(737,15089887040847405711394),(738,34760712756848120325087279),(739,247603725590029681966163705866),(740,14610325770565971460142),(741,963869287847886934),(742,14462751817976295047214),(743,12215107647),(744,11031603344631304355874),(745,62128917282895),(746,2711851),(747,14315123807345938333762),(748,842269348726972551),(749,4612235521360111566877),(751,3187043),(752,8929066404872709161106),(753,14942313105852063088706),(754,15052993570294320398402),(755,3187015),(757,2068998919981883390543564107759622),(758,9335151512112900833489),(759,8855364996965891448886),(761,3252579),(762,711649014735487006),(763,103366643654795),(765,1121528813870096557),(766,78619242389533),(767,1035908187906162790),(768,1089951383434608754),(769,1080944184179867760),(771,16913416315),(772,837749804301860987),(773,1116972981198831736),(774,53332220043293),(777,846779546028318867),(778,2040035),(779,842273747377537171),(782,47832447049754),(783,126457662529583),(786,138548934877277),(798,932341341542989959),(800,9150404802562128052254),(808,1859767),(812,50582501416991),(816,810742502202245148),(822,15838961803),(823,563003286044147741),(831,1026919682631098536),(837,549472143847866410),(840,819735405792378934),(842,837749804301860922),(843,8389402712),(845,927840490828922958),(846,927821796849270862),(848,16980418748),(849,139104597450972),(851,27112915043),(852,1026919683100868776),(856,68725986779184),(858,517946946456313882),(860,15089999657227509891106),(862,1135006073687965820),(870,7583760431),(893,1117010367815032890),(909,1022417731398590602),(912,8892393607397863047224),(920,1134987379708313724),(923,549472143847800858),(952,76171477310752275358351477),(963,131953073455153),(964,508960089509019718),(965,131956832059503),(966,8929070911221921120426),(967,113813010628689),(968,113813011112078),(969,131956831797359),(970,1135033563760001135),(971,70372502659089),(972,4058747620858488348719),(973,1117019161626460249),(975,3959676950),(976,1117024659184681049),(977,7895990143215137570841),(978,113813212225681),(979,102261024088091),(980,12215238719),(981,51679127060494),(983,8855148803293056737310),(984,4722915984153504366654),(985,66524144877606),(986,1933507),(987,1085463728604979342),(988,33249260347934903160397866),(990,1080949679992873053),(991,436896996570619935),(992,1080949679992578107),(994,508960090515767313),(995,12483739711),(996,139104060407989),(997,1139547061408456877),(998,130303873360014),(1001,8965991420966902775942),(1002,968374535870169230),(1004,129754184671371),(1005,8053850166),(1006,963885227813077078),(1007,139104396050640),(1008,139104396001482),(1009,70372771102751),(1010,963850593868234838),(1011,716157561896435770),(1012,70372771192880),(1013,16912957563),(1014,12483305530),(1015,74959009283906837427200087),(1016,80273610948704),(1017,132506721845421),(1018,103915594293390),(1019,96218677321870),(1020,16980418780),(1021,1117010367546572857),(1022,1117010367546597430),(1023,16710811702),(1024,136351656443961),(1025,932341891634380959),(1026,563016481593065532),(1027,7490202348875288789131),(1028,102816149790886),(1029,788217356300238987),(1030,842269348257251467),(1031,8486322025257252348046),(1032,129755929600175),(1033,12214599743),(1034,932341340804694166),(1035,133606502359210),(1036,968388282987126926),(1037,4501523519625499435034),(1038,2031745),(1039,1035945575462789254),(1041,70376462598203),(1042,1040432130981970062),(1043,1035941174596984862),(1045,138548934582331),(1046,563013182722654270),(1047,1035930179346415677),(1048,1089973374874959933),(1049,842269348726947979),(1050,1135002774078464046),(1052,1035945575864721494),(1053,85768349671451),(1054,842269899086766219),(1055,4058499894839288782862),(1056,9150670557827942449320),(1057,846779546565255338),(1058,819754099772031030),(1059,810743601982406719),(1060,6973711533054597242934),(1061,16912711773),(1062,13557538989),(1063,1040445877024571527),(1065,102265051635847),(1066,833263249520951440),(1067,5276264235128024588330),(1068,1121528812259319953),(1069,96216797290539),(1070,136352528539703),(1071,7651246166),(1072,102816753819802),(1073,1085481323139809415),(1074,53199193063047703353057306),(1075,16616688737389691836617105506075492358),(1076,8892375592454631850127),(1077,9298275992726473170974),(1079,752161617823416390),(1080,1085497268072218825),(1081,136354944974934),(1082,8053899350),(1083,16710942806),(1084,16711041110),(1085,136355750281302),(1086,8053997654),(1087,7651115062),(1088,806178421851078678),(1089,936862532081139847),(1090,4612235524110098776114),(1091,4464503913093844484121),(1092,279253416017076246),(1093,7600878300365559554063),(1094,97315369500732),(1095,103912439267384),(1096,136351656902713),(1097,68726859505726),(1098,136349642858551),(1099,1121528814205984976),(1100,4722911482202070376473),(1102,33249260347934903093248014),(1103,16242229475),(1104,4501523521823851372599),(1105,68727597850653),(1106,15167873163),(1107,68727597391927),(1108,15167774859),(1109,463901001410535438),(1111,139104396001450),(1112,132506319446221),(1113,96216797241383),(1114,576494841123766301),(1115,103912439267376),(1116,436896997308817433),(1117,102816149790862),(1118,136353871036473),(1119,932332544510328975),(1120,96218878623886),(1121,9298248997517256466510),(1122,68725986902042),(1123,711652309847171095),(1124,936862535503962271),(1125,1080963428250878096),(1126,74962293209726508034818248),(1127,932356186829086879),(1128,1094477526070542490),(1130,95667712679960),(1131,70372435558425),(1132,1103503417425625244),(1133,70372704059421),(1134,8254881848),(1135,139102986281117),(1136,896269658066968598),(1137,549501284328915006),(1139,53331817357341),(1140,6510280733),(1141,134702725243050),(1143,4464621029226963206169),(1144,563001636642504778),(1145,114363102093451),(1146,842273747377578123),(1147,6715331001493094449206),(1148,139103389212877),(1149,576522878401765401),(1152,3468343704314898989073),(1153,797232803033186448),(1154,563003286044213277),(1156,69521130771167260804972683),(1158,9335169527061702738093),(1159,1089954680828477532),(1161,1049399193229869126),(1162,837770144125821017),(1164,36573806464478319221088278),(1165,8892380109248801398926),(1166,62568368241635472765436038),(1167,4722915978655342125118),(1168,1089970077414260850),(1170,544997684231815238),(1171,932332544376094859),(1172,807167736690852362737047683144),(1173,576529479162904638),(1174,1117010367009726510),(1175,68915413320611903885770907),(1177,68723436568605),(1178,4501428942933141708831),(1179,4612235524109763330110),(1182,76473450443706893184426066),(1183,549502382296875034),(1184,544999334170386520),(1185,6752292044734167334958),(1186,423388947474243613),(1187,4462635249165255837419295248351370),(1188,1139544862318100653),(1189,576514084926259229),(1190,8707890147764991549640),(1191,8929070894726830407803),(1192,576522881220673615),(1194,549492487027834906),(1195,1017924578943811722),(1196,102816284008602),(1197,7158129430352400441490),(1198,1103448986633388114),(1199,68727597703193),(1200,824246153117778006),(1201,4243188033950035714074),(1203,113813011087375),(1204,626470506071704371203474423965),(1205,139104395952309),(1206,9335169527061367455956),(1207,1139514622124294240),(1208,129757540491469),(1211,132502896615566),(1212,9335079443521531822237),(1214,576514084456497177),(1216,1139540462862213293),(1217,1139547061341593814),(1218,1103485275349622938),(1219,121509726724252),(1220,102816283836555),(1221,6715330968503584210960),(1222,5866744739803985289270),(1223,6457126115808912064572),(1224,14315123789751940145186),(1225,932347939015483537),(1226,14905419600110645796898),(1227,136353804386393),(1228,851283146058317978),(1229,102816485294234),(1230,8892398110452433166478),(1231,8486322025257252274310),(1232,34086941048846),(1233,124258639757450),(1235,1040440927074992270),(1236,819708464468508697),(1237,1139531664621707437),(1238,1049465169229701254),(1239,1040428282691272873),(1240,103366643761299),(1241,1085497266528559277),(1242,34086941073422),(1243,968388282986668167),(1244,131955220668463),(1245,1103514961828012178),(1246,873796744135172234),(1248,1116992772810154000),(1249,83569326628919),(1250,70372771160089),(1251,1135011021960085660),(1252,1135011021960126620),(1253,873796744135131270),(1254,8929066404873044705419),(1255,752135226322731030),(1256,7158124910807975280774),(1257,113812541137055),(1258,74961296842296063217352752),(1259,563017031415988284),(1261,8389091376),(1263,1040445877024710791),(1264,576494841190801425),(1265,1049465171377447046),(1266,1121528814205788361),(1267,102266863288378),(1268,100616991817774),(1269,74960116079538558355341359),(1270,8412526042313250930856),(1271,963870387493060671),(1273,11677728831),(1275,837768498281513018),(1276,7158183480145401471146),(1277,7158183480145401471149),(1278,70375254491216),(1279,9335169527061367193780),(1280,846779546699489450),(1281,1139547611231781052),(1282,3800466176182080364561),(1283,851276548451590279),(1284,9335169526511208620205),(1285,4722803383716721319953),(1286,1139513522210095274),(1287,101716571013289),(1288,1017926778034184330),(1289,76473487157030168680571050),(1290,139103389049005),(1291,139103388950701),(1292,788217356300238983),(1293,842269349196808334),(1294,126456051843135),(1295,819754099772031039),(1296,124258371461295),(1297,100065222320144),(1298,73148498516796158119698478),(1299,8892141388779454971934),(1300,76473265980763713637466300),(1301,1017916331868340363),(1302,132506319184045),(1303,138549069307934),(1305,70377133580368),(1307,1139547610761617589),(1309,6510313560),(1310,76473745668184818457444521),(1311,549502383035179058),(1312,139104597450940),(1313,53330005327897),(1314,1089954680358510679),(1315,4058499894839288782865),(1316,86869069840414),(1317,6899911046515867771027),(1319,3800466176732373311510),(1320,56523739179598271273353350),(1321,52896666536813259746492494),(1322,58639839069350577686372486),(1323,117659958689855),(1325,1134986277444886544),(1326,76473598022154291630325941),(1327,53330273763357),(1328,63227824889878),(1329,544988884917157919),(1330,544988887534731344),(1331,69520097334598938997153850),(1332,70375254491224),(1333,129757540368588),(1334,62126098341913),(1335,9298086833846011830353),(1336,114912791191690),(1337,16175112368),(1339,614091105974070521880817033383),(1340,69521130766643865874161798),(1342,62871780211585455974137882),(1343,7158129430351393734795),(1345,1134993974026280990),(1346,9335137993064527020204),(1347,1085481323139948679),(1348,58639654547857848767987850),(1349,927820695659610193),(1350,932341339932188702),(1351,936862533691826311),(1352,9150675058121249792105),(1353,4624869764775942602002249773301894),(1354,6789226075725204021383),(1355,1116991675178483832),(1357,1035945575932354699),(1358,1089988764011003926),(1359,9298249001915302977622),(1360,61360143506397979670143118),(1361,1085491769037635761),(1362,96768768712870),(1363,7600770212331275804806),(1364,8892393617298770231439),(1365,517967839056322615),(1366,563016481592803357),(1367,1139543211641249949),(1368,563016481660272696),(1369,100616991588398),(1370,100616991866926),(1371,86871888846983),(1372,124806650757288),(1373,8412557571359201657000),(1374,1026919682631073959),(1376,1089956880120168541),(1377,7490224873471770607772),(1378,873801694353686703),(1379,563012082338488349),(1380,8929246549407895470222),(1382,711654513434574991),(1383,1094478076094898346),(1386,517967289300475929),(1387,846779546565165203),(1388,963870386016215063),(1389,544988887534764112),(1391,98967590600800),(1392,837755296490446875),(1393,1035926881885814886),(1394,9150620988537844391975),(1395,1085495067438088337),(1396,7600576528956774875223),(1397,8412557569709464420506),(1398,98414411309094),(1399,36573806464468972835561497),(1400,423364205576634385),(1401,1294399),(1403,70376932360254),(1404,1080965627274182828),(1405,423388947474243610),(1406,792729753027199111),(1407,11879292987),(1408,9597050911),(1409,623994927707701334441653354552),(1411,1040445877024596103),(1413,932341891634380939),(1414,932345739992227975),(1415,133050571644944),(1416,8389091384),(1417,8892294512816187367510),(1418,70376932360251),(1419,8928656510228959256602),(1420,1094492369409720377),(1421,73450139567777776748970044),(1422,932341340804661275),(1423,932341340803653655),(1424,1134993971475775518),(1425,1139543212379472041),(1426,62126568177712),(1427,7674777879852872949902),(1428,14362353750),(1429,1049465169229701263),(1430,139104395796656),(1431,68727597703255),(1432,139104395854000),(1434,102265185853575),(1435,1135007168165773366),(1436,837769589873172507),(1438,544992736026746935),(1439,64684505060910222651138134),(1440,1117005969499996217),(1441,9150404814659709632569),(1443,8855473044873370263623),(1447,1026919682966642856),(1448,1049464069583937707),(1449,102265185591326),(1450,138554706968699),(1451,138550679920694),(1452,711621523521593370),(1453,16241868923),(1454,133051108515864),(1455,102266796204086),(1457,9150422813660022513722),(1458,9298122867041077305433),(1459,9298275991627162722397),(1461,9298276038908578627644),(1462,8486186877131357364311),(1463,846779545692659869),(1465,1135009369000501275),(1466,8929151952371149709393),(1467,8929305058264664997967),(1469,131953878589552),(1470,1089973372055707675),(1471,1103514962096447634),(1473,9297969755651815989363),(1474,8338775100862409982108),(1475,8855401009271242760281),(1476,7896044216647773003834),(1477,4612231017210728382493),(1478,131953677680751),(1479,563016481592795165),(1480,837755300987248698),(1481,133053188816998),(1482,9298240007367478976682),(1483,1035913683047768091),(1484,7158178974346951868550),(1487,126457662529632),(1488,1080990366889271354),(1490,1135024762164027481),(1491,8707800065326412341423),(1492,131956831281248),(1493,770182610516664370),(1494,9150548929847785488473),(1495,1117024663345430617),(1496,1116994970424639603),(1497,896282853884354658),(1498,1117024664419237999),(1500,623994323687810650511867199622),(1501,66528037167129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574920,get4 s2574920 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574920 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ac024891f0e7d 0x17457987770f02 0x1e5a024c5430072 0xb1439b405d850e) (w 0x8c6045891c80f3 0xe3a148c1b50575 0x86214dc30b061a 0x120427e4327836e)) (q (w 0x9c415d432f88fe 0xd1e05f859284e3 0x2ee2051c8c70145 0x16843bc434d82ba) (w 0xd360ab834c86b7 0xc9a1c2c27d0f2d 0x12f427e819d038a 0x14e41a043278a02))) (q (q (w 0x45c08c8602889f 0x13060da899e88c3 0x14863b287250645 0xa0c2acc0c70b25) (w 0x1776043813a8b47 0x133453545f181de 0x18ce14c89348c0b 0x1112346c2991289)) (q (w 0x282a222c3190636 0xdcc1bb46998532 0x189a1bbc36f034a 0xa64214469f8412) (w 0x4c614c81308853 0x18ca18cc319130d 0x54c4ad46338ade 0x2bf2356c1150226)))) (q (q (q (w 0x65c25946cf8422 0x1b4e07e89a08967 0x27e23cec1b502a5 0x1eb617c81f7057a) (w 0x1eee3b981770dd9 0xbf23e1c06f1341 0xf3c3ab47ad8f5a 0x28a446647cf8eb6)) (q (w 0x13f23e8c6a1099a 0x230c39f47d7895a 0xa641be84629043 0x4d21bec2990856) (w 0xa641f341358532 0x118e14c846487cf 0x1f1209bc299026d 0xa6421544658532))) (q (q (w 0x109e14c84268857 0xfb21f5c29907d5 0xa641f443ed8532 0x10b614c842c87d3) (w 0xe021c1c2990705 0xa641c343818532 0x1eae14c87aa870f 0x23c23e2c2991059)) (q (w 0xa6449b48298532 0x19be14c866e905b 0x24a2022c2990089 0xa6448248378532) (w 0x21b614c8a6490a3 0x24aa44dc29915f5 0xa6456d48ad8532 0x231e14c894a9187))))) (q (q (q (q (w 0x2bc21b3c29906cd 0xa6448048d38532 0x31614c80c491cb 0x1ec2471c29911c5) (w 0xa6440d47b18532 0x16ae14c85aa9037 0xe2254c2990951 0xa6402940398532)) (q (w 0x13c614c84f080a7 0x7d2024c2990091 0x8dc1368155004e 0x23b607f89a08533) (w 0x28e56c80a30ce1 0xfaa1f4c0c707d1 0xca41c348f1818e 0x7c4014818691fb))) (q (q (w 0x7bc59581f091ff 0x4c43cf8ae09203 0x241e4978aea920b 0x27f2485c1b71709) (w 0x8243f14911885e 0x100c20385e4922f 0x247621a8698880f 0x1e0a48fc0590f55)) (q (w 0xd64414492393b6 0xe6421989fc9053 0x24a61cb89fc8733 0x219a495c39708c5) (w 0x27c021801d031e 0x4d44d081e303c2 0x7617e82fb0492 0x199a021c4d91365)))) (q (q (q (w 0x1bc00e409f936a 0x78e2708af6831f 0x139c57b48678ef6 0x24c629c8774925f) (w 0x24d606e80d70c01 0x2bda49bc1191311 0x24ee39e893989be 0x238a4a2c00b14fd)) (q (w 0x50432448e385ca 0x2eec324494b850e 0x254e3c086d50282 0x1d321eac4cd07a9) (w 0x1ec315496587ee 0x2544231873d0756 0x1026204887c92a3 0x16744b9c36d03bd))) (q (q (w 0x21f444a84cd0976 0x3d429d887f08e2 0x1dea07ac2e50e9a 0x16d400580f512a2) (w 0x10243a680eb0276 0x2484591889e81eb 0xed416882d514d6 0x2cc459683b71452)) (q (w 0x7fc315877b099a 0x1ca43b481f703fa 0x1e021dbcb5b0c0e 0x1d341fd887d8a72) (w 0x15143a649518a8a 0x1f2a4bdc3fb12eb 0x2d6c0d984bd0c2a 0x238a4bfc60709aa)))))) (q (q (q (q (q (w 0xfd449548e389c2 0xbc427082009257 0x1dc3154201825a 0x27f41cb83ab0726) (w 0xce619c87590b62 0x27942c2898513fd 0x50c3244985899a 0xbc409a80c3130f)) (q (w 0x175a178c6d5025a 0xe4c2db833512ca 0xbc402c806500d6 0xe8c04e86ef0c56) (w 0x54c2cf83970756 0x16c419c8a6913fa 0x1d9c09389850ef6 0x1d6421786b30e4e))) (q (q (w 0x1ca43b489790686 0x6dc36a81bb05ae 0x248455d8a0c813b 0xedc00e42f18ed2) (w 0x163c35987270ece 0x4ea19cc5970b36 0x29e40fa4343917e 0x151c13980ed1512)) (q (w 0x194447a8a1084e7 0x23d61cb8380917f 0xeca4b2c3fd14d1 0x20c0aa498582fe) (w 0xf0c1f649898c7a 0x7bc0f281f4934b 0x7960da826d1576 0x7b2134c2690575)))) (q (q (q (w 0x6dc4cf41ed9392 0x1fdc50d800c9367 0x61425349bf836a 0x29420c2c2370b3e) (w 0xe5c43644a782fe 0x27262388a108b3f 0x161a4ecc56b15ed 0xba434349dd84aa)) (q (w 0x27d61ac845093e3 0xaaa1b2c36f06c9 0x1c5494a0b81fa 0x364bb8007801a) (w 0x1d5a4bbc5b515bd 0x25da506c5b50b66 0x28c60b5816502d2 0x25da51ac5b50e2d))) (q (q (w 0x158451b858505aa 0x293629d881c9473 0x158c0cc82250cfd 0x13ec27c83310a56) (w 0x15845188a35038a 0x13fc2568a38844b 0xa54149867e9473 0xc8c44b8316852b)) (q (w 0x28e218bc9e50662 0x1a343f68327044a 0x197c30a84bb06b2 0x14ac351842f12f2) (w 0x20742da89e5062e 0x283426687b5149a 0x89419743278ac2 0x2074506832714e6))))) (q (q (q (q (w 0x158c27a8a28844b 0x1fb647f81ee864f 0x20742b08615115d 0x16d43ac4225844a) (w 0x28e6266856091ff 0x16243e4804312ed 0x185425e4a598ac2 0x7dc401878694cb)) (q (w 0x29e61ac893e94eb 0x158a112c2251419 0xd4c5064a7b8526 0x113a1a9c2250ac2) (w 0x29341a9881d146a 0x1f6c1f4864286a7 0xf0c11283f50b6a 0x15345268b2911fe))) (q (q (w 0xd4c51a83ad081e 0x14dc1128a31103a 0x28321a9ca0d103a 0x8942b08361084a) (w 0x8965188353061a 0x28321a9c5391039 0x28321f4c225076a 0x6f4457444f9472)) (q (w 0xd0429b8909113e 0x14e422789e5146e 0x2cc410a821312ee 0x216451a83e90ac2) (w 0x14ec40e8225141a 0x14dc47f41bd903a 0xfa616186b4844b 0xdb41b787d714b1)))) (q (q (q (w 0x6f42b084bb0c0a 0x141c1a9889f103a 0x1334506881d044a 0x19a20deca0d0ac2) (w 0x64c4f641018202 0x89625585028327 0x158a1a9c6d30571 0x17c4d0444f8bda)) (q (w 0x17b60de8af68ac3 0x28c3cf84510e0d 0x94429881505d2 0x7a41c989e3005e) (w 0x19fc51b80cf01b6 0x10c19188af07be 0xd641b7842f12f2 0x13dc1a085830b0a))) (q (q (w 0x12ac25685570abe 0x185429e8537065e 0x14e43ef853b1662 0x540fe88aa804b) (w 0x9200ac5ff0d22 0x13343da40258536 0xf7e4fe8ade805f 0x1f6a2afc1bd1251)) (q (w 0x1bf43ac81090d6a 0x14dc2af896f0cfa 0x1b4e012854d057a 0x6f437e88b50cbd) (w 0x5a426c8a288faf 0x6f41ef802f0762 0x14ac2c347db872e 0x20761d8833112f2))))))) (q (q (q (q (q (q (w 0x1b4e01286d30fb5 0xcc429584ad1479 0xbe23edc02f02ca 0x1f6c36948ab837a) (w 0x20ec09846d3804a 0x27f432c86fc8fb7 0x227c27a84bb06b2 0x95416885370ac6)) (q (w 0xba42968397037a 0x14ec05144f582ce 0x196449487da8cb3 0x207419382930516) (w 0x5ac29682e909ea 0xec40de86d302ce 0x9429c802f15e6 0x74e24181d28517))) (q (q (w 0x6f437289c50c85 0x2bcc15e88aa8527 0x74c2c3844f04ee 0x94145842f005e) (w 0x1fe44888752805f 0x8ec2b1428b837a 0x6f41ef423b895a 0x40c1ac889a85d3)) (q (w 0x157c32f86fd0976 0xb641688537113e 0x15fc11d839705d2 0x14dc58b423b8b02) (w 0x1b9432f86fd0206 0x8ec16d82d513fa 0xe5c29e81bd057a 0xc344b380148477)))) (q (q (q (w 0x24185800f0026 0x13343da8a28802b 0xa2c1d8823b05d3 0x54362423b872e) (w 0x14f42c381d313a6 0x1ea40224327876a 0x136427c819287bf 0x113c12a855b0b06)) (q (w 0x64e4e9808b03a6 0x13343da81d30d45 0x540e9423b8476 0x64c1ef86a3076a) (w 0xa2c11d842f064e 0x9401783970a7a 0xdb453540158a72 0x28b436340258976))) (q (q (w 0x8344fd402f8c3e 0x1b841718af68327 0x74e0de80150a7a 0x133425d83650d45) (w 0x12b4108832c8477 0x6e411d852d0d36 0x1b1c30a802f115e 0x14e400a81d30c3e)) (q (w 0x5429b8530805f 0xb9457b4015805e 0x74e2b38778805f 0xd9211dc1b70f59) (w 0x17540d4428b809e 0xed428041a986be 0xd7e2a18b18864f 0x6f43cb823b0089))))) (q (q (q (q (w 0x123c3f985ca86db 0x6dc58981ef135e 0x13d64978732889f 0x26822adc42f1475) (w 0xb4c59f457f80b2 0x58c0b3821a8bab 0x1a6e1d589fc8cb3 0x1fec36646d38b62)) (q (w 0x238c2b5874d0a6e 0x28c3d547db8d92 0x2ce059823e8fe7 0x154211fc9d90e99) (w 0xbf41038203048e 0x28429b874f0942 0x97413087490e9a 0xa743a484dd15ee))) (q (q (w 0x1b8c3a6853f06be 0x28652b81bd0032 0x9fc43a84dd13b1 0x2840de8a570dc6) (w 0x80e0c1863c8143 0x295c05087130475 0x28600c87db037a 0x105429b88b70f19)) (q (w 0x7bc0fb8a57037a 0x2840b78019036e 0x185415642078fb6 0x640db81ef09d6) (w 0x91e3ed80a102de 0x26c43f280891421 0x6dc25e8a2b0b02 0x91c10386150766)))) (q (q (q (w 0x2840b780190fb6 0x2843fd823a8143 0x643ed81bd14ae 0x23ac2c240a18e26) (w 0x6dc457420785a2 0x2843a58019048f 0x1f6e242887486bf 0x20760fb8a5713a9)) (q (w 0x153424f87fb1561 0x22ec45481de9077 0x12f41b884c309f2 0x153440e41df836e) (w 0x77c28145a58b4a 0x1d2c00c85a51076 0x7dc2d741df8142 0x2a7c0ef45a58dc6))) (q (q (w 0x77e1af87510fb6 0xd7e0ef854d0a95 0x13dc2b181750e85 0xdc425e824d11d6) (w 0x2c4c0fb87470e26 0x5d63a7874b036e 0xd6439988390705 0x16426183970716)) (q (w 0x1d2c48081f10a06 0x1b8c0ba81b70142 0xd7c0ef80a10032 0x77e2d2874e82eb) (w 0x19741afc43913ad 0x77c4fc82bd0baa 0x1c4c3a8854f153e 0x113c29c874f02c6)))))) (q (q (q (q (q (w 0x6dc050874b113e 0x81a0efc01902ea 0x113c0db81df099a 0x1d2c00c8175113e) (w 0x86459641758142 0x1fec3908a29034e 0x1d1c38985cb0a5a 0x16241ee81bd13de)) (q (w 0x2843a584cd0b0a 0x133429c89fe83bf 0x77a1c1c89f02c6 0x77e00c85cb05a2) (w 0xd72227c2830aa5 0xbd4310454f84fe 0x1b244f784f48b4b 0xe5c51944f582ea))) (q (q (w 0x1d1c17487510e86 0x2843a584f50762 0x1d4421a87dc89eb 0x64463865d05ae) (w 0x15ac27a8743072e 0x27bc11f44f58e9a 0x27bc4ea45d582ea 0x13943a4853902ea)) (q (w 0x1d2c28181f70baa 0x13d40ba86c90142 0x1c842668b028bab 0x13d40ba89ef0ff6) (w 0x1754252874f093e 0x8fa252c0a10e96 0x27bc252874909ca 0x5d60de81750d92)))) (q (q (q (w 0x1c4c2948b131589 0x1d2c00c81751482 0x2c6c0ba423f8142 0x129615e8a57037a) (w 0x69c2d2423f847e 0x13d63a387130e42 0x18840fb81a70a05 0xc8c25782f505fa)) (q (w 0x1d3c3fd84f509ae 0x1b8c38985250a4e 0x5d4050874b0e8e 0x8fc3648a57037a) (w 0x295c4478a40895f 0x2c64050874b037a 0x12be0ba85cb095e 0x8fc257816303bd))) (q (q (w 0x1d3c3fd84f483bf 0x64c50185270d92 0x77c16a84d91292 0x2843a586e30e26) (w 0x295c0de801902ea 0x5d411488ac8143 0x295c0508751037a 0x28456280448143)) (q (w 0x295c25280190e26 0x28629b81748033 0x27520bac4e50f71 0x295c00c81f70142) (w 0x52c2e84019837a 0xbf40ba81ab04f6 0xfe42f240a182ee 0x14e4378419387ee))))) (q (q (q (q (w 0x256401689ca8357 0x7a41c941df8766 0xcd459683b10453 0x273429f880e847f) (w 0x20540ef8335836a 0xfde04586df0996 0x640de897d0dc9 0x37454783970c6e)) (q (w 0xd52252c81501de 0x14e424e84fb032e 0x1e441de88c886ab 0x162426984b7099a) (w 0x18dc4d486970de6 0x4fc092813d0dca 0x14001811d024e 0x22c1d9863d094a))) (q (q (w 0xe5c46386e4877b 0x12940888655037a 0x12be1de803107de 0x1b9431b89a908c5) (w 0x6f4257811d027a 0xef401883ef072e 0xef625280050006 0x129604589a7133d)) (q (w 0x1f343fb80990441 0x267c24b84bd09f2 0x129440183ef03ea 0x16e2252c3bd0116) (w 0xf0c1ac86ef0a7e 0x10dc1f184290856 0x1ffc46186f08853 0x2d7c07e84370852)))) (q (q (q (w 0xef447b865507ee 0x10a61cb86e50116 0x2634257c1bd08c5 0xe5c21488150dca) (w 0xef425281b90d22 0x26341f580188853 0xc9434880bf01d6 0x132e21b868c87d7)) (q (w 0x205227ac6e50caa 0x1b9427a810d07d6 0x6e434883f70db6 0xe441ac8393077a) (w 0xef6252808b0852 0x1bca1a8c10306a1 0x216c39b43eb92d6 0xe7c4c543f793b6))) (q (q (w 0x10a60de846314d2 0x195430c839f118d 0x26a431b813d0282 0x6f41de86e10852) (w 0x15a42bd43bd8dca 0x13344084429858a 0xe941d485d6894b 0x2b3c208860289eb)) (q (w 0x1c941e381811362 0x1072208c1b702fe 0x5e420882d105aa 0x256415784da8823) (w 0x5e43b28abb0ca2 0x17f43fa44118822 0x1a0c57982d30cca 0x136e208817f08c2)))))))) (q (q (q (q (q (q (q (w 0x136c468889f0979 0x60420881cf038e 0x5fc39283c68823 0x9bc15a44db8822) (w 0xad2137c411035a 0x6dc56b44fb809a 0x9bc55d84fb0c06 0x136c20881790eca)) (q (w 0x227c515426f82fe 0x104613785430a8e 0x7bc50781cb0839 0x2141d9425584aa) (w 0x136e5008274883b 0x1a0c39d878b08b5 0x164042808906b2 0x1dcc1d981b70986))) (q (q (w 0x151c2a4874b113e 0x8dc301826f0a86 0x95426d44118822 0x6dc137841104ea) (w 0x180c230829084ab 0x9be12a80e901da 0x3f43418af30261 0x95405f826f0576)) (q (w 0x6f43f1868284df 0x7bc14c81f700fe 0xaf4137826d03ea 0xa62137c2550e4a) (w 0xae413681f5008e 0x954392826f056a 0x9fc3844255836e 0xa46084870484df)))) (q (q (q (w 0xa6637783cf0f01 0x104649b81bb0835 0x106e0b084d91081 0x23c222dc211135d) (w 0x109400a44db87fe 0x13744bd877489f7 0x1dd454880208a4b 0x177c1fd846d12f6)) (q (w 0x1c9c20085d70bce 0x14941d183490ece 0xc5a010c781073a 0xfec5344317899e) (w 0x14964bd8a688693 0x25d22d2c27f10f9 0x6e426145d181a6 0x169417e45d586c6))) (q (q (w 0xbbe17782648b4b 0x227c26e88af0ef5 0xb5c2fb45fd8eea 0x6743ef45f796b6) (w 0x4fc58746219662 0x1140ff81e100c6 0x68c2cb859b096a 0x18e08882d70572)) (q (w 0x1334031856b0ef5 0x17c4300406396b6 0x1924522874d01ea 0x18ac3bd8465027a) (w 0x114298813f0ad6 0xb5c2cd84b5099a 0x18e0318b5b0222 0x78207ac53d1375))))) (q (q (q (q (w 0x4ec4f280590f0e 0x3d400283bf011e 0x1140d1859712f2 0x16241e5859b096a) (w 0x4fc24182b904a6 0xb5c08882b700c6 0x4c4a7408f96b6 0x23c2c240f58012)) (q (w 0x2d6c16b806301ea 0x23e2b5892080c7 0x14c4037856b0671 0x1bbc29e878081eb) (w 0x1b34536828703c3 0x166c2c7818e84a7 0x94c5ae418f8b2e 0xecc24b889e8673))) (q (q (w 0x7c40c883b288cb 0x12fc15a4651836e 0xb5c04f465d85a2 0x1ca4303859b158a) (w 0x227c4d1409f96b6 0x1e3430085470112 0x199c16b85f71362 0x166c4908651136a)) (q (w 0x1a365ad81b70c0e 0x27c34682d51355 0xd4a04fcb5b0c0e 0x181c2cd809f05a2) (w 0x1bba04fcb5b036e 0xbc415a878115da 0x181c0b382d1082a 0xecc0b781b70ca2)))) (q (q (q (w 0xd4e5ad809f00b2 0x1c50b8ac91425 0x27c02c865106a6 0x6dc39487690c0e) (w 0x22344d7409f96b6 0x28444d8889f057a 0x1fc042808b02b6 0x1ca42cd858f0ca2)) (q (w 0x23a1a9cb5b036e 0x19743038b5b0826 0x6dc04f868506a6 0x181a04fc60716b6) (w 0x1a6a1a9cb5b0cba 0x18ac0318667086e 0x254c32ec6850b1e 0x10543bd83530376))) (q (q (w 0x1d643038b5b12d6 0x254a1a9c685013e 0x5d4377468d813e 0xedc29c87750a7a) (w 0x1a6e2cd809f008a 0x181c34d868d0cb9 0x6ec0d186850eb2 0x231c333465d96b6)) (q (w 0x18842c4839705ae 0x19fc32e877b099a 0x181c5ad858f0366 0x19761a987590ed2) (w 0x18843338397118d 0x104c2c4892105ae 0x181c5ad858f099a 0x50452244138eb2)))))) (q (q (q (q (q (w 0x199c21b887914d2 0x18ac039868d00c6 0xe5c1ce83ab0a62 0x1a143ac86070b1e) (w 0xd4e1a984130ef6 0x27f2346c2d716dd 0x1a34333843706a6 0x2d6c2c786850cba)) (q (w 0x231a1a9c7590c0e 0xbea32ec7590b1e 0x1802346c59b0b1e 0xae44d88ab711e6) (w 0x19741cb868d057a 0xedc5ad812101ea 0x4b42cd809f008a 0xcf43a6412186a6))) (q (q (w 0x109c02c83e50726 0xac1ac89a10262 0x180453480f50b36 0x163c15c89b101fa) (w 0x17dc3ac8b5b05ae 0x1141cb86070cce 0x4841a9809f0b36 0xf963ac858f13fa)) (q (w 0x4c423180f7130d 0x163c17e85610c56 0x166c04f8045076e 0x484333875906a6) (w 0x18ac0a1833881ef 0x1624266877b0756 0x1d642cd809f008a 0xce65ad860705ae)))) (q (q (q (w 0x484333842101ee 0x24c0d040f787ca 0xe441c783230312 0x134c25b852b0056) (w 0xaf414a85890b0e 0x254447d82fb0c92 0x105429e89210dde 0xedc39487690c0e)) (q (w 0x3dc0d9859b008a 0x163c04f877b16b6 0x18ac1cb80210eb2 0x1dec1ce85310756) (w 0x163c53440218eb2 0x10dc19c86668057 0x863ac80210056 0xae303896b0825))) (q (q (w 0x38c07340218042 0x1e0414c828d07f6 0x14ac1f084631242 0x192449583af0a5e) (w 0x161c25b82530722 0xaf431585310b12 0xbec100805900de 0xac3bd8021003a)) (q (w 0x3dc0d181bb0366 0x27c02283b706a6 0x2d6c2cb859b0b1e 0x1d9c39386b30c0e) (w 0x863ac87290ed2 0x14c41db89930da9 0x1dec1d5839d0c56 0x181c5ad83971662))))) (q (q (q (q (w 0x227a015c1f70eb2 0x160449084bd135e 0x6dc56282d105aa 0xac4fe40938e52) (w 0x8421787590b1e 0x1d642c789fc8057 0xe4204fc021085e 0x27c1cb80e390ae)) (q (w 0x12dc3bd85d30a62 0x1d643038597099a 0x1140158021085e 0x38a073c1a30b36) (w 0xc642238a2906de 0x2d6c2cb80f5013a 0x11401587290ed2 0x16141ee81a30b36))) (q (q (w 0x253204ec0210c0e 0x181c03183190c2a 0x18e01087590ed2 0xd9425d838316ed) (w 0x27434280630a62 0x27fc0dd842f0eb2 0x16141ee816316b6 0x18e010860701ce)) (q (w 0x2d6c30380210126 0x2744a9868481c7 0x1d6404f83ab0c56 0xa843bd40f581ce) (w 0x1ca40738a3701ea 0x19fc30380210126 0x1da45ad81b301c6 0x166c015858f116e)))) (q (q (q (w 0x166c2c788b681c7 0x1e3207ac02b01cf 0x26a07bcb5b0a7a 0x180408d812900ee) (w 0x19244d882b9006a 0x1cc07b895304a6 0xeac1ce862b0a62 0x2cc44bf877b1242)) (q (w 0x24c0228759072e 0x166c5ad86070042 0x163c4fe80f501c6 0xd6010842f0eb2) (w 0x1ce0b3816305e1 0x1dd40ba81bf0141 0x163c17d82990a72 0xac3b3829d0b2e))) (q (q (w 0x1bbc121859b008a 0x2d6c010809300e6 0x1ce0718607006a 0x2cc403bcb2d05d1) (w 0xb44039877b0127 0x1da43038b5b006a 0x1e044a58720806b 0x19fc1ee852d034e)) (q (w 0x163c03185850432 0x8439487690b36 0x1a1430384cd006a 0x133401580e7013a) (w 0x14943c040738c0e 0x1cc457889f0a72 0x8421787590b1e 0x1a6427d40738c0e))))))) (q (q (q (q (q (q (w 0x85448683770c56 0x2d6c2c7807305aa 0x1d6439487690c0e 0x1ce01a8021085e) (w 0x86c031865901ed 0x26e01a807312fe 0x28ec04ec3f50ac5 0x2d6c04d82d711b2)) (q (w 0x8421787590c0e 0x25fc10d819d15f2 0x2ada04dc03500e6 0x151c4a980530286) (w 0xa1c03186490572 0xbec17e8299057a 0x25fc10d809b0f02 0x114039877b043a))) (q (q (w 0x1d645ad859b0b1e 0x1a32031c0350056 0x81c047402b8056 0x181c2668211041a) (w 0x1802039cb5b036e 0x19b444f83650406 0x23e0db84bd1022 0xc3c1788b270765)) (q (w 0xe743158531041e 0x135404f83970756 0x26c4039877b011e 0x6dc01582bd096a) (w 0x181c5ad806303a2 0x15ac01a80210eb2 0xae0578acc8043 0x25ca01ac27d07e1)))) (q (q (q (w 0x7dc591404b8096 0x1ce1fd846280c7 0x1aa2047c5b3122d 0x8457b409b841a) (w 0x2863c98af6813f 0x27a057c3291349 0xb943d140e3837a 0xba073c8d513e6)) (q (w 0x204419402f837a 0x3d65c387568103 0x11436580e70911 0x2a0c33e40f78d92) (w 0x14d454587568237 0x4a616686108243 0x29a20bac9630ca5 0x6dc25e40e781ce))) (q (q (w 0x3f408881748313 0x152436482e10d82 0x1443c7897c82eb 0x37c4a186c90c6a) (w 0x8dc299813b0faa 0x16540ba82b9056e 0x1b1c36a82e10d82 0x3dc05f834280a3)) (q (w 0x67629e804881ef 0x37c09d80870a8e 0x152407b41a18b2a 0x1b0416b86d50342) (w 0x1b1c028817505c2 0x1462a186cb0daa 0x166c2a4881b0d91 0x150c36a86d90872))))) (q (q (q (q (w 0x1afc07e81110ca6 0x3de13282e10d82 0x3c4364857d07a1 0x5d635f89e90d7e) (w 0x14f436b85470071 0x5d409d808713e6 0x14ca0bac6bf0b2a 0x249c09d8087030a)) (q (w 0x3dc0ba813d01be 0x1afc36386c500a2 0xb8c13282e10d82 0x2c7c4aa405185ca) (w 0x166c1fe83c30912 0xb8c1de826481ef 0x129c1d9417580a2 0x274c0788272830b))) (q (q (w 0x29e42dc41a18116 0x6fe40385b8834f 0x80608c81b504e1 0x6d4040826d0575) (w 0x274c0ba8a890232 0x20602882650116 0x86e04589d31541 0x2e2410d88e1119d)) (q (w 0x37c04086fd019e 0x5d417080bf01e2 0x352040c05104ca 0x13e4110421b8006) (w 0x1c244298038843b 0xb8409e85470a7a 0x1c12121c8150b2a 0xa1c2c488ef099a)))) (q (q (q (w 0x14f421a87090e16 0x1c0c2a1870701ee 0x18e409381250a8e 0x20540678243028e) (w 0x3de2a482e10dfa 0x18f407c82b11529 0x4444e8814702fe 0x205407b880d022e)) (q (w 0x22c4e981750102 0x352040c05104ca 0x7ca026c04d104a 0x20940c080e50132) (w 0x3b40788a89037e 0x23ca06ac08b13a6 0x2e22072c9450132 0x1f9c32b860d0a92))) (q (q (w 0x3c6170817f14a2 0xb843f3853d00a5 0x61408e40f78b2a 0x3dc002808b102a) (w 0x4fc1098547102a 0x274c06a881501ca 0x39407881f281cb 0x35440a8141027e)) (q (w 0x144132808b0102 0x61437c408182ea 0x994028817505c2 0x256402840d58102) (w 0x20437c8117046e 0x1a74132817505c2 0x99404080d5010a 0x144132880d00a2)))))) (q (q (q (q (q (w 0x35617080810df2 0x3b407482010d39 0x5d404086f901aa 0x146170826500a2) (w 0x146028812d15e5 0x206185830d0729 0x3561d8833707dd 0x2482072c1671425)) (q (w 0x12b428140f185aa 0x47624081c881ef 0x13420bac3fb0aa5 0xb9c28441bf8366) (w 0x80617088ec8393 0x233201cc5ad0071 0xa6c1a04243865e 0x9963508a2884a7))) (q (q (w 0x118a139c91900a1 0x139444e428d8b62 0x1e0b68006852b 0x1320a5c14b0b8d) (w 0x4644df404d808e 0xa6617289ea82db 0x13c214dc00b0821 0x16441be42a18b6a)) (q (w 0x76173801c85e3 0xe2173c1bd05f5 0x159444240398a9a 0xa561768294861f) (w 0x13219cc5a90851 0x1fc0b6404d8006 0xd0630e801882db 0x1bc21a1c0dd1431)))) (q (q (q (w 0xb4455c43538c3a 0x9fc338437785aa 0xe0e081865e86fb 0xc3e34383c3061d) (w 0xe7650888a90ca1 0x942808b5109f9 0x1be2012c371099e 0x1fb21dbc6790212)) (q (w 0x2c04641af835e 0xdf434343e1800a 0x9be13786da87cb 0xfc6376827f0ef9) (w 0x1a0a012c0250c09 0x19c4343863106ae 0x154a1abc67d0d02 0xf9459243fd8f42))) (q (q (w 0x1c2a208c1ff15e6 0x104e4158657059a 0x10560e9817716ad 0x1dda04dc2110135) (w 0x7d2213c73f09c6 0x16414a44299312 0x12ec08e84c2895b 0x45c0188a52823b)) (q (w 0x8ac3c144d18766 0x134e39b82ab058a 0x200c278c4b709fd 0x12e40f3835489ff) (w 0x7d424b84bc83cf 0x233c27f84f903ce 0x79e04583ef1236 0x1e0a1c4c3891545))))) (q (q (q (q (w 0x2d1c39d44ff9582 0x1b6c2b686ee8a13 0x1bdc2b687288a4b 0x14b648885888a57) (w 0x8207bc21101ed 0xf4e1e985318a6e 0x62299c18303e9 0x137434f45358a8a)) (q (w 0x20bc26e86648a9b 0x13743b045658586 0x15f6271863e8ad7 0xad22c0c1030855) (w 0x2c8a015c2b90056 0x95c4ee458f8422 0xc4418684c284af 0x16a611d859b836e))) (q (q (w 0x7a18bc31f062d 0x169c2ba401f8882 0x11065ac86e4863f 0xa5455481e90089) (w 0x7a602c81a3096e 0x16b659886210431 0x12322d8c7d312b1 0x1812246c17709ca)) (q (w 0x185a2d9c4cd12e2 0xb943688af3022e 0x17fc1708703143a 0x1c0c17286d1101a) (w 0x6122dacaf305c2 0x1b442da85c7810a 0x2bcc170870305ca 0xfec2cf45b5943a)))) (q (q (q (w 0x174e53b81f28b3f 0xf0c2fbc1090859 0x18361fd886c8c0f 0x72318c0891309) (w 0x198a31ac1fd00be 0x1d1232cc779059a 0x11ec23a87670992 0xfec1f344758042)) (q (w 0xc3e187868888f7 0x10d433183d50ef1 0xfec534842f086e 0x282264c7770eaa) (w 0x840de80510c62 0x19761bc85430a8e 0x6f427284c90e91 0x1ddc03987548993))) (q (q (w 0x132407140738e92 0x11429e854300a2 0x19742a3837900a2 0x16ac3ba40e38c62) (w 0x16ae01388828993 0x90613a85430481 0x1932318c5430041 0x20c260465d8ace)) (q (w 0x13cc19c44c18006 0x12d219cc9db13fa 0x232a279c959138e 0x2e5425e466d82c6) (w 0x3bc075860a8d1b 0x5b40da899881df 0x2db43aa469b94aa 0x1a8617289e88d3f))))))))) (q (q (q (q (q (q (q (q (w 0x151c35fc3bd0f51 0x288a360c2e315e6 0x1b1609f8813123a 0x87c1d9808502a9) (w 0x27ca30bc9590c2e 0x39e09e859501ce 0x4fc30d891d0df9 0x2bcc17080510b2a)) (q (w 0x1b2e076813a8d8f 0x14f44cb80491539 0x234409e880b017e 0x4442ca8003036a) (w 0x2bc30046d98a92 0x2142ca819c8dc7 0x1b0436381110276 0x14f44cb419d95e6))) (q (q (w 0x6743a1875915d2 0x152402883790a86 0x1b8a0cecaf3027a 0x3a407689610a86) (w 0x1b64028819d017e 0x67657986c10d8e 0x1b12363c43512c9 0x1b1657980510b2a)) (q (w 0x1d242ca86c70ea9 0x67409e86450d82 0x1b0457986c50a92 0xde438d8a10833b) (w 0x7b2362caf300a2 0x4641e382bb04da 0x3b4007807f036a 0x6742b886c515e6)))) (q (q (q (w 0x150c44f8a1083db 0x144579880d06f2 0x2bcc1de86c103da 0x14744f341ed85c6) (w 0x7b43e385430e0e 0x16542b3857905c2 0x7b420982e11722 0x2ad20cec19d0ae2)) (q (w 0x1b5441a8653155a 0xb941ef85710a86 0x1a841ef41ed833a 0x2acc1ef426d85ca) (w 0x10d44f943c785ca 0xf1c1f180e7033a 0x39e579819d03da 0x620cec0591175))) (q (q (w 0x169c51941ed8a76 0x15e6041860a878f 0x6dc34682ad0655 0xcae57982fa855b) (w 0x24ea2cac1170c01 0x77a2d3c1bd102a 0x93c0b685a7137a 0x1ca43b48959096a)) (q (w 0xb944ac86d483bf 0x18022d3c2e10e0e 0x1922329c08500fe 0x2fc06f878104e6) (w 0x1dd4329813b0a7a 0x152411b874d0a8e 0xb9417186d50dde 0x169c170870715e6))))) (q (q (q (q (w 0x194c076818484e7 0x45c36a86ef0c02 0x2bcc17282e30232 0x61613982e10e0e) (w 0x169e010827395ee 0x1b540c2802103c5 0x9ce0de82728d43 0x10dc333842f07a9)) (q (w 0x78c3bd84350f06 0xf560de81850daa 0x178c203839b08c5 0x7ec15f89950b86) (w 0x9f452182f903f2 0x1dec1da8b308737 0x6f40c286d503c6 0x101c0fb8a42880f))) (q (q (w 0xf54383839b0e7a 0x10d421884330f06 0x1b543b387270d66 0x9ca1cdc1bd030a) (w 0x147a1eac6d509ce 0x131435c831f0592 0x7ec00a83270f06 0x1e041fa840303ee)) (q (w 0x243c5348a4305f2 0x78c3bd87670d66 0x6f40c286d504fa 0x19241cd83d50e7a) (w 0x151c26441e38042 0x840de86d5030a 0xe6e52284088593 0x78e0f182c90ddd)))) (q (q (q (w 0x13943ba828710f9 0x19240de87970daa 0xb2636a81e30c56 0x9cc31883850ddd) (w 0x18ac32481bd0592 0x78e3ac86d503c6 0x1a82164c02104e5 0x151c3774385837a)) (q (w 0x1dd42a2874d01a6 0x4d436a84e507ab 0x100e36a818503b2 0x101e3a68b2f0eb1) (w 0x139449844098a8a 0x25c07d44c98daa 0x167449082770172 0x18844c184cd042a))) (q (q (w 0x61420487831662 0x2c1c30085450f02 0x25e0f182f3076a 0x25c06c8a630ddd) (w 0x180420184c90f02 0x1cf417983b5160e 0x1b5427284e70eea 0xe143bd81e30eb2)) (q (w 0x26042d640978592 0x243205cc4cd1662 0x1e021c2c5ad0086 0x14e41c28783080e) (w 0x13843bd84e50eea 0x6f404b862b0c6a 0x1b5435987270ece 0x18d427287750a8a)))))) (q (q (q (q (q (w 0x1d9c0de80970c56 0x100e36a86b30e4e 0xba416b8b7d0ac1 0x26d43338a330f06) (w 0x1cf420183970762 0x18d427084e70ef6 0x1acc04b862b00be 0x6143b487670e4e)) (q (w 0x25e3ac81bd0daa 0xba60de818505f5 0x1d640de84cd0a59 0x1b540c28867072e) (w 0x7f417482bd037a 0xba601087830daa 0x25c342814103c5 0xba6174862b0807))) (q (q (w 0x78c166813d0ccd 0xbec04bc0970d0a 0x1cf41da862b03fa 0x61427084e70ef6) (w 0xb2417481bd0daa 0x100c4f0862a83c7 0xba60de86d5030a 0x155c1c24097812e)) (q (w 0x100c43387df1482 0x1e0c17482bd0042 0x1b540de81e3012e 0x12e41aa4097830a) (w 0x60c101884f072a 0x78e044822d067e 0x1e042c8897b08c5 0x1dec26e87750a72)))) (q (q (q (w 0xf341fd824a85d3 0xcdc19d83230e9a 0x18ac03e87a50726 0xeac1d383a309de) (w 0x1da439382e9072e 0x1cf42c885710e52 0x1dd429c878109be 0x1d6404b877b09ba)) (q (w 0x9ce01082730497 0x794174c91f0ca1 0x2fc3b489590bc2 0x79604b81b50016) (w 0x9e01680270765 0x18044e580a912b1 0xb604b80270e52 0x1da434d81e50d09))) (q (q (w 0xb404b80270e52 0x11c23288a4804f 0x9e04b802d004e 0x25a016c4971459) (w 0x1a1407f82c710ca 0x1c1c3c18b550cce 0x11e383878315fe 0x1a1402380590401)) (q (w 0x2142023c7070cce 0x13fc2c040a987f6 0x25c045839106b2 0x1540d440ff8cce) (w 0x1cdc21581c10076 0xde40e8803b8246 0x18ac27f80970206 0x199c16380ff0132))))) (q (q (q (q (w 0x40c39b40558f06 0x22c02a81f10346 0x199c1638b55012e 0x15602387830e0e) (w 0xe5c44b84c70f01 0x15ec26289fd030a 0x1dd43338759087e 0x6143bd8af709c6)) (q (w 0x19ba07fc6490e7a 0x2b1c07f814116ea 0x1cf433382c70eb2 0x1e0c383804700aa) (w 0x23aa023cb55037a 0x268434240ff836e 0xb7432880590272 0x25c0c2816302c2))) (q (q (w 0x3c2091c12501fa 0x6744d040f185a2 0x6a60c2888c833b 0x1a140ce81bd057a) (w 0x67604b80fd030a 0xab40c4899d1421 0x18040188183113e 0x45c08c81f503e2)) (q (w 0x6dc078819d0272 0x1622091c123012e 0x1e209cc125024e 0x174409840798ad2) (w 0x1da4049419d830a 0x14bc2c641c1857a 0x7961d8833112f2 0x1dd42a385a50ddd)))) (q (q (q (w 0x13e40f2873d09c6 0x7dc0c287290ed2 0x25c108820d1242 0x21c4297896883cb) (w 0x138c2668a410eea 0x80639487690e7a 0x21c41a582290bf9 0x1ca43b4896b12f2)) (q (w 0x84410689210402 0x7942668201812e 0x1cdc15e81c11062 0x70603c8783053a) (w 0x8a601081bd162a 0x8a403c82730f05 0x1dd426e85a6858f 0xb760de82290ef6))) (q (q (w 0x25644d7824f1241 0x192217dc097036e 0x2c44383433b8736 0x25c0c287290476) (w 0xa7e35c829e867f 0x6060bf81810071 0xd5646784990985 0x79a1cdc8d70ddd)) (q (w 0xa820f3c8af092a 0x79c29c877b1122 0x1e0c2fe833b104a 0xb242cb818513b6) (w 0x4f40fb80970116 0xb1c0d182050cce 0xb640f2820083cf 0x248416481bd099a))))))) (q (q (q (q (q (q (w 0x79604b8211041a 0x137c3bd82019246 0x81433381e70e7a 0x12d20f3c1f70592) (w 0x8a163c2cf0222 0x51c42883b307ea 0x9443c186010ca6 0x203415a8a411362)) (q (w 0x6dc12680ff004e 0x8e04b82c70cce 0x8c078812309e5 0x8341098921058e) (w 0x1652011c0970422 0x1cf43ba88150406 0x8c3bd84df09ba 0x9c40682c9036e))) (q (q (w 0x6f446b4023812e 0x1bbc32481f701e3 0x199a091c0e901ae 0x137c102877b0402) (w 0x25c09188150e7a 0x79c07e81f70592 0x51a091c0230e0e 0x1dec10981f70402)) (q (w 0x51e04b82c909be 0x1c1c09e82050ccd 0x6841cd42018046 0x80432481470e7a) (w 0x3f409186530276 0x7dc011870703ce 0x1bba011c1bd012e 0x61405f81a11112)))) (q (q (q (w 0x22c0f9816f0c92 0x1802091c0970046 0x3f408682dd045a 0x6dc38381b90346) (w 0x20520a3c0971006 0x8c04b81470246 0x70412587828247 0x48c333810300f2)) (q (w 0x165c0de81b70e0e 0x25c16488030346 0x40c11440798046 0x124c19641238346) (w 0x1e0c15e8092828f 0x1da413e833f05f2 0x192401181bd030a 0x1e439e84df0ef6))) (q (q (w 0x138c5c941e78592 0x1bba100c2c90e7a 0x1e603c820103ce 0x7ba023c147008d) (w 0x1dec3ba82fb005a 0x77c2718ac5036e 0x61439488150e7a 0xb2401180270b2e)) (q (w 0x6dc4ad4027812e 0x25c3948027022e 0x9cc02a40278046 0x4f440181a30452) (w 0x25c01180270e0e 0x27f202ac0fd00f2 0x68c0f7814709fe 0x138c3bd87750382))))) (q (q (q (q (w 0x15439e8b7509be 0x6f404b80fd0282 0x4f401182c90b2e 0x156013870700f2) (w 0x4f404b804703dd 0x138c3bd87750246 0x8c164873d09be 0x1c1c03c813d0cce)) (q (w 0x6e449a4027804e 0x25c0138803102a 0x8e02a80790046 0x4d402c88bb16f9) (w 0x217c37780d30c3a 0x1a1404b81850a8e 0xb72013c4850046 0x7c4023c1a30212))) (q (q (w 0x9c0118685012e 0xa44d6886880ab 0x1e640488bb1442 0x7a41c589010a05) (w 0x48c02384c28247 0x1bbc03c870700aa 0x8c3428097030a 0x1dec271873d113e)) (q (w 0xb24013877509ba 0x2c3401c8780808f 0x138c39e80470a7a 0xb2404b80270eea) (w 0x151c0ce86ee804f 0x782023c0230d0a 0x61417e827b050a 0x1560de802703ee)))) (q (q (q (w 0x13342c280ff1061 0x6144d040ff83ca 0x2482091c0230d0a 0x25c106821101fe) (w 0x267207fc2bd004e 0x180444f84bd0062 0xf0408983b3090a 0x199c27481b7096a)) (q (w 0x276c16686b90e0e 0x6a415e80ff0f06 0x6f40e887670d66 0x25c27581f70592) (w 0x18402c873d004e 0x18ac01186850246 0x15401380970426 0x1374023877480ab))) (q (q (w 0x11e16480550ef6 0x25c0e584b516f9 0x3f401380230d0a 0x13741ea4055808e) (w 0x3fe01186850592 0x11c01181090d09 0x6dc4cc84b48247 0x84449081230e0e)) (q (w 0x9c04b80ff0ef6 0x9e02a804701fa 0xaec12782e91241 0x1a1404b81b7096a) (w 0x15402380fd0046 0x8c3428b7d004e 0x60c2ec4023808e 0x8e0118758804f)))))) (q (q (q (q (q (w 0x8a023c1bd1389 0x10e42c040558a82 0x3fe29f8022812f 0x48e087810d02a5) (w 0x175a0a3c4351135 0x8a0c2c4310866 0x15f4322419d8a6e 0x70635a80228353)) (q (w 0x18630c80610dc1 0x77e32380c70dd9 0x78632180c71539 0x77e3ab81df0911) (w 0x7020f2c53f0041 0x144c01141c18a82 0x7a61bd858283cf 0x8427c87b10ef9))) (q (q (w 0x256c23885410312 0x1443bb872d036e 0x2241c9800506f2 0x8720f8c1bd067a) (w 0x11c404c84bd039a 0xc08f88030fee 0xcf40448393000a 0x1d6c0a38784823f)) (q (w 0x12dc09281270b12 0x3f4384811f10a6 0xcf4044839506b2 0x1442bf411f83e2) (w 0x1444c7868706f2 0x26c415e81bd06f2 0x1d3a0a3c11701fa 0x1514343804d06a6)))) (q (q (q (w 0x3f410181590c16 0x182c0718352809b 0x13407e83e30436 0x150c44f8a20839b) (w 0x1d3a0f8c04f0982 0x7c4305811f039a 0x4d4343404d809a 0xde402880590116)) (q (w 0xde4028898e823f 0x73608f81bd057a 0x13743be88430019 0x20943bb872d0eda) (w 0x18c41bc805115ee 0xaca006c1bd039a 0x2243058147046e 0x360e6800d0106))) (q (q (w 0x14408f89cf03e9 0x88c00686f106f2 0xad2041c1cd0566 0x7341bc80511102) (w 0x360b7800d0de2 0x3431e857903e9 0x1fda006c083028e 0x137404f4083823e)) (q (w 0x8f41bc80510eee 0x51c0f782110efa 0x1fdc28780890c16 0x34c439411f837a) (w 0x20c08f85470de2 0x20e3fb808b0d0e 0x26d415382d70cd1 0x3ec1fa875b14d2))))) (q (q (q (q (w 0xde402880c30c96 0x272c13181bd014e 0x1cb44d882bb0446 0x164507837900a2) (w 0x6540b7808b0d0e 0x1fdc044860b028e 0x20c0bc86f10a1e 0x34069874e8107)) (q (w 0x72c34387ed0a8a 0x272c54b86f1102a 0x26c415d899b046e 0x1cb4002800b028e) (w 0x2240ae400d8106 0x2a5c0e587f51616 0x20c396899b0572 0x340264083801a))) (q (q (w 0x231c3ad404d8106 0xc43348393072e 0x2a340ac811103ea 0x34041804d0d0e) (w 0x23c3be400d837a 0x7bc038809b0c5a 0xae415e82bb03ea 0x1db44cd816d0d0e)) (q (w 0x2394069887a809b 0x5b417786870e7e 0x18b4378876d1336 0xc0c38191107a) (w 0x136006804d11a2 0x22ea038c1f703dd 0xaf444681ef0052 0x234415c86f105de)))) (q (q (q (w 0x1fdc54b4029837a 0x1f4c0148085140e 0xaec4cd82b9009a 0x21436540298e5a) (w 0x5fc038832b009b 0x1401482bd0832 0x2bda038c2b9037a 0x840de800d084e)) (q (w 0x8dc37882e30052 0x2ba038c0710c16 0xa24406874f017e 0x3439f89cd15e6) (w 0xa403880230eee 0xa40068427013e 0x2a5a014c2bb037a 0x1c64cd82b905aa))) (q (q (w 0x20e0de80e71159 0x624538848f0a09 0x137c3be884d0fb2 0x72c0e781ef0106) (w 0x23e006873f0572 0x2a5a04dc5670f09 0x6dc4cd86511436 0x2a5c0478784815f)) (q (w 0x6dc4cd802900e2 0xf842a3841880e3 0x1bc4171809e811f 0xaec396808f0c2e) (w 0x5f429f80af0572 0x83c22d877d09be 0x1cfc0388029135e 0x1c60de81b7001a)))))))) (q (q (q (q (q (q (q (w 0x3f402c89a10d0d 0x2140ac408f80e2 0x2bcc038808f013f 0x8a047c071013e) (w 0xa0423c409f847a 0x39e0de8938815f 0x2a9208fc2c50d69 0x6f458a4147841a)) (q (w 0x5b617685ec82b3 0x208a0bcc8170045 0x20842a94187837a 0x7362a180228323) (w 0x8a0e7c2330045 0x146401141f18a52 0x81623780228403 0x8a10dc7d30045))) (q (q (w 0x145c01142298a2a 0x8ce0de82fc845b 0x8a11bc1bd05ed 0x6f42aa423d8a4e) (w 0x9360de85508497 0x27f2127c1bd0ae9 0x141c2a54251837a 0xa060de87e884e7)) (q (w 0x25b2142c507113d 0x6f444c42b38a0e 0xb2628389cc858f 0x2c216ec5070795) (w 0x141c3e540b18a0e 0xbb6283890c85d3 0x8a177c5070ee1 0x141c4ff42f79406)))) (q (q (q (w 0xbee0de88c685f3 0x1902135c26b0045 0x6f43cb42fd837a 0xcee2838a248657) (w 0xd9a19ec1bd06d5 0x6f4225433f837a 0x3160de80c486a7 0x2d521b3c50716d5)) (q (w 0x6f4029436b8a0e 0x8e6283823880a7 0x1a62024c1bd0091 0x6f43d6437b837a) (w 0xe660de83988737 0x276200ec1bd0039 0x141c3c643a3837a 0xf2e0de88da8783))) (q (q (w 0x25f214cc1bd0531 0x6f411d43d5837a 0xa6e283829a8477 0x821a4c1bd0691) (w 0x141c2f040218a0e 0x39628380e487c3 0x1492201c1bd0b51 0x141c26944078a0e)) (q (w 0x1066283852a8813 0x17200fc01f0045 0x6f4039405d837a 0x2860de80a080e7) (w 0xe1219cc1bd0671 0x141c23a43858a0e 0x10ce2d880228857 0x2ca21cc50716fd))))) (q (q (q (q (w 0x6f414f40b38a0e 0xa7e2838354837b 0x8a0f0c50703c1 0x141c0c8402383d2) (w 0x2d7c13f83d28323 0xd563e0870483d3 0xd84290856b0645 0x1d6a08ec78b023a)) (q (w 0xb8c2f6443f886e 0x1f3404c821c8897 0x22ec508818907de 0x11c420e803102f6) (w 0x17b220ec0850006 0x8c450844638f16 0x107408b811902ae 0x166c1f0843288cb))) (q (q (w 0x96c232841d036e 0x119440a89c8883b 0xef220ec41d01d6 0xcd220ec41d0a92) (w 0x1074144880d00fe 0x6e44cf428988ca 0x202a19ac00300fe 0x135c52e410f821e)) (q (w 0x10760b585890b0e 0x142232c1090555 0x152237c2e114ce 0x173a058c3f30162) (w 0x61c36d44758d7e 0x11d411a83a288f3 0x106020893e846b 0x89223ac42f04a1)))) (q (q (q (w 0x13741d142258426 0x124e27185ec891f 0xbb220dc0ff0835 0xb5417c449585b6) (w 0xa142d9449982ce 0xde416d84d905ee 0x565578539002a 0x782264ca3b0e2d)) (q (w 0x102c20780191476 0x110c00a83f50992 0x96c17b8aaf085e 0x5616d84d902d2) (w 0x122c27e41e1892a 0x13941bd873f0662 0x1ddc3ad862d15ca 0x22bc0bc84690b5e))) (q (q (w 0x8541068b4f07be 0x96c04987b503ee 0x540b4816102ce 0x7842c4842f003e) (w 0x1fb200ac4d905b6 0x112a00fc161035a 0x285438141798042 0x139451683de83c3)) (q (w 0x96c0bc81e1042b 0xfa43314179850a 0x5412d8215172e 0x5e20f0c179050a) (w 0xbb20bcc1e1030e 0x20043eb41e18a72 0x146c2c1842f04a2 0x8561cb84690a1a)))))) (q (q (q (q (q (w 0x22ba1bdc2e30a9d 0x17ec0e38043042a 0x96c14e822b03c2 0x840bc801509b2) (w 0x9bc455404385c6 0x126417682bd0086 0x136417181790a72 0x40c334404384b6)) (q (w 0x674021841a8207 0x3fc12141798086 0x10c18c82f706e6 0x16242c283dd088e) (w 0x5426c81790396 0x10e15e8280802b 0x1a0bcc3c3106d 0x137c3824197832e))) (q (q (w 0x78628e82c6838f 0x8563ae8a6f04a1 0x1bb2163c99714c1 0x46416442f789be) (w 0x1c14473866486e7 0x106e04285328817 0x2842225c27d0655 0xa9c3ad448b82ae)) (q (w 0xf7e2a383de854f 0x2af224acb431155 0x54424081171336 0x125c0db859b0312) (w 0x151c1b9817d0306 0xb8c13f823682a3 0x6dc0fb89b1057a 0x106c045848b011e)))) (q (q (q (w 0xdcc40481b70766 0x5442a383bd0a72 0x153c379415187be 0x8de1d1819c82fb) (w 0x2721b9cbad1475 0x11fc4558a3b04ee 0x16143fc842f057a 0x2763a984810906)) (q (w 0x120c2c282bd0929 0x5a40b581650902 0x15241b943df813a 0x1fe4217809d07be) (w 0x5a40b581650ea6 0x6243588700813b 0x1394539804503ee 0xc8418e847d023a))) (q (q (w 0x1af43a9871d0902 0x5940b48ae3013a 0x14e411b837382d6 0xc7c12480ae846f) (w 0x1174200819f100a 0x1a945c182ef1282 0x59404e86bd0e32 0xe9c3b6816b02d2)) (q (w 0x1d4c1cb832f0eca 0x1545d68696815f 0x27435e8ae3015e 0x8dc0b5816902ca) (w 0x18342e540af8ea6 0x5940b58545033f 0x8dc3b6875302d2 0x1d4c02a819e8493))))) (q (q (q (q (w 0x5ac0b282370eda 0x128c126419f82d2 0x15243748b43037a 0x10f43a384050bca) (w 0x230c30684af0876 0x924571819f05de 0x1d4c38c86a508e6 0x8dc3b6809d0d7a)) (q (w 0x67e0b4816b02ca 0x3fc0e680af0dd1 0x70a057c19f0746 0x47407f8545175a) (w 0xc8418e847d0eca 0x59435e87530e3a 0x4763b6816b02d2 0x5a40b58bad10d9))) (q (q (w 0x47427e839702ca 0x1d4c3b6848108fe 0x67e1b980ae823b 0x2bc0cf85450239) (w 0x114a04ec09d046e 0x152457185cb175a 0x287c0e685470a7a 0x5940b5809d00a2)) (q (w 0xfec150409d82d2 0xd8c2ff40af84fe 0x1e7c381411d89ca 0x5a63c382e682cb) (w 0x1de20b5cba50f09 0x67e3bb8755165e 0x6f63118a5b04a1 0xc8a0e1c435063d)))) (q (q (q (w 0x2742064237813a 0x4604e80108493 0x103a126c09d0849 0x2744bc42ef813a) (w 0xc7e04e86a8863b 0x4ca190c09d0661 0x27433f4133813a 0x1e04e80068647)) (q (w 0xeba197c09d120d 0x27427d4331813a 0xdce04e8abc86c7 0x9218bc09d062d) (w 0x27403b4025813a 0xe9e04e85d280ef 0x65a049c09d0125 0x15400c409d813a))) (q (q (w 0xebe2728a48832f 0xf7e38880d30951 0x14e439583fb0e29 0xc0c2a2871107ce) (w 0xc24450440d860e 0xf7c33a440f860e 0x106e21a863287bf 0x24a212c2c50a9d)) (q (w 0x8cc2a781f7057a 0x84450443b84fe 0x17da21ec3070612 0x11ea22ec307060a) (w 0x1cac38a83070606 0x15bc22e4473833a 0x154239871088bb 0x10b458e867488e7))))))) (q (q (q (q (w 0x10f4239442d88ba 0xfbc24d83b2887b 0xc041cd445d8116 0x10f621e86f5036e) (w 0x1e438684e30701 0xc14181818909f2 0x1e61cb82850e3e 0x62618383050859)) (q (w 0xc0c21e848d0d85 0x10b6206871f0612 0x1c7c18483030919 0x154388443d881a) (w 0x140c33a845900f2 0x22ec480880300b2 0x1e60db840d04b6 0xf7a239c4f914c9))) (q (q (w 0x11cc12d853b08ba 0x1e4108827f0e56 0x10b421e86c3036e 0x146c2b3850a80f3) (w 0x18ec1778563033a 0x133c13f827d0e56 0xc043ef84fd0e5e 0x10b413b83070612)) (q (w 0xc24181891285df 0xc06206871f09c6 0xc0c18088f505dd 0x103438f84e3060a) (w 0x67203cc0790e1a 0x1e429886f5081e 0x1e413f872a80f3 0x5b203cc2e3085a)))) (w 0x8403c872309c2 0xbbe0ce816d8d86 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(3,810744151738220686),(6,9150517408498885935224),(8,98967590600851),(10,139104395567159),(12,14362787926),(14,272377034223460442559754788878),(15,8486344547104082747565),(16,1007731),(17,1139540462862155890),(18,1139543212044173492),(19,1040434330005020807),(20,74961887160650264221007992),(21,6936818038314202529935),(22,1085494515534766247),(23,8188182575),(25,7305734908138730094727),(26,30239925461017),(28,1035928528602734689),(29,2474681776188999659203928877383697),(32,4501523515772778962955),(33,12684058672),(34,11677450286),(35,4026982425),(36,9150620989089882620001),(37,14027415695),(38,824254949747802247),(40,639039),(41,9150666050926625734753),(42,1761394),(46,66523607801873),(48,7600878292668978028559),(49,1139543212379414577),(56,1116995523670392952),(57,1117019165787209808),(59,1139543210903175344),(60,16173785143),(64,13893132430),(65,1024110),(71,1116995523670302840),(73,139104395690160),(74,1135009367189028922),(75,563017028597145629),(77,138555109105784),(78,1049437680969285774),(79,842266599142613106),(80,1080990366084055102),(81,963870386419859479),(82,282270278373146871828672757766),(84,563016480385064989),(87,36876702119272117585821751),(88,8154433776309922652310),(89,950359589014364275),(90,64383048328715367900954771),(92,9335137989767468531856),(98,436896996771749913),(100,117570471175457090184601610),(103,14362820694),(106,8892371088854870253727),(109,9335137993064728445102),(113,963884132261617799),(114,9334894774494520754291),(115,67077793243198),(119,9150553421901131235448),(120,3691380761),(121,963870386017198219),(122,1080981568514555993),(123,1121528812326477993),(124,12416393279),(127,1892466),(128,1116978477548167195),(129,1116978477548396571),(135,788217356501565579),(141,138549069062174),(142,69520872494198690998509615),(143,563013179299782682),(144,131955220938833),(145,7158106903557298151558),(148,702640715096104976),(152,34086941048854),(153,626470506366937841476809498769),(154,34086941016078),(155,279240221072211982),(156,139104059891867),(163,132502896615590),(164,80273610948643),(165,30225064158939170161885194),(166,67077927485475),(168,8523238029752802369582),(169,873792345753075846),(170,873796743799586950),(171,124804368777350),(172,8188182587),(173,873791246241448070),(174,873793445264703622),(175,873797843311214726),(178,1035930175721955350),(180,1080959577744719932),(181,1135043459901522009),(182,95665229684791),(184,563016481593065531),(186,544999333096513592),(188,98531697509144777277947976),(190,9297978736459637047356),(192,824254950284402785),(194,14315123814493904764994),(195,7718420539),(196,7637740258922104119355),(199,304563475724576740967501283359),(200,5111781300643850835637586866323512),(201,123314123386405015691821122),(203,12214747222),(206,2039922),(207,1135043460975083607),(208,932345739924988055),(210,13557440685),(211,4665484109743848984188945919827994),(212,1035941174194331672),(213,127005807804470),(215,8486322025807343886504),(216,569517102945257196904988704902),(222,138548129431568),(223,132506319282349),(224,968306909193363482),(225,563017031416119393),(227,1080966172600033338),(228,47830836396057),(230,1499250),(231,102816485367922),(233,138553901146214),(239,72542264476330953554985047),(240,4612231017210057252889),(241,127007485976711),(242,1892475),(243,16443531378),(244,102266796204089),(246,16711598166),(248,139104664068210),(256,1099002567986659442),(257,1040445325121503367),(258,15504007282),(259,1139540460647653546),(266,1135020365459718236),(267,1085494517682217105),(269,7158178972145177116786),(270,8744698040578771058832),(271,96218408804491),(274,9187564030580252598417),(276,134705409581170),(278,15235178610),(279,4612235524110098899003),(280,7637740263871517638790),(281,4161208368),(282,119309226369078),(283,116561924391106),(284,76473708761177622731669619),(285,873801143791632440),(286,139104664330354),(287,76473450389656556132491435),(288,56221839838157080735432850),(289,9150670557827942711496),(291,1139543212044017839),(292,7933045819780329840787),(293,66527433523256),(294,1139543211440177346),(295,563017031416119388),(296,6510313552),(297,8486466158589753508040),(298,1080966727188471920),(299,139102986379445),(306,9335115465721481019580),(308,842274847426166938),(309,1080950779638833182),(310,11677876287),(311,1116994974383554617),(312,842273747041992855),(313,1117019165787865203),(320,4027015216),(322,15436898419),(324,118210050777247),(325,121509860958363),(326,62128917250128),(328,1080966172666748955),(329,100065759461436),(330,463901001343385614),(331,14429921343),(332,1116992772810178607),(333,6899902026121064046707),(335,62569364437886242936578163),(336,4501514514075243495480),(338,1116992773615460380),(339,138555109081181),(340,391856601981771793),(341,549471593488007194),(342,1135039062660833455),(345,9335169523761758765171),(355,9150548914450796830742),(356,6899902034917157068915),(366,9150688572223633391731),(371,4161241136),(372,1139547057717354611),(373,3959676942),(374,9335169526508390031475),(375,136900875149367),(376,4501505506876257329178),(377,132505043869835),(378,66524144853009),(379,1080963973576777782),(380,9335169523759611019379),(381,6510215197),(382,1116992773749702686),(383,932332544376094865),(391,76171476932414166826106910),(393,14499591248083033849922),(395,9187564033879190380738),(396,14832705692),(398,1139532215182966941),(399,98968060395688),(400,1085484072456282306),(401,98967590625448),(403,1085497266461343889),(405,3758481425),(406,139104396050608),(407,6899893026069574566044),(408,954878033860771985),(409,12027736546106405347334),(410,1035927981598695563),(412,563012082338594875),(413,69520835470089108868227118),(414,20771662175346898744834332367579054146),(415,67076719484954),(416,963870379506655258),(417,788217356300263559),(419,680106769611423799),(420,66526963794007),(421,132506990485703),(422,9298239983722609852550),(424,67074169061405),(425,9150665977802995195921),(426,1080966175620202557),(427,74962256289190369874346014),(429,623991297536010052495511093277),(430,66524614721592),(431,563017031415726109),(433,9335174030109091315790),(434,121509860958346),(435,9298275991626827169852),(436,113813211979918),(437,138550948356211),(438,873801136208281617),(440,15168282794),(441,98967590600871),(442,1135039061385666699),(443,1139535512979595432),(445,8120664119),(446,819742001720664094),(448,495439944778072134),(449,85768349900827),(450,76473708761167726321467507),(451,495439394686681102),(452,8892348571956647878833),(460,6510207053),(461,7158178969948300755000),(462,1017926778034184361),(464,1040418383730794526),(465,7718420542),(467,74962293209700666021634190),(471,711631420736790558),(473,102816082608270),(475,927843788423544859),(477,995410430440046736),(478,100067303481398),(479,103366643605651),(480,6936818044912748806259),(483,8389402704),(485,3959881757),(487,66528037232687),(488,83020846137431),(489,12483256440),(490,53332153073689),(491,8375664084311025746090),(492,842259452384034912),(493,68311208714765065155330182),(495,117658347921463),(496,6899902032168378056819),(498,1116992773749678110),(499,48384350765126),(500,517946396431851546),(501,8892321535513731235894),(502,47834259308566),(503,936862535235526815),(504,1117024661197946937),(507,52895744046473987563675674),(510,614090800643080691842254905400),(513,102816081756216),(515,837769594504372278),(516,76166828159222019569041434),(517,8855274910680699641938),(518,1892419),(520,9150404802561121312798),(521,138550948626493),(522,9298194941127722131495),(523,124807925784691),(524,107214866964595),(525,563003285238669343),(526,76473450412170705508991157),(530,563016478036025399),(531,1117019165250486383),(532,62569069307998211073687698),(533,14362239077),(537,58639802121807688792850546),(540,1103484175300837491),(541,1139543204996562999),(543,136347495669789),(544,819742000043188250),(546,16913244361),(548,391843957598109727),(549,30239724085265),(550,66526963687497),(551,4464634536726706446361),(552,63228093325386),(553,517970587902730319),(554,63227824889926),(555,4464548965584940433487),(556,47832447049742),(557,1085494515534741673),(559,47832715681823),(560,8855279415932480438384),(561,1080990368231538750),(562,549471593488007199),(563,8855473063568490938479),(565,23757373539),(566,23757471843),(567,8486340006664909545535),(568,1859799),(570,14831853648),(571,1035941176476033082),(572,837769593967460406),(580,517967289367846934),(583,63229502742590),(584,8597119600884155211944),(585,67077122154558),(594,1139543210433405103),(595,56524034363536646295699598),(598,644071375254183978),(599,6510280784),(600,1117020816129196200),(601,9150666052577034363022),(602,103366643802266),(607,139102986346675),(608,8486434621845811880075),(611,544988885387018265),(613,53331280486429),(616,492756659374724916684545671246),(621,544983388365709337),(630,15168258157),(632,1085495067169652907),(634,117269494288329120636485649),(644,8855473096552094556231),(657,3800470679781707800623),(664,2039931),(666,15503638614),(678,1035907086716624945),(681,544999333096521784),(684,4243142982560129671193),(685,14831853656),(686,927841586246377526),(687,14026547292),(690,72544035516906956923576379),(699,9297978736457355091994),(711,1139543212379463849),(713,517946396499173398),(716,517946396499173414),(717,13087760559),(718,8892393607397393285176),(719,114907086069847),(720,4612235524110098858013),(721,4464630027627574779929),(725,114363102060679),(727,8120623152),(729,1139543212044296398),(730,126453904359487),(731,14351864145614343323654),(732,8486466158039661658246),(733,14315123789751604543522),(734,563017027590438943),(735,14942159955973048975366),(736,15089733908562725388294),(737,15089887040847405711394),(738,34760712756848120325087279),(739,6899906538517120073863),(740,14610325770565971460142),(742,14462751817976295047214),(746,124258706907275),(747,14315123807345938333762),(749,4612235521360111566877),(750,932332544376094855),(751,3187043),(755,3187015),(757,2068998919981883390543564107759622),(758,8188182590),(759,8855364996965891448886),(760,968387730009702535),(761,3252579),(762,711649014735487006),(767,1035908187906162790),(769,1080944184179867760),(770,1139543212044173516),(771,4501523515776000548895),(772,837749804301860987),(773,1116972981198831736),(774,66526963753040),(777,846779546028318867),(778,2040035),(782,47832447049754),(783,126457662529583),(784,139104395853993),(786,138548934877277),(792,1499259),(808,102816082632846),(812,1135033560404377661),(814,138548666654744),(816,810742502202245148),(822,131953543487632),(837,549472143847866410),(838,1135039062660849834),(840,819735405792378934),(842,837749804301860922),(843,8389402712),(846,927821796849270862),(847,1035911484024758359),(849,139104597450972),(851,27112915043),(854,58639802126322834567553158),(856,68725986779184),(858,517946946456313882),(862,1135006073687965820),(863,100066228953142),(870,7583760431),(871,1085463728806281351),(873,62128917282833),(893,1117010367815032890),(920,1134987379708313724),(923,549472143847800858),(963,131953073455153),(964,508960089509019718),(965,131956832059503),(968,113813011112078),(969,131956831797359),(970,1135033563760001135),(972,4058747620858488348719),(973,1117019161626460249),(974,7158178969948368552070),(976,1117024659184681049),(979,102261024088091),(981,2080555022),(983,8855148803293056737310),(985,66524144877606),(986,1933507),(987,1085463728604979342),(989,8855473083357954695207),(990,1080949679992873053),(991,436896996570619935),(993,355818458577100826),(994,68727195156542),(996,139104060407989),(998,130303873360014),(999,1117024655426117679),(1000,76473708761179822694613180),(1007,139104396050640),(1008,139104396001482),(1010,963850593868234838),(1011,716157561896435770),(1013,16912957563),(1015,74959009283906837427200087),(1016,80273610948704),(1017,7896026205551488917518),(1019,96218677321870),(1022,1117010367546597430),(1024,136351656443961),(1025,932341891634380959),(1026,563016481593065532),(1028,102816149790886),(1030,842269348257251467),(1034,932341340804694166),(1036,968388282987126926),(1037,549502382632525850),(1039,1035945575462789254),(1043,1035941174596984862),(1044,111608819581010),(1046,563017031751680062),(1051,98531217830747915955060808),(1055,4058499894839288782862),(1058,819754099772031030),(1059,810743601982406719),(1060,6973711533054597242934),(1061,16912711773),(1063,1040445877024571527),(1065,102265051635847),(1066,833263249520951440),(1068,1121528812259319953),(1070,136352528539703),(1071,7651246166),(1072,102816753819802),(1073,1085481323139809415),(1077,9298275992726473170974),(1079,752161617823416390),(1082,8053899350),(1083,16710942806),(1087,7651115062),(1091,4464503913093844484121),(1093,7600878300365559554063),(1096,136351656902713),(1097,68726859505726),(1098,136349642858551),(1105,68727597850653),(1106,15167873163),(1107,68727597391927),(1108,15167774859),(1109,4161241144),(1111,139104396001450),(1112,132506319446221),(1113,96216797241383),(1116,436896997308817433),(1117,102816149790862),(1118,136353871036473),(1119,927844339857875103),(1120,96218878623886),(1122,68725986902042),(1124,936862535503962271),(1127,932356186829086879),(1129,25840603807761),(1130,95667712679960),(1134,8254881848),(1135,139102986281117),(1137,8188207151),(1139,53331817357341),(1140,6510280733),(1148,139103389212877),(1150,4058747614811778531342),(1153,797232803033186448),(1154,837755296758882326),(1157,8338775100862745526428),(1161,1049399193229869126),(1162,837770144125821017),(1170,544997684231815238),(1174,1117010367009726510),(1177,68723436568605),(1182,76473450443706893184426066),(1183,549502382296875034),(1187,4462635249165255837419295248351370),(1194,549492487027834906),(1195,1017924578943811722),(1196,102816284008602),(1197,7158129430352400441490),(1198,1103448986633388114),(1199,68727597703193),(1200,824246153117778006),(1205,139104395952309),(1207,1139514622124294240),(1217,1139547061341593814),(1224,14315123789751940145186),(1227,136353804386393),(1229,102816485294234),(1231,8486322025257252274310),(1232,34086941048846),(1234,63227757641750),(1239,1040428282691272873),(1240,103366643761299),(1241,8486344547104015368326),(1242,34086941073422),(1243,968388282986668167),(1244,131955220668463),(1248,1116992772810154000),(1249,83569326628919),(1257,113812541137055),(1259,563017031415988284),(1261,8389091376),(1263,1040445877024710791),(1266,1121528814205788361),(1272,9335137963375833579550),(1274,111608148492375),(1275,837768498281513018),(1282,3800466176182080364561),(1284,9335169526511208620205),(1285,698125016411553834),(1288,1017926778034184330),(1290,139103389049005),(1291,139103388950701),(1293,842269349196808334),(1296,124258371461295),(1299,8892141388779454971934),(1302,132506319184045),(1303,138549069307934),(1307,1139547610761617589),(1309,6510313560),(1311,549502383035179058),(1312,139104597450940),(1315,4058499894839288782865),(1317,6899911046515867771027),(1319,3800466176732373311510),(1325,1134986277444886544),(1327,53330273763357),(1328,63227824889878),(1338,8855369493972610318385),(1341,9187577554574280925337),(1342,62871780211585455974137882),(1345,1134993974026280990),(1346,9335137993064527020204),(1347,1085481323139948679),(1350,932341339932188702),(1354,6789226075725204021383),(1355,1116991675178483832),(1357,1035945575932354699),(1363,7600770212331275804806),(1365,517967839056322615),(1367,1139543211641249949),(1368,563016481660272696),(1370,100616991866926),(1371,86871888846983),(1372,124806650757288),(1377,7490224873471770607772),(1378,873801694353686703),(1386,517967289300475929),(1393,1035926881885814886),(1394,9150620988537844391975),(1395,1085495067438088337),(1399,36573806464468972835561497),(1401,1294399),(1408,9597050911),(1414,932345739992227975),(1416,8389091384),(1424,1134993971475775518),(1425,1139543212379472041),(1426,62126568177712),(1430,139104395796656),(1431,68727597703255),(1432,139104395854000),(1434,102265185853575),(1435,1135007168165773366),(1436,837769589873172507),(1438,544992736026746935),(1440,1117005969499996217),(1441,9150404814659709632569),(1449,102265185591326),(1451,138550679920694),(1455,102266796204086),(1457,9150422813660022513722),(1458,9298122867041077305433),(1459,9298275991627162722397),(1465,1135009369000501275),(1469,131953878589552),(1475,8855401009271242760281),(1476,7896044216647773003834),(1477,4612231017210728382493),(1478,131953677680751),(1479,563016481592795165),(1484,7158178974346951868550),(1487,126457662529632),(1488,1080990366889271354),(1491,8707800065326412341423),(1492,131956831281248),(1493,770182610516664370),(1495,1117024663345430617),(1496,1116994970424639603),(1497,896282853884354658),(1498,1117024664419237999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574920 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c8c18483031249 0x3fc38f430180f2 0x5b4177872b0602 0xbbe2b785ec82db) (w 0x15bc1f680bf0311 0xeca0c4c3070606 0xc0c0c486f510de 0x1c8c38f84dd0612)) (q (w 0x22c02a871100f2 0x5b602a83df02da 0x14403c848f0e45 0x5b638f816d06f2) (w 0xc1418187890e29 0x5b438680790e46 0xc0c1f34079881a 0x14f4395416d860e))) (q (q (w 0x1e436e816d07f6 0x5b42a4871082db 0x1e638a80790dba 0xc2c19b8361046d) (w 0x19c08389a082db 0x286c4cd800680cf 0x2d20c4c1b70ca2 0xed44db40b58792)) (q (w 0x5860b081ae8603 0x4da0d7c7fd166d 0x165c03783870846 0x8563128214826f) (w 0x1bb43be84250e09 0x74405043038efe 0xc1e0ec8232860b 0x1bb4184c0d30a69)))) (q (q (q (w 0xfc40178307026a 0x6c2f54337860a 0xfb41fc803d020a 0xf0c53081350262) (w 0x34c530401b80f2 0xe1e2d9896a826b 0xb8c17085490db5 0x14f417086fa8793)) (q (w 0x1b6c1e480cf08de 0x1b6c0e682e105c6 0x1b6c2a382e305c2 0x22ba170c2e305c2) (w 0x24b422941bb8376 0x1b24028826d0a7a 0x151c17286d10a92 0xf263f7845284db))) (q (q (w 0x14f404780390fe1 0xb84525880d0a8e 0xf7e1368af3010a 0xb840fa82b104e9) (w 0x2bcc1ef813b04da 0xb8457983df094e 0x1fbc53042b184da 0x292c13881b512c2)) (q (w 0x3b405f82e104da 0x14f40e68af301be 0xf242ff41b58562 0x14f40da811912c2) (w 0xac407680df039a 0x1442a3826d1496 0x28420dac2e115e6 0x2bcc08c8485050a))))) (q (q (q (q (w 0x734028837905c2 0xb941ff8ab484db 0x114c0da80f911aa 0x9b6028826d039a) (w 0x2bcc07685470b69 0x4642a385fe81db 0x3b457982e1022e 0x25842e340ed84da)) (q (w 0x45c07686c90fca 0xa5c17082e50232 0x2bca076c1b515e6 0x4ea026c0ed009a) (w 0xaea136caf301da 0x9b407482670f3a 0x13438980ed05c2 0x6d414b82e50d92))) (q (q (w 0x1fc1ed426795e6 0x121414280ed04ce 0xb8417286c9009a 0x73457981b5052e) (w 0x6d414b85470e92 0x1fe0db82e0809b 0x1441bc833b0399 0x1b5a028c2e5009a)) (q (w 0x14442383ff051e 0x235402682e10366 0x1fc17281b501f2 0x6d4170854710c2) (w 0x6d4170826901da 0x2bcc17186bf01da 0x17b2028c493009b 0x11a4489407f809a)))) (q (q (q (w 0x3e6090860c81db 0x622012c3870049 0x116430e805901fa 0x97e026825e836b) (w 0xf02133c04d1369 0x1fa0d9c2d30366 0xff43ab426989ca 0x2ebc51d426d8efa)) (q (w 0xa3e2a3878a84e3 0xd4a14bc04d08c5 0x1d5c31487bd033a 0x5a2158c141027a) (w 0x3fc3c94169902a 0x28ec29c8bae85a7 0x1e4c09e87570f7a 0xb8602680210bda))) (q (q (w 0xac617082b10e95 0x1d5c09087bd04a1 0xb8640a8141027a 0xb82158c0d70562) (w 0x8405042e181ae 0xb8402680550a8a 0xf0c20540a18562 0x1ef448a8a3a8563)) (q (w 0x43429e87570efa 0xb8600280a108c2 0x28408687bd0ead 0x3f41aa81c085c7) (w 0x43400284610e0a 0xb84376874b0142 0xb860d18a748383 0xac43ab819d04e1)))))) (q (q (q (q (q (w 0x1423081c107c6 0x1d5c17180a1021a 0x7062a2878a8143 0x28ea138c3d50c8d) (w 0x1ef43ab819d0f42 0x146c13642b18eae 0x16e425c8201033a 0x2b405580eb04fa)) (q (w 0x267c158810d102a 0x1e2c04581cd0dda 0x284323800501fe 0x4841ea40ad85a6) (w 0x4863a58647027e 0x80608683d11029 0xea427a85e7106d 0x28ec21883d500f2))) (q (q (w 0x18a4100804509ca 0x2e1c1e186470ec6 0x2b409083790e96 0x1d5c09f804d0142) (w 0x45c17f828e8243 0x122420581df017e 0xf0c050875701ea 0x2b609080ad0e96)) (q (w 0x5a2100c2551719 0x8041aa828f009a 0x3a609080ad01d2 0x1bb40b4c27d0795) (w 0x9f4009836c8403 0x1bb433282010e0a 0x2b4314812101d2 0x3a602680a10c8e)))) (q (q (q (w 0x165c17382e10e6d 0x1bb41478355009a 0x3f4230870502d2 0x48433280ad01d2) (w 0x2b60508647000a 0x70405640e98a92 0x4fc40a87868243 0xf2c1198665021a)) (q (w 0x9f409080ad01d6 0x28432380e90dda 0x15143c940e9809a 0x1c12056c0ad0512) (w 0xbbc056c0ad01d2 0x13457740e9809a 0xa1c29e877c8243 0xaf402388ab0dda))) (q (q (w 0x45c0508647056e 0x28602680e90e0a 0x1405083a30435 0x1c14056800b0026) (w 0x1c12005c04d01d2 0x13409840a18b26 0x4c602681dc81d3 0xb9a0b4c04d0465)) (q (w 0x1344d041c1809a 0x806026826083bb 0x97210dc04d1155 0x1341314233809a) (w 0x97602687c484ab 0x224a130c04d06b9 0x1344164263809a 0xa3e026859c84db))))) (q (q (q (q (w 0x1702158c0790b7d 0x1e42eb42b780f2 0xb8603c831285a7 0x2171c0790b6d) (w 0x134263400180f2 0x116026804485cb 0x322173c04d110d 0x1e419e40c980f2)) (q (w 0x29603c80a485df 0x2c92062c04d0189 0x13415042ff809a 0xc4e026839a8543) (w 0x241200ec0790039 0x1341d1433b809a 0x64e03c8192867b 0x63a11dc04d0475))) (q (q (w 0x134201418f80f2 0x39e02680e686a7 0x6121aec04d0f85 0x134057407980f2) (w 0x5f6026817c815f 0x19a0c2c04d0875 0x13409b4067809a 0xc0e0268302826f)) (q (w 0xc1a182c04d0609 0x13419b4307809a 0x6e026801a866f 0x6ca026c4dd00fd) (w 0x13440c441b382ce 0xb6016814686db 0x1fa1c3c53100fd 0x1fac03f439b89ce)))) (q (q (q (w 0xf2607e81dc8747 0x293a1e5c2bd0435 0x1934063875116ca 0xde410a43d18ea2) (w 0x2461e8813d0122 0x1d4404882a90d11 0x1141ac8a208123 0x7341428a050702)) (q (w 0xca42718485073e 0xe8c04886f30ea2 0x1e5403f409189c6 0xaa602c81dc842b) (w 0x1fa1c0c61f00fd 0x11dc03f43a3904e 0x1d603a87b687a3 0x7cc1208199000d))) (q (q (w 0x30409e86468333 0x16ec06482e30d06 0x1d8c3828355057e 0x30c05040c18d5e) (w 0x1514067424184fa 0x52a1efc61d05c7 0x1ad4382403f807e 0x50c314414b8522)) (q (w 0x77407480c900b6 0x1d8c13d85bb0d5e 0x90432382910d5e 0x52c1aa82c1057e) (w 0x137c301405b8e0a 0x2aac10241438d3a 0x14e4259414b88d2 0x4ec33b4241893a))))))) (q (q (q (q (q (q (w 0x95450580bf01a6 0x54c11581a302de 0x7cc27b84ba84f7 0xc2c18a8241093a) (w 0x10640ab827b061a 0x1a5434880ff02a6 0x147442e8ab08483 0x1cb424f87e10e62)) (q (w 0x1fa13dc157061a 0x119454641438286 0x1a5411584190286 0x7ac24e853904f6) (w 0xc2c0ab81a30482 0x255c171825b02a6 0x50e0a9830d02ae 0x54c0a185470dbd))) (q (q (w 0x238c301414381fe 0x7942cd80450fc2 0x54c0a1830d02ae 0xc34276824e8287) (w 0x14743f884350ace 0x1cc40ab85390e5a 0x50e0a1815301fe 0xcf20f2c63100fd)) (q (w 0x50c2ff804509ca 0x3341e283ec83d7 0x524034806d0562 0x1f9419485230d4e) (w 0x7ac0e6869100aa 0xa540a185ff008a 0x1140f581cd0d22 0x1a60d181430bfe)))) (q (q (q (w 0x1a440d184ad0101 0x50c2ff81eb039a 0x54c034870f008a 0x1a54580839480d3) (w 0x17d4186830b036e 0x1a40a9870f13a6 0x2060ac869480db 0x202066c59b0c11)) (q (w 0x50c2ff806d09c6 0x166c0348153019a 0x23f2034c06902a6 0x10d43ca406d89c6) (w 0x1ecc45982aa8103 0x50e5a08168819b 0x1e20a4c2c504c1 0x1dbc033844d0192))) (q (q (w 0x18e2033c4350d76 0x7ae3848b63089e 0xb4c1bf80c90f55 0x1014200839904a2) (w 0x10d44b5870a8483 0xc7420e424f885e 0x138419e426185b2 0x1f603e804484f7)) (q (w 0x1fa148c2130089 0x14742a9429596be 0x6b60d680448557 0x112158ca1b0089) (w 0xb1402342d38ca2 0x6d60da8044808f 0xa1c172857302e9 0xf4c03f417580fe))))) (q (q (q (q (w 0xc2e189804485cb 0x112189c23b0089 0x8ec33941898312 0xc561a980448477) (w 0x1eaa1a9c4890df9 0x1e2183c27d060e 0x11541a281790bce 0x1d7203cca3b095e)) (q (w 0x3dc02241798106 0xd1637d835281ef 0x28ec34b842f07d5 0x1baa1aac6f107f6) (w 0x1bec04a437f8aba 0xc3403484c2812b 0xa8434140138026 0x2e8403f406987ca))) (q (q (w 0x46c19c8688861b 0x32c06882b68237 0x1e400d833f0326 0x7e106801e80f3) (w 0x64e33b88a70475 0x2ce403c804105d5 0xf0c0a686e50db6 0x6c3d340418042)) (q (w 0x53402080d30c3a 0x641e180210856 0x1bb426e86ea8037 0x1e604a86fc8083) (w 0x58204ac23d0641 0x2bc181414d8416 0x82e27186ea82c3 0x7c60f882d91481)))) (q (q (q (w 0x83634482c505f9 0x8ee23682b70bf1 0x4cc16e81630431 0x133417680931482) (w 0x7040318a968267 0x4cc15e82d905b6 0x1f2455c40638e5a 0xcf407f42b7955e)) (q (w 0xb6e588875c85b3 0xb76378811f0f09 0x165c3ad82a705e1 0x154c0838240854f) (w 0x1c2c28e843505e2 0x1c2436d826f030a 0x165c37e86ff0d26 0x198400a86548483))) (q (q (w 0x10bc21b896b056e 0xade266859705e2 0xadc372814b05c5 0x1141bc80250b1e) (w 0x151c120810909ce 0x19c12f42b785b2 0x10d4379822b04fe 0x19e084859705e2)) (q (w 0x19c3ae811f0dc9 0x42415b82a70212 0x19e16c85470482 0x3fa120c10905b9) (w 0x154067406780ce 0x42412fc0e901a6 0xade1438b10854f 0x6e24285450035)))))) (q (q (q (q (q (w 0x1a8a16cc6fb0d2d 0x1bec51d842f12ba 0xf0c23480210dfa 0xda422342dd819e) (w 0x29042c4861107ba 0xa0415e82c30266 0xbac02c81d900be 0x4ce02284cd0f6a)) (q (w 0x4b41db83df0dc1 0x61436d42ed80ce 0x195217ec70905e3 0x239c422842f11be) (w 0x1b943fe83551476 0x17cc23585110456 0x12140e8858f0b92 0x4cc1e1802109d6))) (q (q (w 0x151406782fd0a8a 0xcf42a382ed00ce 0xbb61fd84408267 0xbac02c859f14f9) (w 0x4b417681350dca 0x1b8209ac3c30212 0x1d0416285470d6a 0xbb609686f9076e)) (q (w 0xd12181c2d90df9 0x1b6c2a280cf01a6 0x4d4067433f8a8e 0xcfc1208545026b) (w 0x8409982ed0a8e 0x1c12033c0ff00ce 0x1bb2099c6f901ce 0x39c033810907be)))) (q (q (q (w 0x2bc17142418042 0x90439d873f0dc2 0x19c01085470266 0x1cd407387568267) (w 0x19e01080670266 0xb8a073c5450df5 0xf340b6413387f6 0x9bc15086fc82db)) (q (w 0x19c1bc801a8483 0x39c120401b8a8e 0x826104816880cf 0x3fa120c3c314f9) (w 0x15b41cd401b8036 0xbb61b5807e85c7 0x33a0bec80502f9 0x1334159433f8692))) (q (q (w 0xd16209837a8567 0x1c1217bc2f70dc1 0xccc1f6406780ce 0xe9c022433387f2) (w 0xda6142802486ab 0xda213ac25704e9 0x61438443698036 0x1c1278a3a8733)) (q (w 0x152404486cf0df6 0xa1411c8a2d0072 0xbf4127c6fd0e12 0x33a17ec3690036) (w 0x841ac85490c0e 0xcb21d3c2850fc2 0x90c108804b013a 0xacc4b5831b108a))))) (q (q (q (q (w 0xa143f08a2d099a 0x27411f831c813b 0xa1426687b5115e 0x1bc42658655026a) (w 0x841ac82390dca 0x2761d382850fc2 0x8445781a308c9 0xbf404e822b050a)) (q (w 0xc3204ec3690036 0x4d6010809d0036 0x10bc0cc84bf04e9 0xf0c5308955017e) (w 0x1404480cf07f6 0x42401c81810a92 0xbac02c80cc847f 0x8411f80410456))) (q (q (w 0x1e2c0848793142e 0xcf45da8ba9050a 0x27604e801b026a 0x18ba09acbb100fd) (w 0x27417640918122 0xb144028426847f 0x20413ac4770f2a 0x27400d823f173e)) (q (w 0x16416283f68103 0x1e141b5810905d6 0x1ddc27280450e12 0xbbc12842b38036) (w 0x154c202840109d6 0xb642a4826f086a 0xdac385851d0dfe 0xb6604e823f0566)))) (q (q (q (w 0x10bc1d682bd128d 0x19343358281017a 0x23a4003895514fa 0x7dc10883c30392) (w 0x33c0b58075028e 0xc59a8b0d0112 0x4b401c85490302 0xfa096cb7306d6)) (q (w 0xbac3d98409031a 0x1ad416082bf0456 0x11409686f30b5e 0x1de45b9876f09ca) (w 0x8fc159836b0036 0x8bc16c809d0102 0x27411f82b306d6 0xaa41ca403f85b2))) (q (q (w 0x2dc0d8860706b2 0x7dc58687f101b2 0x22f40678a9b13b6 0x20413b82870c86) (w 0x47c37281711096 0x1d5427287a7008a 0x1d6c3ae823f0036 0x2741b5803f0dfa)) (q (w 0x1bf404e875d1622 0xdac186403f807e 0x1de4026877e8103 0x2ed409a40b786d6) (w 0x2dc00d822f01b3 0x2741b5801b0102 0x13741364081807e 0x1d6c3aa87570eba)))))))) (q (q (q (q (q (q (q (w 0xdac00d803f0102 0x2ed403f403f813a 0x2762a681c08103 0xf4c01f8055067d) (w 0x47e01f8054816f 0x1bf403f8421016d 0x7340f488dc816f 0x1fc01f80b70546)) (q (w 0x73412f86da816f 0xcc440c8236825b 0xfc05b812c826b 0x218c1cb8242816f) (w 0x90a096c0390c1a 0x5c626687df069e 0x3b601280ed0fbd 0x2dc0c0c56f00fd))) (q (q (w 0x6365868044816f 0x1c2401f81cd05e1 0x6c605b801b1742 0x6c438580550605) (w 0x8f435141b1807e 0x18845968321063a 0x7c454b81c98422 0x1efc06741e98e5a)) (q (w 0x734378875b00aa 0x9fc1058b408423 0x8be2cf828e8417 0x133402a80cf0416) (w 0x10dc01d420b973e 0x8f630c86550586 0x2d0a109c213064d 0x200411e81f10392)))) (q (q (q (w 0x1ed40e8837904fe 0x1b920e4c4cd0426 0x4240e4822f030a 0x7341058597099a) (w 0x282401f80b70362 0x42608f80cf0036 0x1bac3aa87bf10bd 0x734084804509ca)) (q (w 0x6c01f80b70362 0x42415380408213 0x2dc0d88211039a 0x33a05bc01b007e) (w 0x7345b980550aee 0x196a05bc03f016e 0xfc108410989c6 0x200458841c98362))) (q (q (w 0xfc0e481cd165e 0x47c06781b1016e 0x1c242b48784807f 0x47e1c3803e816f) (w 0x22bc54281c50125 0x137c3ab40db81b6 0x71c37c41b18e6a 0x1d745c7865e838b)) (q (w 0x1df426f873e838f 0x7160e2833c8393 0x1b820a7c14f0475 0x914052405180a2) (w 0x5dc03582550402 0x3a43d5803d807a 0x7c6141824a814b 0xc44004800f0025))))) (q (q (q (q (w 0x3e29c86868013 0x4e38189330cc5 0xa5a105cb2f0c15 0x98c38542118042) (w 0x8be5a9807e8427 0x1bca11dc2f700fd 0xef4022423d878e 0x9162a2879a847f)) (q (w 0x193a125c8c90089 0x1c2212ac7af05f6 0x198a0f8c63903e2 0x2b5432641098212) (w 0x19342d1878484bf 0x916122899684c7 0x1120dcc1b90089 0x5fc02241b7836e))) (q (q (w 0x226044804482ff 0x1120c1c1830089 0x214022417b82f6 0x7be0f78044810b) (w 0x8620f9c1f30089 0x7d4022421983a2 0x9b60e8879283eb 0x112045c08b0089)) (q (w 0x74442a420f841e 0xa063e6804484ef 0x112141c8cf0089 0x1fdc022421f843e) (w 0xa8e4048044850f 0x112153c2c90089 0x26bc02242b393a6 0xb2651380448587)))) (q (q (q (w 0x11216cc8c10089 0x284402242eb92b6 0xbc6516804485df 0x112019c0330089) (w 0x205402242fb8766 0xc0e54a804485fb 0x112188c3ef0089 0xf5c022431b8c26)) (q (w 0xcb65d38044863b 0x11211cc1d10471 0x74406d433186ea 0xcfe54d804481b7) (w 0x1121a7c3db0089 0x74448143698d5a 0xe9e45f804486eb 0x112003c0070089))) (q (q (w 0x12d402243b39216 0xef64ac8044876f 0x1121e2c8030089 0x91c02243c7942e) (w 0xf362ea8044848f 0x1121ebcac50089 0x1b3c02243db894a 0xf9e22d804487bf)) (q (w 0x112101c2030089 0xd0c02243eb9176 0x35606a80448687 0x1120d0c1a10089) (w 0x10a4022439d873a 0xdb61b6804487db 0x11205cc1d10171 0x7441c2402d805a)))))) (q (q (q (q (q (w 0x78e0f18044870b 0x1121f7c4330089 0xab402243f18982 0x9e0138044855b) (w 0x112038c0710089 0xa7c02240298052 0x23e0478044853f 0x112006c00d0089)) (q (w 0x7c0224147828e 0x8961128044803f 0x11219ac3350089 0xa2402242318462) (w 0x43e08780448513 0x1121fbc9b30089 0x66402241938326 0x1d603a80448333))) (q (q (w 0x18a1fcc58f0089 0x534022406383a2 0x7460f48044829b 0x1d6a022c0cd0089) (w 0x10423c40cd838e 0x1a0c5a9804c838f 0x1a1a026c03f0d02 0x13401f81e9830a)) (q (w 0x8be413822e809b 0x13401f820d0ce5 0x84186404d84b6 0x42c0b980c0841b) (w 0xb0402287b30b26 0x2b4233801706f6 0x22c115827f09ba 0x1ad200bc07f04da)))) (q (q (q (w 0xbf409e80fd0aca 0xa8400c879b01c2 0xcd400b8773015e 0x83403f826d1752) (w 0x9fc010804d04b6 0x832022c0d9002f 0x116022878b030e 0x4e433440c1830a)) (q (w 0x1d6c07782fd0996 0xcd426680c10e12 0x8e413987e106b2 0x96c0268045050a) (w 0x1161cc804481b3 0x15b4060842702b1 0x7c2022c0d9008a 0x186c37e814116c6))) (q (q (w 0x128412d826f0412 0x1c1402687030e12 0x96c05781968183 0x3060c080c081b3) (w 0x38609e88530685 0x2cf424388b90c8e 0x1dcc23380550032 0x165c5d480d9015a)) (q (w 0x96c19a80450182 0xf3c5bd40c1809a 0xb92060c0c1060a 0xc42060c0c1176a) (w 0x61406040d982e2 0x68c0fb83c481df 0xf4c334835114be 0x42e3ad870903a2))))) (q (q (q (q (w 0x79c1cb84750d45 0x1cfc194802501da 0x1d6c3bb810b084e 0x96c02a801901de) (w 0x30400a8045009a 0x1ddc1e98268808b 0xe4a022c04501de 0xed403d80c182e2)) (q (w 0x1540b0801881db 0xb6c12d8045002e 0x1fac022827f061a 0x1fac14b4017808a) (w 0x20200bc045002e 0x5e0228017016e 0x20602a83490031 0x5ec14184b109e1))) (q (q (w 0xbf40918a870062 0x7cc0b78201017e 0x86c0fb8413078a 0x9fc00b80450b5e) (w 0xc6026808b0566 0xc942fc846d0f31 0xafc1c985c30b32 0xed403d81f903f6)) (q (w 0x139431785af0436 0x1dbc3bc832b02ee 0x1ee13f870b0d76 0x1ec45382690e05) (w 0x5c022804d0062 0x85400bc0450fd6 0x5c1e888a7008a 0x1e1200bc0450fd6)))) (q (q (q (w 0x40c01d40319622 0x19a45b381410c5a 0x1d6c03f84e3027a 0x22543c282c50eee) (w 0x1c2405b804d0062 0x1ddc1348017008a 0x5e0228017016e 0x1fa01dc0970cd1)) (q (w 0xe1c00b4045884e 0x640698164809b 0x1ee12d80170a76 0x1ec26e805b0141) (w 0x5c29d801901a6 0x1374341405b84b6 0x16c0ce407b8d02 0x16e026807b002e))) (q (q (w 0x4f42b281410139 0x25e0268ba100b6 0x25c322827d0ab1 0x14ec00c819d09ba) (w 0x1345d0825b002e 0x38407a81de812f 0x13404b800b08ce 0x14ec00c819d066a)) (q (w 0xc1412d801700b6 0xd8a005c0170a62 0x16e004837911f2 0xeb41b0832d0a01) (w 0x14ec00b4097899e 0xe5c4fa8252813b 0x15c12c812a8143 0x12ac112844514f6))))))) (q (q (q (q (q (q (w 0x3dc4fb80a1017a 0x3a407e8251072e 0x10d41fa8b890676 0x1c2c37e82f106a6) (w 0x2c04b828500b6 0x1c0c272833f002e 0x96c00c80d3009a 0x187202bc673013a)) (q (w 0x62050c68916e6 0x130a05bc25b08be 0x3865d580bd9052 0x19f454182c50786) (w 0x8ac142805b016e 0x14c4050825b0032 0x2c02b828500b6 0x96c04e8019002e))) (q (q (w 0x207c2af831080af 0x35c118409d90a6 0x4f404e82fd0686 0x2e240638352813b) (w 0x1bf412d80190c72 0x1e4425b80bc8143 0x10d4050809d13ca 0x22c37e870b0786)) (q (w 0xa1402d8057066a 0x5c29d80190016 0x239c335409d84b6 0x1d741e1825f027a) (w 0x10d416280e08143 0x4f44e140b78786 0x24cc05b865f1622 0x6404e822b0142)))) (q (q (q (w 0x15c298825b0a76 0x2c00b828500b6 0x1a2c0ea86b080af 0x1d543bc822b058a) (w 0x16c02b84e50e06 0x5c0058531050a 0x13600b819d009a 0x15e3398477023d)) (q (w 0x56441385bd0f29 0x5c29880570456 0x1340058285004a 0x1bf423b821280af) (w 0x1340058285004a 0x24cc09e865a813b 0x284023863e8143 0x11c32240a18456))) (q (q (w 0x2842718013027a 0x274115807f0f2a 0x13400b8531004a 0x67402b800b050a) (w 0x84033400b802e 0x19f41fd80688027 0x3cc08740178d0e 0x4341a382fc808f)) (q (w 0x4f444880470462 0x19a2023c1e304b6 0xf0c20588e7015e 0x13612d80190ada) (w 0x13432f838307d1 0x15b400c8017008e 0x96c005801b0026 0x712009c00b0a8a))))) (q (q (q (q (w 0x2a023c013030e 0x4fc07c404d8a8a 0x5c02381b10392 0x4c0e2856d0032) (w 0x15e12d800b0036 0x6c40e480af0815 0x641e18057008e 0x96c00981c50ada)) (q (w 0xa7c10f4013809a 0x1a22023c04f0372 0x1a1c1be8149030a 0x2c00d867304b6) (w 0x4f40f5401b8026 0x176c32b404d8dfa 0x1474026836b0826 0x1bf438481850e16))) (q (q (w 0x4f4131404d8026 0x151400c827f0292 0xd12027c25b030a 0x4c005804f030a) (w 0x1812027c01b009a 0x98422180d50296 0xfe454b887512d6 0x225202bc485002a)) (q (w 0xc602b8031027a 0x25ac21781031035 0x541fc8a9710ea 0xb8202bc56d090a) (w 0x1734125831102da 0xe941cf83a90e7e 0x5043168251072e 0x1e145b38b11112a)))) (q (q (q (w 0x1dac3ad803100ae 0x12140268187009e 0x6c00984eb0016 0xf3c38240138012) (w 0x56200dc0130e12 0x9fc2b681690b8a 0x13600d80318026 0x4c02688e30ef9)) (q (w 0xb7200dc01b0ada 0x1c2a026c0db0a8a 0x1bf4073804d0556 0x62026c70904de) (w 0x36c23485451556 0x2c009801b009a 0x26444ed404f84b6 0x11ac55540578bbe))) (q (q (w 0x64588827900ae 0x1adc3b587850a8a 0x96c026804f0062 0x4c00d800b090a) (w 0x4c07f800a8027 0x5a2005c00b0a72 0x1ec0c3401383ae 0x66200dc03f0ce6)) (q (w 0x10e40bf830304ae 0x49c08685870462 0xc617e808b024a 0x33c0188853034d) (w 0xa141e683c70a92 0xbf407e86310116 0x6c005823f0342 0x19cc08d867c8037)))))) (q (q (q (q (q (w 0x10d419c40318d06 0x1b6c37686e50de6 0x19b40cc404d8016 0x8c40bf818d05b2) (w 0xbf4045813f021a 0x214c0298366809f 0x68417e804f0826 0x6c0188331009a)) (q (w 0x9ac0f2401b807e 0x6c01f800b0ce2 0xc40e6823e8063 0x8fa00dc01b0016) (w 0x151c33840318016 0x6c026c03f0016 0xc62a38030809f 0x71a00dc01b009e))) (q (q (w 0x67400d853d0016 0x6e00d85390036 0x2c338853b007d 0x33c1e1841a809f) (w 0x25c1b186f3009e 0x6c338803f06f2 0x2c37286db0dbe 0x2c338803f033a)) (q (w 0x4b2027c00b047e 0x1a1c01c8089099a 0x33c0c681f71642 0x13c00d85490072) (w 0x19f401f86730d0e 0x2ec07d4053807e 0x13c29e805280af 0x7dc02187d080a7)))) (q (q (q (w 0x3641aa824f0762 0xacc045804f099a 0x1e12021c01b00a6 0xd6406680390076) (w 0x22c11885b9021a 0x1e40d082fd008e 0x13c318804300a6 0xcc1c482408077)) (q (w 0xf7c429813d006e 0x5fc0c68a8700ea 0x18c400d80cf0076 0xbf414280fd0116) (w 0x152402780530342 0x734027853d009e 0x6e0278547009e 0x9b40058b5f005d))) (q (q (w 0x18c418240338036 0x792019c01b0066 0x19c400d868109ca 0x1baa01bc03f0016) (w 0x6c005803b84d2 0x10c0058b5e8087 0x1d52023c1e50087 0x1394027c7770072)) (q (w 0x14e021801b008e 0x13942a4839700e5 0x19e021801b008e 0xe4c0b886970ef1) (w 0x1ddc3aa83fb00ce 0x21c00d804709ca 0x14c0218549019e 0x1a02019c033006e))))) (q (q (q (q (w 0x2d7c471403784d2 0x2c376801b0016 0x36a023c0330a8e 0xf0c379842f127a) (w 0x151406786971476 0xcc099801b080e 0x2cda029c00b0de2 0x6c029820501b6)) (q (w 0x2c37880330266 0x151c023800b0dca 0xcac52d401b8066 0xde418b83628067) (w 0x6c29e8042808f 0x8ec00dc01b0a72 0x842021c00b16be 0x2c14a40538036))) (q (q (w 0x732033c01b0f16 0x10a029c06700a6 0xe8a021c0530a8e 0xfc5a9801b007e) (w 0x6c117403f809a 0x6c005837e809b 0x47c033c53d00a7 0xfc29c804d007e)) (q (w 0x10c00d8024807f 0x212c13a82ec8087 0x6a2026c01b027a 0x11dc2138795056e) (w 0x1341b5807f0036 0x10e01f82850086 0xfa026c61f0679 0x1b82018c0430062)))) (q (q (q (w 0x6c00586db05c6 0x6e02185470062 0x6c29c8067070e 0x2c02982948037) (w 0x2c00d81cc8017 0x1de2005c01b01fe 0xa74005401b8122 0x1a0c0da874a8063)) (q (w 0xfe00586ed00aa 0x2a021c1cf0015 0xb3c005405385a2 0x1a60db800a80cf) (w 0x2a039c1190015 0x4440054075822a 0x1ee08b800a80f3 0x2a048c1130015))) (q (q (w 0xae40054097856a 0x28616b800a813b 0x2a057c2bb0015 0xb5400540b7835a) (w 0x336157800a8177 0x2a067c8490015 0xa8c005409f813e 0x3664d8800a81ab)) (q (w 0x1f9a06dc2a70015 0xbbc00540e18062 0x3be174800a81cf 0x2a079c2fb0015) (w 0x28dc00540f58562 0x3e61df800a81ef 0x2a081cac30015 0xc74005410b8636))))))))) (q (q (q (q (q (q (q (q (w 0x43e4b7800a821b 0x2a088c3d90015 0xda40054113869e 0x45e185800a822b) (w 0x2a08cc4610015 0xcbc005411b874e 0x48e1e0800a823f 0x2a092c3b30015)) (q (w 0xef40054127876e 0x4b6103800a8257 0x2a099c2470015 0xf6c005413987ae) (w 0x52e169800a8293 0x2a0acc3130015 0xddc00541618536 0x5a650a800a82cb))) (q (q (w 0x2a0b6c3eb0015 0x6fc005416f87c2 0x396072800a82e3 0x2a0b9c39d0015) (w 0xac0054177862a 0x5fe1b6800a8057 0x2a0c0c3ef0015 0xab4005418787e2)) (q (w 0x38e071800a831b 0x2a013c0270015 0xa4005407180e2 0x6664cd800a8053) (w 0x2a047c08f0015 0x7c005400d801a 0x686144800a803f 0x2a0a8c1510015)))) (q (q (q (w 0xfdc00541a79732 0x6260c4800a8353 0x2a0d6c1bb0015 0x6cc00541b1836a) (w 0xf6018803c8017 0x1a018c0310149 0x29607a8007850e 0x116407e80590332)) (q (w 0x152407140f58c3a 0x1c15482c88367 0x1d7400d8740836b 0xa4c15086468037) (w 0x8d41ab8891006a 0x9cc1f9824907ea 0x88c1c680b30156 0x130c0cc816f057a))) (q (q (w 0xdc40c481270256 0x844142802100d2 0x2ec0bd8372806b 0x274057815507da) (w 0x61c034809f0332 0x8b40b940b3806a 0x28408f80af0166 0x1a404e80bb0332)) (q (w 0x22405240b3806a 0x27c0cc80af02aa 0xd601a818700d2 0xdec044c5ef0479) (w 0xaf401480350166 0x1e2c0bc8069013a 0x5da014c0b3006a 0x1fc020803584fe))))) (q (q (q (q (w 0x5a204fc069001a 0x25c021831f045a 0x6a40a58ab70142 0x29607e81dd00b2) (w 0x29605283e502b1 0xaf410d827f16ad 0x2940c6822d012e 0x27c0108069001a)) (q (w 0x2294073409f8052 0x2ce04f8210814b 0x65a0aac09f052d 0x10c04b41598362) (w 0x52c0a68165108a 0x774034805900c2 0x18605280fd02b2 0xbfc15e81f70271))) (q (q (w 0x18433883e506f6 0x564378403f807e 0xd0201fc03f0d0e 0xfc517808900aa) (w 0x27c01480fd02aa 0x6c400c40298166 0x1fc0108158807f 0xa45d4867d0dca)) (q (w 0x1fc22c80408053 0x16403e82550042 0x1a404e81890142 0x10407e893e8083) (w 0x8403484c306b2 0x67429d8019050a 0x29406d80e68083 0x14c4020829680c3)))) (q (q (q (w 0xa140c640418052 0x106014819d0082 0xa401fc53b007d 0xa6020867d0dca) (w 0x2ae4003804b0c41 0x22bc2668149025a 0x14740e1400780d2 0x12e01a86f28083)) (q (w 0xa1425e84c50082 0x1a4006801f000e 0x22601481590083 0x22437984350101) (w 0xa400f80070082 0x12a020c069001a 0x7c00380410ace 0x106034800d0052))) (q (q (w 0x19c434483e50325 0x1c034800d0082 0x2f2020c029003e 0x67437983c3086a) (w 0x1a430a853b0032 0x1a241e180bc8097 0x6402581b11506 0x1040ce86150a76)) (q (w 0xa400f800700d2 0xfc4008176803f 0x7e00f86e50cfa 0x8b4011828b0255) (w 0x22bc2668149050a 0xa14030402380d2 0x1bcc01a8784807f 0xd601a80448083)))))) (q (q (q (q (q (w 0x7c01a80510dd5 0xd42b38040806b 0x674014801f0046 0x45a00fc01f007e) (w 0xe3a011c00d04fe 0xe400640298922 0xc02440358366 0x1a401a80e7014a)) (q (w 0x99c02c814a8007 0xd6142818d021e 0x152405e83c30e85 0xd4099875d1096) (w 0x69c08880970cbe 0x7c0d983cd0226 0xd633e828500d2 0x39c05288a90311))) (q (q (w 0x7c1428003006a 0x42a01ac01f039a 0xd201cc0110176 0x9ca00fc01f0a7a) (w 0x62201ac01f0342 0x11619a8181010a 0x1a400f8023047d 0x6941b2858a8047)) (q (w 0x10c1148ab909aa 0x422021c165012e 0x10403f84270152 0x1041a4809a8083) (w 0x1d745cf80828083 0x52c021884b0082 0x8c0528157010a 0x11403c807b05d6)))) (q (q (q (w 0x68400c8069066a 0xa011c035003e 0xb1a001c1cd050a 0x38417e80bf01be) (w 0x6cc0e680030e86 0x8c00f811b0342 0x8e04581888007 0x7c011803f0089)) (q (w 0x12f4140821c8047 0x5b40a58069050a 0x5b41888099033a 0xc045837902fe) (w 0x7e00f802300e6 0x7c001803f0339 0x7ba001c0030a7a 0xb7a00fc19b032a))) (q (q (w 0x1640fa40238cda 0x83c0a2403583ba 0xc05080390586 0x1a40b78199024e) (w 0x3ec07a82348073 0x884086801f0fe6 0x5c24b80d50396 0x1f42a28019031a)) (q (w 0x49c0c480590042 0x5e0b780ab014e 0x72c00fc49703dd 0x6640938011007f) (w 0x1a401c818d02de 0x83c16140418006 0xe400b808d0082 0x62406d816f000a))))) (q (q (q (q (w 0x5e034812b0006 0xe60728199063d 0x5e001801701fd 0x1bcc32a8b8b0dc9) (w 0x212c0be40418de2 0xe601c80ae8087 0xc7c005837b0081 0x4ac0938199057a)) (q (w 0x5c1f3803900e2 0x193a00bc0690006 0xe6344886b06be 0x5e001801701fd) (w 0x57c1a680a10245 0xe52020c09100ea 0xac08183ed082e 0x116092809701b2))) (q (q (w 0x47c16181f70381 0x11415e80e500a6 0x5c00182030082 0x72c011404b80d2) (w 0x125c0fa81ef00fa 0x104022804b0d1a 0x1a400b80030406 0x83c553814a8047)) (q (w 0x125c079404b8586 0x594015c02b00a3 0x8c0258041014a 0x12e001801700d2) (w 0xaf401c84970069 0x104052802101fa 0xc00b80690046 0xc020802b0096)))) (q (q (q (w 0x5c01180a500d2 0x28433681228057 0x1fc1bd82f6806b 0x7741874039857a) (w 0xd401c80970446 0x16404785450032 0x60c55b82eb03ea 0x840158005004e)) (q (w 0x5c07e80030046 0x394003400580d2 0x4540af81b4800f 0x3f4005809100ea) (w 0x10a005c0030406 0x1c0058045057a 0x1a40028017001a 0x1c00f80a4800f))) (q (q (w 0x2e001801700d2 0x36010884b1035 0x2c1488aa700a1 0xc00b8007014a) (w 0x8451f400b800a 0x6403380970446 0x2adc0a385451572 0x294234800b0306)) (q (w 0x141f38017000e 0xc07f800300d2 0xc29c80030a8e 0x1e0a880fe800b) (w 0x2e0028003016e 0x3940c6803f0245 0xc002800b02a2 0x1a005c00301fe))))))) (q (q (q (q (q (q (w 0x14001800b02ce 0xc0168150800f 0xc07f8007000a 0xc12001c0030a8e) (w 0xa002c0030042 0x63c3704007860a 0x89c13c82328017 0x189c02f8266802f)) (q (w 0x13941da86810cc6 0x1884050807f0c3e 0x22bc266832305f2 0xc002828502e2) (w 0xc02d8380803f 0x7e0028285003e 0x275a009c27f0025 0x32421a85bb0596))) (q (q (w 0x1eac00b81070eaa 0x1de428e801303ba 0xc27286ab0ebe 0x4d405a85fe8027) (w 0x2fc32282f30602 0x3c431382230032 0x17c3d984490402 0x4c02c81db03b2)) (q (w 0x1ddc571827f0316 0x1fc30f84e51162 0xa140b8801f0006 0xec0018037000a) (w 0xed40de40178006 0x7e02c8393072e 0x7b2011c2690005 0x2164313402788b2)))) (q (q (q (w 0x9c037805f0e72 0x5c4001802315c6 0xdc1428005002e 0x84001803b0006) (w 0xd6421a8450800b 0x189c1da83910eaa 0x21dc098805900be 0x21da00bc7790006)) (q (w 0x187c00b81db08b2 0x1c03f86810006 0x8e0b18028802f 0xc9c01184b70331) (w 0x7dc30f83b515ce 0x1fc00181fd0c4e 0x5e0038005002e 0x1400b81a30331))) (q (q (w 0x5c26680f6802f 0x1dda00bc007000a 0x4a011c0170b5e 0x8c0fd807f03b2) (w 0x5c3bb86810006 0xdd41dc828e8027 0x22bc26680930fa2 0x1ddc13f801300a6)) (q (w 0x58c1428003002e 0xc1348007000a 0x1601080030076 0xe441ac88c50ea9) (w 0x16402f8627076a 0xd743bc87390792 0x9a400280fd0006 0xc1400180370006))))) (q (q (q (q (w 0x1fa003c0210006 0x2c407c85ab023a 0x8dc19082730696 0xd941ee8363049a) (w 0x3342c4858506de 0x22bc26681ad0fc2 0xc14009c2850006 0x1407e800306ba)) (q (w 0xc01b8021000e 0x187429a40058042 0x5e18487aa800f 0x27c2011c8e30005) (w 0x1a0a00ac015030a 0x56001801504f6 0x2cc403b8053152d 0x14e400240279646))) (q (q (w 0xae2a280048053 0xc01088e3066d 0x402016c029002a 0xb4074818500c6) (w 0xa4015801901a6 0x560028003002a 0x28ec21780cf0b11 0xb626686e50ffa)) (q (w 0x151401080230dda 0x5600280150052 0x12011c3a100fd 0x8c3444035802e) (w 0x19e42738005002a 0x1d02011c003006a 0xc037801504ba 0x7640a140378046)))) (q (q (q (w 0x8c0378029006e 0xe841cd40238006 0xc01186890cf2 0x1dfa011c015000a) (w 0xa6010800311c6 0x17a421a83331475 0x19408280010eae 0x34c357800300d6)) (q (w 0x6406980e90786 0xc19e84e10a8a 0x5c0148379090a 0x600280150046) (w 0xac19289a50031 0x4003812f003e 0x17c00280150046 0x3a000c003006a))) (q (q (w 0x54344867d165e 0x4015867b000a 0x1b9459781aa8003 0x42a280190de6) (w 0x151c000c005002a 0x1e2a48000800b 0xa007c53d0001 0x200ac005009a)) (q (w 0x14027401783ca 0xc00b84e5001e 0x54000800701c6 0x160a9816e8003) (w 0x17741cb80dd04e1 0x15140a9801913be 0x151c000816f02c2 0x157c4ef40078eae)))))) (q (q (q (q (q (w 0x1c03c81190f7a 0x26e4056826d0eae 0x4001833d09c2 0x40b08004800f) (w 0x1f841c58384800b 0x3ac23880ed0276 0xaf414c400f8a8a 0x11c4278265076a)) (q (w 0x840018013099a 0x40438a8706f2 0x2d040c28190802b 0x151c29c873f0dc2) (w 0x1cfc2a2873307f6 0x1cd430f80070a72 0x5e001833d09ce 0x154c331813d0489))) (q (q (w 0x1de413f851d1146 0x151437587550eee 0x4002853b001e 0xc19e84e5000e) (w 0x15c190400f802e 0xe1410c82770336 0xfec06b8141004e 0xc19e84e5048a)) (q (w 0x429c80ef002e 0x85c14c401f800e 0x25ac2c48011057a 0x3bc00f855b099a) (w 0x1c29c8003002e 0x1b940c2875a8023 0x14e400c89830022 0xb3414c4011800e)))) (q (q (q (w 0xfec0b581410cd2 0x189451d8019048a 0x22440198a3a803f 0x7c09f813d132e) (w 0x168432f401f89ca 0x784321813d1096 0x7c372875b0eba 0x165c00085390022)) (q (w 0x4600c8003067a 0x70200fc04704e5 0x4f4313865903fa 0x10d451d869f0282) (w 0x443aa801f0ef2 0x13940038001000a 0x6400b8003067a 0x1243aa4005801e))) (q (q (w 0xcf4272853d0a8e 0x2982002c0050006 0x6405f8539048a 0x177406e85f101c6) (w 0x1d541ea8644801f 0x16ac00c8397001e 0x17742f880e301ba 0xcf42728001000a)) (q (w 0x1f92002c0170006 0x1af42a285390416 0x57c0ae85ff115e 0x3840ab815302b6) (w 0x3e000807b00e6 0x3c2a280e30029 0xcf400184e5002e 0x640068005000e))))) (q (q (q (q (w 0x1e407e854501c6 0xc2728005001e 0x400b8007067a 0x4c1ad8874801b) (w 0x1e433183e30a92 0x206c3a4400f8002 0x1d543318437001e 0x1403c80fd001a)) (q (w 0x165c00184e509ce 0x60038001067a 0xcac10d81290c5d 0x1e000819c800b) (w 0x152006c0010399 0x407f400f8002 0x30c32e807e8023 0x142426d877c8027))) (q (q (w 0xc36686ed0c8e 0x6400388910022 0xf2c5204015801e 0x5e000802503ce) (w 0x105432e80c70401 0x644488003002e 0x54003800f0022 0x29040678456802f)) (q (w 0x9414781e7072e 0x1bc40ba86f3099a 0x5c37086370dca 0x187c00c88910002) (w 0x54003800f0022 0x4430f807f0006 0x1b3432340158006 0x40e68014802f)))) (q (q (q (w 0x1df43dd82e6802b 0x6436686ed0c8e 0x73400180071122 0x7e00780110002) (w 0xa3c0fb80f10de1 0x19c2010c4cd1662 0x314311402383d2 0xa3a010c021076a)) (q (w 0x84325860f076a 0x64266802311a6 0x3c02388910146 0x540e68003003e) (w 0xebc03f401f8002 0xc01881d28043 0x1bca013c07f0002 0x7c01380298106))) (q (q (w 0x9e00081cd0022 0x7c01380130051 0xc1a009c001039a 0x139437586450186) (w 0x73400880030026 0x8400140138002 0x4c010ca2f0002 0x4843be4013803e)) (q (w 0x4444886cd0ee6 0x3c00c8003000e 0xc00b8001039a 0x40e680071122) (w 0x614225862c802f 0x7c0c2864a803f 0x1c009800301da 0x5e00b80150022)))))))) (q (q (q (q (q (w 0x1bb4076805d0c31 0x5c31b86f10d9a 0x1c44880130006 0x400a81cd0022) (w 0x1974090809a8027 0xc007801903a6 0x40e68011000e 0x9a43bb40158026)) (q (w 0x257c3bc40178006 0x6400181210eaa 0x4c00a8017001e 0x40e68011000e) (w 0x5c1348644802f 0x560088003002a 0x139443f81750dc9 0x18dc37586f10de6))) (q (q (w 0x440038003002a 0x4e0098001039a 0x5600080310005 0x4001803d0c39) (w 0x34c00a401781a6 0x9e0d786e4803f 0x1ddc5728017107d 0x641e7800303fe)) (q (w 0x1c008826d001e 0x7fc00540178006 0x28ea005c6e70d1e 0x3c3fe80e90842) (w 0x53c5d940298dca 0x7402c80650726 0x32c068828d072e 0xa400780190ffa)))) (q (q (q (w 0x1bac378802f0016 0x5c34786e70dca 0xc136800103fe 0x1c20880070022) (w 0x7c00c400b8006 0x1a0c02a86ed0ee6 0x34008800b0002 0x9a419481368017)) (q (w 0x1bc43bb873f01a6 0x1c00780190006 0x107c03640178022 0x222c3fe8a3b06ba) (w 0x61437286eb0dc2 0xc0078019002e 0x18b200bc0070022 0x760fb81fd064e))) (q (q (w 0x18b402c83b50181 0x139400e8a47107e 0x76266877715ca 0x614003800f0059) (w 0x440018017003a 0x1c011800b000e 0x540cf400b8016 0x3c00c802701a6)) (q (w 0x84003800b0022 0x4a005c00d0016 0x4a006c00b0282 0x10fc3694013827a) (w 0x5630686690c5a 0x541d589c10d99 0x543e786e4802b 0x34009800f0032))))) (q (q (q (w 0x560058003000e 0x1bb431482f50ef9 0x1c001800d002a 0xc641dd8242800f) (w 0x133401281e70d46 0x2c000819d0026 0x5e4e08004802b 0x3c00d861f0105)) (q (w 0xc0068007002a 0x25405c400f8022 0x5600080030d46 0x1f4415e82990005) (w 0x4c00680150632 0x3c000800b033a 0x1e12003c011000e 0xa9416686f305ea))) (q (w 0xa640098017000a 0x40018007033a 0x40e6800d0016 0x12) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h45 h80 h95 h96 h109 h112 h117 h123 h128 h184
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s2574920 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1192,Z2235,Z3821⟩,⟨Z341,Z1403,(R u98 (R u82 Z2586 82) 98),Z3975⟩,⟨(R u45 Z622 45),Z1659,(R (R Z2909 u119 119) u128 128),Z4058⟩,⟨Z961,(R Z1979 u167 167),Z3223,Z4165⟩⟩,⟨⟨(R u1 Z104 1),(R Z1234 u96 96),(R u45 Z2286 45),Z3907⟩,⟨(R u1 Z420 1),Z1455,Z2652,Z3996⟩,⟨Z671,(R u98 Z1742 98),Z2990,Z4092⟩,⟨Z1021,Z2021,(R u63 Z3246 63),Z1021⟩⟩,⟨⟨(R u1 Z207 1),Z1286,Z2374,Z3929⟩,⟨Z515,(R u32 Z1502 32),(R (R (R u117 Z2750 117) u119 119) u125 125),Z4018⟩,⟨(R u80 Z808 80),Z1796,(R u127 (R u123 Z3056 123) 127),Z4113⟩,⟨(R u18 Z1082 18),(R u45 Z2065 45),Z3327,(R u18 Z1082 18)⟩⟩,⟨⟨Z309,(R (R Z1366 u59 59) u155 155),(R (R Z2458 u16 16) u176 176),Z3954⟩,⟨Z545,(R u63 (R u32 Z1557 32) 63),(R u63 Z2815 63),Z4038⟩,⟨(R u82 Z906 82),(R u117 Z1881 117),Z3111,Z4142⟩,⟨(R Z1153 u151 151),(R u98 Z2163 98),Z3635,(R Z1153 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z1202 32),Z2242,Z3854⟩,⟨Z345,Z1423,(R (R Z2615 u59 59) u179 179),Z3980⟩,⟨(R u45 Z634 45),(R u34 (R u1 Z1669 1) 34),Z2919,Z4063⟩,⟨Z969,Z1985,(R (R Z3227 u125 125) u128 128),Z969⟩⟩,⟨⟨(R u65 Z126 65),Z1247,(R (R u45 Z2299 45) u173 173),Z3914⟩,⟨(R u65 Z443 65),(R Z1471 u157 157),Z2680,Z4004⟩,⟨Z706,Z1763,Z2998,Z4098⟩,⟨(R Z1046 u53 53),Z2029,(R u63 (R u32 Z3268 32) 63),(R Z1046 u53 53)⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1299 18),(R u63 (R u45 Z2385 45) 63),Z3937⟩,⟨Z524,(R u32 Z1513 32),Z2768,Z4023⟩,⟨Z830,(R u34 Z1810 34),(R u127 (R u123 Z3063 123) 127),Z4118⟩,⟨(R u82 Z1109 82),Z2094,Z3491,(R u82 Z1109 82)⟩⟩,⟨⟨Z316,(R u123 Z1371 123),Z2488,Z3959⟩,⟨Z550,(R u63 Z1566 63),(R Z2829 u53 53),Z4043⟩,⟨(R u82 Z912 82),(R u34 Z1911 34),(R u63 Z3128 63),Z4148⟩,⟨Z1158,(R (R Z2193 u59 59) u171 171),Z3644,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1215,Z2258,Z3896⟩,⟨Z353,Z1430,(R u123 Z2628 123),Z3984⟩,⟨Z647,(R u98 (R u65 Z1695 65) 98),(R (R Z2938 u59 59) u185 185),Z4081⟩,⟨(R u82 Z997 82),(R (R Z2008 u111 111) u119 119),(R u63 Z3234 63),(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1264,(R u45 Z2330 45),Z3919⟩,⟨(R u65 Z450 65),Z1490,Z2697,Z4010⟩,⟨(R (R Z747 u16 16) u143 143),Z1768,Z3012,Z4102⟩,⟨Z1057,Z2043,(R u63 Z3272 63),Z1057⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1322 82),(R u63 (R u45 Z2394 45) 63),Z3942⟩,⟨Z530,Z1533,(R u117 Z2783 117),Z4028⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1829 98),(R (R Z3093 u59 59) u188 188),Z4123⟩,⟨Z1129,(R u34 Z2125 34),Z3517,Z1129⟩⟩,⟨⟨Z329,(R u123 Z1383 123),Z2538,Z3964⟩,⟨Z557,(R u63 Z1573 63),Z2869,Z4048⟩,⟨Z922,(R u98 Z1937 98),Z3177,Z4152⟩,⟨(R (R Z1179 u95 95) u119 119),(R u123 Z2216 123),Z3756,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1229 u96 96),(R u45 Z2281 45),Z3901⟩,⟨(R u80 Z399 80),(R Z1445 u96 96),Z2636,Z3991⟩,⟨Z658,(R u98 Z1735 98),(R Z2963 u125 125),Z4088⟩,⟨(R u82 Z1007 82),Z2013,(R u63 Z3239 63),(R u82 Z1007 82)⟩⟩,⟨⟨Z194,Z1274,(R u45 Z2339 45),Z3924⟩,⟨Z488,(R (R Z1497 u95 95) u125 125),(R u117 Z2745 117),Z4014⟩,⟨(R u80 Z752 80),Z1779,(R u127 (R u123 Z3049 123) 127),Z4108⟩,⟨(R u117 Z1065 117),Z2056,Z3318,(R u117 Z1065 117)⟩⟩,⟨⟨Z300,(R u82 Z1332 82),(R u63 Z2401 63),Z3948⟩,⟨Z541,Z1545,Z2794,Z4033⟩,⟨(R u18 (R Z900 u2 2) 18),Z1852,(R u123 Z3100 123),(R Z4138 u112 112)⟩,⟨Z1139,(R u98 Z2154 98),Z3560,Z1139⟩⟩,⟨⟨Z334,(R u32 Z1395 32),(R u34 (R u18 Z2560 18) 34),Z3969⟩,⟨(R u80 Z597 80),(R (R u32 (R Z1629 u16 16) 32) u160 160),Z2901,Z4053⟩,⟨Z948,Z1958,(R Z3200 u190 190),Z4157⟩,⟨(R u32 Z1184 32),Z2228,Z3774,(R u32 Z1184 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 Z1197 32),Z2236,Z3825⟩,⟨Z342,Z1404,(R u98 (R u82 Z2587 82) 98),Z3977⟩,⟨(R u45 Z628 45),(R u34 (R u1 Z1663 1) 34),(R (R Z2910 u119 119) u128 128),Z4059⟩,⟨Z962,(R Z1982 u167 167),(R (R Z3224 u125 125) u128 128),Z4166⟩⟩,⟨⟨(R u65 Z117 65),Z1235,(R u45 Z2296 45),(R Z3909 u112 112)⟩,⟨(R u1 Z421 1),Z1457,Z2656,(R Z4000 u112 112)⟩,⟨(R (R Z695 u16 16) u142 142),(R u98 (R Z1745 u66 66) 98),Z2991,Z4095⟩,⟨Z1023,Z2025,(R (R u63 (R Z3247 u59 59) 63) u191 191),Z1023⟩⟩,⟨⟨(R u1 Z211 1),Z1288,Z2375,(R Z3931 u112 112)⟩,⟨Z518,(R u32 Z1503 32),(R (R (R u117 Z2752 117) u119 119) u125 125),Z4020⟩,⟨(R u80 Z814 80),Z1799,(R u127 (R u123 Z3057 123) 127),(R Z4115 u112 112)⟩,⟨(R u18 Z1094 18),(R u45 Z2076 45),Z3328,(R u18 Z1094 18)⟩⟩,⟨⟨Z310,(R (R Z1367 u59 59) u155 155),(R (R Z2459 u16 16) u176 176),Z3955⟩,⟨Z546,(R u63 (R u32 Z1560 32) 63),(R u63 Z2823 63),Z4039⟩,⟨(R u82 Z907 82),(R u117 Z1894 117),(R Z3123 u128 128),Z4145⟩,⟨(R Z1154 u151 151),Z2170,Z3639,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1211,Z2252,Z3866⟩,⟨Z346,Z1424,(R (R Z2616 u59 59) u179 179),Z3981⟩,⟨(R u45 Z638 45),(R u98 (R u65 Z1689 65) 98),(R (R Z2933 u59 59) u185 185),Z4064⟩,⟨Z970,Z1988,(R Z3228 u125 125),Z970⟩⟩,⟨⟨(R u65 Z127 65),Z1248,(R (R u45 Z2300 45) u173 173),Z3915⟩,⟨(R u65 Z446 65),(R Z1473 u157 157),Z2690,Z4005⟩,⟨Z722,Z1764,Z3003,Z4099⟩,⟨(R Z1048 u53 53),Z2031,(R u63 Z3269 63),(R Z1048 u53 53)⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1303 18),(R u63 Z2388 63),Z3938⟩,⟨Z525,(R u32 Z1515 32),(R Z2776 u53 53),(R Z4025 u112 112)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1826 98),(R u123 Z3068 123),Z4120⟩,⟨(R u82 Z1113 82),(R Z2115 u109 109),Z3493,(R u82 Z1113 82)⟩⟩,⟨⟨Z317,(R u123 Z1376 123),(R Z2511 u53 53),Z3960⟩,⟨Z551,(R u63 Z1569 63),Z2859,Z4044⟩,⟨(R u82 Z914 82),(R u34 Z1917 34),(R u63 (R u45 Z3136 45) 63),Z4149⟩,⟨Z1167,(R (R Z2195 u59 59) u171 171),Z3651,Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1218,Z2265,Z3897⟩,⟨(R u80 Z387 80),Z1436,(R u123 Z2629 123),Z3985⟩,⟨Z650,(R u34 (R Z1729 u2 2) 34),(R u123 Z2940 123),Z4082⟩,⟨(R u82 Z998 82),(R (R Z2009 u111 111) u119 119),(R u63 Z3235 63),(R u82 Z998 82)⟩⟩,⟨⟨Z139,Z1268,(R u45 Z2331 45),Z3921⟩,⟨(R u65 Z452 65),(R Z1494 u95 95),Z2699,Z4011⟩,⟨(R (R Z748 u16 16) u143 143),Z1769,Z3013,Z4103⟩,⟨(R u117 Z1058 117),Z2044,(R u63 (R u32 Z3273 32) 63),(R u117 Z1058 117)⟩⟩,⟨⟨Z244,(R u82 Z1323 82),(R u63 (R u45 Z2396 45) 63),Z3943⟩,⟨Z531,Z1534,(R u117 Z2787 117),Z4030⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1836 98),(R (R Z3094 u59 59) u188 188),(R Z4134 u112 112)⟩,⟨Z1130,(R u34 Z2134 34),Z3521,Z1130⟩⟩,⟨⟨Z330,(R u123 Z1387 123),Z2541,Z3965⟩,⟨Z562,(R u32 Z1607 32),Z2875,Z4049⟩,⟨Z926,(R u98 Z1942 98),Z3184,Z4154⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2218 u111 111),Z3765,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1230 u96 96),(R u45 Z2282 45),Z3902⟩,⟨Z402,(R Z1446 u96 96),(R u123 Z2640 123),Z3992⟩,⟨(R Z666 u109 109),(R u98 Z1736 98),Z2965,Z4089⟩,⟨(R u82 Z1008 82),Z2016,(R u63 Z3240 63),(R u82 Z1008 82)⟩⟩,⟨⟨(R u1 Z200 1),Z1277,Z2341,Z3926⟩,⟨Z489,(R (R Z1499 u95 95) u125 125),(R (R (R u117 Z2747 117) u119 119) u125 125),Z4015⟩,⟨(R (R Z776 u95 95) u111 111),Z1789,(R u127 (R u123 Z3050 123) 127),Z4110⟩,⟨(R u117 Z1069 117),(R Z2059 u112 112),Z3319,(R u117 Z1069 117)⟩⟩,⟨⟨Z302,Z1341,(R u63 Z2402 63),Z3949⟩,⟨Z542,Z1546,Z2805,Z4034⟩,⟨(R u82 Z901 82),(R u45 Z1854 45),(R u123 Z3101 123),(R Z4139 u112 112)⟩,⟨Z1148,(R u98 Z2157 98),Z3613,Z1148⟩⟩,⟨⟨Z335,(R u32 Z1399 32),(R u34 (R u18 Z2561 18) 34),Z3970⟩,⟨Z615,(R (R u32 (R Z1630 u16 16) 32) u160 160),Z2904,Z4054⟩,⟨Z949,Z1959,(R Z3201 u190 190),Z4162⟩,⟨(R u32 Z1187 32),Z2229,Z3813,(R u32 Z1187 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1199 32),Z2240,Z3848⟩,⟨Z343,(R u32 Z1412 32),Z2594,Z3978⟩,⟨(R u45 Z631 45),(R u34 (R u1 Z1666 1) 34),(R Z2911 u128 128),Z4061⟩,⟨Z966,(R Z1983 u167 167),(R (R Z3225 u125 125) u128 128),Z4167⟩⟩,⟨⟨(R u65 Z118 65),Z1236,(R (R u45 Z2297 45) u173 173),Z3911⟩,⟨(R u1 Z423 1),(R Z1469 u157 157),Z2678,Z4002⟩,⟨(R u80 Z700 80),Z1746,Z2992,Z4096⟩,⟨Z1025,Z2026,(R u63 Z3265 63),Z1025⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1290 18),(R (R Z2376 u109 109) u112 112),Z3934⟩,⟨Z519,(R u32 Z1504 32),Z2753,Z4021⟩,⟨(R (R (R u80 Z827 80) u96 96) u112 112),(R u34 Z1800 34),(R u127 (R u123 Z3061 123) 127),Z4116⟩,⟨(R u82 Z1103 82),(R u45 Z2077 45),Z3422,(R u82 Z1103 82)⟩⟩,⟨⟨Z314,Z1369,(R (R Z2460 u16 16) u176 176),Z3957⟩,⟨Z547,(R u63 (R u32 Z1562 32) 63),(R u63 Z2824 63),(R Z4041 u112 112)⟩,⟨(R u82 Z909 82),(R Z1900 u109 109),(R u63 Z3125 63),Z4146⟩,⟨(R Z1155 u151 151),Z2174,Z3641,(R Z1155 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1212,Z2253,Z3868⟩,⟨Z348,Z1428,(R (R Z2620 u59 59) u179 179),Z3982⟩,⟨Z645,(R u98 (R u65 Z1692 65) 98),(R (R Z2934 u59 59) u185 185),Z4079⟩,⟨(R u18 Z971 18),Z1997,(R Z3229 u128 128),(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1260,(R (R u45 Z2302 45) u173 173),Z3916⟩,⟨(R u65 Z447 65),Z1479,Z2691,Z4006⟩,⟨Z724,Z1765,Z3004,Z4100⟩,⟨Z1051,Z2040,(R u63 Z3270 63),Z1051⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1316 82),(R u63 Z2390 63),Z3939⟩,⟨Z528,(R u32 Z1516 32),(R u117 Z2781 117),Z4026⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1827 98),Z3071,Z4121⟩,⟨(R u82 Z1115 82),Z2117,Z3495,(R u82 Z1115 82)⟩⟩,⟨⟨Z319,Z1381,(R Z2513 u53 53),Z3962⟩,⟨Z555,(R u63 Z1571 63),Z2862,Z4046⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1932 98),(R u63 Z3137 63),Z4150⟩,⟨(R Z1176 u95 95),(R (R Z2196 u59 59) u171 171),Z3661,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1224,Z2269,Z3899⟩,⟨Z395,Z1440,(R u123 Z2634 123),Z3986⟩,⟨Z652,(R u98 Z1730 98),Z2947,(R Z4085 u112 112)⟩,⟨(R u82 Z999 82),(R (R Z2010 u111 111) u119 119),(R u63 Z3236 63),(R u82 Z999 82)⟩⟩,⟨⟨Z184,Z1271,(R u45 Z2332 45),Z3922⟩,⟨Z455,(R (R Z1495 u95 95) u125 125),(R u117 Z2732 117),Z4012⟩,⟨(R (R Z749 u16 16) u143 143),Z1777,Z3015,(R Z4105 u112 112)⟩,⟨Z1063,Z2047,(R u63 (R u32 Z3274 32) 63),Z1063⟩⟩,⟨⟨Z262,(R u82 Z1325 82),(R u63 (R u45 Z2398 45) 63),Z3944⟩,⟨Z534,Z1535,(R u117 Z2788 117),Z4031⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1837 98),(R (R Z3096 u59 59) u188 188),(R Z4135 u112 112)⟩,⟨Z1133,(R u98 Z2145 98),Z3525,Z1133⟩⟩,⟨⟨Z332,(R Z1388 u95 95),(R u34 (R u18 Z2551 18) 34),Z3967⟩,⟨Z565,(R u32 Z1617 32),Z2897,Z4051⟩,⟨Z934,(R u98 Z1943 98),(R Z3198 u190 190),Z4155⟩,⟨(R (R Z1181 u95 95) u119 119),Z2223,Z3769,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1232 u96 96),(R u45 Z2283 45),Z3905⟩,⟨Z406,Z1447,(R Z2643 u119 119),Z3994⟩,⟨(R Z669 u109 109),(R u98 Z1737 98),Z2966,Z4090⟩,⟨(R u82 Z1009 82),Z2019,(R u63 Z3244 63),(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1280,Z2343,Z3927⟩,⟨Z497,Z1500,(R (R (R u117 Z2748 117) u119 119) u125 125),Z4016⟩,⟨(R u80 Z804 80),Z1790,(R u127 (R u123 Z3051 123) 127),Z4111⟩,⟨Z1070,(R Z2063 u112 112),Z3324,Z1070⟩⟩,⟨⟨Z307,(R (R Z1363 u59 59) u155 155),Z2446,Z3950⟩,⟨Z543,(R Z1547 u96 96),(R u63 Z2811 63),Z4036⟩,⟨(R u82 Z902 82),(R u45 Z1867 45),(R u123 Z3105 123),(R Z4140 u112 112)⟩,⟨(R Z1150 u151 151),(R u98 Z2160 98),Z3632,(R Z1150 u151 151)⟩⟩,⟨⟨Z336,(R u32 Z1400 32),(R u98 (R u82 Z2577 82) 98),(R Z3972 u112 112)⟩,⟨Z618,(R (R u32 (R Z1631 u16 16) 32) u160 160),(R (R Z2906 u119 119) u128 128),(R Z4056 u112 112)⟩,⟨Z950,Z1961,Z3220,Z4163⟩,⟨(R u32 Z1190 32),Z2230,Z3816,(R u32 Z1190 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u32 Z1200 32),Z2241,Z3849⟩,⟨Z344,(R u32 Z1413 32),Z2600,Z3979⟩,⟨(R u45 Z633 45),(R u34 (R u1 Z1668 1) 34),Z2912,Z4062⟩,⟨Z967,(R Z1984 u167 167),(R (R Z3226 u125 125) u128 128),Z967⟩⟩,⟨⟨(R u65 Z125 65),Z1239,(R (R u45 Z2298 45) u173 173),Z3912⟩,⟨(R u65 Z440 65),(R Z1470 u157 157),Z2679,Z4003⟩,⟨(R u80 Z701 80),Z1754,Z2997,Z4097⟩,⟨Z1037,Z2028,(R u63 Z3267 63),Z1037⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1297 18),(R (R Z2377 u109 109) u112 112),Z3936⟩,⟨Z522,Z1510,Z2767,Z4022⟩,⟨(R (R (R u80 Z829 80) u96 96) u112 112),(R u34 Z1801 34),(R u127 (R u123 Z3062 123) 127),Z4117⟩,⟨(R u82 Z1107 82),(R u45 Z2083 45),Z3488,(R u82 Z1107 82)⟩⟩,⟨⟨Z315,Z1370,(R (R Z2461 u16 16) u176 176),Z3958⟩,⟨Z548,(R u63 (R u32 Z1563 32) 63),(R u63 Z2826 63),Z4042⟩,⟨(R u82 Z910 82),(R u34 Z1906 34),(R u63 (R u45 Z3127 45) 63),Z4147⟩,⟨Z1156,(R (R Z2191 u59 59) u171 171),Z3642,Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1214,Z2257,Z3895⟩,⟨Z349,Z1429,Z2624,Z3983⟩,⟨Z646,(R u98 (R u65 Z1694 65) 98),(R (R Z2935 u59 59) u185 185),Z4080⟩,⟨(R u18 Z972 18),(R (R Z2005 u111 111) u119 119),(R u63 Z3232 63),(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1262,Z2329,Z3917⟩,⟨(R u65 Z449 65),Z1481,Z2692,Z4009⟩,⟨Z735,Z1766,Z3010,Z4101⟩,⟨(R u117 Z1053 117),Z2041,(R u63 (R u32 Z3271 32) 63),(R u117 Z1053 117)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1319 82),(R u63 Z2392 63),Z3940⟩,⟨Z529,Z1532,(R u117 Z2782 117),Z4027⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1828 98),(R (R Z3092 u59 59) u188 188),Z4122⟩,⟨(R u82 Z1120 82),(R u34 Z2119 34),Z3496,(R u82 Z1120 82)⟩⟩,⟨⟨Z320,(R u123 Z1382 123),(R u117 Z2525 117),Z3963⟩,⟨Z556,(R u63 Z1572 63),Z2865,Z4047⟩,⟨Z917,(R u98 Z1936 98),(R u63 (R u45 Z3140 45) 63),Z4151⟩,⟨(R (R Z1177 u95 95) u119 119),(R u123 Z2204 123),Z3670,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z88,Z1227,(R Z2270 u112 112),Z3900⟩,⟨(R u80 Z396 80),(R Z1443 u96 96),(R u123 Z2635 123),Z3990⟩,⟨Z656,(R u98 Z1731 98),(R u123 Z2953 123),(R Z4086 u112 112)⟩,⟨(R u82 Z1000 82),Z2011,(R u63 Z3238 63),(R u82 Z1000 82)⟩⟩,⟨⟨(R Z193 u66 66),Z1273,(R u45 Z2333 45),Z3923⟩,⟨Z486,(R (R Z1496 u95 95) u125 125),(R u117 Z2736 117),Z4013⟩,⟨(R Z750 u143 143),Z1778,(R u127 (R u123 Z3045 123) 127),Z4107⟩,⟨(R u117 Z1064 117),Z2053,Z3317,(R u117 Z1064 117)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1329 82),(R u63 Z2399 63),Z3945⟩,⟨Z539,Z1536,Z2793,Z4032⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1839 98),(R u123 Z3099 123),(R Z4137 u112 112)⟩,⟨Z1136,(R u98 Z2148 98),Z3559,Z1136⟩⟩,⟨⟨Z333,Z1394,(R u34 (R u18 Z2557 18) 34),Z3968⟩,⟨Z575,(R (R u32 Z1628 32) u160 160),Z2898,Z4052⟩,⟨Z935,(R u98 Z1948 98),(R Z3199 u190 190),Z4156⟩,⟨Z1182,Z2224,Z3773,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1233 u96 96),(R u45 Z2285 45),Z3906⟩,⟨(R u1 Z417 1),Z1452,Z2647,Z3995⟩,⟨(R Z670 u109 109),(R u98 Z1739 98),Z2989,Z4091⟩,⟨(R u82 Z1011 82),Z2020,(R u63 Z3245 63),(R u82 Z1011 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1285,Z2345,Z3928⟩,⟨Z512,(R u32 Z1501 32),(R (R u117 Z2749 117) u119 119),Z4017⟩,⟨(R u80 Z805 80),Z1791,(R u127 (R u123 Z3055 123) 127),Z4112⟩,⟨(R u18 Z1081 18),Z2064,Z3325,(R u18 Z1081 18)⟩⟩,⟨⟨Z308,(R (R Z1364 u59 59) u155 155),(R Z2456 u176 176),(R Z3952 u112 112)⟩,⟨Z544,(R Z1552 u96 96),(R u63 Z2814 63),Z4037⟩,⟨(R u82 Z903 82),(R Z1875 u53 53),(R u123 Z3106 123),Z4141⟩,⟨(R Z1151 u151 151),(R u98 Z2161 98),Z3633,(R Z1151 u151 151)⟩⟩,⟨⟨Z340,(R u32 Z1401 32),(R u98 (R u82 Z2583 82) 98),Z3974⟩,⟨Z621,(R (R u32 (R Z1632 u16 16) 32) u160 160),(R (R Z2907 u119 119) u128 128),Z4057⟩,⟨Z960,Z1968,Z3222,Z4164⟩,⟨(R u32 Z1191 32),Z2233,Z3820,(R u32 Z1191 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
