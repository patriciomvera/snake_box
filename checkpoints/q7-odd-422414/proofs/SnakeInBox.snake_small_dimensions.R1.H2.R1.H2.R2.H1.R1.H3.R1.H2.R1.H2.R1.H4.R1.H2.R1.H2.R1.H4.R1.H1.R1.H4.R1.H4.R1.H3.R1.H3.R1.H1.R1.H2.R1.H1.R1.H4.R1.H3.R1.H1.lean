import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2400052 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 62126769446957) (lf 1761367) (lf 1056831)) (node (lf 13892722831) (lf 66524279136281) (lf 53332555800657) (lf 117657408552976)) (node (lf 10537361555) (lf 12953559217) (lf 130307900137643) (lf 105564793733166)) (node (lf 7046897705) (lf 13758980237) (lf 68727597867123) (lf 15705071722))) (node (node (lf 9597689991) (lf 132504104607889) (lf 1777753) (lf 8657969217)) (node (lf 7674638247921714299016) (lf 136901614182553) (lf 827491) (lf 117657945423896)) (node (lf 1286289) (lf 1745097) (lf 139104127639757) (lf 12214362166)) (node (lf 58827831861259) (lf 114363102445710) (lf 2039991) (lf 138552290541646))) (node (node (lf 900803498022609030) (lf 4094107701) (lf 136903762026649) (lf 3195205)) (node (lf 954848893111279762) (lf 1548349) (lf 15638257863) (lf 126454307012636)) (node (lf 10773348927599370633250) (lf 118211393151111) (lf 7449927727) (lf 14362001466)) (node (lf 15906218155) (lf 132505178595473) (lf 16712114409) (lf 16643981408))) (node (node (lf 15944059559947) (lf 279253966913847318) (lf 68725987057749) (lf 3178869)) (node (lf 12282159251) (lf 1135011022027194524) (lf 132506789404841) (lf 786467)) (node (lf 100617059377319) (lf 8560262142083443769480) (lf 1990771) (lf 128655746220096)) (node (lf 97318524477583) (lf 14430134419) (lf 4722929499901061333084) (lf 136354877866086)))) (node (node (node (lf 1597575) (lf 106114751783085) (lf 52232641470487) (lf 909407)) (node (lf 113811198697611) (lf 106115288719541) (lf 576514084926357584) (lf 131951059927056)) (node (lf 10537361547) (lf 614467) (lf 1062978719843958954) (lf 117659421818926)) (node (lf 15637749927) (lf 15906480269) (lf 136905641320629) (lf 16643981379))) (node (node (lf 10134610055) (lf 1466419) (lf 53332287348761) (lf 3293443)) (node (lf 5570453523) (lf 9150449853405433495704) (lf 1876195) (lf 131951596797976)) (node (lf 1581201) (lf 1876181) (lf 132507057627309) (lf 12214599734)) (node (lf 129204227498123) (lf 53331750412361) (lf 1892567) (lf 126458199326806))) (node (node (lf 1812062219) (lf 12148170901) (lf 1117012018962530456) (lf 3162439)) (node (lf 30238247673863) (lf 68723839311931) (lf 15504007335) (lf 136349911810076)) (node (lf 1417385) (lf 7047094345) (lf 62129856946257) (lf 15435874362)) (node (lf 15906349229) (lf 941365585509941392) (lf 16712016057) (lf 15704342629))) (node (node (lf 918828892453707914) (lf 12282388647) (lf 68725987057693) (lf 3252619)) (node (lf 14429905047) (lf 4228341815) (lf 132506789159081) (lf 15436374118)) (node (lf 127004935774343) (lf 129206509478091) (lf 549502933931933778) (lf 138551351017536)) (node (lf 96768768655502) (lf 1744981) (lf 139104664527069) (lf 136355146301546)))) (node (node (node (lf 1335443) (lf 132503030849705) (lf 423386749323591702) (lf 8658067577)) (node (lf 13892968591) (lf 136902151184567) (lf 63229100089443) (lf 85772107743256)) (node (lf 14832345229) (lf 1663171) (lf 68727060930667) (lf 126455514972206)) (node (lf 15637881001) (lf 4058644027621966921742) (lf 139104933028021) (lf 13825212494))) (node (node (lf 13355901063) (lf 63225878470707) (lf 66526963769417) (lf 3178789)) (node (lf 14161207443) (lf 67624059232299) (lf 1892455) (lf 95667980976156)) (node (lf 319523) (lf 56630687948871) (lf 7584211051) (lf 131953610063926)) (node (lf 1053936882281627786) (lf 53331750395921) (lf 2039929) (lf 136353804124246))) (node (node (lf 13624254603) (lf 16443187381) (lf 14832787611) (lf 3162467)) (node (lf 10256777027746147745798) (lf 68723839311917) (lf 1908841) (lf 475171)) (node (lf 1876141) (lf 15638012103) (lf 132507057660081) (lf 16643981370)) (node (lf 26941189349415) (lf 1728595) (lf 8389615723) (lf 16242221170))) (node (node (lf 43433863553039) (lf 35737953558581) (lf 14832738461) (lf 85771570872336)) (node (lf 48932092846089) (lf 35738356260921) (lf 9150666052578913616040) (lf 16241279011)) (node (lf 6715398561535624495238) (lf 129206509461643) (lf 16443662563) (lf 14362894422)) (node (lf 26941189365777) (lf 14564368595) (lf 139104597409980) (lf 138554572243056)))) (node (node (node (lf 1543626759) (lf 132504104607917) (lf 118211661586583) (lf 8658034801)) (node (lf 9731956877) (lf 136902151184565) (lf 8634112179769926238370) (lf 10201022488)) (node (lf 1237135) (lf 1646787) (lf 110016382146554406048989228) (lf 136351119769646)) (node (lf 32438747504683) (lf 114912858267791) (lf 9150688575524852891828) (lf 128656685744206))) (node (node (lf 84122371432583) (lf 1089970077883973778) (lf 119311441764505) (lf 3244331)) (node (lf 7748434236364146507923) (lf 4501284810151336230938) (lf 495452590436827174) (lf 113260167282716)) (node (lf 1368227) (lf 127007486189767) (lf 7449960551) (lf 12885426234)) (node (lf 4094042157) (lf 132505178595533) (lf 576527280542384216) (lf 15435874400))) (node (node (lf 11476885643) (lf 9002857885867424759956) (lf 14765670554) (lf 3309929)) (node (lf 12282175639) (lf 139101174472861) (lf 108807456308923179341512744) (lf 13825064995)) (node (lf 30239724216359) (lf 14027399305) (lf 1085497268139327664) (lf 117660629778496)) (node (lf 4058562945784431820814) (lf 14430150867) (lf 8255266875) (lf 16913309820))) (node (node (lf 9731956871) (lf 35737953558553) (lf 1135028616360984732) (lf 9664151568)) (node (lf 7969822186296669536392) (lf 576496490592567344) (lf 4501501009324950700074) (lf 16912449571)) (node (lf 8486322024707295297670) (lf 7315628109) (lf 16309313747) (lf 1876163)) (node (lf 35737416622097) (lf 14832836821) (lf 1139544861982818492) (lf 35737416622097))))) (node (node (node (node (lf 1138823) (lf 35737416572945) (lf 48934106587207) (lf 1007727)) (node (lf 113811198713999) (lf 66524816023605) (lf 4722803383716721393744) (lf 9664462864)) (node (lf 10537361547) (lf 12953526449) (lf 129207851638955) (lf 11677491246)) (node (lf 11879653543) (lf 14832771277) (lf 112434676543674628493180980) (lf 16107044931))) (node (node (lf 10134560903) (lf 7084346957107568115856) (lf 53332287348821) (lf 8657838145)) (node (lf 1204243) (lf 9150449853405433594024) (lf 860261) (lf 10201333784)) (node (lf 1581213) (lf 1876169) (lf 139104127639725) (lf 13087719478)) (node (lf 90068884478223274941366282) (lf 113813011087502) (lf 1990887) (lf 14362083414))) (node (node (lf 900812294652502150) (lf 7852204085) (lf 136903761928345) (lf 3227973)) (node (lf 954862087250813074) (lf 35738222026805) (lf 15638257831) (lf 128653330300956)) (node (lf 1384611) (lf 127007486173319) (lf 7449731119) (lf 786490)) (node (lf 12685025453) (lf 132505178579089) (lf 16712114393) (lf 16912449632))) (node (node (lf 24740957921293) (lf 279253416822489110) (lf 53332555767837) (lf 3277173)) (node (lf 14429642899) (lf 4362592315) (lf 136904835915977) (lf 1335392)) (node (lf 96218610196615) (lf 1663051) (lf 64329148555347) (lf 131954281152576)) (node (lf 96218744414351) (lf 133605092909203) (lf 4722929499901061333052) (lf 138553901154406)))) (node (node (node (lf 1204363) (lf 97318524526737) (lf 52232641372183) (lf 909375)) (node (lf 11745222791) (lf 101717107974297) (lf 576514084926324816) (lf 133050571571216)) (node (lf 1269907) (lf 680003) (lf 129758144315562) (lf 11677728814)) (node (lf 12416589993) (lf 1695823) (lf 139104664576213) (lf 16644595832))) (node (node (lf 11208351879) (lf 32439284441139) (lf 66526426882073) (lf 3326211)) (node (lf 10134659219) (lf 33539064487979) (lf 1908965) (lf 133051108442136)) (node (lf 10537345169) (lf 1026937276964864194) (lf 8855504637150434525356) (lf 15369420854)) (node (lf 129204361715851) (lf 62128917192783) (lf 1892535) (lf 128657222615126))) (node (node (lf 5033287691) (lf 16443154611) (lf 1117012018962432152) (lf 3162443)) (node (lf 47832447000599) (lf 68723570860061) (lf 127008828350631) (lf 138548935098396)) (node (lf 1482921) (lf 7047159881) (lf 62129856716849) (lf 15704342586)) (node (lf 15906218125) (lf 1080978823360118928) (lf 136905641238745) (lf 15705350250))) (node (node (lf 918828892453732493) (lf 12282290327) (lf 16980353237) (lf 3187075)) (node (lf 7896026202252887867526) (lf 4228341807) (lf 136904835670185) (lf 15704342563)) (node (lf 100617059360903) (lf 15772262603) (lf 549502933931933746) (lf 13825065027)) (node (lf 96218677297294) (lf 7852433491) (lf 139104664527037) (lf 138554169589866)))) (node (node (node (lf 1597587) (lf 106114751783057) (lf 423386749323493398) (lf 8658067569)) (node (lf 7600842263877932630150) (lf 101717107875993) (lf 106993846205060452603936802) (lf 10939990040)) (node (lf 8117414155484147122316) (lf 1728707) (lf 68726792478797) (lf 128654538260526)) (node (lf 15637749897) (lf 4058707078566841499662) (lf 139104664330421) (lf 13825253454))) (node (node (lf 13356032135) (lf 100617462112403) (lf 53332287234073) (lf 3227941)) (node (lf 12013756563) (lf 67624059232283) (lf 495453140528414790) (lf 100066027552796)) (node (lf 352291) (lf 98530627489893313900199942) (lf 7584211047) (lf 133053121708086)) (node (lf 1053937981793255562) (lf 62128917192777) (lf 70926621122649) (lf 138552827412566))) (node (node (lf 10403045515) (lf 12685058197) (lf 14832722075) (lf 3260771)) (node (lf 10268893331) (lf 68723839311901) (lf 66528037642343) (lf 1335354)) (node (lf 1876149) (lf 13490512009) (lf 132506789224625) (lf 16912449594)) (node (lf 61026184060967) (lf 63227757764691) (lf 8389615675) (lf 16643981413))) (node (node (lf 9731956875) (lf 31339772813337) (lf 16980353181) (lf 10939924496)) (node (lf 12416393367) (lf 35738222010417) (lf 1925227) (lf 16241680498)) (node (lf 8486322024707362447522) (lf 15772246155) (lf 16443662547) (lf 786499)) (node (lf 62125695688749) (lf 14832804051) (lf 139104597278908) (lf 136355683172466)))) (node (node (node (lf 4764852231) (lf 132503030833297) (lf 14430134423) (lf 8658034785)) (node (lf 14026940559) (lf 136901614280857) (lf 8929260084949279064226) (lf 105563317338136)) (node (lf 10403111055) (lf 1679555) (lf 139104396091627) (lf 138550143057966)) (node (lf 58827831877675) (lf 113813078204559) (lf 2040051) (lf 131955220676686))) (node (node (lf 92919001325703) (lf 1089971177395601554) (lf 136903762043081) (lf 3309867)) (node (lf 99516071190675) (lf 4501284810151336165402) (lf 15638257891) (lf 117658213859356)) (node (lf 1400995) (lf 113812943986823) (lf 7449960527) (lf 548922)) (node (lf 7315365933) (lf 114912858316945) (lf 576527280542384184) (lf 15704342624))) (node (node (lf 13624369291) (lf 1499191) (lf 14765605018) (lf 3244397)) (node (lf 14429659287) (lf 139100905971869) (lf 108807751488355205353373736) (lf 13825761358)) (node (lf 56628540153895) (lf 15638143177) (lf 132506990543024) (lf 12885688384)) (node (lf 4058562945234340462606) (lf 16309199059) (lf 2072701) (lf 128658296356966))) (node (node (lf 96216999387271) (lf 66524816023607) (lf 6510338135) (lf 105562780467216)) (node (lf 1269787) (lf 576496490592534576) (lf 4501501009324950503466) (lf 16912769148)) (node (lf 1384489) (lf 14027432139) (lf 16309182643) (lf 15435874371)) (node (lf 62126769446959) (lf 16443449557) (lf 1056891) (lf 62126769446959))))) (node (node (node (node (lf 1204359) (lf 62126769446953) (lf 52232775720983) (lf 1007711)) (node (lf 11745222795) (lf 66524816023593) (lf 436900847076180048) (lf 126453501706256)) (node (lf 1286299) (lf 106115490054320) (lf 129758144512202) (lf 13087653934)) (node (lf 12416524455) (lf 15906513101) (lf 112434676557187076642734132) (lf 16107724912))) (node (node (lf 11208302727) (lf 8855234388183685070992) (lf 53332287348809) (lf 3162371)) (node (lf 1812127763) (lf 9150449853405433594008) (lf 893029) (lf 126454038577176)) (node (lf 1253521) (lf 1745101) (lf 139104396091597) (lf 113261912113206)) (node (lf 96218878664843) (lf 1712209) (lf 1990871) (lf 14362124374))) (node (node (lf 900812294652559497) (lf 12416622771) (lf 1117012018962530504) (lf 3293509)) (node (lf 954862087519248530) (lf 35738222026797) (lf 128108608413863) (lf 131951865233436)) (node (lf 1417379) (lf 8486466154191170060422) (lf 110620845065368920025317422) (lf 827450)) (node (lf 11879686285) (lf 132505178546321) (lf 16712114361) (lf 15435874405))) (node (node (lf 918820095555379338) (lf 12416639143) (lf 68725987057741) (lf 3309941)) (node (lf 12282159239) (lf 4362592311) (lf 136905372803273) (lf 1876003)) (node (lf 127005338443943) (lf 12175328511995280900106) (lf 64329148424243) (lf 133053792796736)) (node (lf 96768768688294) (lf 16309182611) (lf 4722929499901061201980) (lf 131957099724906)))) (node (node (node (lf 1335435) (lf 132503030849709) (lf 423386749323591750) (lf 778303)) (node (lf 13892706439) (lf 106115288719529) (lf 576514084792107088) (lf 136349106503696)) (node (lf 1269899) (lf 811075) (lf 129207784521898) (lf 11677769774)) (node (lf 11879653513) (lf 61028331806791) (lf 139104664576181) (lf 16913031292))) (node (node (lf 13355835527) (lf 63225610018867) (lf 66526963769429) (lf 3350935)) (node (lf 14161191059) (lf 67624059232307) (lf 1941733) (lf 136349643374616)) (node (lf 12953297049) (lf 1630279) (lf 9298226494919463764140) (lf 126456051843126)) (node (lf 783720904639398026) (lf 53331750412305) (lf 1761463) (lf 131955757547606))) (node (node (lf 2885902347) (lf 12685090997) (lf 1117012018828214424) (lf 3162451)) (node (lf 47832446984211) (lf 35738221977629) (lf 15503777959) (lf 11678277678)) (node (lf 1876137) (lf 14027399367) (lf 132507057856721) (lf 16107044922)) (node (lf 8707709976289488486540) (lf 1080978823360086160) (lf 1121530463204868280) (lf 16108003440))) (node (node (lf 1171471) (lf 828762948696850582) (lf 14832803997) (lf 3219847)) (node (lf 1253401) (lf 4228309039) (lf 8855486620552901755048) (lf 15704809578)) (node (lf 127005875364007) (lf 15772278987) (lf 549502933931802674) (lf 13826023502)) (node (lf 1450033) (lf 6241853525) (lf 139104127525053) (lf 133057014022256)))) (node (node (node (lf 873787397950750854) (lf 132504104607919) (lf 423386199232135190) (lf 8658067553)) (node (lf 360314359609671688) (lf 136901614297241) (lf 106994141370980030466244642) (lf 95667712540696)) (node (lf 1269911) (lf 1859779) (lf 68727060930637) (lf 131953073193006)) (node (lf 8560118009301034123400) (lf 4058707078566841466894) (lf 9298276040563618513108) (lf 15369617486))) (node (node (lf 7305658333200028598407) (lf 819754100241744018) (lf 66526963769369) (lf 3309861)) (node (lf 14161240211) (lf 32439015923739) (lf 495453140528414758) (lf 10469457948)) (node (lf 417827) (lf 98531217785703672605851654) (lf 7584211023) (lf 136351656640566)) (node (lf 3288703019) (lf 53331750363153) (lf 70926621122617) (lf 827488))) (node (node (lf 11476787339) (lf 16443220149) (lf 14161633435) (lf 3342691)) (node (lf 118207768879251) (lf 139101174472885) (lf 66527500755017) (lf 12886237248)) (node (lf 1026919682631073954) (lf 14564335817) (lf 132506990739664) (lf 13087801408)) (node (lf 4058562945784431853606) (lf 63227757748243) (lf 8255332459) (lf 16644874360))) (node (node (lf 96216999387275) (lf 66524279136309) (lf 139103053717661) (lf 95667175669776)) (node (lf 12416393353) (lf 4722659250934311747632) (lf 61030211084331) (lf 16643981347)) (node (lf 8486285992611741450374) (lf 8634004080183119200394) (lf 16443662515) (lf 1597536)) (node (lf 35737416622121) (lf 16443416787) (lf 139104060407996) (lf 138554706460786)))) (node (node (node (lf 4764917767) (lf 132504104607913) (lf 14430036119) (lf 8658034753)) (node (lf 114910844559501) (lf 136902151184553) (lf 8929278099347788546210) (lf 13087473688)) (node (lf 10335993998) (lf 1745091) (lf 132507057873101) (lf 12214288438)) (node (lf 32438747488267) (lf 114363102478534) (lf 2040039) (lf 133054732320846))) (node (node (lf 110512261243017) (lf 1482805) (lf 119311441666201) (lf 3350935)) (node (lf 99516339626131) (lf 4501275802401721630746) (lf 128108608643271) (lf 10469769244)) (node (lf 1466531) (lf 118210990497927) (lf 7449960495) (lf 1597498)) (node (lf 11879686315) (lf 132505178595529) (lf 576527280542253112) (lf 16107044960))) (node (node (lf 13624500363) (lf 279253966913945638) (lf 14094516378) (lf 3211631)) (node (lf 100615582834823) (lf 139100905906333) (lf 136905372803303) (lf 14362001443)) (node (lf 56628540203047) (lf 14564270217) (lf 132506722107568) (lf 15369502784)) (node (lf 97318524510375) (lf 14295916691) (lf 68727732084797) (lf 131956831289446))) (node (node (lf 113809185431687) (lf 31339772715033) (lf 6510338127) (lf 13087408144)) (node (lf 32437539397651) (lf 106115557171377) (lf 4501501008774590709802) (lf 100067235512366)) (node (lf 7046766631) (lf 14832738507) (lf 1099011914909499570) (lf 15436636262)) (node (lf 62125695688721) (lf 16443482325) (lf 1056879) (lf 62125695688721))))) (node (node (node (node (lf 1335431) (lf 62126769446929) (lf 52232641470535) (lf 1007679)) (node (lf 13892706443) (lf 66524816023577) (lf 576514084926357592) (lf 128652524994576)) (node (lf 10537361555) (lf 581699) (lf 129758144512170) (lf 113261375242286)) (node (lf 11342766217) (lf 15906611405) (lf 139104933028083) (lf 16241942642))) (node (node (lf 13355786375) (lf 8855301943827363070096) (lf 66526963769431) (lf 3187075)) (node (lf 5570224147) (lf 9150418326558640242840) (lf 958565) (lf 128653061865496)) (node (lf 1581209) (lf 1876173) (lf 139104396091565) (lf 117659958689846)) (node (lf 129204361732267) (lf 53331750412365) (lf 1990839) (lf 15369683030))) (node (node (lf 1138699) (lf 12685058227) (lf 977398781112287384) (lf 3342661)) (node (lf 1237015) (lf 35738222026781) (lf 15504007367) (lf 133051376877596)) (node (lf 1482915) (lf 1646665) (lf 1974385) (lf 1876026)) (node (lf 15906250925) (lf 1080978823360118984) (lf 16712016089) (lf 15436914790))) (node (node (lf 918828891648401546) (lf 12416639127) (lf 53332555702301) (lf 3342709)) (node (lf 14429642887) (lf 4362592303) (lf 136905372803241) (lf 1876131)) (node (lf 100616656707719) (lf 13893214411) (lf 67627683438675) (lf 136352327729216)) (node (lf 96768768688270) (lf 8929188018558074372242) (lf 4722929499900524331068) (lf 133056611369066)))) (node (node (node (lf 1597579) (lf 106114751783081) (lf 3468384250458863616022) (lf 576527829895462974)) (node (lf 113811198697607) (lf 106115288719513) (lf 1859683) (lf 138548129792016)) (node (lf 12684861595) (lf 1630403) (lf 1941613) (lf 15369355310)) (node (lf 15637815465) (lf 4058707078566841499718) (lf 139104933028053) (lf 117661569302606))) (node (node (lf 11208417415) (lf 32439284424723) (lf 53332287332377) (lf 3162391)) (node (lf 12013723795) (lf 33539064422427) (lf 2007269) (lf 138548666662936)) (node (lf 105563586494608) (lf 47834058006599) (lf 9298240007367613317292) (lf 128655075131446)) (node (lf 1053937981860438178) (lf 62127843434513) (lf 1117025763931635894) (lf 133055269191766))) (node (node (lf 11476770955) (lf 12416622741) (lf 14832787659) (lf 3318163)) (node (lf 47832446984199) (lf 68723839311925) (lf 1044962122311188646) (lf 12215148598)) (node (lf 1482925) (lf 14564270279) (lf 132507057856689) (lf 16241279034)) (node (lf 1433647) (lf 1080978823225868432) (lf 8389615731) (lf 16241279077))) (node (node (lf 43431850270727) (lf 1515577) (lf 16980353229) (lf 83572547584016)) (node (lf 48929945346057) (lf 1581121) (lf 9150634525732254580904) (lf 16107462768)) (node (lf 127005338427527) (lf 13893197963) (lf 549502383035138098) (lf 14362001475)) (node (lf 35737416622125) (lf 7852499029) (lf 139104597410012) (lf 136355548954736)))) (node (node (node (lf 1105927) (lf 132503030849681) (lf 14430134471) (lf 8658067521)) (node (lf 360314359609655304) (lf 106115288703129) (lf 133606435250403) (lf 100065759117336)) (node (lf 1269903) (lf 11953940565911115726914) (lf 68727060930605) (lf 133052584837166)) (node (lf 1400875) (lf 114912858300559) (lf 9298276040563618513076) (lf 126457662455886))) (node (node (lf 13745036271623) (lf 1089971177462849698) (lf 136903762043093) (lf 3326245)) (node (lf 14161436819) (lf 4501284810151336230954) (lf 495453140528185382) (lf 105563585773596)) (node (lf 811043) (lf 118211393167559) (lf 7584210991) (lf 138550679928886)) (node (lf 7315234859) (lf 62128917192721) (lf 66528306077785) (lf 1876064))) (node (node (lf 13624270987) (lf 16443154581) (lf 14765670602) (lf 3211625)) (node (lf 10268893319) (lf 139101174472877) (lf 66527500754985) (lf 1597603)) (node (lf 1368103) (lf 15638077641) (lf 132506990739632) (lf 113262583201856)) (node (lf 4058562945784431853582) (lf 12470386349580669698066) (lf 8255332411) (lf 16912449637))) (node (node (lf 113809185431691) (lf 35737953558569) (lf 139103053652125) (lf 100065222246416)) (node (lf 14564139161) (lf 576496490592567352) (lf 4501501009324950700106) (lf 16644333688)) (node (lf 8486322021408760414342) (lf 6241755211) (lf 134706483716307) (lf 1876035)) (node (lf 26941189333009) (lf 14295916693) (lf 1139544861982818492) (lf 138555109113976)))) (node (node (node (lf 4765048839) (lf 132503030800529) (lf 972895731106496662) (lf 8657969249)) (node (lf 14027202705) (lf 136902151184537) (lf 1876069) (lf 113259898847256)) (node (lf 1286297) (lf 1679561) (lf 132507057873069) (lf 105565330604086)) (node (lf 58827831894059) (lf 114363102478478) (lf 2040023) (lf 136353267253326))) (node (node (lf 756688309946753158) (lf 7852171315) (lf 136903762043033) (lf 3178821)) (node (lf 117108525703317) (lf 4501284809600976371738) (lf 128108608643239) (lf 15369207836)) (node (lf 1859747) (lf 127008023109831) (lf 7449927759) (lf 13825065018)) (node (lf 12684992683) (lf 114912858284177) (lf 576527279736946744) (lf 16241279072))) (node (node (lf 7453250302387237781643) (lf 279253966913945622) (lf 1810525) (lf 3285391)) (node (lf 118207768879239) (lf 864795044384964764) (lf 132506789404873) (lf 14362632278)) (node (lf 56628540137479) (lf 15638012041) (lf 1085497268139327664) (lf 126456722931776)) (node (lf 97318524510351) (lf 16309215443) (lf 68727329366109) (lf 133056342933606))) (node (node (lf 11745239183) (lf 66524279136297) (lf 6376054863) (lf 113259361976336)) (node (lf 32437539397643) (lf 12953559225) (lf 130307900334283) (lf 11677417518)) (node (lf 3825606697) (lf 15906480331) (lf 2007157) (lf 15704342595)) (node (lf 35737416605713) (lf 9003002018649834406036) (lf 1056863) (lf 35737416605713))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fe634181fd0e15 0x1fee0fe82070e01 0x1fec33a81fb0cf5 0x1ff629a838e8ff7) (w 0xeac29a847d071d 0x14cc29a87968fff 0x200e1aa832a9003 0x20161d1834d073d)) (q (w 0x201e3ee85370e21 0x201c29985410e29 0x20260fc82fa900f 0x1f02405c15d0971) (w 0x1a92406c7b909a6 0x2046269880f886a 0x1fbc3de84350d51 0x1f8440787b89027))) (q (q (w 0x9ec10382fa901f 0x11361aa844c902b 0x16e240bc43d0655 0xb9437e481989a6) (w 0xedc342481b85ce 0x14cc307481d8fba 0xb9413d825c903f 0x208e1b684569043)) (q (w 0x209618883150a09 0xe84413c37b1005 0xeec1df832a9053 0xefe196840c8777) (w 0x20ae1cb83590069 0x122a416c15d03a9 0x15dc282482f874a 0x7ec17d483188ae)))) (q (q (q (w 0x20d616386c49067 0x1c7241bc3b70915 0x1f7241cc2e305ca 0xe8a41dc5310a72) (w 0x67c0eb48299052 0xb9c17186fe907b 0x2106213848a907f 0x472421c11f0d75)) (q (w 0x1314277484581d2 0x7ec0ea484786a2 0x94021484985d6 0x212e26985be8087) (w 0x15c285484d8c22 0x7042f8484f83ce 0xb2417b4851837e 0x215628d855490a7))) (q (q (w 0x1ce242bc51b0a09 0x5242cc75305b2 0x1c9242dc7710dbe 0xbe242ec6fd0122) (w 0x42400a485f85c6 0x188c3a14861820e 0x185c3e148638e72 0x1bec3c6801490cb)) (q (w 0x1d5436a801490cf 0x1b8c3ba801490d3 0x1cf4369801490d7 0xc5c316864690db) (w 0xf8400a486f8c6e 0x21ce1b7875690e3 0x21d6237836708b5 0x79221cc439102d))))) (q (q (q (q (w 0x21c3c8481782da 0x21c00a487790d6 0x11ec3b886df0f1e 0x11fc3d1487990ee) (w 0x21e643c887b88fa 0x1c2a43ec39b083d 0x117243fc7910122 0x11ec3ac487190e2)) (q (w 0x24438448818eb6 0x220e43f847b0f1e 0xcac373c6e70029 0x42c0868014910b) (w 0xc441898456910f 0x222e2de87c09113 0x223625684af0bdd 0xcac2cc83850bdd))) (q (q (w 0x1c8c3678014911f 0x1c9c13d87b09123 0x11bc19548938eb2 0x1c9c2138734912b) (w 0x9ec3e048978e52 0x47244cc7290eb6 0x8240aa489b8122 0x227e04881e6913b)) (q (w 0x552450c5cf0bc9 0xc5a451c7a70dbe 0x12bc2f848a58c7e 0x1bec0aa48a7895a) (w 0x150426c48a98fb2 0x9ac0f548ab8a6e 0x5043168636915b 0x18de05884588c5b)))) (q (q (q (w 0x1d0244ec20f1139 0x22c63a188af88f6 0x22ce04380850e0d 0x1c0245ac0850239) (w 0x1c7c04888b785da 0xb9442e48b98eae 0xc1245cc8b905ce 0x42c00a48bb842a)) (q (w 0x22fe23d8488917b 0x230630a86110f81 0x230e30c861f0f81 0x23163ad861b0ecd) (w 0x2314311861d0f81 0x1ca430d8734918b 0x23261878344918f 0x232e3be85330f09))) (q (q (w 0x7aa466c36f08ad 0xb1c36548cf82da 0x173c30748d18592 0x1d2416386c091a7) (w 0x1b1c163874e91ab 0x23662a1875691af 0x236e36687050029 0x23763c7853f0f51)) (q (w 0x237e3b686db0029 0x1f82470c4910f75 0x5d2471c7b90c36 0xd5c27748e58272) (w 0x1f92473c55b0aae 0x7a2474c5390a66 0x1fba475c161041e 0x230e46187bd0c36)))))) (q (q (q (q (q (w 0x23b61aa835b0ab9 0xe8c1aa837b079d 0x14f438a48ef8742 0x14c438948f18fca) (w 0x1c62478c8f10a6e 0x1eea479c709084e 0x23de38588f58a7a 0x23e61de84df06c1)) (q (w 0x23ee0df81c90a15 0x23f625683850a5d 0x23fe1908325079d 0x1efc480c5810b79) (w 0x21343dc89038b46 0x32c13049058bfe 0x55c1328729120f 0x17fc481490983d2))) (q (q (w 0x240c40685be9207 0x1ca2481c7c10bfe 0x18340ab826504c2 0x89a485c47b04de) (w 0x7a40f5818b037a 0x1a8c09281271216 0x2443e0842b080a 0x151c23f847b0f22)) (q (w 0x242e1a183a0880b 0x1f04202826f1209 0x41408e440588f6 0x85c154812f04ce) (w 0x1a8c484818b042a 0x10143de826f0c1a 0x11fc3c880910f86 0xb4c17b440588f6)))) (q (q (q (w 0x49c08f88810d7a 0x9bc30685ff080a 0x101623d87c30802 0xaea482c8091101) (w 0x1af41658909833e 0x181407d81050e86 0x8c43a1490d8c1a 0x1ee42d187bf121f)) (q (w 0x1ca4130825f02ba 0x243408e80c704ce 0xa92488c26f0c1a 0xa9a152c2a90296) (w 0x1f0a154c149029e 0x101438587bb1222 0x49c482491188f6 0x16042de842b0d46))) (q (q (w 0x1004137860d0bfe 0x2022489c47b0f82 0x1a8a48ac60d0bfe 0x24544408127120e) (w 0x1efc2d187b902ba 0x9bc30687291226 0x1172489c40108f6 0x15a448bc36307a2)) (q (w 0x10ac2de491989fa 0x17fc14786a31237 0x1604482847b04de 0x1a0c48985a70f7e) (w 0x101438589110102 0x11ec3e087910f86 0x18342ff840108fe 0x243c2b5440584de))))) (q (q (q (q (w 0x12442d687290c0a 0x1efc2c085a90f72 0x10143dd87a30b4a 0xae2482c7c10f86) (w 0x244e16589118462 0x14b248ec5570f79 0x6442ae8557070a 0x13bc2ae491f829a)) (q (w 0x239c296831f070a 0x16b448f82a302a6 0x53c15149218b52 0xdf41ba49238292) (w 0x244492c45908ba 0x15406d811c924f 0xa9449181b100b2 0x3aa494c13b0b5a))) (q (q (w 0x15408e826701e6 0xa92495c0030016 0x99e08e826701e6 0x24ac13380910365) (w 0x9940f4492b8276 0x6cc0de89230122 0x1e3c49580590362 0x11f4202813b1252)) (q (w 0x234417b4929920a 0x17fc44081051162 0x1d5a495c26f0c1a 0x107c22a83a305f6) (w 0x6140f681770066 0x18342ff81eb03ce 0x24b62d485ad04de 0x2122497c18b0445)))) (q (q (q (w 0x1e643cd815d033e 0x1c943cb87070e7e 0x5ca424c6090eae 0xd0401a4931830a) (w 0xc3c189841e9267 0x24c449988bc926b 0x24b449789211092 0x16a4494890508fa)) (q (w 0x24d409280f51246 0x16b415280db01ee 0x51c15140f59256 0x43407a49298286) (w 0x3d649585ad1252 0x2484495c3cf0739 0xc3c18883190636 0x2440408015125e))) (q (q (w 0x16b44948923011a 0x24bc49088489253 0x24a446f808b00f2 0x3d4029890508fa) (w 0x42c2d689230b52 0x248604680149093 0x1b7c3b8878f0216 0x101407a80531092)) (q (w 0x1a0207ac90508fa 0x17fc44088831012 0x11f4202826f0c1a 0x3d41338081120a) (w 0x117407b887c9093 0x24a415280e307c2 0x99c04388490b5a 0xb4c45040f581ea))))))) (q (q (q (q (q (q (w 0x160435c80f788d2 0x1694152879d023e 0x1e3c3cf87a10b5a 0x3d423e85ff0eae) (w 0x107a07ac905080a 0x11741b3839b0872 0x15a2133c3e101aa 0x17fc07b42a587a2)) (q (w 0x212621a85bc81ef 0x181443ec2310ad5 0x24a61a083a29247 0x41423c492d802a) (w 0xc6c18e888908ba 0x107a497c3110626 0xd9c1cd847907f2 0x42c1f0845d08b2))) (q (q (w 0x7b40eb493581c6 0x24e648087ae926f 0x160409388490d3d 0x17fc3c785a50f3a) (w 0x5249dc47d04de 0xdbc49ec0e701c6 0x16f249fc45d023a 0x16943f649418bfe)) (q (w 0x12b429649438f5a 0x15742ab83b9128b 0x16a42d287de928f 0x1ea42d187ae9293) (w 0x17fc425494b9292 0x239c18f852c929b 0x247c4a384ab09de 0x251c4a68942928f)))) (q (q (q (w 0x25042c0894b0962 0x24e24a1c26f0552 0xc0c4a185a70b5a 0x3d449d826f0bfe) (w 0xaea49cc405120a 0x10d449c49438596 0x20442dd494f920a 0xc0c49c89471026)) (q (w 0x169415486ab0b02 0x253c35085ad0b52 0x3d449d826f0bfe 0x3d40938405120a) (w 0x251c42587f09023 0xaa43578303086a 0x1e8413785ff024e 0x16a43f185ad08fa))) (q (q (w 0x24d609189349027 0x101440888130f65 0x52408c0f5120a 0x204e043808d126a) (w 0x24d608e841b127d 0x24e64778455083d 0x45400a83410746 0x251c49a810b021a)) (q (w 0x49c15481290606 0x1ec42d685a91026 0x204437b878b0f3e 0x1014482847d01ea) (w 0x22c448986ba81eb 0x183430280fb020a 0x204616585e6880b 0x31c12f82310e81))))) (q (q (q (q (w 0x1ecc3938405023a 0x1684137860d0f5e 0x101607a859f0b36 0x55c0ae81e90e15) (w 0x244e3068261120b 0x57449dc23104c5 0x244c104870b0e86 0x1efc35181550196)) (q (w 0x1b8c3db87290f72 0xa6414e840508f6 0x1684137860d053e 0x101607a859b0b3a) (w 0x7b430685ff05f5 0x102c25c493f84de 0x124449f89051226 0x1eec39487b90f7e))) (q (q (w 0x1684137860908f6 0x1014440859b0b3a 0x22c2205c0f50b3e 0x1ecc30685ff10a6) (w 0x9bc20288810816 0x1d02202c0f50b3e 0x18240ed840b833e 0x67c0ed49138c1a)) (q (w 0x1c9c0ae88b1127f 0x183430487a90f56 0x220c036859d0b42 0x24fa4a3c59f10f6) (w 0x9724a7c60d0c12 0x253c3a149518c1a 0x1ca43dc815d12a7 0x220c4a3847b0f76)))) (q (q (q (w 0x167c43d840500da 0x3d607a85a10b3a 0x4318866b0c49 0x1b44a944058282) (w 0x1d9c2cf888092a7 0x1cfc040867892ab 0x22c24acc47d12af 0x1ce439e86d31026)) (q (w 0x24544adc47d0e7e 0x254c036894f12b2 0x1f9c118874a92a7 0x244c3d5495392a6) (w 0x244e2d2806d08f6 0x244c3dd893f0e85 0x1b4306860912a6 0x254e40987649227))) (q (q (w 0x244e306891304b9 0x21ac08583e11249 0xe2c43d80850116 0x24963ba887f0e16) (w 0x237c08583e1124d 0x249e45987070116 0x42c13388490d29 0x1c6c38c80150b02)) (q (w 0x23438b870f0d9a 0x169449789270122 0x11f444188b30b3e 0x17fc4898959924a) (w 0x5742ff89589227 0x102412f49139226 0x256630686050ada 0x1f044aec581121e)))))) (q (q (q (q (q (w 0x16a42ce87bf0f46 0x244c3e187b90b46 0x1a14404875e92bf 0x24404088130e22) (w 0x16a43cb86e90efa 0x258623e860d0bfe 0x49c44080f71085 0x11ec4a084350d42)) (q (w 0x1ea42ce87b10f66 0x257c23d894b12c2 0x16743d848439226 0x252c3d987a90b02) (w 0x1f842c087e29283 0x210c4a0859f0b52 0x244c4af847b1296 0x19dc404871e9087))) (q (q (w 0x1c9442e80811026 0x17fc2d687230d9e 0x244e23e88430c1a 0x9b44578157127d) (w 0x1604248856b0452 0x1ec43d787a901c2 0x16842d385ab10b6 0x220c3938087011a)) (q (w 0x244c3d587b30f1e 0x1824302847d08f6 0x210c03680f50c1a 0x9b40ab84b89227) (w 0x15ac2b48229080e 0x384203c6090c0a 0x21c046886b12bf 0x1e8c2c084910f22)))) (q (q (q (w 0x1f043df87b910f6 0x16842d385ab0b5a 0x244c3e187bb0e52 0x16ba421c0f51086) (w 0x1eec2b0849112be 0x21c046886b0f46 0x16c4258887b0f22 0x49c14086a29227)) (q (w 0x169c44c872912bf 0x244e2d889130f7e 0x16844b0c90f0e51 0x15ac4b1c59b0f7e) (w 0x1f042cd87bf0922 0x244e3dd86051226 0x98c30284090add 0x16844b1872902ba))) (q (q (w 0x183424885810f82 0x21ec44187a30f76 0x1ca44af87c08813 0x169c2cd89639132) (w 0x1f044af889892cb 0x1024489495f84b6 0x258a204c9650f7e 0x10243dc85ab0b3a)) (q (w 0x16b42cf89628813 0x210c07a87c30812 0x244e3b689268813 0x210c13d892312b5) (w 0x49c34f49278812 0x1244493495b8eae 0x1ecc4098768924f 0x1bee3d0878d0df6))))) (q (q (q (q (w 0x1df43cb88130ebd 0x1a824b1c5a90dd2 0x259e4498965824e 0x9ec140892712c6) (w 0x11ec23e88430b62 0x1ec2493c25b0812 0x1ea24b1c7e10b52 0x258e4b1859d0b3e)) (q (w 0x258c2488923115d 0x25a6204847b124e 0x1e7c37b878b1025 0x102423e89690b3e) (w 0x42c1334969924e 0x1ab40468087002a 0x1f543cf86f70f16 0x7e40ec496b8f62))) (q (q (w 0x220c040815d0d02 0x9e44b5859f0f1e 0x249c4b1896912aa 0x210c036860d0c12) (w 0x249e204847b08fa 0x25a63f4827b0ec1 0x1eac3cc859f1026 0x1bea4b6c7810dda)) (q (w 0x255237dc58104f6 0x1bdc3c582791026 0x1ec437d896b0f3e 0x67c45746fb8df6) (w 0x1b4306860903b6 0x10242cf847d1106 0x25c61b184f692df 0x258c441815d12dd)))) (q (q (q (w 0x249c37d85b10b3e 0x102423e847b12da 0x167c3d746fb9086 0x16943d849278b36) (w 0x254a4b6c9270fe6 0x1694379879d0f0e 0x25b413d828112ce 0x210c12d86fb124e)) (q (w 0x1bee204847b08fa 0x254e39385a70f5d 0x254c2d685a50e65 0xa1c133869692a7) (w 0x204c00a871f0216 0x1c9439a808d010e 0x167c391872b0d9e 0x7e40eb48138b5a))) (q (q (w 0x22824b3c60d0c12 0x48c35d84690596 0x22c40cf89671102 0x168434087b10b02) (w 0x1e3c44187270102 0x254c40987ab0f66 0x102423e847b0df6 0x10262ff806d1086)) (q (w 0x1bee31386250001 0x16ac409c34d1191 0xdbc07583a3073e 0x52421c0030016) (w 0x17924b3c0e501c2 0x1ecc30285ff1282 0x25ce165874092df 0x98c140823112d9)))))))) (q (q (q (q (q (q (q (w 0x574458897584c2 0x11a4306897312de 0x1a8409186bb0f66 0x259c39380c70f46) (w 0x21ec3c781271086 0x24bc36f8409023a 0xbc0c4817692e7 0x1eb410a855703d2)) (q (w 0x179c36f850f0a22 0x22c4165896f0962 0x11a43d586050bfe 0x1e8c3d981230d76) (w 0x1e3c093884312ce 0x1b7c204811d10f6 0x25be4b98709125e 0x2422424c2811091))) (q (q (w 0x179a4b9c60d0c0a 0x8543d689778a22 0x6c24bcc6050bfe 0x25ee0f38305037e) (w 0x1eac4b9870912f2 0x43407d86df08d2 0x48c35d87b30596 0x25e62c085e492e7)) (q (w 0x1e8c4b789731161 0x4724b7c40901ea 0x6c402c88439086 0x79c18281bf12e7) (w 0x25f643d87910dc6 0x25f410a89770f79 0x25de3dd86050bfe 0x1af43e182cb0e85)))) (q (q (q (w 0xc41d0497d8246 0x1b8c093897292ff 0x9642bf85e292e7 0x23fc06082630452) (w 0x1ca41d080cb0602 0x17fc002816b0066 0x1e44091860d0c0a 0x1b8c44e86a310f6)) (q (w 0x11ec10a82130f6e 0x18dc08e489d82ae 0x43442146378216 0x144444e81ea9087) (w 0x85410487bd12e6 0x117c31b886b0f76 0x1e44093884312ee 0x25f44bd847b10f6))) (q (q (w 0x49c42187c301ea 0x25bc23d87910dc6 0x256244ec40910f6 0x1f0411885810502) (w 0x25ce2d1859d0f7e 0x25de23d890d0f85 0x25ee30686050575 0x5024b9c47b12e5)) (q (w 0x18c40ea81f103ee 0x3fc00086250c4e 0x1834304897b01fa 0x24143da87730dc2) (w 0x1d0c0cf89730f72 0xb84160847b047a 0x25dc08e89670e52 0x48c35e87bb0f86))))) (q (q (q (q (w 0x5c44e870b0d46 0x49c421863710d6 0x21ec3c8892f0dc6 0x4a434183050812) (w 0x5e4b7847b01ea 0xa04215884d0f79 0x1ee43db87c111ce 0x1efc11882b683ef)) (q (w 0x25cc0fb86258b36 0x67c23d860d0c0a 0x10ac40c87bc83ef 0x239c3df87b90b02) (w 0x16842d385ab0f82 0x7243a181f70e52 0xc1416080170292 0x1f0c3db80f50bfe))) (q (q (w 0x227438586a30f76 0x5e4b7847b024e 0x7de072890d0239 0x189e4b9882d0f71) (w 0x7dc3948743033e 0x18dc435801703da 0x1eec3e1860d0c12 0x210c44e870b0d46)) (q (w 0x102443d8791024e 0x189a00bc96f08f6 0x67c23d860d0c12 0x2136085886a8c4f) (w 0x1ca44b381f7023a 0x1a8c0f687430c4e 0x1e4437181271086 0x1efa0fbc87b08f6)))) (q (q (q (w 0x16842d387c112f2 0x189e23d86050bfe 0x18344bbc28104c1 0x18943e0497d8196) (w 0x25cc3dc890512fa 0x11ec3068605033e 0xb0431387290e86 0x5c22f81f7060a)) (q (w 0x49c351889d0e16 0x25bc23d87c30f76 0x5e497840901ea 0xe7a0fbc27904c1) (w 0xdbc312c3a31026 0x34c06b886b0c4f 0x79c0cb82ba9027 0x47407d890d0e16))) (q (q (w 0x1e4430686051026 0x12c43a182c910f6 0x9e4483489d9102 0x241444e86a3120f) (w 0x1ca43d188810c1a 0x24160de81b0913b 0xb240f685ff10bd 0x102444e87431102)) (q (w 0x22763dd87c3002e 0x2572486c2c105ed 0x16743df87c11132 0x1ca444e87b90b46) (w 0x22763d187c3002e 0x257606c884312cd 0x1ee42c08491080e 0x169c2d587c10f7e)))))) (q (q (q (q (q (w 0x1e8c3c8889d0b42 0x3d437187c30f76 0x101e497887b0812 0x1ec407bc58101ed) (w 0x11ec12d85a112a6 0x25be44982f6913b 0x17fc15c8231124e 0xb24393860d0c0a)) (q (w 0x7ac48281e892e7 0x1aec44e897292fb 0x1ecc07d81051162 0x101c00b888108f6) (w 0x26061f9847892e7 0xe7c22e845b0706 0x35c069885b06de 0x1c224c1c11d023e))) (q (q (w 0x214a4c2c94b02ba 0x9e4429c60d0bfe 0x26260ab8260930f 0x1d024c5c1ed05f5) (w 0x1c9c4c186a1130e 0x1e3c4b9811d12ba 0x101c23d86df0f66 0x21ec49780171102)) (q (w 0x4ec0f540178812 0x25ce4be84078272 0x1d8c34d82811299 0x5c2d489550ebe) (w 0x9e413d86ac92fb 0x8c416482bc9307 0x18144b687f70ea2 0x1ad24c3c59f0802)))) (q (q (q (w 0x2636429874f01ee 0x1fd44c7c49109f9 0x261c4c687eb0fc6 0x1824302897d1306) (w 0x5c2d285a90b3e 0x1c7c143898c92fb 0x25f439b87350d2e 0x5c2d2859f0b5a)) (q (w 0x226448187bc92fb 0x239c182897d0f86 0x6c448281bf0382 0x167c2d680f5032e) (w 0x23ba481c0170b52 0x79c04f812f042a 0xca44b981631206 0x115420f8421089a))) (q (q (w 0xd041d183a106c6 0x4340858105002a 0x101c49a811501f6 0x24bc00b859f0812) (w 0x5ce09c8172889b 0x1b4c24885811245 0x1bb436786e90de6 0x240e43380150dee)) (q (w 0x5cc49983590089 0x8741708304808b 0x24ce0a4814b02e7 0x24cc07383c10089) (w 0x42c48183410742 0x167c2d680f5021a 0x24bc00b85a50b52 0x1162048123089a))))) (q (q (q (q (w 0x39c071800d1205 0x102407ac11d126a 0x16942d4859f0b5a 0x24e24c3c92f002e) (w 0x39c1a083a30252 0x43408580451206 0x167c2d68409130e 0x24bc00b85a50b52)) (q (w 0x1c444a68714808b 0x1d244a6874c9273 0x1c6249cc939033e 0x1c024a6c751033e) (w 0x1c724c3c6fd04f6 0x67c34c873904f2 0x24e64a68939130e 0x1d8436180f70fd1))) (q (q (w 0x16b44be89390fce 0x5c2d285a90b3e 0x226442987429273 0x167c2d689390eb6) (w 0x67c4be4853802e 0x1f0c3f587530e36 0xf0420f842110a6 0xe84097836308aa)) (q (w 0x240c07383410746 0x3ec086810b020a 0x16a42cf85ad0812 0x113449780170b4a) (w 0x16b420480f5008a 0x5c2d285a90b3e 0x3dc3ec4045925e 0x1edc3ea86bf0fa2)))) (q (q (q (w 0x115420f84390eba 0x240c1a083a306ce 0x474086810b020a 0x1024022812701b6) (w 0x16942d4859f0b5a 0x1e72022c92f002e 0x1c9207ac7bf08fa 0x1e7a07bc72908fa)) (q (w 0x1f0a204c7c108fa 0x248a226c7a108fa 0x1ee43a186bf8922 0x1afc39f48538f76) (w 0x214c23e87990f2e 0x16042d680f70b52 0x169407a859f0812 0x240e02e845c90a7))) (q (q (w 0x5c02288530899 0x1160ae8260802f 0x154430808f0359 0x21861de832a90a7) (w 0xf641c3839d0a5e 0x248e22e845b082e 0x18343028231057d 0x25f60ae81da9273)) (q (w 0x17924c3c45f0bc1 0x167c3cf498d8596 0x9e435049918f1e 0x23443849939102) (w 0x48c3ab487186da 0x113416582c90d72 0x11f400b805510e2 0x524cac92f0276))))))) (q (q (q (q (q (q (w 0x38c481c41b1206 0x24bc4ca811d01ce 0x48c44049958276 0x1ecc16582c90d76) (w 0x24e415b80fb132a 0x11ec30686050462 0x21c439f4995832e 0x5c00580e3023a)) (q (w 0x4ec4ca88af08fa 0x25f43834997925e 0x1e5c4cdc08b1333 0x1b402a8871002a) (w 0x5c3068609023a 0x22bc2d4819708fa 0x265c497813b132a 0x26740738902933b))) (q (q (w 0x4ec4ca88af132e 0x2344944903925e 0x42c39f801506da 0x5c497890300b2) (w 0x4ec4ca88af08fa 0x24a604889289207 0x16408581ad002a 0xdb428281c11246)) (q (w 0x1cac39289958936 0x265e09d85ad0b52 0x7a4440821511f9 0x2440b5889d073e) (w 0x4140d6885b0d76 0x7043d980590216 0x1c9c2d5849b0a0a 0x1e3c1b687a70276)))) (q (q (q (w 0x11f42b0892f132e 0x227600b890308f6 0x2c070889b0359 0x117422d83f307ce) (w 0x126c28281c1113a 0x1e3c393836d0b56 0x240c49789970f4e 0x11ec23e80170ac2)) (q (w 0x23443c489d8276 0x14bc19583bd073e 0x15e428281c1070e 0x117422d83e507b6) (w 0x240e00b836d125e 0x41445889430d75 0x1e3c3d7890301f6 0x183430287a70f66))) (q (q (w 0x11ec44e819708fa 0x1e743e889949287 0x5c49789430b4a 0x252c258813b08fa) (w 0x143244ec47b113a 0x1f44379836d0936 0x204435d49438f3a 0x115c082845f1162)) (q (w 0x142c2bc850f08ba 0x1ecc3c7836d0a1a 0x12c449789430b4a 0x5c30285ff1296) (w 0x204644e847b08fa 0x16ac4a0887d0e4d 0x1434247849b0962 0x1b7c3c788af06da))))) (q (q (q (q (w 0x11f400b86050f4e 0x20442b0889d08f6 0x12a424d4941925e 0xb243ab4943827e) (w 0x11a435c873f0246 0x18142ff85e30bc2 0x1e7c2c085070a1e 0xdb4226847d0b3e)) (q (w 0x25042d489430a1a 0x5c44e8561125e 0x11a42f0444d9022 0x16402d850c9023) (w 0x18343028910913b 0x222e215888a9283 0x1d6a4cac7c10bfe 0x2654351812705ee))) (q (q (w 0x16942cd87a312be 0x18342ff89410f7e 0x15440f44941889a 0x26560e081ad11fa) (w 0xe7c28685050066 0x1e441b6808d0746 0x16ac2d6894310f6 0x1b8c3ba80170b4e)) (q (w 0xdb41d14997889a 0x14344ca8504933b 0x142c28785e6932b 0x115c22f897b032e) (w 0xd0c4ca849b0af2 0xdb41d1839f0066 0x18142ff887b0f22 0x1edc3718775002e)))) (q (q (q (w 0x25ee22687430f86 0x16943e085810f7d 0x2344bd49958b3e 0x25044ca887b0f22) (w 0x21ac16589970e52 0x41408687430d7a 0x3ec22687c30216 0x14140e089229283)) (q (w 0x16944a1836d0a1a 0x24543ad49238b52 0x22c09186830e16 0xe1c435847900f2) (w 0x116c28283e107b2 0x16a42d2894308ba 0x16b4394859f12be 0x113400b87751282))) (q (q (w 0x18142ff898692f7 0x265e22687c3132a 0x16943df85ad12c1 0x1c2c0ae825d12c3) (w 0xf84435808b133f 0x1834287899708b2 0x167c4af85a90f72 0x11344a085ad0e52)) (q (w 0x1834487825c932f 0x1ca42cf895f0f7e 0x268622685a50b5a 0x155c2ad83570791) (w 0x1ef440685ba9347 0x1fc0ef89a3134b 0x141c4d0815d0e16 0x257c4bd836b132e)))))) (q (q (q (q (q (w 0x1ca43e189950bfe 0x1ee42cf87c10b5a 0x248c2d485a51286 0x5c3ba87b71282) (w 0x15c286497b889a 0x250c4bd899580aa 0x1dd400b85a90b4a 0x16044ac497b889a)) (q (w 0x1ca43e0895f0462 0x265e3a185ab0b3a 0x1b8c3ba850d0936 0x1efc3d187c30f6e) (w 0x5c1b6845d07ca 0x1e4404688791282 0x2686226897b10f6 0x1efc3d189970f85))) (q (q (w 0x5c1b6845d07ca 0x21ec3c8808d10f2 0x265e4bd8941089a 0x250c28281c10359) (w 0x11741f289a1132e 0x2341b6808710f2 0x25ec43d87910122 0x11343718775002e)) (q (w 0x240c3c8497b9282 0x106c058887b07ce 0x11343db8775023a 0x117422d83f312f6) (w 0x15e41f349039282 0x240c20d80b10a1a 0x5c22e845b07e6 0x25ec08e844d0eea)))) (q (q (q (w 0x21ec3c849039282 0x240c1b9836d127a 0x1b8c4a0897b023a 0x5e00b844d0eea) (w 0x11363c8847b0f1d 0x762481c87b06da 0x1c1c0fe894182ba 0x182403c808b0cfe)) (q (w 0x1e6036847d0c1a 0x4943ab89831065 0x17fc38380930252 0x9ec17d497b8c1a) (w 0x49c40a8756932f 0xedc24684350d3e 0x117c4bd807f0cfe 0x1e446f83e108b2))) (q (q (w 0x17fc283851b0f36 0x11f43cb859f0c1a 0x10d44ad40798b52 0x17fc15b848d058e) (w 0xedc23e860d0c0a 0x268c118879b102b 0x1fc0ef867f0e7e 0x1ae44cc819708fa)) (q (w 0xf8422c845f08e6 0x5c306860911be 0x167c20485ad01ee 0x11f43cb85a501ea) (w 0x266c0cb806d0b52 0x1b403c81970a02 0x1b6c3cb893d023a 0x5c306860908fa))))) (q (q (q (q (w 0xdcc2d483111286 0x10242d680f706d6 0x240c2d2836d0b3e 0x25ee28d850680f3) (w 0x1c2c4ccc15d04b9 0x5524d0c60d1337 0xd4c16a82ff032a 0x15fc20f85f106a2)) (q (w 0x269e2df85bb0842 0x269a4d4c57f0ad5 0x69c4d187bd101a 0x5c2ff850103be) (w 0x1edc371859f0812 0x1ee44d0895102ae 0x240c2d680f70b52 0x16fc0778094934f))) (q (q (w 0x1ef41d7880d04be 0x141c0f2851b03da 0xcac4a88157134e 0x21ac1f0845908d6) (w 0x1a8c48789a10116 0x5c30685ff024e 0x3d4204836b1286 0x1ee43c887b70b4a)) (q (w 0x257c08e806d0b52 0xc441b986e3127a 0x16b41b680f70b3e 0x3be03c86831206) (w 0xe463de83af0721 0xe424a8c6090a36 0xd441a689510aaa 0x4bc21e841f065a)))) (q (q (q (w 0x116423584730656 0x1c2c045886b07c2 0x1a0c077875b122a 0xdac1b180170c12) (w 0x47403687910f6e 0xdcc371893d12be 0xdb407b859f0622 0x3be03c89030b5a)) (q (w 0x257c077807f133d 0x1b8c3dc893d023a 0xdcc1b680f700f2 0xc442cf85ad0c1a) (w 0x1a8a03cc9030b52 0x268420f82810872 0x1f043db808b005a 0x24f42d487b90b3e))) (q (q (w 0x11541b583110dc6 0x8c402d810b10d6 0x16b439480790e86 0x3be48185a50f7e) (w 0x7aa1c8c57f0bdd 0xafc21ec157032e 0x2456306860504ba 0x26824a8c03303d1)) (q (w 0x16a43dc80fb122a 0x1efc03c87430462 0x167c077895f0b4a 0x3be48185ad0e52) (w 0x18342ff82c705ed 0x8c448a899a933f 0x8c412e499b8c1a 0xc0428085f49343))))))))) (q (q (q (q (q (q (q (q (w 0x57438381e903d6 0x267c3ab825d02ae 0x41439f86b90462 0x3dc07a879708a6) (w 0x16a42d680170c1a 0x3bc23e89030b4a 0x245203cc079022e 0x146c2f749158462)) (q (w 0x1e61b68078933f 0x102413d828112b5 0x11f403c836d01ee 0x240c2d6859f01de) (w 0x3ec49c869880f3 0x24d4043887081df 0x14340cb80ef10e3 0x1a4c34e869f1286))) (q (q (w 0x16942d482810d56 0x45c49640ef88fa 0x21c444e89038216 0x1bdc3c589911286) (w 0x16944af847d01de 0x1e4200859f0b52 0x257c23d87b081df 0xe1428d83ce925b)) (q (w 0xe7c4adc5050676 0x1e4443589430746 0x269e2cd859d0eea 0xe8c1cf849b12b5) (w 0x1e9c36f877110b6 0x45c4d3847b0f1e 0x1e400b810d0216 0x256e2cd859d10f6)))) (q (q (q (w 0x47418281df0359 0x4405885230bda 0xf9c28685050016 0x116c189846b1286) (w 0x16742cd895b08ba 0x269e0948079002e 0x24b423d82810d41 0x49c07789a712be)) (q (w 0x43448140ef84de 0x11f43ab890390e2 0x257c44086d50eaa 0x3bc03c85b104f6) (w 0x42c1a08014925b 0x25ac43883a3021a 0x26442cf86f70f16 0x3e41af85cc92d7))) (q (q (w 0xcac05880ad0886 0x21d423585e907ce 0x14144d3c45d08b6 0x1dc4092894312b6) (w 0x25ac44989930f4e 0x25b44c884b10ac2 0x5c23e847b12c6 0x9e412d826f00f2)) (q (w 0x25ae077892d12aa 0x256c28289a70f21 0x167c092849b10f6 0x1f04351859d0b36) (w 0x25ac3ba86e30f6e 0x3bc496895504f2 0x3be1378079002e 0x24b639485a10f81))))) (q (q (q (q (w 0x25562d0859f0e4d 0x25543d885ad0e69 0x1d024adc92d08f6 0x1eb410382f9058e) (w 0x47c28d86810d76 0x126c3508505024a 0x1e9c36f8771050e 0x17fc2d585ad1102)) (q (w 0x256c03c80170c1a 0x3bc23d89530ac2 0x1b3c481872492d7 0x25ac481c7230e4e) (w 0x3bc03c847d08f6 0xbe4163874292d7 0x1a0c35e87bd040e 0x1414092811f0a36))) (q (q (w 0x16ac143849b0d46 0x1edc394875b0b4e 0x17fc4b587750dc6 0x256c03c80170c1a) (w 0x60c0ba496b81de 0x2dc08e826d0122 0xf9c18280050162 0x117422d846b0bda)) (q (w 0x5d62d685ab0b4e 0xe8c1cf833b079d 0x42c08b80151323 0x146c2908175021a) (w 0x126c43d85050f22 0x1ca42d385ab0b5a 0x5c3ba86e30f6e 0x216a4c9c12900f2)))) (q (q (q (w 0x43408581171322 0x141428d852102ea 0x1b7c3b8878f0936 0x4a42d585ad0f4e) (w 0x11ec4a985611206 0x5c4b5899308fa 0x3be077826f00f2 0x5d63aa827b0f15)) (q (w 0x126a481c2310add 0x126a4b5c59d0b36 0x14324c8c5a70b56 0x169443889430276) (w 0x21c622e83130b52 0x18143d789030e4d 0x1ca448187be9327 0x2644458899308f6))) (q (q (w 0x1814286848f0952 0x1e422e83d10626 0x1ef43fc81d69327 0x75a3fcc60d0c12) (w 0x26ae3d689a783fa 0xef43fc847b0d02 0x250c19584c7073a 0x21d430686090952)) (q (w 0x116c235845d0626 0x6b23fcc01700f2 0x65c3fc85050a46 0x21e400883e51326) (w 0x20422e88711106 0x45c043808d0122 0xe2c03c801700da 0x544a881ac8ff3)))))) (q (q (q (q (q (w 0x49404f86371086 0x148419583cf08d6 0x4ec25685230a36 0xd34187850d0a0a) (w 0x225243cc3a3073e 0x264e22b889588d6 0x264426385af0af2 0x21e409f84a912d6)) (q (w 0xe8c1cf834d061e 0x11ac23788848af3 0xd0422b810d0216 0xd342bc841710e2) (w 0x1fe41d1839f061e 0x11722bcc079002e 0xcf620b833d110e 0x1cfc33f82311029))) (q (q (w 0x1fe63c886b90f36 0x11f43dc899b0e85 0x77405087f9102b 0x107c1aa835d006a) (w 0x45403481ad002a 0x117407d810d0216 0x10242d680f701de 0x117c2bc80f50b3e)) (q (w 0x146c291819708e6 0x1414256832b067a 0x4ec00b846f08d6 0x16942d489430a1a) (w 0x106c08e47f980f2 0x11f43b6487188a2 0x21c43fc48798eea 0x20523fcc57910f2)))) (q (q (q (w 0x3d42d680f701de 0x3ec2d285a90af2 0x205603c87f908b6 0x6b440a89150e7d) (w 0x1fe422d80fb021a 0x1434282813b0a46 0x169407b80f51286 0x1e400b85ad0b52)) (q (w 0x3be2bc887901de 0x6b2226c87b0899 0x148c1f080150116 0x141422e813b00aa) (w 0x3bc4a181170a1a 0x21e422685a90b4a 0x1e603c80170af2 0x3be306860912f9))) (q (q (w 0xc442d847b10d5 0x14ac2f84579883a 0x10e406a841e8ff3 0x8c412f40d58026) (w 0x21c60ae894e902b 0xe42442c24b0be5 0x23321c8c5690a1e 0xe8c20b8337112a)) (q (w 0x225248ac00f06de 0xe8c22b830f066e 0x24e60cf8938935b 0x17ba4d7c7bf0e86) (w 0x79a4d8c5f504aa 0x79a4d9c1c1038e 0x17d44dac1bf0386 0x60c0f349b79366))))) (q (q (q (q (w 0x60c01781769373 0x26b24ddc1e703d6 0xc3c086810b0dce 0xd0420e811d082e) (w 0x25cc02c81ea8dcf 0x5744dec70b135b 0x1b9c00b49bf82ae 0xcf619e832a9383)) (q (w 0x270e18786e30f6e 0x11f436d87950679 0x115c235846f1386 0x105c18780171382) (w 0x17bc12a8598867b 0x114c192837f0bea 0x1e400b83750f2a 0x105e02d85a50b3e))) (q (q (w 0x101c36684911015 0x1bb436786e90de6 0x11f420b8341002a 0x16a42d680790c12) (w 0x16c085832d0b4a 0x107408e830f067a 0xcc4d789bc8db7 0x1b6c3dd872910d6)) (q (w 0x3ec19e805b0216 0x16b403c841d023a 0x257c4cd433d8b4a 0x1ca43dc87bf0e86) (w 0x16942d4859f0b5a 0x143c27b46db81f6 0x209c1fd85ef1337 0x181407389bd883e)))) (q (q (q (w 0xe8400b888d0c12 0x115436d847d082e 0x270619e836308a6 0x270e00a840711b5) (w 0x270602d810b1382 0x24e4369893d1379 0x3ec30486051382 0x105c1d08017111a)) (q (w 0x114c22a86db08fa 0x271619e836300b6 0x15440ae81e70e25 0x724295825d0362) (w 0x1a9c2f985ef0502 0x107c21c882707f6 0x271e3a5893d0462 0x18344e286ed0fd2))) (q (q (w 0x5c446859f00f2 0x11f420b83a106ce 0x16c22984550db6 0x24e44e049c5867a) (w 0x1e44e287db0e92 0x13ea49cc0fb0b52 0xb0415c49c1833e 0x107c41383fb0be6)) (q (w 0x1ba43a4893d0462 0x16a430686050922 0xe8400b888d01f6 0x115436d847d082e) (w 0x24e419e805b08a6 0x1fa44e387da9273 0x1e430689390dda 0x5c44685a90b3e))))))) (q (q (q (q (q (q (w 0x11f420b83a106ce 0x16c22984550db6 0x270438b4939867a 0x14ac0d8855103ce) (w 0x17cc2f7850f0392 0x24f420f882707f6 0x18143f386f30e9e 0x22342d280790c12)) (q (w 0x105c1d08367002e 0x114c22a86db08fa 0x209e19e836300b6 0x1cb449e84911379) (w 0x209c49c872f0d9e 0x1b6c23e84170742 0x16c2298455111a 0x1e400b86090c0a))) (q (q (w 0xd8c19e85a90b5a 0x1b3c49a80f6882f 0xa0402246db8b5a 0x10243cb869f0e0e) (w 0x167c306847d126a 0x26ec36d80db018e 0x39c071801500ba 0x16b42d48417023a)) (q (w 0x209e4af825e808b 0x167c306804512c2 0x105c36d811d018e 0x1b4c0ae8974808b) (w 0x1ba4203869311b6 0x39c36d8045001a 0x47406380e301b6 0x16a4200860d082e)))) (q (q (q (w 0x47420d845c808b 0x21ac23e88de882f 0xd40ab825c8db7 0xcac34f835d0502) (w 0x107c1fc846f0872 0x11f43ca860d08ae 0x15ba1aec2310746 0x1244118835d07a2)) (q (w 0x11f43cc87970e7e 0x16a403c80170c0a 0x167c20485ad01ee 0x1b6c07385a501ea) (w 0xe8c20b810d0216 0x9721aec33d008a 0x257c3a18231137e 0x3d420b835d0f72))) (q (q (w 0x183402283a301ee 0x16a42cf85ad00f2 0x21e2022c33d0b4a 0xcf402283110746) (w 0x3d61408964808b 0x115a19ec25b1126 0x17ba1aec46b07b6 0x11bc1c284570ae6)) (q (w 0x1c221aec35d0656 0xcc16089ad1212 0xfd442d88b10be6 0x116c1f380fb021a) (w 0xd7444a84570c6e 0x183430287ab0f4e 0xd341878079002e 0x11422683a3073e))))) (q (q (q (q (w 0x105e484870a8813 0x17cc01982c1135a 0x4341fa80151162 0x18dc22d83e701f6) (w 0x1eec1ae889508ae 0x102423d86e30f6e 0xe8c1cf830f069a 0x1e400b860d0c0a)) (q (w 0x263a1aec045089a 0xd8c204c6090c0a 0x1c2c0cf87b906ba 0x22c403c87bb135a) (w 0x8d221cc045023a 0x1b6e2f9857d048e 0x1efc2d388798b16 0x126419584550872))) (q (q (w 0xcc1a1833b023a 0xd9c03c80170af2 0x1b8c31b80150f6e 0xc44022844d06de) (w 0x21e4195443986ba 0xd9c08e882b08aa 0xc441b78637002a 0x1a8a43cc5a70742)) (q (w 0x21e4063881312ee 0x18344b9870b02ba 0x10e4226836f002e 0x166c3e085a70e52) (w 0x1b8c03c87b70932 0x168c3dc835d0622 0x1b6a43cc04508f6 0xef44d246db8b4e)))) (q (q (q (w 0x1b6c2bf858b0656 0xbc08e845512be 0xd9c00b85ff10f2 0xe841b78637002a) (w 0x1ca4022844d0872 0x12642cd87c10b4e 0xc4437180790f6e 0x1b6e23d85a306ba)) (q (w 0x79c43cc9c10e15 0x6c429585511213 0x17cc2f7850f0392 0xd8c00b86090c0a) (w 0x1b8c1ae836f06ce 0xe8403c87bb0f6e 0x114458844d0872 0x24e61fa83e6926b))) (q (q (w 0x24224b0c28d0609 0x143c29385510362 0xd8c00b86090c0a 0x1b8c226835d06de) (w 0x11445880790f76 0x16bc4ae80349213 0x155c27081890326 0x64e0aa82df043a)) (q (w 0x22644acc23112b1 0xb5c47385ab0e52 0x17d40c981490386 0x15fc45887b71212) (w 0x164c49c8459020a 0x10e41d089350b1e 0xdbc3718637002a 0x114226835d0622)))))) (q (q (q (q (q (w 0x11ec00b86db0f7e 0x18144db84168327 0x1e43dd80170c1a 0x4a416f44178582) (w 0x105e02288b1082e 0x143c29589b310f1 0x64c1e784170bea 0x182430283210b26)) (q (w 0x22c43dd87b706c6 0x24e422c810501f6 0xd9c21c83a1126a 0x11ec00b8079089a) (w 0xd7418886370db6 0x26bc4964193808a 0x26cc2cc870b0b62 0xd741b3852b029e))) (q (q (w 0x1eec3db8045089a 0x1afc3dc441780f2 0x16642d8859d125a 0xef420b85f504aa) (w 0x116407d81930656 0x22c449a857f1272 0x10e41d086db0f7e 0xd9c18880170c6e)) (q (w 0x1edc022844d06ba 0x64e03c847b0f76 0x1a8a20bc9730e15 0x15fc2ff88131116) (w 0x2574394895f0f82 0x113418886e3023a 0x1141ae819308a6 0x25643df443988f6)))) (q (q (q (w 0x1ca44af84390b46 0x64c229811d12ba 0x11341ae83110dc6 0x15fc02288b108f6) (w 0x55c0ae84168873 0x1ee435f87be882f 0x15fc21c859d0b36 0x257439480790f76)) (q (w 0x1b8c0c98453023a 0x11ec226835d0622 0x98a21cc0451162 0x1ee43df8231082e) (w 0xdbc306859d0b36 0x257439480c700f2 0x1b8c0c98453023a 0x11ec226835d0622))) (q (q (w 0x1fe220bc0451162 0xe840a78247077a 0x1e40578579046a 0x1edc44a836f06ce) (w 0x114c08e895d002e 0xc4423d86e30326 0x10e4022844d06ba 0x168c24c857c8af3)) (q (w 0x1afc40a87be8d7f 0x10e420b895f0af2 0x113c03c860d1162 0x257439480c70f6e) (w 0x1b8c0c98453023a 0x114226835d0622 0xef41d0419388f6 0x10e62a8852a882f))))) (q (q (q (q (w 0x15e606b80d30029 0x55c11889731309 0x1e4306897504be 0x257439380c71162) (w 0xdbc36f85790d42 0x1141ae8311089a 0x25cc38446bf8326 0x258c4ba815702ba)) (q (w 0x1e430686bf0502 0x257439380c71162 0xdbc36f85790d42 0x64c1ae8311089a) (w 0x143c2fa4579808a 0x181415d84fb0582 0x26c235fc60d0c12 0x58c1d081550872))) (q (q (w 0x26b44db81e70066 0x1eac0cb819f0e12 0x5435f86df0f4e 0x47407d810b08a6) (w 0x1eac36f88b10af2 0xd8c1b3836f0326 0x114226835d0622 0x1162022c079002e)) (q (w 0x251c3d84193854a 0x1552152c04500f2 0x17fc424435d89be 0x2462152c2a50f46) (w 0x12440cf86090c0a 0x1c9c2d587a91162 0x1e43d582a512a6 0x54085887b1106)))) (q (q (q (w 0x1dc404386df011a 0x133a152c045089a 0x14ac4a784df02ae 0xf740e488af0656) (w 0x1e422c85f30bde 0x21ec022888300da 0x113400b810b10ea 0xfc0c384ce8af3)) (q (w 0x123235fc8f909be 0x1afc3d686db876e 0x117c23588950892 0x1eac00b85ff0af2) (w 0x3b4043808d002a 0x11422680810d02 0x10d4152859d0afe 0x1e9c2d1849d0f46))) (q (q (w 0x1ea436f877100f2 0x225422d457992c6 0x1ea42bc839b0672 0x5408587a7002e) (w 0x113404386df011a 0x269a2bcc771008a 0x55235fc60d0c12 0x149c181821d04b2)) (q (w 0x1eb42aa855d0bda 0x1b41cc83510d7e 0x2b4152857f0d02 0x11cc09787a7112a) (w 0x3b4040801708b6 0x117405b88af033e 0x1b7c04680150216 0x1e8c3b8844d010e)))))))) (q (q (q (q (q (w 0x11444180790f56 0xef44d542a590f6 0x22bc0cf82a5073a 0x1834304845b112a) (w 0x21ec441806d002e 0x42c3d380790f56 0x21c36f808d002a 0x20434087a30ee2)) (q (w 0x13f2152c045089a 0x220a1ccc6090c0a 0x1e43d5887b0816 0x3bc4a946bf808a) (w 0x21ec441806d0922 0x15e402280790f56 0xd8c35f83990d7e 0xa9603c87ab054a))) (q (q (w 0x1b4306860903ad 0x220c093888103f2 0x1134040868110f6 0x102c15286a1008a) (w 0x1e443d88830f56 0x16a43a442a5808a 0x1d34476841e8817 0x11640fe839b112a)) (q (w 0x1d1c4ab83e108ba 0x4c02280170e7e 0x11f40f682a501c6 0x5740ec87430216) (w 0x114036860d0c12 0x16b438e82a50816 0x21c490440b854a 0x3de39186cf01ee)))) (q (q (q (w 0x21c39f847d0e85 0x1cfa2bcc045002a 0x1d0c2bc847d011a 0x15e636980450e7a) (w 0x2682205c19f0816 0x99c353874b0502 0x21c04680150216 0x1f9c23e815d0f32)) (q (w 0x1f2c39787e90fb6 0x102c3dd87810dda 0x16b402280790c1a 0xa942d285a90b3e) (w 0x1cbc07787da8817 0x16a42d6804500da 0x1b407746bf80f2 0x1f72367c0450816))) (q (q (w 0x75c0f681fd0aba 0x1f1c342889506b6 0x1b400b860d0c12 0x10244a946d3808a) (w 0x102c2d486d30d9e 0x107c1cb808106c6 0x11641be83750736 0x11400580790026)) (q (w 0xa941f080e308ba 0x42c20582a50d7e 0x1afe1fe85f48813 0x11f400a808d0f31) (w 0x1172367c7bb0f02 0x1e5a369c3110626 0x1df236fc7b908fa 0x16a4036801510e2))))) (q (q (q (w 0x1b3c2bc85ad01ee 0x1b7a3fcc079008a 0x1b3c3fc808d10e2 0x16b407b85a900da) (w 0x15e603c80450af2 0x1b404380ef0dbd 0x1ba2367c5a9008a 0x3dc367857901de)) (q (w 0x114036840b0812 0x3be15285a90b5a 0x18fc07bc66b0c99 0x1c544cd85548813) (w 0x10d420f835b0db6 0xe5c1cd845f112a 0x117422c869506c6 0x42c1f0849104ce))) (q (w 0x1c4c3878675127a 0x1c5c38c871111b6 0x24404086cd0e0a 0x11f448988b3011a) (w 0x16a42d280ef124a 0x18142ff82a50b3e 0x11403c80170c12 0x1df))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(11,2064479),(33,900812295659257993),(34,1163359),(60,1925215),(106,68916704763853643288092819),(119,778326),(122,7896075724801995907127),(123,3187027),(185,623994624701735413707848360092),(186,1116999922856960055),(201,8117261013852812632162),(251,2398355982998258786326),(340,1116994424628682904),(414,9150548897406420197431),(430,1085497268072218825),(456,76472675207520111276343378),(460,481939042574352426),(477,8412670175645416308881),(479,896268008799526994),(514,2028404384168011861222355525255174),(515,11745386638),(516,2777413),(523,1085481323140268174),(540,71637488915328902368731308),(542,96216797241383),(550,14362984543),(786,8486466158039661658246),(787,8486466158035635101830),(790,15089887040847405711394),(795,14765154446),(863,1139545411738575036),(873,1597594),(883,9335020889029928870030),(893,14351864145614343323654),(1021,864786795631353905),(1022,4169387543009098809414),(1023,508960089509019718),(1024,126457662546031),(1025,8412692695292954902722),(1026,113813011112078),(1027,131956831797359),(1028,4722659250934043238417),(1029,4058747620858488348719),(1030,1117019159009239136),(1031,1117019161626460249),(1032,38690238463189494440665117),(1034,4243030392569445408790),(1035,1040432131049119914),(1036,4722911482203815600216),(1037,100067235602495),(1038,8855473062466563088465),(1039,4722915984153504366654),(1040,544971292731129894),(1041,129207381934287),(1042,15839617219),(1043,9150017440212717027350),(1044,68916778559838786648817806),(1045,517521505822737438281596846215),(1046,33249260347934903160397866),(1047,941322697374941272),(1048,9039999100585275785418),(1049,4722875425365827190831),(1050,8855139778499468304443),(1051,4722875442960160981009),(1052,12214345791),(1053,131956831281259),(1054,33249407921889691860066318),(1055,11677474879),(1056,4722911471757179936848),(1057,963884129912471691),(1058,118209782169742),(1059,9150634524630796533927),(1060,4722911482202741465113),(1061,4722911480553876947000),(1062,85221413273696),(1063,8707921645472109117579),(1064,139104596893867),(1065,512565815512848909286556000399),(1066,1139543212648366288),(1067,1139543212648317130),(1068,851266649557827642),(1069,963850593868234838),(1070,819733752497750062),(1071,576496490458341424),(1072,72846193301957053192437954),(1073,12885958714),(1074,138547122929729),(1075,1134987379708313724),(1076,864771402066083904),(1077,80273610948704),(1078,80273610948666),(1079,10810242433341123526722),(1080,32342566131844918475612174),(1081,914336286801248320),(1082,139102114128026),(1083,657604169670852686),(1086,4501528034770401321015),(1087,78621524475950),(1088,117660629852224),(1089,963848941714653230),(1090,1139531664621740211),(1091,106663500800134),(1092,1802435),(1094,16980418780),(1095,42041866003511565998212394579412926644),(1096,819735405792378934),(1097,9150548936445525671993),(1098,1139536064882999490),(1099,1117010367546597430),(1100,1116998272918749241),(1101,113811198787734),(1102,129207784136843),(1103,113811266068650),(1104,4722929496602459209788),(1105,963869287847886934),(1106,14315123807345938333762),(1107,16980418748),(1108,1135006073687965820),(1109,108807419415433930531528744),(1110,824254950485975182),(1112,14362075194),(1114,96217603424395),(1115,864786790262235191),(1116,864791193610469439),(1117,1085473625686343855),(1118,873787398554730630),(1119,576514084792098896),(1120,16644055165),(1121,16644964481),(1122,16644571265),(1123,136351656714294),(1124,1035945575462789254),(1125,131956831969391),(1126,120960373612683),(1127,1040432130981970062),(1128,1134992872366907451),(1129,4722929496052367867966),(1130,1035913683047817277),(1131,1089956879381569597),(1132,927847083804196911),(1133,783706608773414958),(1134,1035945575864721494),(1135,927821796849270862),(1136,1053905541636317280),(1137,136354877939814),(1138,1035923583082487942),(1139,74962293209726508034556072),(1140,131957099716711),(1141,869295345141883022),(1142,132505715417264),(1143,8855414550312466382990),(1144,131957100232815),(1145,9150548926544216793134),(1146,128650310320175),(1147,128654538301536),(1149,129206173802669),(1150,1135039063399211180),(1151,131955691233424),(1152,4722929499351238246456),(1153,4501523521823851372599),(1154,1053939631060697226),(1155,3210026236889792823321),(1157,1040445877024571527),(1158,851250702679785528),(1159,63228361498675),(1160,36876480528639309231087642),(1162,9335079440223466274955),(1163,10335445067),(1165,4722911482202070384665),(1166,1062977067220336736),(1167,76171219020309195453202601),(1169,76170997632375207929331866),(1171,16711041110),(1172,968387732895555719),(1173,72543187047769654318121104),(1174,8053850166),(1175,2064579),(1176,8486335539904693723298),(1177,9298244486775031799964),(1179,6530642832140206948366),(1180,9039994584889409683602),(1181,4243030392569378160662),(1182,968380583385424010),(1183,33249407921889691792883726),(1184,33249260347934903160397838),(1185,133056343859394),(1186,1135037413930401964),(1188,14429339750),(1189,7651246166),(1190,1116988373153439787),(1192,896313094615187591),(1193,7651115062),(1194,16710811702),(1197,8053841974),(1199,136345884762167),(1200,869298094457880745),(1201,8053899350),(1203,873798943896690826),(1204,9150639008432972570679),(1205,1121521666776121506),(1206,8053997654),(1207,5030567478077582940749641472786492),(1208,7489927593561005318242),(1209,1053938531213361290),(1211,4464391319253728567318),(1212,38690238463192243689455676),(1213,1139543212648317098),(1214,33249260347934903093248014),(1215,936862532081139847),(1216,1135028616293875868),(1217,1116976274834137143),(1219,8154037410059590205548),(1220,752135226389880854),(1221,797207507151339576),(1222,38690238463189493366611997),(1223,36876480744837932821069866),(1224,1026945522630844578),(1225,9335079437474352136386),(1226,129207784038539),(1227,4722911454162846146608),(1228,3800308533151081578543),(1230,129206509420686),(1231,1139544862318485724),(1232,4243030392569445408806),(1233,8892393606303452627088),(1236,1103448986633388082),(1238,1053938531213467790),(1240,139104060407989),(1241,130303873360014),(1242,103915594293390),(1243,1139531663749259406),(1244,788223404620963982),(1245,69519950030907411973464206),(1249,7157994304219489812526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400052,get4 s2400052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eec03688711161 0x1004441847b00f2 0x99e077847f008a 0xf4422e83630731) (w 0x169c3df84910216 0x99c39488b1033e 0x1134043808d002a 0x11ec3dd87750dc6)) (q (w 0x114200888300f2 0x15ba152c0ef08fe 0x169c3df84910c0a 0x11ec3dd82670e52) (w 0xa9615280ef00f2 0xa24473852702a9 0x9b43de8881051a 0x55c0f681fd03f2))) (q (q (w 0x183430481db03ae 0x1a0c3db806d002e 0x256c2d884b10102 0x1ca4458819f12ce) (w 0x1b8c226808704ce 0x1e423d87bb0eea 0x11fc02284011106 0x5e152822901de)) (q (w 0x97a0fec66b0c95 0x49c35182678196 0x75c0fc8881121e 0x220c036860d0c12) (w 0x1efc040868308fe 0x11342ce895f0b46 0x16ac3948401008a 0x3bc23d80170f72)))) (q (q (q (w 0x1eec0cf88b0802f 0x11423f888300f2 0x5c077847b0802 0x1163c588bc802f) (w 0x1e6046809111b5 0x21b2077c36d08b9 0x7e434442a58216 0xe660e781fb0e2a)) (q (w 0x1d9a205c08d0745 0xbc08e444d8502 0x115408e4579811a 0x18fe16586b68bff) (w 0xcaa325c4d30b75 0x2441cf464d87f2 0xcde19b839c8d9f 0x89a36dc10b0239))) (q (q (w 0x16044c646df829e 0x156c0c784ee8dc7 0x70c16f47f98aaa 0x21c61be84589027) (w 0x1b5636a87551279 0x12da1c8c39109ed 0x6ac0f5487989a2 0x22061b6839c90f7)) (q (w 0x52441c0910745 0x16f2349c69d0d26 0x8bc202488b8afe 0x50c00a48af8456) (w 0x21be43781408287 0x17ba458c3fb0bdd 0x12a424c48b38b0e 0x185431187688933))))) (q (q (q (q (w 0x11bc1b5845a917b 0x2426163885e91f3 0x244e30385fb05ed 0x18142fd8429090d) (w 0x21c6438845c8c0b 0x126a265c4cb1285 0xdd224dc5a50b52 0x246622c845700b6)) (q (w 0x14b2490c61d05ed 0xbac38e452d870e 0x24d6310860e924b 0x157249ec21d0aad) (w 0x10d42df494789ba 0x8b4437494f89a6 0x26e40f5422d87a6 0x16c029839e92af))) (q (q (w 0x256e2a1860e92b3 0xda44aec5210a09 0x259e04083a092cb 0x104a4bac3730a19) (w 0x31c20949858196 0x266e1d68392931b 0x122a4d2c435090d 0x117c24349a7875a)) (q (w 0x26be0c188e49357 0x183a4dcc469090d 0x191c18b49bd8a7e 0x26fe2e9860e8c8f) (w 0x1c5440384d30965 0x21c08e49c18e22 0x271e1d28488938b 0x1b3638286cd110d)))) (q (q (q (w 0x221e1cf802d0739 0x11624e4c3a50905 0x87418249cb9356 0xe744438344939b) (w 0x273e16482b6868b 0x121a4e8c3310819 0x190c18b49d391e6 0x275617486fe8c87)) (q (w 0xc5a4ebc8070c1d 0xa1c17b46458c8a 0x134c30c85b893b3 0x12e40be84da93b7) (w 0x102418b44db8966 0x277619887fe8813 0x17ba4efc3310965 0x117c24449e188d6))) (q (q (w 0x279626e855493c7 0x250a4f3c27905f5 0x61c0214943862a 0x132e18784ca8087) (w 0x8e224cc13f0931 0x4e40b84239827a 0x5e609c817882e3 0x16622cac4af0b29)) (q (w 0x4fc24e4599895e 0x6b609d81ac893b 0x6c20d7c13b035d 0xc4c1f341b18276) (w 0x5de09c817687cf 0x211a11dc13d0475 0x12bc2cb48478956 0x8de09e82368b2f)))))) (q (q (q (q (q (w 0x6ca11ac13d0469 0x12b429541b38276 0xdd618883748a57 0x13c2276c4ab09d9) (w 0x12b429744f18956 0x13be25584ee8a5f 0x24c203cc08700f1 0xc4c49c49318272)) (q (w 0x25ae09f896a9273 0x2642482c13b1209 0x4fc24d4991827e 0x275617689d48937) (w 0x13620d1c1330345 0x129c2c144d98946 0xd9618483648b07 0x14622c2c4a70b09))) (q (q (w 0xc2c1eb4519894a 0xcd6183833487af 0x124a199c3070665 0x4dc24a4493826e) (w 0x22ae25188aa892b 0x10e2424c61b1091 0x21443d4439895a 0x20ae19d882a90f7)) (q (w 0x1ec24f4c61f106d 0x101c4dd433d867a 0x11637b8044880f 0x214a421c0871085) (w 0x1b4c49148538276 0x26ee17482629247 0x121a4f5c47b0825 0x11f424549ed8c46)))) (q (q (q (w 0x27c630f848293df 0x253a4f9c5330965 0x10a44c2494f8c36 0x223e446888e930b) (w 0x2116c30b0459 0x18ac00046298c52 0x18ae31881408003 0x502318c6330281)) (q (w 0x190418b41418c6a 0x151632e8544862f 0x1922319c66b0ca1 0x19ac31746358cd6) (w 0xc5e33683168c5f 0x190a318c6690c61 0x197c32946418cd2 0x18a632786288c87))) (q (q (w 0x2322c64f0c89 0x4e400a40018c7a 0x51e0a380148273 0x5209fc13f0029) (w 0x4f400a413b8276 0x5160a28014827b 0x5231ec6e90029 0x1bbc00a46498de6)) (q (w 0x194637b80148c9f 0x52329c6ed0029 0x1c0aa40158ce6 0x360068154800f) (w 0x552008c01102a9 0xc3424941558dae 0x125618684948927 0x1252249c4a10925))))) (q (q (q (q (w 0xc5424c44958942 0x1276254849c8cbb 0x25aa32fc189108d 0xc544c84669862a) (w 0x126e18a849a8cd7 0x55209fc315027d 0xe1421c41558ef2 0x18f63be863c8873)) (q (w 0x193a324c7870c91 0x1e2c328464f8f0a 0x194e3c086528ca3 0x249200ac67d0029) (w 0x4d4116466d85da 0x8b623f89d0826b 0x183a339c36b0a09 0x1c09e467d8a72))) (q (q (w 0x135c43746d7801a 0xb2442f44d589aa 0x1bb606584108dd3 0x1fe2377c3670689) (w 0x14ec30746f38a4a 0x15740e389448def 0x72429548478aaa 0xb4431649258be6)) (q (w 0x25ae4c5855a85a3 0x34008800711b5 0x27461d783929323 0x26424fac4910ad1) (w 0x27de3878299053a 0x15c00188c90741 0x39407088da93f3 0x27f61fa85f293f7)))) (q (q (q (w 0x1434297c1c10a5d 0x14d430749ff8a0a 0x280e13783049403 0x276a502c02b0271) (w 0xf442064a078b02 0x282e24884f69413 0xe8a506c5d50c1d 0xcb44ce4a0f80da)) (q (w 0x256444388da9423 0x175c3074a1388aa 0x35406f88da942b 0x145c28a886e81bf) (w 0x145e16489208a2b 0x17ba437ca010e29 0x285e2c78925924a 0x27fa50cc58f0bdd))) (q (q (w 0x22740d649ff86da 0x1c4a50dc45b0a1a 0xb1c17c46f78dee 0x287e12a85f4943b) (w 0x17bc2fa82550b31 0x264638789909443 0x1362511c3ad0909 0x11dc19541818302)) (q (w 0x123c2b7447788ea 0x22c61fc88b089b3 0x289610f821b1321 0x178445081bb0a31) (w 0x1466247856a8377 0x6ee320865b0375 0x19061a8834d0aa9 0x196e2ad83570aad))))))) (q (q (q (q (q (q (w 0xf22513c2210ab9 0xc942aa8557144a 0x16e42688a210642 0x17d42f7857f04aa) (w 0xdfc1ba4a258e32 0x17bc1fa8a209453 0x28b608284589457 0x289638d851b1449)) (q (w 0x28be479845f0716 0x195c2dc81810b79 0x1c0c3868181862e 0x195e2c084650a8e) (w 0x1c2420683d11459 0x117c32b832f11e6 0x1c6438b88f30e12 0x168c51784690d62))) (q (q (w 0x1c44307853b0e26 0x168c510432f937a 0xfa4230871b0a36 0x183c29d8713065e) (w 0x21bc22f89bd0e22 0x15a405483d6865f 0x16040c040a98ad6 0x195e28e867287af)) (q (w 0x19ce29f85a90e21 0x12c1b2432f865e 0x183a025c395071e 0x19cc307432f865e) (w 0xde41bb84f686cb 0xf5c1e9840c86f3 0x14fc1c683a9074e 0x1c4c512838d8906)))) (q (q (q (w 0xe2c381870d0a76 0x183c2b087150e32 0xea61978a010e12 0x225426f89c910a9) (w 0xe3438887130e36 0x1c3c382853f0a76 0x1c2438c87030e1a 0xea41978a010e2a)) (q (w 0x168c388438d8c1e 0x183c1c687170a7e 0xe9c244436586ca 0x1c0c38684f30376) (w 0x16042a3842d0862 0x144c20480a88377 0x17840dd87130922 0x1c5c2c085a90e22))) (q (q (w 0x109c21887030e1a 0x23cc19785a5085a 0x6b20ddc71906ca 0x107a197c5f5037e) (w 0xcbc44a864101be 0x288206fc70f0e0a 0xdcc06f83d9089e 0x250c282850706d6)) (q (w 0x1bea06fc51b0b52 0x37c37b4047808e 0x10d434a88f30842 0x6ec38d871906ca) (w 0x21bc1b288f30b4a 0x6ee1b9845a81bf 0x1c5c1b2c5d70dfd 0xeac245438d81be))))) (q (q (q (q (w 0xea62d1838c874f 0x141a1e9c7ff0e29 0x146c4cf832f0ae2 0xd8c1e9845706e6) (w 0x176438d871308ae 0x1c4419886ff0ba6 0x37c384838d0752 0xcc450488f31356)) (q (w 0x23cc38483a90e22 0x37c2d2838c81bf 0xd541ad885481bf 0xe361d58488865f) (w 0xf9a1d4c281129d 0x15b21e9c45b016a 0xdd422d43d787a2 0x24641f3800b016a))) (q (q (w 0x144e13785be8813 0x1c2a339c5d90dfd 0x11a424440df81be 0x26f42ce87108def) (w 0x11b419547ff81be 0xe1c297446d88e2 0x68a238c5050a1a 0x2292297c6310c72)) (q (w 0xc12025c04b03fa 0x177c27b41fd8522 0x116c1e883630ad2 0x11a4358810508b2) (w 0x18c629285ee8bbf 0x116c1e883630721 0x168437e439188b2 0x1c5c1b287fe8c73)))) (q (q (q (w 0x1ffe28e850486cb 0xcaa437c4e50655 0xcaa21bc43b086e 0x200a4dec4430882) (w 0x115a401c3f90706 0x23ec2fa43d387a6 0x41c22c48fb8a46 0x28061b5895c9393)) (q (w 0x1022512c59f07a5 0xb742fa4a2f8b3e 0x16444c84a318a46 0x28d61d2855c9467) (w 0x28de294821b0abd 0x28b251cc1c90be5 0xe0c1954a2d87be 0x28f629385f09477))) (q (q (w 0x225419585251165 0x166c1b248b387b6 0x48c35840df81be 0x11c419283d286cb) (w 0xd3c1a24a3f93fe 0xfc44114a41873a 0x29161b383d29487 0x1612523c1c10359)) (q (w 0x8fe2b4856f047e 0x17c2524c58f0655 0xfd44114a4b8a46 0x10a43764a4d87fa) (w 0x285e50b832a8ddb 0xcaa522c3251489 0x122250cc8951432 0x175433e4a4f876e)))))) (q (q (q (q (q (w 0x28fa529c71314a3 0x9c07c4a3f86da 0x6b252ac8c90062 0x14140e0839f00aa) (w 0x116a52bc36d0a1a 0x271c52b446d88da 0x19a452bc0df0e0e 0x1c44529870b0e1e)) (q (w 0xcd252cc7170b3a 0xcd6208840d003a 0x290a52dc055073d 0xda43ff4a4387f2) (w 0x116c05a8a128fff 0x2282509c36d1046 0xb544c848a18b02 0x8143164a5d85ae))) (q (q (w 0x126c52b42018402 0xdb428242058e1e 0x816102870a94af 0x56e26b815b0969) (w 0x16a4388820514a5 0x15242f042058e2e 0x274a2a4c5810906 0x8163858a59040a)) (q (w 0x193252cca5d0be5 0xd441ce464d86fa 0x12d400f833294bf 0xcce1bf8554803f) (w 0x2182530c3690739 0xef419b48618772 0x1c4c2e8867c866f 0xcbc458832a8cfb)))) (q (q (q (w 0x91c11a432f8a36 0xcce199884694c7 0x274a532c4e11279 0x1c2c10285a50b36) (w 0x117c4178a12840b 0x37c383870b040a 0x284e1a183a293a7 0x1162533c5810b71)) (q (w 0x145c37f4a6987ba 0x47c3808695050e 0x1ac42ce87190246 0x1c2c38d820508d2) (w 0x124429c85de8a2f 0x116c1b687130b9e 0x117c23486b1020a 0x37c383870b040a))) (q (q (w 0x29ae2ce88f28bbf 0x1c5c2ef85170e21 0x117c51645df8e36 0x1c6c2ef84690d62) (w 0x2722516c70b040a 0x274c33e49c987ca 0x145e38d85170e22 0x145c33ec59b11e5)) (q (w 0x145e38585df145a 0xcd22efc1010171 0x15b219ac8a50c6a 0x14945104a2d8afe) (w 0x42c03c4a6d864a 0xd0c41783a094df 0x11643858a6f0d9a 0x1c1c102845f07a2))))) (q (q (q (q (w 0x118c19a4a7181be 0xcac358834708ce 0x1a5403c83dd023e 0x1c1453786ed08b2) (w 0x117c381870d0e1e 0x60c0b843358e0e 0x16ac19a86fc8307 0x1c2c1d0839d06ce)) (q (w 0x37c38384b1040a 0xefc53885a90e12 0x20bc53885a90e12 0x1c2c2d48a6b0e16) (w 0x1c444e98a52866b 0x286a1dfc717066a 0x1c1c22f836d11f6 0xcd44a1851701be))) (q (q (w 0xe14195482f840a 0x2a409a863891f7 0x3dc2b4856b0e32 0x1554452857f1382) (w 0x13441a5817d0bde 0x12cc25c81b70a1e 0xd8c19684fd09ee 0x1c0c386839f0742)) (q (w 0x175424880df0e0e 0x12ca09ac7110a72 0x3dc05485b7003e 0x1c6421888a50c6a) (w 0x1c0c38687090b3e 0x35c4158a16803f 0x1b341b381570a8e 0x100c22b84b909b6)))) (q (q (q (w 0x1964332823f07a2 0x10a447986450d2a 0x7c2008427084a 0xde41c88a6f026a) (w 0x1c4c2ea85390922 0x1c343878705105e 0x176c22f870b0e06 0x1c4428b80df0e0e)) (q (w 0xefc1f68717066a 0xc94295401f840a 0x37e2d2801e8153 0x183a07bc9e90ce9) (w 0x274c38985390ce6 0x37c33e83350e22 0x17c200fc70b003e 0x146c27385cb14ba))) (q (q (w 0x172c52c40df90aa 0x16442f9413589ce 0x8744c88a5d02fb 0x4d42aa855d0a4e) (w 0x29741c385f0826b 0xd6c27385cb0656 0x6de1fc870f0e0a 0x17d42f985251491)) (q (w 0x1c1427284e714ba 0x16442e642058e1e 0x149c10e89f71322 0x28ca11fc5550aba) (w 0x29742ad85f10432 0x153c4fb8304866b 0x139c52e83350a4e 0x24f452e423f847e)))))))) (q (q (q (q (q (q (q (w 0xff419543358bea 0x81452e83830be2 0x1c141ab854d09ce 0x16442f842058e1e) (w 0x24f410c8a5d1322 0x170c2f7434b8aae 0x17a44fb85cc86f3 0x100e2c685f2877f)) (q (w 0x297226dc58d0be1 0x8142f985cd053a 0x289c51186748a2f 0x1c5431187010842) (w 0x4d422f81b70c3e 0x186c38c86230e02 0x185438d861f0e2a 0xcac1f889188b6f))) (q (q (w 0xd2c292851b0b87 0x16dc1aa8803040a 0x1c0438c87150e36 0x188c30d861f0c2a) (w 0x1c1c00f870f0e0a 0x185438545b78e16 0x1c5c50587108c6b 0x18e61b1859b0b3a)) (q (w 0xd3c2aa839d0a1e 0x4d43898895036e 0x187c380871501be 0x17ec38787050c46) (w 0x18d4385871b0bfa 0x115a06fc5b7003e 0x143c38983f10c72 0xee450c832f0656)))) (q (q (q (w 0x187c30a87150e36 0x37c1aa88030e16 0x17f42fd870f0e0a 0x1c2a06fc5b7003e) (w 0x37c09ac7190c36 0x8fc38d40df803e 0x185438087190e2a 0x6de311861b0c3e)) (q (w 0x8fe06f801f0e16 0x16de00f86350e35 0xcd4292851b145d 0x1c1428b85870b1e) (w 0x149c1df4335840a 0x1c5410283350696 0x1c2c311861f0e02 0x16dc11f80df003e))) (q (q (w 0x145a102c01f026a 0xef444a832b0b1e 0x1c0438a871b0772 0x188c30f8615036e) (w 0x4d4385870f0e0a 0x7e00f80df040a 0x14942f785cb0aa9 0x4d60e385f081bf)) (q (w 0x122a0dbc3b70ded 0x11a42f242058c02 0xcd624784b4847f 0x22821a5c6011201) (w 0xe0403343bf8c02 0x145e52786748703 0x145a2dbc601090d 0x1c5400f86010252))))) (q (q (q (q (w 0x11a41b245178e16 0xd96385871b0a2e 0x142a28bc9ab08b5 0x174c38e46358356) (w 0xdb41f2845c8c73 0x19ce14387348ccb 0x27a233ec48b0e51 0x7ec17c4695886a)) (q (w 0x7bc0fa862a8d9b 0x4400688908e07 0xeb433b470d8e56 0x119423081809057) (w 0xac0f081828303 0x20be10a81e48307 0x1c92386c0070e19 0x130c0f248a58a7e))) (q (q (w 0x2706468823e91e7 0x79a03dc07b03d1 0x15440f349d3842e 0x286e2a981e8942f) (w 0x288e08580d30239 0x7aa50dc4c31435 0x17ca513c95702ee 0xcc0f54a2f848e)) (q (w 0x292608584589467 0x115a27ac4f50bc5 0x792529c45b016a 0x85c0f44a598362) (w 0x29be04883a094d7 0x126624c857d0b5d 0x112a538c3ad13dd 0x23b2224c4490642)))) (q (q (q (w 0x1cac386444b842e 0x16742d488968e1b 0x10a44aa873494e7 0x20c0f44955886a) (w 0x29de266817694eb 0x79253cc18902ed 0xeb43944a7b82ca 0x70c2ad4a7d8cee)) (q (w 0x217403f882a94ff 0xfd42cc482b8dfa 0x67c27c4a818ae6 0x2a1644a84589507) (w 0x12d2543c3bd0739 0x67c27e4a8989a2 0x52410688e69517 0xdee1bd83c8951b))) (q (q (w 0xbda547c0e30db5 0x39c4354a9184f2 0x2a56057813c9527 0x117422d83f31475) (w 0x6c254bc34d1477 0x25cc51381770292 0x2a6e24884b89533 0x98a487c90f0add)) (q (w 0x4e40f54a9d82ae 0xc444414a9f8276 0x8540974aa1861e 0x5dc19f88829547) (w 0x7a40f3818500ba 0x15743de433f8122 0x2a9e0cf87ba954b 0x2422554c32d096d)))))) (q (q (q (q (q (w 0xd8c27e4aab83f2 0x2136086884c955b 0x1412553caa70e85 0x1a4a523c50d148e) (w 0x20b2557c6a101c6 0x2a5c1cf4ab1833e 0xdb42864a978746 0x2ad60fd89e69567)) (q (w 0x12d255bc383079d 0x2aee0ae8ab98922 0x15ba55ec19f056d 0x3e248bc4fd122e) (w 0x2c408e4abf831a 0x11cc22d4ac18216 0x38442d4ac3820a 0x2c0754ac581ca))) (q (q (w 0x242435d4ac78006 0x17c40e3852a9593 0xfcc1f34acb860a 0x2b3e0ae87b8959b) (w 0xe8219dc33b082d 0x105e1de884706a2 0xc8423589fd1509 0x1b408e49fd8da6)) (q (w 0x2b4e1de88c895a3 0x242a4bbc0cb12ed 0xd44464490b811a 0x2b5e1a788c895ab) (w 0x18603080630809 0x1552031c4910ad5 0xdfc2864ad989ca 0x184c4df4adb8a0e)))) (q (q (q (w 0x2b761988394937f 0x1c7a56fc3ab0cfd 0xe9a40dc81b116e 0x2b3c39448b78c3e) (w 0x2b860658262959f 0x273a571c51f0a0d 0x84c3b249cf8ba6 0x1c3244ae58d16)) (q (w 0x1a573c7d1001a 0x21b2574c20f0412 0x2bae3a3800d000e 0x1c09d813903c9) (w 0x2812576c155001a 0x28160f381e500a6 0x1662576c01115d9 0x2bbe2fa85f107fa))) (q (q (w 0x21a2578c6010b75 0x1d74003800d0022 0x2bd6045886895e7 0x25121dfc469077d) (w 0x2bde2ab855d070a 0x2be638f82e90e71 0x22c0a34afb824e 0xb2c1df4afd810a)) (q (w 0x1d9408f86b70eb6 0xa543b387390b4e 0x2bd257fc12715f6 0x22c09d4af5810a) (w 0x8340f281e9034a 0x2c0e57a811c9603 0x2c16015809111c9 0x1ce2583c4270eb1))))) (q (q (q (q (w 0x1222584c70105d6 0xcc43ac4b0b875a 0xa2c38f4b0d8ebe 0x2c3e39c8af305d2) (w 0x7ac0f481a70316 0x134c19a4b11824e 0x8340e387630a0e 0x49c0d38b0e866b)) (q (w 0x1d9c19a875e961f 0xa2c14a816d15e6 0x61458781e715f6 0x49c3058b1102ae) (w 0x183430589d0866b 0x2a324e8c3630eae 0x27443b1820d102e 0x2bcc58785230a16))) (q (q (w 0x1d7414582950526 0x2440368aff0ed2 0x49c19a807f0cf6 0x62c0c281e4866b) (w 0x49c19a8af8902f 0x2c0a19ac1271612 0x21024e8caf5135a 0x16b43ac875b075a)) (q (w 0x24403f87570cf6 0x18044e8800b12e6 0x1d9c06c83350c1a 0x1ce41758701052a) (w 0xdd214ac265024e 0xcd622e88710122 0xa56093829515f1 0x17ba35fc6bf0b31)))) (q (q (q (w 0x69c4b949d19472 0xeb41ca4a3983d6 0x19e43a1873f0662 0x183430587410e92) (w 0x1b42d585ad0122 0xb8c092883f023a 0x149c5464afb852a 0x69c291850695ff)) (q (w 0x2c3e045811c9607 0xb8c1728afb0e39 0xa52079c0f3052a 0x1afc2cb4afb9072) (w 0xeb41db879a8b2f 0x2bec0b581ea8d7f 0x2c4e08682a49623 0x3cc14a82e31622))) (q (q (w 0x21b408580f29623 0xb8c588808b010a 0x2c4614a883f052a 0x2bae57587470021) (w 0x22c0f44b1585c6 0x2c540de883f02d6 0xa5457d828b0526 0xb8c152428b9622)) (q (w 0x2c4414a80f300b2 0x2b7c24540f38516 0xa2e306860113d2 0x19e43a6860d13d1) (w 0x1b2421a86908527 0x2b7e41f8b08852b 0x269a57dc3af0729 0x1d32584c60d0c02))))))) (q (q (q (q (q (q (w 0x269c39f4b1193d2 0x2c564a7874c934f 0x2be258bc3ad0ded 0x2c443a148399072) (w 0x146c2ab4af98cf2 0x1c9432f8a6e9633 0x20ac1d6855d03d2 0x1cc424586fd074a)) (q (w 0x10d42d4872d129e 0xc0c09486770e52 0xba417586970e6a 0x3cc137860d0c02) (w 0x2c6e2cf85ad1072 0x794045818502ed 0x2444d34b1d83ce 0x10d44ea860d0c02))) (q (q (w 0x146c4808752934f 0x5dc47380030362 0x2c744d381e9030a 0x1d3c3a4894f0e9a) (w 0x9bc30085a50b52 0x1c744ea87470552 0x167c3a884350b5a 0x269e0798b1b0d32)) (q (w 0x18344d382151621 0x16b438e89d51072 0x1a642cf8751086a 0x2c6c3a180f31636) (w 0x269c0948678934f 0x269e2d688391636 0x21c622e887106e9 0x275631580c90df5)))) (q (q (q (w 0x24e54a80930239 0x2a5638582ed0e51 0x16f24d2c4691349 0x10d41a54b118c02) (w 0x2c6e03883948697 0x14aa2dbc60d0b6d 0x6140f44b1f870e 0x16de22f85b69643)) (q (w 0x27aa591c5a30931 0x2c7c2f94b258196 0x18044d24b1f8be2 0x5bc0f449a58c1a) (w 0xa401781e8964f 0x2cae44a85f49653 0x116a571c1a715c5 0xf32596c3730212))) (q (q (w 0xf221e5c3cb063e 0x62c2ab43cd864a 0x7a402a81b0965f 0x62c0c28149102e) (w 0x146c50f899e902f 0x2cc626e8556943f 0x27b2599c6230c1d 0x188c17b4b35802e)) (q (w 0x2ce628d85f0966f 0x17ba59dc54d0bdd 0xf141954b3d8b22 0x2d061b6839e967f) (w 0x23043e1861b0fed 0x22f4432875a9183 0x1d44215869890cb 0x1a5c2d686a0917b))))) (q (q (q (q (w 0x1ec421a87a29687 0x25543944b458b5a 0x2d0e5a18b45168f 0x2d0c214842b0f81) (w 0x109c3514b4585d2 0xba45a18b450d5a 0x16845a386969687 0x13c25a1c2e91686)) (q (w 0x10ac3514b4586ae 0x10a43e04b47884e 0x1a825a3cb470d5a 0x1d5a5a4c7a3086a) (w 0x220c3ab4b4b95ba 0x42c0868138969b 0x2d1c5a487b0969f 0x1a7c214878e9693))) (q (q (w 0x17402b81ea96a3 0x1eec21486a696a7 0x1aac21487be96ab 0x82416b830496af) (w 0x2d6e02a81e496b3 0x16842d68b070ecd 0x49c41c875b160f 0x213a5a1cb4305c6)) (q (w 0x2d6c0f4484f8356 0x63c0c481e896b7 0x105e18f841696bb 0xe725afc4e715ed) (w 0x121a326c8030c9a 0x1eec00b87e50c3e 0xbb4065893a96c3 0x1f9c3a5893b82ba)))) (q (q (q (w 0x16842cd87db0e5e 0x157410a87130b3a 0x1084353845f16c2 0x1f2c401864d06b6) (w 0x112622487ab0f02 0x117c22489ed0ec1 0x11263dd80170842 0x12a432e816515d9)) (q (w 0x2a6e1988a9a8c9b 0x1c925b0c45f08b1 0xcaa5b1c7310756 0x14f441e4b658b26) (w 0x34c06b8890907b 0x127618a849c96cf 0x19aa334c4a90cd1 0x12a424d466b8952))) (q (q (w 0x10e60e384388937 0x14b21c0c0510701 0x3a4562452d895a 0x29de0198a76958b) (w 0x2d9a539c5ab14e5 0x162c4f04b6781b2 0x2da630b86e893c3 0x1b5a51bc3c3146d)) (q (w 0xef456c46d78022 0x228630888a096d7 0xd9257fc15115fd 0x11f445b4365802e) (w 0xe3630f838c916f 0x2462541c5d91505 0x11ec4c249199112 0x22ce18988b2930b)))))) (q (q (q (q (q (w 0x28ea19fc003067d 0xb9455a4a3b8da6 0x27f619489fc956b 0x183a5afc14916bd) (w 0xc7c3774b6d8c22 0x2dbe30b85e48ddf 0x2762252c4a50a29 0x185411f45158c36)) (q (w 0x279e17289e693b3 0x13524e7c2e3139d 0x184c24644a38946 0x135630d848a891b) (w 0x20ca204c8890811 0x18242a44b7185ce 0x182630e896a8a93 0x1b5a1c8c5d50721))) (q (q (w 0x11ec37646d782aa 0xe3623e838c8ddb 0x2a3223ec53d1505 0x188455a496b82a2) (w 0x2a362e78b6c9507 0x1ba237bc6150ded 0x18845b846e98c46 0x15262fe8548956b)) (q (w 0x11ec19883ad1635 0x1834300867c9637 0x25ca33ec2e91686 0x2dc64418b6d86da) (w 0xc6c1c1888f05c1 0x196c2ad814b064a 0x223e473896b1346 0xc125b9c36d152d)))) (q (q (q (w 0x24544214b758552 0x2dde1db8728922b 0x84c10a86770e62 0x1bf441c81e916f3) (w 0x2dee33e82e905d6 0xba441c812914f9 0x131453c4a7d8cfa 0x19da5bec033098b)) (q (w 0x1574398812916ee 0xe941d08b7d1072 0xba453e87250cfa 0x1bf441c8b7916f6) (w 0x1bf633e82e905d6 0x19f437e882b0e51 0x264233ec2e905d6 0x156c25581c915da))) (q (q (w 0x16fc38c46fd8aba 0xbac300826f0522 0x26e253ec67d1686 0xd125bbc60d0c02) (w 0x1c5c248888912e2 0x13a42d385ad0e22 0x146c52e85ab0e26 0xc145bb871b0bda)) (q (w 0x1ac41d6870714fa 0x182c30386750e16 0x1344091867d1686 0x4a42ad850f0aba) (w 0x2962388c3a505d6 0x1c4e4758161010a 0x297614482d50609 0x146c3898a7d95da))))) (q (q (q (q (w 0xeb434747138a4e 0xeb435c4b798f42 0x2de45bb8b7b8ce2 0x7040d84b7f9686) (w 0x2e0e280805d1703 0x2e1604886cf03ce 0x169c3df8a671259 0x19f41748b430c02)) (q (w 0xe942ae84d10f86 0x1c443898b8516fe 0x48c2ae855b0956 0x1c461d2867d0252) (w 0x2e025bfcb4316ed 0x2bb25c0c1e516b6 0x25125c3c28d0512 0x4c4344b89863e))) (q (q (w 0x4940214b8b801e 0x13c050835f0087 0x19ec03f81e70362 0x149c3ab875b075a) (w 0x156c2ae8b851702 0x1c4456f83a505c6 0x28418f8042971b 0x7040d8804f128a)) (q (w 0x10e5c0807f03ce 0x13e0b685a109dd 0x1d6a4a2c2cb1141 0x1d5c021867b075a) (w 0x2b7c1d2855b170a 0x10e38882e3171a 0x18042d38a670ec9 0x146c3b4867d1686)))) (q (q (q (w 0xb8c02183a50ab6 0x1c443b384d10e22 0x19f451a85a105c6 0x1c4632a84948087) (w 0x4ba05ec0bd0bbd 0x47405d85df80fe 0x42c07080bd0172 0x2b8c0b0826915e6)) (q (w 0xb8c33e8adf0cd6 0x1b40488b4a8177 0x182c05d81e9017b 0x1d7c56f80430c1a) (w 0x19f42d687590b56 0x2f408e40bb85c6 0x1d6405d80bd816a 0x182c2d585ad0ebe))) (q (q (w 0x2b7c02182e30c1a 0x2f205dc67d01c2 0x38456f860d0c16 0x16b43ac85ab0ebe) (w 0x47205ec2e30cfa 0x10c05e810b066a 0x19f4070800b15be 0x263408e40bb8176)) (q (w 0x1d7c5a1860d0662 0x164422875902da 0x79c0f4816b10d2 0x2b7c05d8af50cfa) (w 0x2b4c44140bd85c6 0x2f43ab42698d9e 0x16402e884504d2 0x79c0b6816b10d2))))))))) (q (q (q (q (q (q (q (q (w 0x2b7c05d8af503d2 0x104a05dc67d05c6 0x9ac0f440bd8c1a 0x239a19ac11d0cfa) (w 0x5440e089b503fa 0x7a40b688eb03ce 0x19d4584870a83fb 0x2d0c17583350252)) (q (w 0x2dfc35c43358176 0xb5409187a10f22 0x7f45c38aed060a 0xcd4383879511d6) (w 0xcd605d867d05d6 0x1aec3d186f70f65 0xb544978b4e8ceb 0x994182816b15da))) (q (q (w 0x1bf24c6c0bb0cfa 0x54c19183270792 0xbac1328305131a 0x7f405d81290cfa) (w 0x2ec33e81e911d6 0xa244c84265866a 0x18341024335851a 0x1c2c02182059686)) (q (w 0x99613286fd85d6 0x197e32f854d14dd 0x9a432f850115ed 0x54c2d085ad11ce) (w 0x7f447581e705c2 0x7a4091816b02da 0x12ac25685568cbf 0xc1416a865e931b)))) (q (q (q (w 0x7f44c68b8715da 0x19f413286fd11d6 0x8b43dc41fd8176 0x2e41e8820510fe) (w 0x2d0c175892f028e 0x19f42d580850116 0x91c12985ad0cea 0x48c08b811905aa)) (q (w 0x19f43068289060a 0x99605d81fd0086 0x7942ab865b009d 0x2bb433e81bf0392) (w 0x25aa027c98d04ca 0xcc43f1465f8b56 0x2b743dc4a358f42 0x2e040b6820510fe))) (q (q (w 0x197c389851f0cea 0xc1409189a70522 0x182c1328aed009e 0x10c33e82eb0c1a) (w 0x7f405d898d00da 0x169c2d0888e8087 0x48c17087130b56 0x52c0a4828d060a)) (q (w 0x19f4048807f0086 0x1bf405d898d03fa 0x5b40b088e68087 0x2ee5c484ee809f) (w 0x1d620fec5a10cf9 0xcc457d426595ba 0x19d602e86248cbf 0x3de09480f70e15))))) (q (q (q (q (w 0x122c14586bf0d11 0x2d3a145c60d0c02 0x181c15e46fd9716 0x1645c5813c857b) (w 0x2bd40f481e702d6 0x5ac37e413d8166 0x1bf6171867d15be 0x134c37e851304d9)) (q (w 0x2d0c30085ab0ebe 0x10c3b1813d0ece 0xb8c33e8adf03fa 0x144e02c8a04827b) (w 0x3940708b8b10d2 0xb8c56f867d027a 0xcb41988b4c827b 0x5b402e875f017a))) (q (q (w 0x2bd443481e903ce 0x39407480e10eb2 0x2b7c33e8b43018e 0x4f408e86fd85c6) (w 0x223e2d5867c8e27 0x182c3af85ad04c9 0x1d5c1d7867d0c1a 0x223c1718adf1136)) (q (w 0x1c4c036807f0cf6 0x1d8c56f813d0dfa 0x4ea09ec04305c6 0x2c243de426581c2) (w 0x10342b184b28dfb 0x21fc32f87a28ac7 0xbac306860b0d06 0x2d0c145865f80da)))) (q (q (q (w 0x22dc3dc428b8086 0xa2e5a1828b0f2e 0xa2c34486fd0f35 0x10c5a1807f0122) (w 0x19f42d681e9111e 0x1bf65a18b088517 0x1e44389caa914dd 0x20343dc8683075e)) (q (w 0x5b40ab81fd0c16 0x4f4094867d0516 0x134c38949a7874a 0xeac1db868d0cfe) (w 0x10c30589a7103a 0xa2c0b6815703fa 0xe9409e81290cfa 0x1c4e085889a83fb))) (q (q (w 0x79c02e864f01c2 0x1a2435f80910d9e 0x10c1d281fd0f7a 0x4a433e828b02d6) (w 0x122c3de41fd827a 0x18343008b430086 0x2114464481d83fa 0x17402c83a3100a)) (q (w 0x4e407086da9193 0x24455081e71192 0x19f4145816d02d6 0x8142d687a29193) (w 0x4724d3c1fd0cfa 0xcc405e80c7109a 0x8143dc87910cbe 0x5b45a189a70802)))))) (q (q (q (q (q (w 0x7f433e828b02d6 0x4f409488c9103a 0xa2e5a189da83fb 0x3de5a1860d01ed) (w 0x7f40218715027a 0x18404b404385d6 0x141402e81ac80c3 0x1bc04a40978a0e)) (q (w 0x4f617e85f080df 0x9b20fec08d0675 0x23940a382fd8466 0x1c1442189fb03fa) (w 0x2d0c2db481d8b5a 0xcaa2dbc2eb0e16 0x164c2928409103a 0x17cc2fa85a70b5a))) (q (q (w 0x287c19a87050e1e 0x223c10c821d1322 0x49c02183010cfa 0x16dc17582e30e02) (w 0x16dc4dc871a8b6f 0x1c2c5a1860d0c02 0xb8c38081230d62 0x3dc38045b785d6)) (q (w 0xbac2db871505c6 0x26b40b58a9e81ef 0x226c229836d0c6e 0x3dc550807f05d7) (w 0x39454f45b78cfa 0x19f42db86b181c2 0x16de07b8aa100fe 0x256402e88ad1135)))) (q (q (q (w 0x1fc36785b70e1f 0x19f4171867b0eae 0x24438745b781ee 0x1ac4175470f8d9e) (w 0x2a84048867d0e1e 0x84c33f80f70d9e 0x10c1db83ab0b6e 0x1d6a175c3a501ee)) (q (w 0x1e422dbc2eb05c6 0x84c1d7c683075e 0x10c33e870f0b6e 0x16de17583a501ee) (w 0xdb4426816b1359 0x2a8436786b11136 0x84c3dc865f075e 0xbac1d280f70086))) (q (q (w 0x16dc33e85ad0b56 0x197e11c826c8b6f 0xbac17185b70eb5 0x16de55483a085d7) (w 0x2412387c08f12fd 0x1c560f5805d06da 0x201238dc45f1045 0x22b61e7881d86da)) (q (w 0x17cc2f883830872 0x299c3e148c98796 0x1804406892d0f7e 0x169c2d582e91686) (w 0x122c4d3c67d0b42 0x18041e580911192 0x3dc0218b430c1a 0x8121e5c2eb0a8e))))) (q (q (q (q (w 0xdb4367420585d6 0x1e44198856293f7 0xe1c56585b913f6 0x1e8c4d385f30be2) (w 0x203449687b90f7e 0x180418083cb040a 0xba45a1860d0c16 0x16842d385ab0a8e)) (q (w 0x10c109867d0b5a 0x134c3f9420581ee 0x122c3ad42e98fbe 0x2d0c3068601040a) (w 0x2a7a102c2eb05c6 0x2ba400682eb8022 0xf2e104820f02aa 0x18043af88190ecd))) (q (q (w 0x16842d582e31686 0x39413645638cfa 0x27a43dc45b982d6 0x183414588198d0a) (w 0x15fc2b182131686 0x16ac02180f7040a 0x11408e428b8cfa 0x44125826d03c2)) (q (w 0x12bc002800b01c2 0x10c07b820f0412 0x16e24d3c67d0b42 0x27ee2578ae90496) (w 0x1f044218b090f3d 0x269c4fd8651024e 0x158c109828b0d1a 0x10c5a182050afe)))) (q (q (q (w 0x19f42d685a101ee 0x1a6c4a7875a840b 0xb8c181875f0ece 0x9bc2d085ab0086) (w 0x81633e820501e6 0x1c00680110ca1 0xdc4312428b8faa 0x2a5a4d3c0030ac7)) (q (w 0xcb44f54a6786de 0x1ebc2c087b29553 0xcc45a180bc9597 0x1d7c33e88450eb2) (w 0x47205ec2e3111e 0x2f605e8ad3818e 0x1d8c07b82690eae 0x19f4422888f040a))) (q (q (w 0x2f44394add85c6 0x19f456e811d0d62 0x2f61718b8b01ee 0x2e2c07b810b153d) (w 0x2f408680bd05c6 0x42c50480b8817b 0x9b43ac824f0662 0x38411985ad0eae)) (q (w 0x2f457a809103c2 0x1d7c33e8b430c1a 0x8441068af3111e 0x10c07b82050ec6) (w 0x8a415e40bd85c6 0x1604588826f04da 0x7ac0cb8b430596 0x1d9c35b80fb0eca))))))) (q (q (q (q (q (q (w 0x39408e82e30b42 0x22c33e816b0b4e 0x14120f0c0bd01ee 0x287c28d823388a6) (w 0x83457981e10ed2 0x10c10287630422 0x474335897305c6 0x3dc045800302d6)) (q (w 0x41433e80bd01ca 0x2f404580e5023a 0x221a05ec0f70cfa 0x25cc51f836d1192) (w 0x16b40b589fb0602 0x42c327866b0b4e 0xf2c1448213021a 0x81410a87cd0122))) (q (q (w 0x2f433e804301ee 0x39431386b083c3 0x2a840f08845023a 0x3dc447867d0122) (w 0x1a2437e87bc83c3 0x8540f0879b0426 0x81402180f7017a 0x2f623985f28087)) (q (w 0x1a207bc8950be5 0xe5c28240698712 0x239413641e18ab6 0xaf610e8960840b) (w 0xb8e29385971479 0x1f543e885810fb1 0x219c2c08ae68713 0x1c00680110ca2)))) (q (q (q (w 0x4409f43898712 0xf2e2548007001a 0xe8a33ec0110271 0xc1237ec08f12a2) (w 0x297a3ecc29d041e 0xe72422c4ed06ae 0x284a439ca41061e 0x11a41c6488f811e)) (q (w 0x18343008a4e9193 0x25460b3826c8c1b 0x16624b0cb49090d 0x2a658f8aef0152) (w 0x2a605481c715dd 0x2d8205dc0bb15ed 0x10ac4ed49fb87a2 0x271e4e3855c9413))) (q (q (w 0xdb4440830f0689 0x10040738aae9427 0x3840728692947b 0x3400386529483) (w 0x4ea52fc7cb0022 0x237a557c011000e 0x1e54008800d000e 0x2bbe0b181e495bb)) (q (w 0x155c2ae85250791 0x2bee02182ba95eb 0x237a55dc53d1575 0x192442d815d1536) (w 0x166c2cf863d073a 0x16842ce853d1122 0x2428d84390f02 0xc44009800f061e))))) (q (q (q (q (w 0x1f6a54dc5f10e0a 0x1bfa5a1c5410a7a 0x2d3600f8b4b8086 0x1c3431e853d1561) (w 0x340038aeb14be 0x8ec060866d04b2 0x1d242ea8a0a9563 0x14f441e8b7f8e9e)) (q (w 0x474224836300da 0x2b4055887108ba 0x42c005866d04b2 0x19b629e8b7e8157) (w 0x19b441ec0431079 0x1174224806d06c6 0x2bc05b8093023a 0x2c008810b0156))) (q (q (w 0xfe45a68ab1000a 0xfe4195834f002e 0x16844de85f308e6 0x17342ce859b0b3e) (w 0x143c28d85250a9e 0x22ec54d85f1095a 0x86411081ed139a 0x124423e4093860a)) (q (w 0x18f411880628157 0x21b42d0859d0e1a 0x4ec4bd8a5f0baa 0x44006800715ce) (w 0x161c2c883cb02aa 0x2734049857f095e 0x2af2031c3050432 0x2af44c840938086)))) (q (q (q (w 0x4ec4bd8a5f105e 0x5541e582c10272 0x2bac11885d70086 0x263205bc2d505ae) (w 0xb5400384498602 0x324c8c06305ae 0x166c57380b70892 0xb5c16a85a10e1a)) (q (w 0x4205bc99100c6 0xb5416b80b70892 0x24454c40b780c6 0x2bd4020819502f2) (w 0x5e600580051632 0xfc40bc83c11231 0x173447689bd0656 0x15742f585250bda))) (q (q (w 0x5342d0859d0aae 0x87403184e71632 0x13ea0bcc013016e 0x11262ec819f0a7a) (w 0x1eac397893b0d4d 0x13ee22487e70fb6 0x2d3427d866d0e95 0x11641b181b1140a)) (q (w 0xc741f88457119a 0x17342d0859f088e 0x143c2f585ed0b3a 0xb5c2ae83bd0aae) (w 0x5c2cd81791632 0x87403184e7024e 0x23b457a4179816e 0x176415d44478b9a)))))) (q (q (q (q (q (w 0x19b62eb891089f7 0x5e422385eb1279 0x2dc273821d00c6 0x2de1e1832a80c7) (w 0x2baa031c12900c5 0x20bc24889f708fa 0x2b9c09c863d0276 0x440038a5f02aa)) (q (w 0x143c28d8527001a 0x18c14e8299095a 0x155a09cc59d0b36 0x17242e28139027a) (w 0x5744d0406380c6 0x17543a5413985da 0x186c244413d8bae 0x44003886a82f3))) (q (q (w 0x10c4d04447801a 0xac0d881e6905f 0x24460bb88cd8006 0x111a498c1851262) (w 0x1c31e44478f6e 0x24ee3e3800d0022 0x2b9a4c8c61b0c1d 0x5743f049a18022)) (q (w 0x10c4df49cd8e6a 0x27de02182b8937f 0x195454cc4950969 0x29411782629537) (w 0x1340d14ab18086 0x68e02182b70572 0xae643285911189 0x215255ec0430c1d)))) (q (q (q (w 0x2982573c59510c2 0xd7419587ff097a 0x16544308ae70a36 0x1ecc05e86ba8b2b) (w 0x2bd600b860e94c3 0xe661cc87fb0ec5 0xe523fdc07f13a5 0xb425bfc3310a7e)) (q (w 0x234c3d742cf859e 0x1194230864685a3 0x2e1e0cc81d491a7 0x2e2613f82750c59) (w 0x79a5c5c1971559 0x14c44df4b8d8356 0x2e461b68a52971f 0xb463d4854105a1))) (q (q (w 0x7a25c9c08f12e5 0x221a5cac08f02d6 0xdbc1cf4b9786da 0x25ba03bc0771733) (w 0x10c17b496f8b36 0x2e7616486171737 0x2e7e59881c115ed 0x2e8630b85d31579)) (q (w 0x147628e836b0a15 0xbda5d1c04315e9 0xcc1d14ba58c2e 0x1d045ce8758974f) (w 0x2ea42cd88929753 0x1e8c58b86ba9753 0x1fc3408017023e 0x7b40f34b178f1e))))) (q (q (q (q (w 0x2eae4e78b69032e 0x2445d54b17962e 0x1ebc1188617162e 0x1d045ce82790d42) (w 0x2e7230bc7590e4e 0x2ea430b4b1784f6 0x2ea60ab81e48c2f 0x6de00b81b70f45)) (q (w 0x5c3d88b4909a9 0x2d242de4bab8f46 0x6de30981b6975b 0x1a040db81230d75) (w 0x185c10a87ad0426 0x2ec628088cc975f 0x1eb43c78b850ab5 0x12240db83a5075a))) (q (q (w 0x1a0435d861508d2 0x4a409180170f46 0x1a820dbc617175e 0x91445d46179522) (w 0x138458c4a91848e 0x2ebe430855c970b 0x22524e3ca79138d 0xac53c4bb38cb6)) (q (w 0x2ede0cb8ba8976b 0x1eb458c85390f55 0x5940c487a90a66 0x2eee31082fa9773) (w 0x161250ec6231439 0x2ec41d14bbd87d6 0x167453b88dd02ee 0x1ecc0f48bb903ce)))) (q (q (q (w 0x15fc1eb4bb1836e 0x47c30b43d788b2 0x1d6439387410086 0x2ee631187a28c2f) (w 0x262a30bc7590c2e 0x9e45dc8bbf8086 0x2eb43d84bc18d42 0x1ecc2f9857f0b0e)) (q (w 0x15fc4cf4bc3836e 0x14ec2de87ad0f56 0x55c4174bc58a6a 0x2f2604881e9178f) (w 0x1ec45a48bc50f1e 0x23725e2c6a104f2 0x2f145e48bcb8b3a 0x1a8413c8bc30f5e))) (q (q (w 0x47c30b82c11782 0x6dc3d987591772 0x2e8a5e0c7410e4e 0x1ebc5e08bc58bae) (w 0x47c35082791786 0x185c1608bb90e4e 0x242230bc7410eb2 0x1e8c5e0c62303da)) (q (w 0x185c35d87590e82 0x19b6021866c9787 0x25ba5e4c20710bd 0x185c35d82c70086) (w 0xb7a4b7c7590e82 0x2444da8bb1167a 0x1ecc5cd88931796 0x185c35d82c7036e)))))))) (q (q (q (q (q (q (q (w 0x183c3a08bc30eb2 0x5c4b787af0bae 0x17ca4dac7410086 0x175c4fb80fb07ae) (w 0x26d44b787af0462 0xb1c0db87b30e4e 0x1d643a086170d76 0x185e2c385f287af)) (q (w 0xf5c4b7cbb90eb1 0x5c24487a287af 0x26d622f855b074a 0x258c59ec5d7103d) (w 0x2ec62d88043124e 0x13942ce89310b99 0x149c5c084871692 0x23b432d85e90a36))) (q (q (w 0x1e9c3b8847708be 0x9e45df87a3002e 0xf5c393811f0d42 0x1d040db87b30eb2) (w 0x1e8c00b89609263 0x258c2998bc4977f 0x1eb45df85b1124e 0x117c3a0811f1262)) (q (w 0x1d04564893187ae 0x2e6a564c1ed0eb2 0x24c435d8b9b858e 0x24c644987590e82) (w 0x149c5c088cd138d 0x1eb42ce89b50a36 0x117c0db87b31762 0x24c4564874107ae)))) (q (q (q (w 0x1d645dc87a3002e 0x24c65a489e887af 0x26d64028ab7073d 0x15fc093833d1759) (w 0x1ec430c89c78be6 0x1e8c1db89e305aa 0x82410788a3002e 0x1eb430c82130d02)) (q (w 0x1ecc39387b1042a 0x17ca55bc3d7036e 0x2c6440b4ac984a2 0x2b241824bad8322) (w 0xe945d54ac985aa 0x267c5c081890aba 0x222c0db87b30bde 0x186c093833d1692))) (q (q (w 0xb5c45187b10f46 0x6dc3d983d71592 0x24c4340488b8e4e 0x1e8c00b8129024e) (w 0xf5c55b888b0f5a 0x1c9c3d1861b138e 0x1ec41eb81b70f66 0x192e30c864a9117)) (q (w 0x1eba498c12712c1 0x186c49849618bae 0x1ec41eb80170f46 0x1a02445c88b08be) (w 0xb540be4931949e 0x5f610782091146 0x3243d4815f04c5 0x3f40cb800114f6))))) (q (q (q (q (w 0x8c433682b701fe 0x119c2cd86470f5e 0x122c2448433085e 0x10c36e87a50ede) (w 0x3242eb89268193 0x4a43508681076e 0xb6445186bb024e 0x187c16082d505ae)) (q (w 0x1ea2064c0630f5a 0x1eb4299842f8b3a 0x187c021860f00c6 0x1ebc2eb80630f5a) (w 0x5c3d180c90c2e 0xf5c445817d0e4e 0x3263a081b70f66 0x24c20bec2d71145))) (q (q (w 0x5c3d1861f0252 0x32422f80630f5a 0x6dc3d983d71116 0x6de2a0860e8193) (w 0x15044b143d78086 0x2e92219c5b10e12 0x1d0402187b30592 0x12e40cf84949117)) (q (w 0x34400c801d03b6 0x8bc38186330c5e 0x974130882f0456 0x222a068c04302ba) (w 0x27da317c7591126 0x11f2381c22f1562 0x10cc5d0447d8a1e 0x3243a080170c5e)))) (q (q (q (w 0xcaa219c7590f66 0x18be2ad88ed070e 0x972445c04304b9 0x74c417415982b2) (w 0x23b602182b683a7 0x9fc0ac49278462 0x24c62e98afa82b3 0x15044e3c5a30f51)) (q (w 0x185400b85d30c1e 0x32438480430f46 0x2762527c7b30e82 0x174c09186bb0596) (w 0x1ecc3d88acb0f46 0x10ce2198741149e 0x5c021859d05a1 0x10cc52787a30c2a))) (q (q (w 0x1ecc06487090e82 0x4388815a85a3 0xbd2000c22f115e 0x188c021851501a2) (w 0x1e943d888930a82 0x1c9c3ac87a30dba 0x8be58c87ac82b7 0x1e8c311801707ad)) (q (w 0x175c2cd87ae87af 0x1d040ad83d70867 0x56e3ac80c90e12 0x1e8c3a08043166d) (w 0x1c460e882f487af 0xf5e3ac889307ad 0x15ba457c58f10c1 0x124c4ecc56b177a)))))) (q (q (q (q (q (w 0x18ac31686330cce 0x972249c27704e2 0xadc0cc84930e22 0x166c3d782310126) (w 0x1d0402186dd0f4a 0x176c06487090e4e 0x16c43d1862305a2 0x1d040ad83d70866)) (q (w 0xfbc2c1415b8eb2 0x34421a884913da 0x7540fa862d0cce 0x574410882f0556) (w 0xb0c16280430a82 0x1ec444989c701a3 0x5c3d1875902b6 0x32438482d10bb6))) (q (q (w 0x1e9436e87410e4e 0x11dc26f8ae68557 0x146c2fa85f108ea 0x150c3d687ab0f1e) (w 0x1dc43d385370a7a 0x3443d482ab0c1e 0x1c9c02186dd0f4a 0xb442ed80c90e12)) (q (w 0xb043d18623002e 0x1d040ad82c70d76 0x34644987b10eb2 0x252c155c15d1041) (w 0x1ec406885d7055a 0x56c06487090e4e 0x185a068c7590e82 0x15fc53043d788e6)))) (q (q (q (w 0x6431480a70ada 0x5040ea81d9033a 0x20bc131827705e6 0x5741eb87af0462) (w 0x1b743d2876f0a82 0xb1416085db0086 0x10bc16386bb0586 0x29842c387ae814f)) (q (w 0xb1c06880a70bae 0x1d043ac815b0582 0x176c06487090e4e 0x4a434040a785a2) (w 0x1dbc00c800103e2 0x1242a086dd0f4a 0x34607a82608093 0xaec0ea81db0092))) (q (q (w 0x1260ae85410086 0x7b426884d3045d 0x6400e81d9096e 0x7b458c40198a82) (w 0x134c00d87ad03b2 0x125425a84b909a2 0x641308b890caa 0x1240ce81990002)) (q (w 0x1b743d2876f0f56 0x60ae85410086 0x34403680fb15a5 0x10c0cf84fb03b6) (w 0x9d400c84048037 0x974131819d0332 0x1e943b782b702b2 0x660ae80430dba))))) (q (q (q (q (w 0x1eac00c82310001 0x15040ae87030036 0x6616a817c8003 0x17d42f883fd0b29) (w 0x1e3c28d8a650032 0x150c2d187ad0f56 0x1dc43d385370a7a 0x29c16880c90e12)) (q (w 0x43d4860f0037 0x1c2439387410086 0x29c00b82d10192 0x63d187b10c36) (w 0x156c32d89e1016d 0x7c43d686810a36 0x7b43b887a703e6 0x1eb410e8b18803b))) (q (q (w 0x136a024c4d109a6 0x1eb400c88a30a36 0x160a00cc4d30092 0x125421686430cc6) (w 0x186c25a85bb0b7e 0x1eb410c8b188093 0x6626884d30032 0x5743d885db0091)) (q (w 0x1ebc00c833d0456 0x180c2ec85d70f56 0x1c2416887a3014e 0x1c9c3d887410192) (w 0x1c9c0ae888a8093 0x1243a080c90e12 0x2e2454d40498002 0x1e940ea801d016f)))) (q (q (q (w 0x1ebc3d580430dba 0x66405b401d82ba 0x57400c8049003a 0x1c2439386dd0f4a) (w 0x1ec405382d10192 0x1ebc2ec87ab0c06 0x252c3a080010bae 0x600087410bae)) (q (w 0x14dc00b8abd0e81 0x1eb430f80c90e12 0x29c168800100c6 0x1d0400084330f46) (w 0x10c0dc8b868003 0x13cc00c8a98803b 0x26443d840198ac2 0x187c30740498086))) (q (q (w 0x150402480630f5a 0x32438487410086 0x29c3d1801705a2 0x1ea400d8048816f) (w 0x1d0400b87a3016e 0x6c05b842e8037 0x2e2432a80188037 0x1e940ae801d04ba)) (q (w 0x1eac39380430dba 0x324384894b0f5e 0xab430180a705a2 0x6c2eb85d90002) (w 0x166c3d840018e82 0x6c2eb87af0002 0x146c2ad40018e82 0x6e1fc862e8033))))))) (q (q (q (q (q (q (w 0x208200ec2c10cd9 0x174c5994049855a 0x10c49087b0814f 0x2de3a087b30592) (w 0x2a5a053c043014d 0x326286899500b2 0x2068c6231579 0xb2445040f58b4e)) (q (w 0x5663d887410283 0x290c05f8a551339 0xf4c22d88530642 0x1eac1b68ae30a1a) (w 0x237429985390f5a 0x16ac3b887a91286 0x56422f84690d76 0x56600087a30f5e))) (q (q (w 0x3744ce802101f1 0x2fc084885b0686 0xf4c22d8a531486 0x117c23486bb06da) (w 0x1eac3d4878f1142 0x1c2429e85410a86 0x5c00080a702b2 0x1ec43a082c90f46)) (q (w 0xa1c35080f50f5e 0x1ecc3d880b704de 0x142a053c0010b42 0x21ba05bc1bd038e) (w 0x2fe2ad855d0a52 0x2fc06ec3c3167d 0x29e0538758817f 0x295a07ac0431429)))) (q (q (q (w 0x14e43d581598a36 0x16ac33587a911ba 0x9342f8415b8002 0x6661088bac82fb) (w 0x254a0bec25102f9 0x1d04021815b142a 0x1e8c311801704b6 0x29c3ac87ad0002)) (q (w 0x56e32b8a18814f 0x16ac4a98b3d0f51 0x5c12d87410086 0x67600087a30c46) (w 0x1d620ecc5d91579 0x2c7a053c0a7033a 0x117c1c6419d8b22 0x7ce021881e83e3))) (q (q (w 0x21ca115c2c91261 0x1604365422f92e2 0x23a43ed42778d8e 0x9ec17b42ad9076) (w 0x1f9c29d879c856f 0x1e7c1d688be8577 0x265a162c487084e 0x29443f442d183f2)) (q (w 0xf5e04781e8867b 0x1f9a1f7c08f164d 0x2cc2202c5d10b9e 0x7aa217c1c90386) (w 0x109c3464433811e 0x1e6a162c2c5090e 0x210223ac53b0a62 0x2102249c6c916f6))))) (q (q (q (q (w 0x124c23487f716f2 0xeac34442c5858a 0x1e5a249c6bf0cfe 0x12e62a184b78a82) (w 0x121c1db84270fdd 0x11a430644fb8912 0x15b62e887ba8a53 0x12da2c1c6130f79)) (q (w 0x157225bc60f12b6 0x87e1e084e7043e 0x1a5a2cac8b70ead 0x1a6a306c9830ce6) (w 0x2aba226c983089a 0x17d230bc155001a 0x14942fa462f9356 0x2502319c4770656))) (q (q (w 0x9ec41946438a82 0x19ce3e889a08cc7 0x28a2340c4930915 0x142a344c05d0a02) (w 0x1c433d46a186e6 0xcf43f046bf8eae 0xb9c385433d8fe6 0xb9c43446cb8eb6)) (q (w 0x26e435a46dd91b6 0x1c2632d837a8e07 0x1d32388c2c10399 0x1e72393c7f10ba6) (w 0x25343f447718bae 0x198e30e86628f1f 0x188c13d84270b7d 0x1c3413d828a8f4b)))) (q (q (q (w 0xb7416d8aea9067 0x1c008864e9083 0x72457b4849801a 0x123c43e48538aae) (w 0x222e56f860e90df 0x185a449c5d70e71 0x176452f48bf837a 0x17643f348db95d6)) (q (w 0xb8a46ec13d0e9e 0x17543f548e985ae 0x250649b83049263 0x1fac3f280630fd1) (w 0x1cfc2ec8798929b 0xb5c16a83ca92b7 0x1d442ec87e892e3 0xb5c16a828a9323))) (q (q (w 0x271e2e9874a9343 0x122c5bc89b916f5 0x17642e88752942b 0x187c30a87f09453) (w 0x1c742ec872e949f 0x1d340cf87e494af 0x52c0a7822494c3 0x175c2e987f4844b)) (q (w 0x1d4c2e7874e94f7 0x8641824a7b94f6 0x2abe28d8a649533 0x1f72424c7cd1091) (w 0x10d43cf4ab18662 0x10d43a84ab78d3e 0x1a3421a866e9593 0x121c2448ab7075a)))))) (q (q (q (q (q (w 0x2b265648698966f 0x1e8259ec4690d91 0x1eca59fc6b908d2 0x1fda5c3c6af0852) (w 0x253c3cb4b3d967a 0x2e2634f879f0f36 0x1d324e3ca29138d 0x23a25d0c7e50bb2)) (q (w 0x146c04b48e9829e 0x16ac4748943012f 0x26564ca89a6974b 0x101620289310fe9) (w 0x24c651489c70fd5 0x271e3a485d90fb5 0x28a63ce83ad0d15 0x2eae3a9819f0fd5))) (q (q (w 0x2eb62d685a10f61 0xe9e42483a715b9 0x19f254cc2d71531 0x19f60068155000e) (w 0x183a442c2d51109 0x4d458f4bb19686 0x292e16b8a4a826b 0x2c563a88b150e91)) (q (w 0x8e258fc9ab0be5 0x165c5254bb9910a 0x1b0a525c2d70a46 0x29ec3074bbd9372) (w 0x2f0e1b68a46977f 0xdb42d689a7148d 0x25843a04bcb8b56 0x2f3e2488390979b)))) (q (q (q (w 0x22a25e8c13b0a19 0x260422e45cf8b9e 0x11c41e9498188b6 0x5ca5e9c32506d6) (w 0x26943a841738292 0x10c34c87530d6a 0x12dc4218bc2934b 0x26944a18a7b039e)) (q (w 0x16ac2d685a10246 0x11a45bd44b78b4e 0x2d0c5df4b7996f2 0x12dc2d08123134a) (w 0x1eb225bc5a70b56 0x1b124d2c6a90852 0x124a338c671076e 0x1eaa5bdc3a50742))) (q (q (w 0x10a43a04b5596aa 0x26e43384bd58d32 0x20dc3f846718916 0x1aea338c6710d1e) (w 0x12da348c6910852 0x2c5434c44b7824e 0x1d3c1a58750906f 0xd2e02186990ea6)) (q (w 0xe62034c1cb00d1 0x36c51e41cb839e 0x28f606c8a408733 0x2dfa15fc043057d) (w 0x18c474447f88fe 0x292e0a78a4a9483 0x2c6a377c31b0ddd 0x18544084b158a86))))) (w 0x202617388089023 0x473c98d11cd 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14362787926),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,95),(12,1139543212648169648),(13,72846193342493847952310448),(14,851243555451494426),(15,95663820357678),(33,516155),(34,1116977929001156728),(35,14352192925980401221638),(36,37178933357983199677308966),(37,149741855744630792542147543385095925186626),(39,614091105974070521880817033383),(48,1115146161251131626764374315927113725758210054),(49,139104932995265),(52,130302598029450),(55,2951834862553510510599),(59,114363102011531),(60,113809252540462),(61,792729752825897095),(73,4501487472134567903279),(75,9335137998015013699756),(83,14362869846),(84,626472622208523650349258932401),(85,4243237584543737667631),(91,129206173704365),(93,5111781311226231937892171847663784),(94,139104597016733),(95,616566985757421325704538464401),(100,71032804635584404366311563),(104,4501501003276764061755),(106,68916704763853643288092819),(110,8892357580805304238225),(111,76473745654662473696542925),(119,129206710821018),(121,12416393279),(122,576523981604765755),(123,9335151504963860447420),(154,9335151511563211866289),(156,4243215040154167599151),(157,873792345753075846),(158,15704481907),(159,124804368777350),(160,4612231017210392879163),(161,873791246241448070),(162,873793445264703622),(163,873797843311214726),(170,107214464712872),(172,1139543212648317135),(173,5132066196709925290091024949510338),(184,819750800968704134),(185,76171218835661061243609244),(186,1116999922856960055),(187,1035927981128999046),(188,544988887534764112),(190,139104060121269),(192,1427417853996346823380293926303540348698820674),(193,100067437764751),(201,8117261013852812632162),(204,1139543209292456105),(206,76473745650166568704188588),(209,737849139562564882072722587692),(214,95669055742090),(215,128654538801323),(216,128654404575370),(217,128654538793098),(219,4722915978655341985839),(221,129207381475467),(229,1080969473349263407),(233,34760712756848120325087279),(236,576521232624369723),(240,72846488553454369823391887),(248,121503618965583),(249,4722915984153504366651),(251,2398355982998258786326),(254,132505044328583),(256,123616834470152191827386402),(258,569508035411287266775788601478),(271,1121528812259319953),(274,1080963428250927248),(277,562985691508981786),(278,463919145969926223),(279,38219706691601532352730714061180592226),(281,1062978719844114587),(282,100067639189650),(283,133053122248883),(284,133052988022930),(285,133053122240658),(287,38690238463189493702164509),(306,7158160953349493571718),(307,3210012722792375926809),(308,72846267097939447437975686),(315,9298248970029465772060),(325,1116991675178483832),(329,8855085727059146170426),(330,9150287705671201398812),(338,85221413273658),(340,1116994424628682904),(341,4464575972337149952047),(342,131957100691567),(347,4722911454162846187575),(348,134703060787329),(349,1089999766509469807),(350,1085473625686335657),(351,549471593488007194),(354,5111781300645142238344178763022423),(359,123617277192009961460531234),(360,38690090632502035633004561),(369,76473708765689468830515373),(372,9150675058121249792105),(373,4624869764775942602002249773301894),(382,6789226077373867409555),(395,14499591248083033849922),(407,76473450479740094625972418),(409,9298244509318241714379),(410,7121276478999942758446),(411,1085485721589465289),(413,1085481323139809415),(414,614091408131747426202198720574),(415,64987400589598832329089163),(418,69521130771167260737863874),(421,76171477310736877161537592),(430,1085497268072218825),(434,1135039060446134318),(442,1053955576194228362),(444,1139547610761887961),(445,941365585442832528),(448,111611974123661),(452,76171477310752275358351477),(454,62128917282895),(456,76472675351635299419381858),(460,118207634554904),(467,4868288390580594797715380348108888),(468,4464621029226963197977),(471,927820695659610193),(477,8412670175645416308881),(479,37783396492990287110963229),(485,124806650757288),(486,959381633421082768),(489,1089992070465749194),(491,932341891634348167),(499,1089988771796639890),(503,1040445325188653191),(513,1139544311153000629),(514,138554707361915),(515,8486322025257252348046),(516,73148646153821141134328012),(517,113813011087495),(523,9298244509316563935374),(535,1121528813870096557),(537,932341341542989959),(539,9187505488733838868674),(540,130307833077937),(542,96216797241383),(547,98967590600800),(548,486447588594638895),(549,1085486820698218641),(550,1116998270905163831),(566,8412625134700467560602),(568,9298240006267967611082),(570,131955220668523),(571,9335079443521531822237),(574,1067411942136045615),(575,463918595744325646),(582,4612194978517769453648),(585,1080977169931051089),(586,194621209395299),(588,5030641767175432444328564204421298),(589,1859799),(590,16242262243),(593,2454431560583041301546289728946210),(594,2535581007851665260734022372622370),(603,76169447903163196956721199),(604,126457662529583),(610,1049448126799470726),(613,133056142303399),(618,544988887534731344),(620,1022384193340588082),(621,1139544312226742453),(630,1080992019110232232),(631,1117020816129196200),(632,1117024664621220008),(634,316950433490448340107867422763),(637,614090799757528877817169371153),(649,7158129430351393734795),(650,4464548950739855573017),(651,7453178230496528416856),(652,1022384193407967282),(654,132506923409578),(660,4612194978515822813201),(661,1080994218401956012),(662,1135037413930541228),(663,2150183021712667094620374800023562),(674,118478862892864009660907566),(676,2535603294400293739227754827317336),(689,71032878368517499649089670),(694,128651250065504),(700,113810661916807),(705,131950053400672),(706,13724936103172250435636),(714,7600923311625707651136),(715,9150688575525389566132),(716,1117027414004367540),(731,62871780211578860045393958),(732,828762948696924295),(737,579424855274820789330480005314),(743,9297969755651815989363),(751,864787346192793743),(767,116012101058702),(770,553996086655246361),(772,72846488431799445993537592),(774,1116992773347090489),(779,1026919682631098536),(786,8486466158039661658246),(787,8486466158035635101830),(788,14942159955973048975366),(789,14315123789751604543522),(790,15089887040847405711394),(791,76473265800575191408689240),(792,1139544862318362829),(793,626470506071704371203474423965),(794,1062978718233125003),(795,14765154446),(796,100063947743286),(798,1035908187906162790),(799,7084252354570109820987),(800,132506990485703),(801,3800308532600855977998),(802,14942313105852063088706),(803,15052993570294320398402),(804,1089951383434608754),(805,544999334170386488),(806,70730536080009972552138919),(807,1080944184179867760),(808,1116972981198831736),(809,1053922586415644778),(811,132506923581645),(813,132506990485680),(814,15705358563),(815,73146801312761889181319314),(817,4464621008333893460015),(818,1094503915960090771),(820,2040035),(821,1859767),(822,517946946456313882),(824,623994321105041276018616942680),(825,1089970077414260850),(826,69521130766643865874161798),(830,1026919682631073959),(832,72543149884024840413495384),(836,130305953980587),(840,7895909108658951888924),(841,684627416971264024),(842,4464621025928226742289),(848,129758144053387),(856,7158160955548516860042),(863,7600923328665922953231),(869,105564793995327),(870,4722875425365827223599),(871,114363102478511),(873,1597594),(874,968379483135492160),(875,1026919683100868776),(877,10067533966),(878,7084333430913241235519),(879,8855301946026721869968),(881,316950433490470860304020889629),(883,9335020889029928870030),(884,563003284097818672),(886,436896998114123801),(887,1035945575999725773),(889,626472622171585122908373622984),(891,563003286044147741),(893,14351864145614343323654),(894,932356185352691847),(897,47152829894456693502967866),(900,72846488436349784127045776),(902,819754099772031030),(903,936862533691826311),(904,8707655931444491026493),(905,113811198754963),(906,7637866374558635049102),(909,129206710820957),(915,138554572234864),(952,1089984367776350267),(967,1117021362126258219),(978,4464580493531110973495),(1004,1121502422705234089),(1020,74962293209726508034818248),(1021,132502896590993),(1022,4169387543009098809414),(1023,1085496717980852429),(1024,126457662546031),(1025,1026942225639678146),(1026,113813011112078),(1027,131956831797359),(1028,576496490189807633),(1029,4058747620858488348719),(1030,1117019159009239136),(1031,1117019161626460249),(1032,4612235521360850067485),(1033,864795044385005724),(1034,4243030392569445408790),(1035,128655277023401),(1036,8486150854381987938392),(1037,105565331505215),(1038,129206509445262),(1039,4722915984153504366654),(1040,544971292731129894),(1041,129207381934287),(1042,15839617219),(1043,9150017440212717027350),(1044,68916778559838786648817806),(1045,6715258910908740976686),(1046,33249260347934903160397866),(1047,517946396499173414),(1048,9039999100585275785418),(1049,74960116241692341310070841),(1050,8855139778499468304443),(1051,74962256289173873105518648),(1052,12886392895),(1053,131956831281259),(1054,481917598943272974),(1055,11677474879),(1056,1139514620849135674),(1057,117661636952203),(1058,8855486620551492485288),(1059,9298244509318241714380),(1060,1080962878159519856),(1061,4722911480553876947000),(1062,10402971744),(1063,1062978716488294539),(1064,139104596893867),(1065,9298244509318241558704),(1066,1139543212648366288),(1067,1139543212648317130),(1068,851266649557827642),(1069,963850593868234838),(1070,819733752497750062),(1071,576496490458341424),(1072,8892357580805304344770),(1073,12885958714),(1074,16913006721),(1075,1134987379708313724),(1076,864771402066083904),(1077,80273610948704),(1078,80273610948666),(1079,8375371312398068047927),(1080,1053957775351300234),(1081,8486479672687237652682),(1082,139102114128026),(1083,657604169670852686),(1084,1049399193229639718),(1085,129204361674891),(1086,4501528034770401321015),(1087,78621524475950),(1088,129206576603334),(1089,113813011087535),(1090,1139531664957284531),(1091,114363102478471),(1092,1802435),(1093,7084333421016562647134),(1094,16980418780),(1095,1040445326933483655),(1096,819735405792378934),(1097,105561371598912),(1098,1139536064882999490),(1099,1117010367546597430),(1100,1116998272918749241),(1101,113811198787734),(1102,129207784136843),(1103,113811266068650),(1104,563016481593065532),(1105,963869287847886934),(1106,927841586246377526),(1107,16980418748),(1108,1135006073687965820),(1109,13282155690358707970088),(1110,72544220087958529236926606),(1111,626472924550663518751311913154),(1112,139104060383445),(1113,76473745663681218561597640),(1114,96217603424395),(1115,62128917250127),(1116,864791193610469439),(1117,1085473625686343855),(1118,1116976276444995642),(1119,1026919682966642856),(1120,16913465473),(1121,16644964481),(1122,16644571265),(1123,136351656714294),(1124,563012082338488349),(1125,131956831969391),(1126,8633868956249298886791),(1127,1040432130981970062),(1128,1134992872366907451),(1129,123315045737123898500644930),(1130,1035913683047817277),(1131,1089956879381569597),(1132,927847083804196911),(1133,1053941280395296891),(1134,16242262139),(1135,927821796849270862),(1136,1053905541636317280),(1137,136354877939814),(1138,1035923583082487942),(1139,9150670557827942449320),(1140,9335169527061702779053),(1141,869295345141883022),(1142,549472143847866410),(1143,8855414550312466382990),(1144,131957100232815),(1145,1049465718582927530),(1146,128650310320175),(1147,128654538301536),(1148,139103993176218),(1149,8744783628215627874498),(1150,1135039063399211180),(1151,131955691233424),(1152,4722929499351238246456),(1153,4501523521823851372599),(1154,128654740119690),(1155,3210026236889792823321),(1156,576496490391142429),(1157,127007553347719),(1158,851250702679785528),(1159,4501523521824791085111),(1160,579425458335593382413841268903),(1161,67624327675960),(1162,9335079435821728776331),(1163,381322408580641962601415589930),(1164,1053963273178300620),(1165,4722911482202070384665),(1166,1062977067220336736),(1167,76171219020309195453202601),(1168,544971293200973880),(1169,9298217484420801749146),(1170,9335151511563212128460),(1171,4501523500931586908202),(1172,968387732895555719),(1173,72543187047769654318121104),(1174,8053850166),(1175,2064579),(1176,16913350779),(1177,9298244486775031799964),(1178,4501514521222471753790),(1179,6530642832140206948366),(1180,1103514963975757970),(1181,1035926881885814886),(1182,1085497268139204777),(1183,33249407921889691792883726),(1184,477901681466575922854413811726),(1185,16242229475),(1186,4612231017210392829981),(1187,1121528813870252208),(1188,14429339750),(1189,7651246166),(1190,8633945489401927565418),(1191,4464621029226963206169),(1192,6789226075724801294471),(1193,7651115062),(1194,819708464468508697),(1195,96218677321870),(1196,114363102093451),(1197,128656685883470),(1198,1139539913509281994),(1199,136345884762167),(1200,1089988765822926907),(1201,8053899350),(1202,1139539913509298381),(1203,114363102445713),(1204,9150639008432972570679),(1205,9150670557827942441133),(1206,8053997654),(1207,117660630130774),(1208,1139535513248047272),(1209,1053938531213361290),(1210,129207784259723),(1211,4464503913093844484121),(1212,38690238463192243689455676),(1213,1139543212648317098),(1214,33249260347934903093248014),(1215,936862532081139847),(1216,1135019269840666778),(1217,1116976274834137143),(1218,436896997308817433),(1219,8154037410059590205548),(1220,752135226389880854),(1221,797207507151339576),(1222,16175112368),(1223,36876480744837932821069866),(1224,136355146326136),(1225,9335079437474352136386),(1226,8671005666816961405067),(1227,4722911454162846146608),(1228,3800308533151081578543),(1229,33249039131134402605752334),(1230,129206509420686),(1231,1139544862318485724),(1232,9335169500120178032760),(1233,8892393606303452627088),(1234,8855401009271242760281),(1235,8671005660219421343883),(1236,1103448986633388082),(1237,995365892903387224),(1238,1053938531213467790),(1239,1035925232752582790),(1240,139104060407989),(1241,130303873360014),(1242,8855432564711244300430),(1243,1139531663749259406),(1244,4722929486155689426973),(1245,265742617940377622),(1246,9187505488733100589209),(1247,563012083211026491),(1248,41873846240073453147504390578498920477),(1249,7157994304219489812526),(1250,113809789468811),(1251,128658296496230),(1252,133605428011155),(1253,7748326135675881242712),(1254,9150620988537844391975),(1255,562985691509047338),(1256,139104597278893),(1257,1085463728873414798),(1258,136123914015001898205888760669593382567946),(1259,72544035462848368970809406),(1260,921064870430277027198275059762),(1261,544999334170386520),(1262,4169428084752130891850),(1263,4058752127208774099023),(1264,139104530301141),(1265,995365892903387216),(1266,1121528814205984976),(1267,576496490122706969),(1268,508960090515767313),(1269,436897548205604886),(1270,436900847076180033),(1271,576514084523606095),(1272,4169401061505434845264),(1273,508963939410526278),(1274,4501528034771005661266),(1275,549472143847866394),(1276,69521130771167260804972683),(1277,10335526995),(1278,139102516641946),(1279,9298240006267967496396),(1280,139103993348301),(1281,106115489988665),(1282,7158129430352400441490),(1283,4612231017211802476632),(1284,4464634545523806363673),(1285,36876480744838482845556810),(1286,4722884457307113766974),(1287,113813011087375),(1288,129206508961863),(1289,8671005660219488985288),(1290,623984045235574551670631940184),(1291,8892398111550401233038),(1292,76473745632148872733720770),(1293,8892380109248801398926),(1294,3578961118364252373021),(1295,1139543212648267957),(1296,9335169527061367455956),(1297,10268860558),(1298,1121529362887901386),(1299,8486322025257252274310),(1300,8929151952371149709393),(1301,9335169527061367455955),(1302,1103448986633257010),(1303,1139544860908757171),(1304,1139539913106366621),(1305,896312544523829383),(1306,9298194954321929101383),(1307,1085495067303846033),(1308,788225053686874250),(1309,1026935627563204762),(1310,100615448510488),(1311,76171255940846431783010511),(1312,1139543762806513837),(1313,129207180632271),(1314,1089992070465708237),(1315,1058470170803421322),(1316,14765670547),(1317,9335169527061300125869),(1318,134705946730703),(1319,138554572284001),(1320,4722884455657577889854),(1321,14765605011),(1322,569517707961641409315949715604),(1323,128655075270710),(1324,8633868956249298878602),(1325,936862535503929483),(1326,1139516820879220912),(1327,1053941280395296874),(1328,1080992560945946667),(1329,103916064104594),(1330,1085497268072095913),(1331,8412647649397385052299),(1332,120960574505107),(1333,1085463728604979342),(1334,9335169527061703000269),(1335,114363102445743),(1336,576514084523597841),(1337,15502876726),(1338,932341891634348177),(1339,109413622153383),(1340,1049465169229701254),(1341,16913416315),(1342,626466575771387920914379538600),(1343,1085497266528559277),(1344,136355885244596),(1345,508942495712141337),(1346,9335079437474217869466),(1347,1085481323207401670),(1348,1049399193229869094),(1349,36876296263881447094837295),(1350,4612231017211601076286),(1351,14429610126),(1352,1085473625216540847),(1353,968356942811578464),(1354,100067235856447),(1355,8412647653798116016270),(1356,1139543209829400749),(1357,123314639953795221704990758),(1358,752135226322731030),(1359,7158124910807975280774),(1360,13893132463),(1361,8892127876879786115216),(1362,1044949474571321440),(1363,128649303285803),(1364,896269658066968598),(1365,4722659249284171669521),(1366,7489927593560938135594),(1367,9335137998015349399721),(1368,8855473044873370263623),(1369,129207784562858),(1370,62126769504303),(1371,9150512885652569923662),(1372,4243246591743059877926),(1373,4243233079294842822703),(1374,576527829895462971),(1375,65288783458239153595138196),(1376,14161174670),(1377,16980197533),(1378,100615448510550),(1379,963870386017198219),(1380,1116976276981882938),(1381,9298249001915302977622),(1382,1089992620221554834),(1383,1035927976296177703),(1384,10335993871),(1385,10335928343),(1386,1049465171377447046),(1387,1035947225669755014),(1388,1121528814205796553),(1389,129207784546474),(1390,927840490828922958),(1391,12886327359),(1392,3210012722242284470297),(1393,1085496717980590253),(1394,8929021365024385925136),(1395,41211037658921112185042395519801483458),(1396,8412584591307564245127),(1397,98967590600762),(1398,8412526042313250930856),(1399,792729753094529159),(1400,544999333566079032),(1401,864790096045736000),(1402,70376932360254),(1403,9298244509318241452204),(1404,1080943081715073082),(1405,549472143847800858),(1406,873797845257437327),(1407,9335169526511208620205),(1408,8892204438074592379026),(1409,1139539913509036205),(1410,1035941725024346255),(1411,864791740279365696),(1412,436897547668676625),(1413,4722803383716721319953),(1414,8486466149785069477952),(1415,96217603424391),(1416,544999332492337208),(1417,10402971706),(1418,3800466176182080364561),(1419,563016478237351991),(1420,1139543212648366256),(1422,8486335539904828006570),(1423,76473560948480370761515096),(1424,833262699832221838),(1425,5030641769895663112414069523923122),(1426,3579064714900315496473),(1427,1040428282691043463),(1428,96768768532615),(1429,9335115476166841483452),(1430,129207381500043),(1431,1085497268139139241),(1432,1121528814205984944),(1433,4501501003276764061758),(1434,53332488683585),(1435,614080524773717556881762533468),(1436,1139544862318485692),(1437,9335151512112900833489),(1438,9298275991627162722397),(1439,9298086840441269624910),(1440,129206576603278),(1441,128658296397871),(1442,1117024664621293736),(1443,136349643120727),(1444,136353804386393),(1445,11677458478),(1446,11677712430),(1447,106663836344454),(1448,7896134288640320413774),(1449,111612175630475),(1450,1053959970750283865),(1451,1089954680358510679),(1452,1139516820946280621),(1453,96768768655499),(1454,128104850071694),(1455,9298280541963685331113),(1456,14094123101),(1457,8855364996965891448886),(1458,76473598022154291630325941),(1459,84122774093878),(1460,68723839295536),(1461,1121528814205788361),(1462,7637866373458519244938),(1463,4612235521359776063548),(1464,7637843855460382392458),(1465,8670996649171003588750),(1466,74960522106096258035064984),(1467,563003285641355293),(1468,76169927396920719559073873),(1469,8855328947281171587153),(1470,128106460790951),(1472,1067481766359851174),(1473,15906463915),(1474,9335137998015349260457),(1475,9298122867041077305433),(1476,614090803521155593099473961016),(1477,7490148276539950456930),(1478,1058442681200525451),(1479,563012083009699899),(1480,129207381909651),(1481,8634008567837344481415),(1482,932345739992227975),(1483,129206576603271),(1484,114363101986955),(1485,576496490391207965),(1486,68723839295544),(1487,623997044324487282614945054891),(1488,131957099815024),(1489,70376932360251),(1490,626472622208528154498977685678),(1491,932356184748441735),(1492,96768768688167),(1493,1135035757279698987),(1494,12281905238),(1495,72846340947968886174138544),(1496,70730646526257541935513647),(1497,76473450484243694521696432),(1498,1049465169229701263),(1499,96768767647783),(1500,9335142493366089310354),(1501,508942496181977136),(1502,579403091215452430294296805464),(1503,9298248954635564597310),(1504,797190464721084445),(1505,1058470171138965642),(1506,70376462598203),(1507,752164363649351735),(1508,4722875425365692997649),(1509,8670987641971010814094),(1510,133055269265494),(1511,76472675351635299419381863),(1512,71032730740514567887077510),(1513,76171255940846431783010509),(1514,963853889651286074)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2452171c14f05c5 0x17640494915810e 0xb4617382d08127 0x198a321c2ed0c85) (w 0x1b4c236466385da 0x2c6e30d85bc88db 0x2b9a5bfc54303ad 0x18442dd4ae7895e)) (q (w 0x265e172899697af 0x13ea05fc151017d 0x14f449f44fb88f6 0xb1623d82c4927f) (w 0xb4223dc0431029 0x180c2a442d18c3a 0x20560218a1c8a93 0x6a4cbc61d132d))) (q (q (w 0x86c05f401b931a 0x287632b8bd2817f 0x157a1e6c3210799 0x20421c1c3870706) (w 0x39413243878a22 0x185e0e0861684cb 0x2c7a054c2250151 0x38417e48118b32)) (q (w 0x7f40708204963f 0x1164442840907ce 0x1494195848708be 0x1b4c40881530c5e) (w 0x2a42d5821d13fa 0x49c5a48129039e 0x17ca054c4b7060a 0x121c4fe845f0b32)))) (q (q (q (w 0x2a45d28225040b 0x4a425b81cf060a 0x28aa054c1271692 0x122c24988750a56) (w 0x896243845f08b2 0x1ebc3d58bcf0f51 0x8e413680c70822 0x624274832b07ba)) (q (w 0x29b422c83d10aba 0x121c245845f074a 0x5342d58b430da6 0xb5416b82250602) (w 0x4a40938b490152 0x124431e4225896e 0xe44008800d000e 0x16ac243845f111a))) (q (q (w 0x8943398a5f0a7a 0xb5c16a81271692 0x1a02054c4b70152 0x121c22f845b06da) (w 0x89625b81cf174a 0x2baa149c0430525 0x16ac5a1439185c6 0xa2417f82048c5f)) (q (w 0x4a425b82250152 0x50a054c1271692 0x117c444823912a2 0x52c243810d0216) (w 0x23940198b7a840b 0x117c5dc85ab04da 0x814243848b0216 0x2d2409484b7039e))))) (q (q (q (q (w 0x2a408b8115024e 0x8965e583a6840b 0x23c4149c2930c1d 0x2d2409481cf11ba) (w 0xf2c11243a7824e 0xa3414483a71496 0x2d2425b81cf040a 0x8160548117024e)) (q (w 0x24f45a785ed1111 0x8e4136818902ce 0x52c10e83050216 0x12dc10280a9022a) (w 0x117c4468006844b 0x8e4136848711ca 0x17cc5368b64874f 0x1022408c153112a))) (q (q (w 0x51c408859303fa 0x117c44485f314da 0x16ac1d382d5090e 0x49c5a4810d0216) (w 0x73c5d280a9022a 0x89425b82051532 0xbfc55e83908153 0x18bc054828d0512)) (q (w 0x73c1028ba511ba 0x3ec57d40a9896e 0x8960408bca840b 0x16b42d385a10151) (w 0xe4628887ba8153 0x15041d3c0f50e85 0x2a43df85ab0f72 0xe9c3df44b78b4e)))) (q (q (q (w 0x14462eb8678874f 0x175c34c462f8d16 0x1a62472c6ab110b 0x1d024a8c6a70bb2) (w 0x10ac35348bd917a 0x4641364a2b8f56 0x29665ad8a589533 0x13ec3464b6582c2)) (q (w 0x1ee227dc7c10f62 0x1f0c3df87bd140e 0xab4202829296f7 0xa4e1098b4916f6) (w 0x4b418282130ce1 0x1eac1c386ba8ce3 0x109c56587b30f5a 0x1d0c09684050ce2))) (q (q (w 0x10141498abd06ca 0x12dc1b28305055a 0x27a40968b468527 0x1fbc34684fb167a) (w 0xa4c1c3c7c10f62 0x12dc1b283050426 0x10141a5860e8527 0x13ee147826f055a)) (q (w 0x1604546880d15e1 0x13ec3e187bf0f7a 0x1d4227dc26f055a 0xa4c27d87f301ea) (w 0x2be2149c5ab055a 0x109c3a144fb8086 0x10c27d86718e82 0x1f7429f879a8d77)))))) (q (q (q (q (q (w 0x28fc30787b19002 0x29ec4a186bb1003 0xe1e1828213070e 0xd2e021834b0e85) (w 0x2002147c28f04de 0xa3c565ca7b1286 0x12dc1b28293070e 0x1604504428f8b56)) (q (w 0x1d4c3a7874d0e92 0xa4e3a886990e82 0x1d0c33c85290d69 0x183c02187530e9a) (w 0x48c09482ad080a 0x1d0c1df86b486cb 0xb0402187530e9e 0xe1e53d89431002))) (q (q (w 0x4b414980431595 0x2af43a84293870e 0x1fbc3f0853314f6 0xa3c2d583650526) (w 0xa4e51f87b0851f 0x24043f58a510fc5 0xcf453d860f0576 0xcf65a48b050696)) (q (w 0xd2e3f385390fbd 0xd963f585390fc5 0x147c0f2833d03cd 0x239c4c68aed0382) (w 0x22ec10a826f0512 0xa3c09382bd169a 0x239a19ec5ab096e 0x2ddc35a40bb8176)))) (q (q (q (w 0xe1e02187530e86 0x21321dfca9903d1 0x14fc3c8451f942a 0x14fc3d045298f72) (w 0x200650a85288e83 0x9a4135851f0239 0x12dc5a681e30a02 0x244400860e8a3f)) (q (w 0x2d3453d851f03ce 0x4a42dc83bf096e 0x2ec1c384b7169a 0x239c0e482e11522) (w 0x2d2425b8b4d0602 0xa3c19e82ff1266 0x2ee09385ab0246 0x1604147ca530c91))) (q (q (w 0xb862f385e308be 0xa4e30782930559 0x1fbc3f081f30ea1 0x1d4c381874283e7) (w 0x1f0c21387b285ff 0x2ee2d380ba867b 0xe1e3a585390e91 0xefe36085390d85)) (q (w 0x19e205dc5ad0175 0x147e34c87430d2a 0x5ca2f1cbb11699 0x1e5a0b9c14b051a) (w 0x1d043f147038a76 0x12de25b8b4c8e83 0x1d42400c2290125 0x4a430780430d76))))) (q (q (q (q (w 0x2d3a426c8dd055a 0x23fc1e9490182d6 0x2441b68b41136a 0x2d2442686811413) (w 0xe9c25b8129024e 0x1d342998748874f 0xe9c50487b08d03 0xe9e42684b70252)) (q (w 0xe9a426c19711d9 0x83c5b243a78b4e 0xa2c21384469413 0x175c3394a999146) (w 0x175c3a44acb95d6 0x175c3df4af18fbe 0x175c3a64af98e86 0x20625bbc7ed160b))) (q (q (w 0x109c3de48198a66 0x1d425bdc7ef0f5a 0x2ec63f98ba58bae 0x2ec421389610ce1) (w 0x19c43a8496195f2 0x26442ec8a2a9773 0x17643dd48bd917a 0xe9a5e5c7431457)) (q (w 0x26c1bd43a78b5a 0x784282865b179f 0x23ac504851b0032 0x29742d38aed1286) (w 0x12dc10a8aff131a 0x2ee2d580bb074e 0xe9e3f785330fc1 0x12de3a8851f0e99)))) (q (q (q (w 0x2e3228fc16116b5 0x43422d4a0980ea 0x48435a4b8d86de 0x10c3a984b71372) (w 0x29ec4a182931692 0x23f2149c5ad0b4e 0x79c285839f038e 0x12de0d583710112)) (q (w 0x23f632785330c79 0x192431e8a0710cd 0x2dee2d68b7a940f 0x29ec05d88071115) (w 0x4942d686ba9117 0x152422f8b908d77 0x12dc3f187df140e 0x183c15687b10a66))) (q (q (w 0xa4c44586bb14f6 0xdb42388a528a93 0xab43d884b70c9e 0x29ec4a185490c1e) (w 0xa4e149888b0d76 0x11c621385ad014d 0x13ea149c0bb0526 0x117c4f644b7824a)) (q (w 0x169c14944fb9046 0x15265508a9e8527 0x10c34c8287106d 0x2ec0218739096e) (w 0x10c2d68bb8896f 0x2c344f544b7896e 0x17643b089a70eae 0x27a433d80730c1e))))))) (q (q (q (q (q (q (w 0x29c06388070e72 0x117c0dd46bb81d2 0xa1c30789ed12a2 0x3a45a486bb156a) (w 0x12dc00f88070176 0x278c22d41bb81b2 0x1cc04380570926 0x1dc439f4073823a)) (q (w 0x1ce0dd80728d77 0x175c3b086650ec9 0x2c1c2ca860f0bb2 0x12dc05d88690e72) (w 0x18ba0ddc073100e 0x49434f45958b4e 0x28f408e85950102 0x27a424582870756))) (q (q (w 0x19963078471156a 0x5140a385a71595 0x199400f47718286 0x6ec03988070176) (w 0x42c4344073896e 0x199608680728377 0x1e0241bc4b713ad 0x1dc446f81d9044a)) (q (w 0x42c2ca886d027e 0x11c44f4848b0756 0x1cc4038665106e 0x169c3f640738176) (w 0x1d3430782258bae 0x1ce03984b7100e 0x158e15685630f61 0x17c290809d079d)))) (q (q (q (w 0x2240f3839f100a 0x1ec40d583710a16 0xdbc4ad409d855a 0xeac22f845b06e6) (w 0x25d22cac48b090e 0x11c42ca46658356 0xa4c05d809d0c1e 0x2760868073096e)) (q (w 0x2062149c4b70c1d 0x232c1b68a970106 0xab429987c70f62 0x122c2a582fa8b2b) (w 0xa4c23885948a97 0x1922149c0730176 0x165643685d70b4e 0x27c23b8c5a711b9))) (q (q (w 0x117c041862f076e 0x18be1b68a530c4a 0x1aea40cc5d70e7d 0x1dc42d3862f116e) (w 0x16542d680a7084e 0x1cc05d82930b2b 0x23f43074293813a 0xab427d87b08c5f)) (q (w 0x18bc05a84711666 0x27440f875f0526 0x183a149c0bb096e 0x165414944fb8a96) (w 0x1ce03980bb013a 0x145a04ec47308b1 0x183c15687b106da 0xa4e0398b7b096e))))) (q (q (q (q (w 0xa4c112c2250e99 0x16b42b1429380e6 0xa4c25b80530c1e 0x158e4d588228a97) (w 0x2dec59982ad0f62 0x12dc2a5864f016a 0xa4c03980bb0ec6 0x44a039c073044a)) (q (w 0x1cc0f942258492 0x386070889a83e7 0x7ec3468a090e31 0x1b2440a81ed040e) (w 0xdcc3fb845b08e6 0x1d9c3a889910ba6 0xdb41c6879e8493 0xf9422c845d08be))) (q (q (w 0x92432889911762 0x7cc05d80730fde 0x1cc022810d03e7 0xee4035407383e6) (w 0x1d7c29c876083e7 0xa4e02e8a5a8493 0x194a03ac07513a5 0x142225bc63d0a72)) (q (w 0xdc4044839f142e 0x1bcc19545098356 0x16561b2860e8a97 0x178a28fc2110a3d) (w 0x6fc17145e395be 0x2c42317c09712f6 0xee42a542f185e2 0x5840f2454b864a)))) (q (q (q (w 0x6fc04b41618422 0x28d420646f392f6 0x222e0db863c906f 0x2eca0c9c45f0325) (w 0x3d439c48fd8bda 0x178e05d85e281eb 0x1e5c1b68995148d 0x250c30785410a86)) (q (w 0x222a4bacadf169a 0x116422d83e106e6 0x2d342f189751356 0x2ec23880bb15be) (w 0x116c28789868bc7 0x1d5c1b6888b8a0a 0x1d7c07a82490a7e 0x250c3b287690b02))) (q (q (w 0x1604178897881eb 0x1604248819305e3 0x1d243a787530e96 0xd6c07c41938086) (w 0xcac430884706be 0x211e05883dd015a 0x1e641b3836f0ca6 0x14e429f87cb0d4e)) (q (w 0xdbc42384b692eb 0x1a9429d879706ce 0x116c4ba87c70fb6 0x117c137828708b2) (w 0xe1c16484871242 0x16540c986d30c1e 0xeb433c41938326 0xdb439f812113de)))))) (q (q (q (q (q (w 0x117c234845b0d6a 0x10c3a7875305e2 0x1d2429f873e85e3 0x7fc095867e8b2b) (w 0xd1c469862d16d2 0x1a7c46f83dd0656 0x1dac59f87950db2 0x602095c53f0f26)) (q (w 0x18f41ee832b068e 0x4ac3bd87c50f8e 0xb244bc85810a8e 0xa141438b610b2a) (w 0xb244bc89210506 0x222c1b9836d0b2a 0x195c36985810c1e 0x141428782e08257))) (q (q (w 0x14fc3ce836d0a12 0x1d3c3ef82c90c1e 0x64c17889430256 0x20dc053412b81ea) (w 0xdcc1b6886707c2 0x117c22c845b07a2 0x3d40c9812b090e 0x4ae1ec886081eb)) (q (w 0x2ec03980f50bc5 0x28ba07ac0bb08e2 0x226c1ba41818496 0x109c4e54193916a) (w 0x9ac5a9886c8497 0x116c53681930162 0x267c50f8a808327 0x92c4d5819304d7)))) (q (q (q (w 0x16b405384270086 0x2ec03985e301ea 0xd4c07c41938c1e 0x38425b424b869e) (w 0x14fc3cc828386de 0x1e5a142c45b0a72 0xa143ed853b0506 0x3d422c826b08b6)) (q (w 0x26ac0c980730bc6 0x2ec2d680a7084e 0x64e38187da81eb 0x29ec07ac5a701e9) (w 0xa1646e80f48507 0x25844d5826b08b1 0x1cc14185ad050a 0xe7207ac5a701ea))) (q (q (w 0x11a435b428390c2 0x2ef45d542858ed2 0xa144688afb033e 0x2562170c2ff090e) (w 0x1d42458a15074a 0x16408482e1169a 0x10c152407581f6 0x21b425b8abc8213)) (q (w 0x16044e042a5880a 0xd941c38249077e 0xa94083860f0696 0x1d620280750212) (w 0x1d2152c46916dd 0x3d403980bb08e2 0xb864448bd080eb 0x179446f845f06da))))) (q (q (q (q (w 0xb242c08abd0a7e 0x192443388690c7a 0xbc653d894310da 0x1da435b82850dc5) (w 0xa1653d87390eca 0x179211fc2d3047d 0x14fc46886b90e36 0x8fe11f86c10d6a)) (q (w 0x29ec11f89b904ed 0x14fc2b187a0847f 0x2efc142823f0fc6 0x42417880b5020e) (w 0x1d42388943113a 0x1e6203ac0f50176 0x2d60c985390a7e 0x3d408681090c1d))) (q (q (w 0x14c312410991ba 0x42c25b405b80b6 0x42407a80b500b6 0x1ce405587648213) (w 0xb7a0c9c7610ebe 0x16b4084423f849a 0x17d408382de8213 0xc44229813b143e)) (q (w 0x18bc44e850512d6 0x1d4084851b12f6 0x3d403980bb1286 0x194c2ec886c80eb) (w 0x1d62d3807481eb 0x263a083c5d30f41 0xf0403b410986c6 0xdb451d888080ef)))) (q (q (q (w 0x291c1a1894284ef 0xa16001836d133a 0x2712178c16b1725 0x2442a442ff821a) (w 0xc3c188839c868f 0xe760858a6886a7 0x101625584ad0aa9 0x11c61b7895908b5)) (q (w 0xfa284c59d1285 0xfe2ae8361031a 0x29da0c6c2791011 0x15264b981b10292) (w 0x158e3e687850655 0xa042f1c0cb08f5 0x30e05680c28bcb 0x1c7a307caa1148d))) (q (q (w 0x14d43f2444d889a 0x2e042ad46e388ea 0x1c6e10b867a8e07 0x121a3b5c017137d) (w 0x5c5854487802e 0x1d5c29d87608ef7 0x1d5c29f875e8f8b 0x11d43718798906f)) (q (w 0x1b8e103868488eb 0x1ef2244c0170911 0x14ec3dd43918722 0x5c06848478f22) (w 0x222e28d865a81a3 0x234e30f86230ec5 0x25ae3c8861b0f3d 0x25d6223861b0515)))))))) (q (q (q (q (q (q (q (w 0x1eea4bcc21d0432 0x2d340cf878f0c36 0x9ec3044987802e 0x20d641a87628c13) (w 0x1ea366c2e70d99 0x18543d0407b82de 0x65c5bf498f8f22 0x13c65ae84f0934f)) (q (w 0xa9a1c8c3910f85 0x160c3e1412d825a 0x198c3de42a7949e 0x26ae5c487908b07) (w 0x1fa22efc5df0239 0x1faa4dfc79f0a76 0x10323d0c7a10a76 0x5c245440d802e))) (q (q (w 0x270600b89e88917 0x120a242c0170909 0x5c2094483802e 0x105600b84148827) (w 0x103a208c0170821 0x5c1c9440f802e 0xe5600b83948727 0x2a321c7c017071d)) (q (w 0x5c4f849cb802e 0x1ff600b87fc93a7 0x12a37bc0170ded 0x5c00f404b802e) (w 0x275e00b8a50803f 0x1a5226ac01709a9 0x5c5064695802e 0x76600b81d893c7)))) (q (q (q (w 0x5e24f4c0171699 0x5c5c74179802e 0x27be00b8b3693db 0x24d24f8c0171665) (w 0x5c0544935802e 0x207e00b881e8153 0x266a0dbc017036d 0x5c4dc499b802e)) (q (w 0x2ee00b80ba9373 0x1ca03ac01700e9 0x5c27d4073802e 0x5e00b851689f7) (w 0x1fd228bc53915e9 0x187c30a87ed00c6 0x8fe11f85cc940f 0x7a506c0cb0821))) (q (q (w 0x104a50ac98d042a 0xf442084a178196 0x241e0ae8906945f 0xd8251ac363071d) (w 0xe4a010c02d0042 0xac0bb4a3b86c6 0xcc42094a4f83ce 0xa7414c8aec94a3)) (q (w 0x7945da81e694b7 0x17f42fd891694d3 0xe561968394922f 0x1222540c4690911) (w 0x2da43fa4a8d88be 0x2b7e55a8716957b 0x1b1a583c8b70f39 0xe942454b0b902a))))) (q (q (q (q (w 0x29fe2938a7e961b 0x120a588c4210915 0x14dc57a4b33874a 0x23741b98ac2966f) (w 0x109c2414b3f94f6 0x34c32444838c36 0xe942414b4d81ae 0x2d4e29a8af48907)) (q (w 0x19a289c00b0a25 0x1d92033c1130242 0xb9c49a41138a2a 0xf644ae832a926b) (w 0x1f443c3889508ae 0x2d861d587be92bb 0x2c3249ac5371269 0x1efc30f88730842))) (q (q (w 0x148428d84370fda 0x250c3c387d10a0a 0x281c3f945218b3a 0xe941c74a078c36) (w 0xe7c0f9805e961b 0x2dbe1d284d483e7 0x1c025bdc0430e71 0x17ec2b447018e36)) (q (w 0x1c6e56083e68ad3 0xd825c4c0fb057d 0xd860bb802514ee 0xbaa51aca3508ad) (w 0x1a2006c00d000e 0x1461cf80a100a2 0xbae5798623088d 0x234c3de86210eb5)))) (q (q (q (w 0x1d9409c871e8c43 0x4e439448d38ebe 0x234a5c7c7b90f7e 0x7c469cb8f0c46) (w 0x5340a882ea971f 0x188c3aa4bb382a6 0x167c4624bb58eea 0x1d4430e8738977b)) (q (w 0xc0448674977f 0x1d7a33ac1af0362 0x1d825e8c7b90c46 0x218a5e9c7bb0c46) (w 0x9bc2d0859b11a6 0x293e52781e497b3 0x16845ec8b1d003d 0x62c2ae4bdb8c02))) (q (q (w 0x9341754bdd89ce 0x1efa5efc86514fe 0x13e40c984910c46 0x67c5e885fd0bf6) (w 0x1c7a0c9c86317a6 0x7a5f0c7290c46 0x29fc1754be38326 0x2f9643285f51362)) (q (w 0x18044318817171d 0x2f9e1758b8f84de 0x16842a685cd049a 0x27442f9859d0b36) (w 0x2ed419283211432 0x23142c7899f1766 0x17325f4c8650c42 0x2f8a5f5c4e717ba)))))) (q (q (q (q (q (w 0x17342a7867514d2 0x143c5f48beb17be 0x28642f989d1133e 0x180419083250b1e) (w 0x2ef42cd859d0b42 0x18845da8bb3118a 0xa6c2e64be390ca 0x2f7455f4be98572)) (q (w 0x2afe2ae8be905d6 0x2afc01f839b0e35 0xf9c05680050162 0x149c272886108b2) (w 0xf4c1b3832b16d6 0x2f8c5d98bbd0b36 0x188443288c5176a 0x1efc3118764957f))) (q (q (w 0x86010833a97db 0x840a3814305d5 0x13942938abf0216 0xd9c1b7832b16d6) (w 0x166c5f183d310c2 0x18845da8bb3118a 0x17a55fcbbd10ca 0xdbc4ac82930112)) (q (w 0x1574367822280bf 0x2dac29385e917d6 0x22541de88c509ca 0x2ecc4328bb5157e) (w 0xe6c4b940898c42 0xa6c01f805f0112 0x173417583610446 0x1574010806b17d6)))) (q (q (q (w 0x139429385e90a36 0x11bc2398b6b077a 0x2ecc5da8abf112a 0x23142d0859d0c42) (w 0x18743b0402190ca 0x282c5e8403f8fd2 0x17f42fd8bed0b3a 0x22045e983630a1e)) (q (w 0xd542aa88c5069e 0x166c010835b0c42 0x2f745ef405f918a 0x17c141406b918a) (w 0xc84191834f0c42 0x88a02fc0210632 0xe7404680910286 0x22541b783a10aba))) (q (q (w 0xcac43288b10a4e 0x2ecc1b3831100be 0x281400f40898042 0xe7443186750892) (w 0x2f4c18883630c02 0x2ef4044855106da 0x2a1445885270a1e 0x219444a83f10b3a)) (q (w 0x17c1b38bb30656 0x842e380210622 0xcc4b94089918a 0xb7c2248147003e) (w 0xfc087839d177e 0x17cc458850f0c02 0x7a01fc86507f6 0x218c0d8844903d6))))) (q (q (q (q (w 0x2b5c0198bd30c02 0x2241cd803f0b3a 0xfc42878527150a 0x2ecc44a832b1162) (w 0x219402f8021177a 0xdbc1b3831106c6 0xf9a01fc62106da 0x264c52983f11166)) (q (w 0x845de8bb5112a 0x2ecc01f886500be 0x15a2010c8c50c42 0x10dc117403f8922) (w 0x2ed444685fd0bf6 0x2fb424885250a1e 0x2f4428d8bd30b36 0x87c4328be50b3a))) (q (q (w 0x17e46280210c42 0x1f402880270741 0xffc4fc83dd028e 0x153c2cf832b068a) (w 0x167402f85cd09ca 0x17cc03582db04a6 0x149c29282eb0572 0x18845da821f17ca)) (q (w 0x21944468021118a 0x841e08620804f 0x17345ec801e80a3 0x16742ae85e9042e) (w 0x180444a84e516d6 0x2314028802110ca 0x9c3108bb51766 0x20f4431405f80a2)))) (q (q (q (w 0x2f4c1a7882900da 0x2194292851b0656 0x7c1fc81ed1766 0x2ed402f801b042e) (w 0x18840108051004e 0x171c2aa401b8c02 0x2314310805f0036 0x188c3c8401b80a2)) (q (w 0x170a010c01b0eae 0x4ba013c89501be 0x11cc22186210896 0xc8418f801b0812) (w 0x10ec0c9801f10ca 0x2b642878601118a 0x6c432859b004e 0x2ed45d98621118a))) (q (q (w 0x9c2e38854804f 0x9e31088c510ca 0x1462c385e90811 0x9e462859d004d) (w 0x1a0a02fc5fb10f9 0x6c03886bf0c46 0x15441bc406b8042 0x21945d98bb51006)) (q (w 0x1f601388c50c42 0xf0c1f8832f1231 0x188400d886501ba 0x2ecc5da80271006) (w 0xf442bf89f48113 0x195c22b85ef17a6 0xf241c2837b0bf6 0x188400d859b17da))))))) (q (q (q (q (q (q (w 0x250c06fc8c510ca 0x166c1c28b3117a2 0x6c03e80890792 0x2ed44018621118a) (w 0x9e01383551766 0x2c8a03ec06d0725 0x1132044c57d0cd6 0x2fc38441938c1a)) (q (w 0x163c16f8a7f0386 0x21942f789b10bea 0x246205fcbb50036 0x2fc10fc5250a36) (w 0x6c22b8459020a 0x1ac23f40bf90ca 0xae40be85cc8447 0x2f42117c02710ca))) (q (q (w 0x167c2ce896f0446 0x18843008211003e 0x2f44248805e8447 0x17e5f68bd30b3a) (w 0x15fc02f851912f5 0xbac0e181bd0be2 0xe941e282310446 0x168456c865b17c2)) (q (w 0x166c5f685fb10c6 0x2fc44a84e5045e 0x23144328bb51766 0x7a15cc62107a2) (w 0x15c5ec811d080e 0x1804229837500ba 0x1684432846f0036 0x15441b081ea869f)))) (q (q (q (w 0xbac5ed801f15fa 0x218c5c781b111a6 0xd3c22e810b021a 0x16742e685a104de) (w 0xae4293851b0bd2 0x2fc44a84e50b36 0xf444628bb3176a 0x188401388650c02)) (q (w 0xd8457e89728573 0x2e3c00f855105d6 0x17345ec8bdb0b42 0x149c2f481b10b3a) (w 0x13942cd8bb50c02 0xd5643288c5004e 0x70c2f8857f00bd 0xe941e2822305d6))) (q (q (w 0x168456c865b17c2 0x13942cd8355045e 0x2ed45d980bf112a 0x42c43288c50c42) (w 0x14121aac863021a 0xd5428d835b8cd2 0x2194462862108ba 0x25ec2bf886e86ab)) (q (w 0x70c0de85f110c6 0xf145f0822305d6 0x222c11785a1074a 0x2fb42fd851b10aa) (w 0x2fc44a84e50b36 0x23143108bb51766 0x1ac5bf422390ca 0x2b6432d83c503da))))) (q (q (q (q (w 0x22543008863033e 0x2ecc31088c5017e 0x88c5e98865176a 0x834108800c80d7) (w 0x8bc035865b003e 0x2ecc44a84e50c02 0x88c1ba8057176a 0x188446280bf08de)) (q (w 0x1ae1aa801b10ca 0x17a42ce834f0b99 0x13941aa822300d6 0x9c43280bf112a) (w 0x2ed45d988c50c42 0xc842cf83e680d7 0x2c462859b017f 0x219428d852506ea))) (q (q (w 0x16845f342238036 0x16744fe85cd049a 0x1154111832b0b1e 0x14942938bb51766) (w 0x2314013859b0a36 0x8fc2f9422390ca 0x9c19588950b1e 0x2b0c5da8bb3118a)) (q (w 0x2fa42ef423f90ca 0x2e3c5ec82eb003e 0x10241f384510162 0x16742e685a10b3e) (w 0x166c28d801b0c02 0xc8456188c5004e 0x21942938525047e 0x9c2cf8050804f)))) (q (q (q (w 0x6c111823f0642 0x146c2928527118a 0x277c4b7401b90ca 0x2f441ec8bed0922) (w 0x139426e832b1166 0x146c5e9801b09a2 0x231431085fd0a4a 0x1ac4328bb51766)) (q (w 0x15fc4fa8bd28037 0x2f44318865717da 0x286444a88b31286 0x23142fd84e509ba) (w 0x9e4328bb51766 0x250c5e880df0abd 0x28dc2fa842f0386 0x23142cd831f08de))) (q (q (w 0x70c2ab405190ca 0x88e43285f501bf 0x196c5f080b700bd 0x37c2f8857f0b42) (w 0x14450c8223089e 0x23142cd8bb51766 0x17a028c86310ca 0xb7c2f8857f06b6)) (q (w 0x2f84431844f08e6 0x8bc2cd80510b42 0x17ba028c8c510ca 0x2f841188051145a) (w 0x2fb42fd88630b42 0x1ac00d80270b36 0x219446286210572 0x9e41287808037)))))) (q (q (q (q (q (w 0x56a028cb2115d9 0x2cec2e6405f8a36 0x2ce059811c80d7 0x9bc09c8817003d) (w 0x6e00d802081bf 0x864f48b4315e9 0x820adc01b15e9 0x88e00d88b90122)) (q (w 0x4431b85e917d5 0x275c3294011880a 0x2faa117c6490c7a 0xcec003832b0b1e) (w 0x1b741174007880a 0xdbc0088007153e 0x1bbc2cd801b073e 0x190a003c51b0b3e))) (q (q (w 0x21a4448801503f2 0x237411140118c7a 0x16742d0859b000e 0x22541ce40078a36) (w 0x289c010422f8656 0x20e40d888dd0446 0x16742d0859b0036 0x21c5cc40218a36)) (q (w 0xc42ff83fe8447 0x225407b83a104a6 0x7f4443808d0656 0x101400385910042) (w 0x1674111859f0dde 0x865b58a18800f 0x1bbc0108527000d 0xd4c202859d0b3e)))) (q (q (q (w 0x86244875a800f 0x1eda11fc4af115d 0xae600d888d151a 0xbae2738b2f0b99) (w 0xcee1d2801b0911 0xef419d87751129 0x1eea19dc3a50572 0x283c008434f8a72)) (q (w 0xc3c00780130622 0x209459540118012 0x4438243558a36 0x16842f9823f1542) (w 0x23740ad40118782 0x73c2cd881b1686 0x206c00f435b8b42 0x149c2a8805086c3))) (q (q (w 0x1ac12685c50bde 0x1465508091047e 0x146c412823f133d 0x44028836106b6) (w 0x168415c833b0023 0x8bc0a14051874a 0x14422f801080d7 0x1c1d285a10572)) (q (w 0x2b8c38340078b3a 0x17ba008c0b50972 0xb9457a4051843e 0x1c2d087250eae) (w 0x13942e6423f8036 0xbac56e805f02fa 0x5f628d87950eda 0x2b7427382111631))))) (q (q (q (q (w 0x19a4008817d0b22 0x8fc05a84b90e0e 0x1aea008c59d000e 0x1e00880070b36) (w 0x462a984bf03c9 0x12220bec4e10ab9 0x184c57a423f876e 0xbae30f823e8573)) (q (w 0x141a19dc57f1635 0x14c457a435b8cd2 0xde60b7843286eb 0x2c6a0cec14f0339) (w 0x9ec490439b8502 0x133c0c183a0873b 0xf0e29e8af48307 0x22ea1e2c5411059))) (q (q (w 0x13fc1a24297852e 0x12a418a865d0ff2 0x121a1fcc49b0cd2 0x117c394859d118e) (w 0x18c39b43fb94e6 0xffe30a88c70e62 0x101e2d1849d099d 0x226c2bc803116e1)) (q (w 0x2d1221bc0030122 0x1674267855316ba 0x110e0488b6c8877 0x112600d89090e3d) (w 0x3042b9857b04b1 0x26d447f84570e36 0xc040938ae90606 0xd0404f8449042a)))) (q (q (q (w 0x4144ce8b410d66 0x7a40f6871d06da 0x24421b80050e56 0x304019899c8183) (w 0x10e44d840c18122 0x58c4db870d119a 0x1ca212cc00312e6 0x1acc12c87370dee)) (q (w 0x29bc22983a5020a 0xc4b980330746 0x3060608091086e 0x24451384cd03d5) (w 0x1ca453989ea84b3 0x31c20e86750002 0x152402c89c5034a 0x304048832d04b2))) (q (q (w 0x18dc1fd8176834b 0x6c444889730292 0x2440d283a300ba 0xfec31b441d8182) (w 0x1074513836f1122 0x30404881a50746 0x24412c899c834b 0x224212cc1a50182)) (q (w 0x69412c81ab0216 0x6c24540c18182 0x1cac0608b7284b3 0x3060d280910e46) (w 0xffa0d2c4c115a9 0x1c721fdc01b0c3e 0x29cc396853f178a 0x1ca41fd80c10e4a))))))))) (q (q (q (q (q (q (q (q (w 0x107628d8a2087ff 0xfec0608a710e49 0x1aca1ffc3ff0e52 0x10de38f81931736) (w 0x1674396853f13e1 0x1c7441c85d7086e 0x49409481210e3e 0x30439283ff0cee)) (q (w 0x13521ffc72907f6 0x55c43c4437875a 0x1cc410b81e90aba 0x20ac1d683ab0cee) (w 0x14fc39481cf074a 0x1ccc2d1872d0662 0xffc4a980c10e4a 0x1ca41fd848a8183))) (q (q (w 0x1ccc2d2859b112e 0x179a060c0c107fe 0x1f921fdc2c90ba6 0x168405d43ff907a) (w 0x1d4413d87388893 0xfee22f83fa8897 0x11360e485ed0a59 0x1ee429c81d90e85)) (q (w 0x239a228c7bb0b46 0x230446185270432 0x168c2cd81490036 0x2472228c45108ff) (w 0x1eec47b853111e6 0x8c4049870a897f 0x1684260c92d149e 0x2ea400f44cd8b62)))) (q (q (q (w 0x203427e819f096a 0x124426688e70f7a 0x10c2ea87b90a72 0x139e02189e2899b) (w 0x139c00d82d71181 0x1d0c266859d097e 0xb040e181c9037e 0x1efc1b187bb0292)) (q (w 0x230427344cd88a2 0x1eec2cb84bf0be2 0x13fe3a1859d0f7e 0x6c4608a411185) (w 0x23cc1cb8aa48a33 0x7c42385311366 0x1eec27f809309ce 0x8c4021859d0a32))) (q (q (w 0x1ca40a784cd0e86 0x13fe22887bf0b56 0x1d6c35e812d0609 0x5240a782c90596) (w 0x1ef2096c5ab0b3a 0x4b43e182e306ea 0x17543a1804309fe 0x146426687bb0f7e)) (q (w 0x23b227fc4510b3a 0x1f0c3a18231025a 0x65c0e0859710a2 0x16742d5872909fe) (w 0x11443df85d5029e 0x2e2a27fc4cd0f76 0x1ee424885390baa 0x1eec22887bf09fe))))) (q (q (q (q (w 0x1c2c54587428a5b 0x17540a485a1149e 0x15263dc84910a72 0x13c2cb85f10721) (w 0x13dc52781e50a1e 0x10c27e819f003e 0x17540a88149029e 0x15243dc84910a72)) (q (w 0x1efc26684ff0a5a 0x1d0c22887bb06c6 0xe44106801e809f 0x1eec27e84f7033e) (w 0x10c4e544f78086 0x165c2f887c30e86 0x13c3e087bf038e 0x13f60a78451099a))) (q (q (w 0x23dc298820d0f79 0x26a409a44ff8f76 0x17541b1820d09ee 0x1eec2ce87b90922) (w 0x24b426687430462 0x13c27f84fd0b62 0x1c2a266c4510f7e 0x1d0c24884cd1516)) (q (w 0x13fc27e859d0f72 0x11443df85d5009e 0x2f12027c7bb06c6 0x15843a184518a32) (w 0xf143dc44cd89fe 0x13342d8859d125a 0x7b43dd8743033e 0x1efc23f8af4899b)))) (q (q (q (w 0x1b2a266c4ff099a 0x13de3008a950892 0x165c2f889cb0f85 0x12443dc859d0f82) (w 0x1c2a27ec14f0ac2 0x1d0a266c4f7099a 0x265c39444f78bb2 0x7b42cd85a70f82)) (q (w 0x13dc26682090eb6 0xae43e1452d8f76 0xae602185970be2 0x115c3e1839107f5) (w 0x15bc2bf83d10be2 0x16c449682310ad6 0x1d0c02184fd0572 0x6c3ad852d0f7e))) (q (q (w 0x133410682090f7a 0x70c0e384ff09ee 0x13e02787bb029e 0x273c09c8a030eb5) (w 0xc120e3c19f0462 0x1ef43ad85570b92 0x293c0cb89ed139e 0x17c43e181c7003e)) (q (w 0x24b411885a10086 0x71e2ce87b90b62 0x70452780ab0e15 0x12444d481c70a1e) (w 0x167449687b90462 0x71e0a485b10b42 0x15843dd804f08a2 0x4b427a88ec8573)))))) (q (q (q (q (q (w 0x1ca43e182310b02 0x1ee43de85ab05c6 0x146415c85390a62 0x13c3dd81c70f82) (w 0x12fc273412d8ac2 0x145c3dc41c78f76 0x13c3dd8519038e 0x6fc0e480430ac2)) (q (w 0x167426041c7825a 0x6fc0e385b10b42 0x1eec0a4812d0582 0x1d0a027c743009e) (w 0x1ee429c847f1746 0x1eec02787bf0b46 0x52429388e6809f 0x1eec27b804e825b))) (q (q (w 0x71e2158a16809f 0x10720e4c32f000d 0x109c24342b988e6 0x11cc58587be865f) (w 0xbe415883c48723 0x107629e8ba287f7 0x9ec228c59d0fe5 0x29344cf44bf85f6)) (q (w 0x13061de8861112a 0x11c40168a530285 0xb64408b4106da 0x1fb2064c36d0191) (w 0x250c1a5853312f6 0x23e446e44718fbe 0x29ec3e887870656 0x139e21388b6899b)))) (q (q (q (w 0x1e1c3e8847708b1 0x17dc291806689eb 0x22c0b181ea89ef 0x13f628086cd0e2e) (w 0x13f450c8961116d 0xb6c16e87651596 0x1e7427b82c105b2 0x23744cf836d0fda)) (q (w 0x1efc1fb85fb0c92 0xfd45618325045e 0x1f4423b84f5099a 0xe4a16ecb3f0f0e) (w 0xae43f68b6115a2 0xd8c301841b0b3e 0xf6446e836d0f3a 0xae65618105013a))) (q (q (w 0x1a2a1c9c9610915 0x1b43df81211336 0xc843ce86030e36 0xdb415c809d05ba) (w 0xae6561836311ba 0xae216ec3311469 0x126c1e942b9820a 0xf66192836b1402)) (q (w 0x293422d810f0be5 0x1d1c1ec832b06da 0xf1a1fbc4731112 0xfdc23983d9133e) (w 0x43c22c44cd91ba 0xf6419584cd07ea 0x11cc444874711ba 0x1d1c1ec83c706aa))))) (q (q (q (q (w 0xfde46e83f708e6 0x133600c818f10a9 0xb0430385fb05f1 0x13d60f685db10b2) (w 0x14043668aef003d 0xfd41ee85ef10da 0x13d4087809d08b6 0x216442084cd0e9a)) (q (w 0x176c30385fb0582 0x22243a383d90656 0x175c1fb88dd08e6 0x4144fe43dd8572) (w 0x23741ec832b07ba 0x175c3a384731112 0x2b407c43dd8572 0xa842cf83e70162))) (q (q (w 0xc8418f803d137a 0xc843a38a21007b 0x2be41988984815b 0x16742d087490e3a) (w 0x288405f83e1179a 0x116c1b6873f0642 0x27405688e511ba 0x175c1ee8841020a)) (q (w 0x2b623988890572 0x17d2033c10500cd 0x19a056c473015a 0x23742398a31063e) (w 0x166412b80ad0bd6 0x289205fc3dd0642 0x27212bc32106da 0xc7c08280670186)))) (q (q (q (w 0x23741ee83211462 0x164405685eb08e6 0xb745e64067817e 0xf42ce859f0e92) (w 0x95c39f83ab00ce 0x2fc2c88acb15f2 0x28c43a388890c06 0x146c3a6847307ba)) (q (w 0xae42eb88dd015a 0x1f44ab403d817a 0x1b3400f40678c06 0x210457c83ab00ce) (w 0x1cfc01e82c110b2 0x2b0c1b1836d0a02 0x175c056851b0e9a 0x181c2fd88dd0572))) (q (q (w 0x109c245403d8bb6 0x1f628d802680cf 0x18f446584b70a72 0x2b64038af4813b) (w 0x19ba05ec8e10f71 0x27ec20840bf8852 0xb9c5bd40c3890e 0xae600d8af504af)) (q (w 0x1ef216ec9a50f79 0x2a2190c493075e 0x111c14583350c36 0x1bda19ac28d0512) (w 0x174c3f143dd875a 0x1c449f43f78e92 0x12de3a186830f76 0x1e3c4c3861b0e85))))))) (q (q (q (q (q (q (w 0x25ac031898e89eb 0x4a410a89b489ef 0x42c436803303d2 0x10c22e8457021a) (w 0x2c9227ec0911106 0x49c3a1869917aa 0x43443683410002 0x96c0218747152e)) (q (w 0x2b0419682e516f6 0x2dec4418aa109fa 0x123227ec09105ca 0x107c3a98bd508d2) (w 0xcc22a88ef0bea 0x21b42958579005e 0x1d0c1db836f06ce 0x48c09383010d6a))) (q (q (w 0x8543a682090122 0x2dec1b682130cf2 0x24438a804305ca 0x38c5ea848a86cf) (w 0x49c20fc10b1136 0x18041b38743076e 0x84c33c82150e9a 0xd9e02182e516f6)) (q (w 0x1d34300823f0e85 0x2dec1098679042a 0xd9c22f804305ca 0x17d45408752847f) (w 0x48c3a183a50d6a 0x7040df845314de 0x21b40d885790066 0x2dec300804306da)))) (q (q (q (w 0x79c02e81e905ca 0x15721b3c091047e 0xedc1d0874d16fa 0x49c33c841f074a) (w 0x7a41b387430252 0x10c04884fd047e 0xb945bd825b0c02 0xfe211fc0430e7e)) (q (w 0xda41dc8283098e 0xa0e18f83250ffe 0x10c176823f0dfd 0x95c3008448847f) (w 0x8fc0218b4b0e3a 0x95c11f80c084af 0x2a841b786b0847f 0x2aa444143678122))) (q (q (w 0x29c5ea836707f3 0x31c07480d90e86 0xd9e12b823f0086 0x89a20fc00300b5) (w 0x8e4282814b0aa2 0x25cc51c8b410886 0x140b585b903d2 0x1684335875100ea)) (q (w 0x3cc2d5841f0b4e 0x24444d86010086 0x3cc082812e81e7 0x16b402187431136) (w 0x112412b823f06ce 0x16a079c23f0c02 0x7a202cc059119e 0x233c0b68293013e))))) (q (q (q (q (w 0x39407486b10c4e 0x1ca02dc0911542 0x180402187430b42 0x7ac1b6867480e7) (w 0x2a84048889b1202 0x29bc2d580730682 0x82c04f82170d9e 0x24040f4407380b6)) (q (w 0x3cc02d889b00e6 0x8fc12b8aa10122 0x2caa02dc0430e7e 0x1ce402839f0872) (w 0x4d2079cb6515d9 0x230c22441358b0e 0x112211cc5a10417 0x95e2d0823f9182))) (q (q (w 0xd9e341861b0d19 0x65c3c7866b12f5 0x19ac317444380c6 0x2502246c0630b4e) (w 0x18c05d85fd1342 0x1cc08488e289fb 0x1f542fe85fb0b56 0x18c05d87e90f16)) (q (w 0x268418284fd00da 0x2ec2d38a070c36 0x11f42ab407380c6 0x197a084c4910312) (w 0xef402080050046 0x8740a5855d032a 0x10640087508047 0x9b4072891500d5)))) (q (q (q (w 0x8c274854b0082 0x281c09481270212 0x1fa43c587d50ea2 0xaf4160821d0b56) (w 0x18c05d861b0b4e 0x110c03985ab11c6 0x2ec246801f0c36 0x197a011c063066a)) (q (w 0x52c002816701ca 0x16b455686248083 0x1494274822e80d7 0x1ce1cb855b0aba) (w 0x21dc03988fd14a5 0x16ac05e804100d6 0x17f42fd82bd043a 0x1efc3db80630176))) (q (q (w 0x1eec3ba82390b4e 0x46417e88768083 0x4742d6841e80d7 0x45455681f280e7) (w 0x1ac58f814700e6 0x2042035c775135e 0xb5403185a703fa 0x1efc05e806a80e7)) (q (w 0x88403985ab0f76 0x1dd4020844714ba 0x169c19a81af0046 0x16c09185fd0bf6) (w 0x18c05d848d09ea 0x169c520823904ae 0x2a2011c23904ae 0x7c011879109ee)))))) (q (q (q (q (q (w 0x1122011c23900b6 0x23a2020c23909ee 0x2ec57688c10b4e 0x26341448291051a) (w 0x2d6453e406b842a 0x854035898d04ae 0x230428d81e080d7 0x169c2d089430176)) (q (w 0x52c0a488eb01e6 0x8542d5898d00d6 0x5cc28d80f280d7 0x1ce10a898d0296) (w 0x8e4011806b0081 0x1062378a448047 0x17da035c3e101a9 0x12b430b40a9921a))) (q (q (w 0x3ce2138b1a81ab 0x42639c85d90ec1 0x29c2138a2b1771 0x176434341158b62) (w 0x169404441678cf2 0x24c446e858b07b6 0x1ad42ec86c282e7 0x786503801a835f)) (q (w 0x6a003c063000d 0x11bc53641f389ee 0x95e00785128473 0x272136c2ed0789) (w 0x2c2402d409d8012 0x1d630d80748513 0xd12148c4050ff1 0x229c59542fd86a6)))) (q (q (q (w 0xd165008a1c866b 0x321cbc54112f9 0x4cc297400d82aa 0x72603181c882ab) (w 0x162141c3270505 0x524039405980a6 0xc9e30d89b880e7 0xfea1e2c62309f5)) (q (w 0x187457a42e785ce 0x37e02180de87f7 0x107e177801b05f1 0x1d204ec00f0139) (w 0x186440f40758b62 0xbb617683968887 0x162064c00f0191 0x2dec0ad40598006))) (q (q (w 0xb9e2fd82e682b7 0xf4448d857f0111 0x112606b8b0e872f 0x1f0a23ec59b11b9) (w 0x17ec4c544f78ada 0xb440b344fb8c0e 0x2bbc168801e89fb 0x6c427d812502ce)) (q (w 0x9ec00186070292 0x13ee3b88a571322 0x13f64c8812509f9 0x271c57f884b1741) (w 0x1114125803502de 0x47c062811501f2 0x1420085fb0116 0x7a01ac99101ae))))) (q (q (q (q (w 0xa8c46d803509fa 0xbbc498860709f6 0x264413d800902e6 0x2e8201ac77114ae) (w 0xbec00f82071602 0xec0b388db05a2 0x17ec01a80250072 0x9ec00480050c0e)) (q (w 0xd64c8877114ae 0x163430385fb0151 0x54c004889511ba 0x4941138a048073) (w 0xdfc22d8ab5003e 0xcac3188ba10072 0x141778607112a 0x1dc452b827b0012))) (q (q (w 0x23742c681530296 0xc0a781b11262 0xcc42d189c6800b 0x10041778115081a) (w 0x14ac0fe895b11ba 0x2f2a01cc31f029e 0x17ec2f7845f090e 0x1401c88dd0b1a)) (q (w 0xd42c6808907a2 0x23744c88173022a 0x2417784011262 0x1042002c8dd0b36) (w 0x32c46e85fb072e 0x1dc452b895104f2 0x11f445e80091322 0x18aa002c401000a)))) (q (q (q (w 0x1b444368035808e 0x1bac01a86528073 0x59a01ac0390bb2 0x6ba01cc203024a) (w 0x1d1201dc2cd023e 0x1042023c7c90bb2 0x176439d40a9884e 0xe401a41158efe)) (q (w 0x17ec17b82fb0372 0xd608a80470c0e 0x254401a803b05ed 0x2a406580cd019e) (w 0x181c2fd83d107ca 0x15f201ac27b11ba 0xcec01cc089062a 0x100446e8427006a))) (q (q (w 0x295c4c8827b000a 0x23742cd8bcb0ee2 0x1dc43768a56800b 0xe4140833a806b) (w 0x295c20088dd1322 0x166c1e884290ee2 0x254201ac8dd006a 0x140848035024e)) (q (w 0x169400040059796 0x1646e8771000a 0xd640288fb073d 0x1eec01f85b30819) (w 0x1efc3d187b90662 0xaf4223403b8c36 0x23b201fc5270bd6 0x169c01d40478582)))))))) (q (q (q (q (q (q (w 0x2304135802307a2 0x102201dc5ab0176 0xfc1fa858d0b5a 0x17cc28d821f0a4a) (w 0xfe011838b0bea 0x8e448c85ad0075 0x169c46180230716 0x23ac04d83cc8077)) (q (w 0x123400c85a70b32 0xc04223803b133e 0x186c01f82d505ae 0x2ec011838b1186) (w 0x2f3c282403b847e 0x6c403984cd1116 0x23ac28f816105b2 0x19ac52e8aed057a))) (q (q (w 0x8c1c5821515fe 0x2eb201fc23f0b56 0x1c642d587e1162a 0x8c3e087d5007e) (w 0x1ce10581290d1a 0x17f424684f503ad 0x884341807103da 0x7c011823f14ba)) (q (w 0x1cc30d87b7007e 0x22610580bb0c02 0x1edc01f848d009d 0x1cc05d861b088e) (w 0x226105823f0112 0x3740ca8157096d 0x2254274855f06b2 0xaf410e844d08d6)))) (q (q (q (w 0x7c2468089051a 0x186c3db8775007e 0x82c05d823f0c02 0x8e01180730076) (w 0x100a01dc1c111cd 0x1684011403f85aa 0x2e1c37b86908047 0x174c3a140738916)) (q (w 0x2de424340898f86 0x8c12c40a98916 0x3360c086d68177 0x1fba08ac44b0e39) (w 0x586398876304f6 0x59e3fb89a10be5 0x5ce2c4858d0fed 0x234435a82d30ea5))) (q (q (w 0x1e7c29f87e08303 0x116c566845c832b 0x141406a850c8373 0x6ee08681ba8407) (w 0x82e2248a2310d1 0x2441cf870f0bfd 0x21a42bc8972843f 0x25ca110c0911582)) (q (w 0x21a41108455174e 0x2bd2110c0911582 0x4244b9816f0492 0x8fe0488b7b0036) (w 0x208c1d2845f0041 0x24400d823f1682 0x1d6c21480c28043 0x2a3c063869b0eb2))))) (q (q (q (q (w 0x6ec434889b0416 0x86048801b0042 0x226c018899d0441 0x840488ac110d2) (w 0x3145888a548417 0x23fc113814b0316 0x3163ad83a50036 0x218428283db1285)) (q (w 0x27c09780c50aa2 0xcc0f489731472 0x20141d183410686 0x4340108455043e) (w 0x1d5408581050376 0x82a010c0910eba 0x1d743aa802114ce 0x14cc3af40218122))) (q (q (w 0x2d2420840c58ec6 0x227c5c185568317 0x140c0ee843a8377 0x7ac264850683bb) (w 0x220c0dd855103ba 0x6ee0488a6f1436 0x23920eecab10f35 0x10844de84130196)) (q (w 0x2b2c14e82de8417 0x175c399421f849a 0xd1410542218e3a 0xcc418882210cd2) (w 0x446e836d0d76 0x167457885a10b3e 0x5340a88aca847f 0x1cf4105424b82a6)))) (q (q (q (w 0x19a41258221068a 0x167c000833111ba 0x9662ce8af10b42 0x9642eb87870415) (w 0x1cf4401420b8662 0x21cc29083d30bae 0x167453d88dd1486 0x8fe125823f0b3e)) (q (w 0x411f820b0d75 0x167c1a28af10442 0x23742ce85a10cd2 0x2cb401e420b8496) (w 0x8fe53d88dd08e6 0x237453d846f07b1 0x1cf42eb878684b3 0xe3444086ba84d7))) (q (q (w 0xa3646e835706a2 0x173414d860511c9 0x2ce422f8b77051a 0x92c46e85f301ee) (w 0x2f34105859104d6 0x211207bca7b0b3e 0x237435d800706da 0x16740a5820b14f6)) (q (w 0x17e272805e851b 0x125432a820105f1 0x180c30385fb0966 0x1bc43e787650662) (w 0x12ca14dc8dd09e6 0x3e406384150ace 0xd7c14d898511ca 0xcc402f8b7709da)))))) (q (q (q (q (q (w 0x9342e684d1051a 0x3dc16082d504a6 0x9ac12588dd0c06 0x8842c8823d0296) (w 0x19a41058a7b0b42 0x167c5e6859d15e2 0x29d45e1405f95f2 0x3de1e383cf132a)) (q (w 0xddc18484a10095 0xe343fe89f3084a 0x1aec19883ab116e 0x2bc45e680f7005a) (w 0x6240c786690b3e 0xfa42918acb0b3a 0x180c19588951432 0x92c53d88dd09e6))) (q (q (w 0x2ddc02f826b04b2 0x141a016caf909a2 0x2b2c29185c110a2 0xb427184eb1286) (w 0xb602f8a7b11ba 0x1aec5bb81f115f1 0x2b2c29181bf0bea 0x3de53d88dd00be)) (q (w 0x69c07b85091785 0x237402f8acb0352 0xd8c4ee8af881ef 0x3e646e836d0d76) (w 0x2b2c29180f706b5 0x3de02f8a7b11ba 0x52410f85c50be5 0x63e07b8a7b047e)))) (q (q (q (w 0x2be42cf86051799 0xa84472818f08be 0x3e428240f781ee 0x63e53d88dd0bd2) (w 0x2f340c780f907a5 0x19a42cf858f15e2 0xb407b85cd0b3a 0xb61058a7b16ee)) (q (w 0x2be44098a8d0be9 0x286456c865b074a 0x17c01680630a36 0x92c12c826b047e) (w 0xb62fd88dd14f6 0x202fc6390e6d 0x1a92053c0a70046 0x8b4208872d0196))) (q (q (w 0x3e623982de81ef 0x63e35785d30d31 0x1a3a083c1070e7d 0x2b620d4c6790ba6) (w 0xc2402541f1961a 0xb2105c38f06ee 0x6d40aa402d8b36 0x5564fb88ed009a)) (q (w 0x6d621385a5014d 0x1b8a057c0af0475 0x14cc3e3421f8a66 0x93629f869e845b) (w 0x94e3a685310e95 0x2e12146c21d02f9 0x614182429b8422 0xa7630a85e0830b))))) (q (q (q (q (w 0x2372150c45f05d5 0x20dc0ad42a38b46 0xaf600d806682b7 0x2c9a166c42716dd) (w 0x10d426a42d18116 0xaf615e875885a7 0x1352175c6670b09 0x16c1e14309884e)) (q (w 0x4243b0801b0716 0xbc400f433b8046 0x21a41c5805b0676 0x8c010433b8046) (w 0xd1607d8b728683 0xcec1a0866b1785 0x33644680cc8677 0x1ee21a0c4270819))) (q (q (w 0x19e3d487e100ce 0x1a921acc02912fd 0x6de0538429036e 0xbec17b81ed0e21) (w 0xbc600182f086bf 0x2be42d089610175 0x2e5c1d285a70b5a 0x2ccc44040bb8ee2)) (q (w 0x1d42d4833912c2 0x294c22f889515f2 0x2ec4135836d0276 0x6c46e8a7b0496) (w 0x169c01680bb0046 0x14342d589428177 0x2ec2d388dd06da 0x14c2d481b88177)))) (q (w 0xe361b7800b103a 0x29c19689610819 0x116c02985a9133a 0xe344c9889507a2) (w 0x29ec12580c91286 0xdbc007802d11ba 0x29c5a70176 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14362787926),(2,15704932475),(3,1139547611097399374),(6,8412526041763293757582),(8,72846377854976078946623658),(10,657604719695413264),(11,909811795714908248),(12,1139543212648169648),(13,1572993),(14,851243555451494426),(15,11677450286),(16,113812339810368),(17,1581239),(19,15839289450),(22,2039931),(26,71637267482341324170477710),(28,74962403921718345767469234),(29,74962293182675219765354664),(30,1139543757168918651),(31,1139544311153041589),(32,1139543760994689229),(33,516155),(34,1116977929001156728),(35,851247403742150698),(36,37178933357983199677308966),(37,18279035125073978580615125630349525058),(39,15704891488),(40,9335151512112028336334),(41,13893034107),(44,7896138809287613046923),(45,639039),(47,138550679920694),(48,1115146161251131626764374315927113725758210054),(49,139104932995265),(51,9150621006130567757904),(52,130302598029450),(53,8412683683694915035283),(55,2951834862553510510599),(57,76170222544830299038818384),(58,1035928528602734689),(59,132505043869835),(60,113809252540462),(61,1040428282691068039),(62,1139543212648063082),(68,16912441440),(73,481918149437308975),(75,9335137998015013699756),(78,1139537162649354351),(83,1753174),(84,76169927396920721639481432),(85,4243237584543737667631),(86,8855473078960982540350),(87,133053122240663),(89,98416358219918),(90,128658297176175),(91,129206173704365),(94,1053968764360220768),(95,5608458770086332391440),(96,12215246902),(97,5682173688787065561110),(98,1080990367291924544),(100,1058471271925932171),(102,1139531664017686696),(104,549499634188820539),(106,130304208887976),(110,8892357580805304238225),(111,70728986503934645111316535),(112,932345739924947091),(119,129206710821018),(121,544999333096513592),(122,1053922586415644795),(123,69519949927279535533473871),(124,9335047902380483313836),(131,138552290533454),(132,128655746359360),(137,599221011918091084777268936729),(138,1116998272918437945),(149,72846193315468951720419522),(150,9335169526511208628397),(154,76473745663680669208248497),(156,4243215040154167599151),(157,873792345753075846),(158,15704481907),(159,124804368777350),(160,4612231017210392879163),(161,873791246241448070),(162,873793445264703622),(163,873797843311214726),(170,20272877118744098060168285864786772008),(172,1139543212648317135),(173,1035941176878776384),(176,9150666030035837517881),(179,74962403818113011261866104),(184,819750800968704134),(185,1103515511516266616),(186,1116999922856960055),(187,1035927981128999046),(188,66526963794000),(190,1085494517749383337),(192,138548934615101),(193,574474002033364376239985836209),(194,869298093988061351),(197,9150548914448917741590),(198,4722659247085148381201),(199,138548666654744),(201,1116998272919207993),(202,1117019165250486383),(204,1139543209292456105),(206,9335174029561348718773),(209,737849139562564882072722587692),(210,128107467563142),(212,138548129783824),(214,95669055742090),(215,128653330440220),(216,128654404575370),(217,128654538793098),(218,133598783742041),(219,4665484093120602401596789731344431),(220,1089988771125084306),(221,8892389116447922110639),(227,544983388365709337),(228,626472924403062544563535626318),(229,1080969473349263407),(233,34760712756848120325087279),(236,70376127029307),(238,8855473096552094556231),(240,133049564938337),(248,616566986052519645101991477318),(249,132504976629838),(251,2398355982998258786326),(254,132505044328583),(256,123616834470152191827386402),(257,1058470170803470504),(258,698125016478736426),(261,2231327529916589210362270066475078),(271,8486150854382591680561),(272,133053121781814),(273,13960339595),(274,66497856869826268782346380),(277,562985691508981786),(278,126459206049903),(279,9335079434175682986131),(281,1062978719844114587),(282,100067639189650),(283,133053122248883),(284,1139547061408899277),(285,133053122240658),(287,16241631355),(292,1053968769527701568),(294,927825093571960856),(297,131957099716666),(299,96768768565387),(300,16242024571),(306,873798944500670602),(307,3210012722792375926809),(308,72846267097939447437975686),(309,16241942651),(310,463901001410535466),(315,8670996649171406602394),(321,1085496716705767618),(322,8929282591398986629255),(324,53332220043281),(325,1116991675178483832),(326,1085494517749522601),(327,8929215034653381017714),(328,9150670557827942711496),(329,114363102224523),(330,9150287705671201398812),(331,8892199941622327533721),(333,9335137998015349252265),(334,4612235521360850067548),(336,121503618965521),(337,15705366651),(338,37783433390982034291654685),(339,16913399937),(340,1116994424628682904),(341,4464575972337149952047),(342,131957100691567),(347,4722911454162846187575),(348,105561304449071),(349,1089999766509469807),(350,7896071221203106922560),(351,549471593488007194),(354,623996740801408964641623384151),(358,114907086069847),(359,123617277192009961460531234),(360,127005405601927),(361,66526963695641),(366,1080981568514555993),(368,71032730821583759226257542),(369,9335169527061702738093),(371,37178269275195446353330223),(372,9150675058121249792105),(373,15053101676479338151988),(374,463901001343385614),(376,1053956124540526727),(382,8486466158589753508040),(383,13892763787),(388,66526963753040),(395,14499591248083033849922),(400,131955220938833),(403,563016480385073181),(407,576527279267217495),(409,9298244509318241714379),(410,1139540461520175292),(411,1085485721589465289),(413,932345737978658880),(414,1135024762164027481),(415,64987400589598832329089163),(416,544988887064920134),(418,8670996649171003490331),(419,932341339932147846),(421,1089999768120082543),(423,128650310377568),(425,13960339651),(426,9335137998015148130492),(428,114363102060679),(429,136905037275306),(430,1085497268072218825),(431,584359990856921381846378856504),(432,105565331505198),(434,1135035764393869423),(435,136349106577424),(442,576527830096896062),(444,1040445325121503367),(445,941365585442832528),(448,111611974123661),(449,1085495068377850032),(451,128658296397882),(452,76171477310752275358351477),(455,495439944778072134),(456,76473487310115164897370160),(457,74962330004079381511413840),(458,896276804355612686),(460,118207634554904),(461,4464634536726706446361),(462,544971293200973879),(467,1117024664419237999),(468,4464621029226963197977),(471,927820695659610193),(477,8412670175645416308881),(479,1053968767111782428),(481,576527829693874223),(482,36876406899304394916347960),(485,124806650757288),(489,1089992070465749194),(491,932341891634348167),(492,1139543762404081869),(494,563003285037096977),(499,1089988771796639890),(503,1040445325188653191),(507,138553901146214),(508,62569364437846105459974166),(509,549505682375188542),(511,72544182757539843632652302),(514,16175112400),(515,1053969871657287846),(517,113813011087495),(518,48384350765126),(519,396364601467912214),(520,48384350765078),(521,48384350666774),(522,47834259308566),(523,9298244509316563935374),(526,576527829693849647),(527,35738289143856),(535,1121528813870096557),(537,932341341542989959),(539,544988887132004369),(540,130307833077937),(542,96216797241383),(545,549505682576826430),(547,98967590600800),(548,96217603448967),(550,130307833176253),(552,133056410091634),(566,1026931779137937562),(568,9335142498862103412847),(570,131957100494959),(571,9335079443521531822237),(573,517946396499173398),(574,16712024187),(575,16308871297),(577,941318849084227671),(578,53332488683600),(579,70375254491224),(580,70375254491216),(581,70375254458448),(585,1080977169931051089),(586,194621209395299),(588,5030641767175432444328564204421298),(589,1859799),(590,16242262243),(593,2454431560583041301546289728946210),(594,2535581007851665260734022372622370),(604,126457662529583),(607,599232799203086726851469959216),(608,76473450479740094089126082),(610,1049448126799470726),(613,133056142303399),(614,1139543212648169641),(618,66526963761232),(620,1022384193340588082),(621,1139544312226742453),(627,544997683829071951),(631,1117020816129196200),(632,9150666052577034363022),(634,1117021362126331947),(635,138554169581664),(648,79173092532240),(650,4464548950739855573017),(654,132506923409578),(660,126457662529632),(674,118478862892864009660907566),(689,1080980472493310064),(705,8854982143716417265711),(714,126457662529594),(731,62871780211578860045393958),(743,9297969755651815989363),(753,4243142982560129671193),(754,4464630027627574779929),(770,553996086655246361),(772,72846488431799445993537591),(774,1116992773347090489),(775,8670987641972286054538),(786,8486466158039661658246),(788,14942159955973048975366),(790,15089887040847405711394),(791,76473708765689471985008814),(793,626470506071704371203474423965),(794,1062978718233125003),(795,14765154446),(798,1035908187906162790),(799,7084252354570109820987),(800,132506990485703),(802,14942313105852063088706),(803,15052993570294320398402),(804,1089951383434608754),(805,544999334170386488),(806,70730536080009972552138919),(807,1080944184179867760),(808,1116972981198831736),(809,1053922586415644778),(811,132506923581645),(813,132506990485680),(817,544997681681326127),(818,129207784300683),(820,2040035),(822,517946946456313882),(824,117655865073722),(825,1089970077414260850),(826,8634112172072002486443),(830,1026919682631073959),(832,131956831281210),(836,130305953980587),(841,684627416971264024),(842,544997683828563985),(848,129758144053387),(856,7158160955548516860042),(871,114363102478511),(873,1597594),(874,968379483135492160),(877,10067533966),(879,8855301946026721869968),(883,9335020889029928870030),(884,563003284097818672),(886,436896998114123801),(887,1035945575999725773),(889,9335137998015013822638),(891,68725986951197),(893,14351864145614343323654),(894,932356185352691847),(896,8892195431967533416464),(897,8892384600201830457510),(905,113811198754963),(915,138554572234864),(928,1135033563760001135),(949,68727060938811),(957,576514084792033297),(967,1117021362126258219),(976,1135035762783256687),(978,4464580493531110973495),(984,131956832059503),(994,1053955575388168256),(1004,1121502422705234089),(1021,132502896590993),(1025,1026942225639678146),(1026,113813011112078),(1027,131956831797359),(1028,576496490189807633),(1029,4058747620858488348719),(1031,1117019161626460249),(1034,436884901942657053),(1035,128655277023401),(1036,113257952993358),(1038,129206509445262),(1040,544971292731129894),(1041,129207381934287),(1042,15839617219),(1043,9150017440212717027350),(1047,517946396499173414),(1048,9039999100585275785418),(1049,74960116241692341310070841),(1050,8855301932278463569979),(1051,1035941176878686272),(1053,131956831281259),(1055,11677474879),(1057,117661636952203),(1059,128656685785184),(1060,1080962878159519856),(1062,770182610516664370),(1063,1062978716488294539),(1065,9298244509318241558704),(1066,1139543212648366288),(1067,1139543212648317130),(1069,963850593868234838),(1070,819733752497750062),(1071,576496490458341424),(1072,8892357580805304344770),(1075,1134987379708313724),(1077,80273610948704),(1078,80273610948666),(1080,1053957775351300234),(1082,139102114128026),(1083,657604169670852686),(1085,129204361674891),(1087,78621524475950),(1088,129206576603334),(1089,113813011087535),(1090,83571139043352),(1092,1802435),(1093,1139543212648112304),(1094,16980418780),(1095,1040445326933483655),(1096,819735405792378934),(1097,105561371598912),(1098,1139536064882999490),(1099,1117010367546597430),(1100,1116998272918749241),(1101,113811198787734),(1102,129207784136843),(1103,113811266068650),(1104,563016481593065532),(1105,963869287847886934),(1106,927841586246377526),(1107,16980418748),(1108,1135006073687965820),(1109,13282155690358707970088),(1110,72544220087958529236926606),(1114,96217603424395),(1115,62128917250127),(1117,1085473625686343855),(1119,1026919682966642856),(1120,16913465473),(1121,16644964481),(1123,136351656714294),(1124,563012082338488349),(1126,8633868956249298886791),(1127,1040432130981970062),(1130,1035913683047817277),(1131,1089956879381569597),(1132,927847083804196911),(1134,16242262139),(1135,927821796849270862),(1137,136354877939814),(1139,9150670557827942449320),(1142,549472143847866410),(1144,131957100232815),(1145,1049465718582927530),(1146,128650310320175),(1147,128654538301536),(1148,139103993176218),(1150,76473450448211047400054960),(1151,131955691233424),(1153,4501523521823851372599),(1154,128654740119690),(1155,31133049881313591041581081),(1156,576496490391142429),(1157,127007553347719),(1159,4501523521824791085111),(1160,579425458335593382413841268903),(1161,67624327675960),(1162,1139536063943082123),(1163,46548403833107027887276074),(1164,1053963273178300620),(1167,76171219020309195453202601),(1168,544971293200973880),(1169,9298217484420801749146),(1170,9335151511563212128460),(1171,4501523500931586908202),(1172,968387732895555719),(1173,72543187047769654318121104),(1175,2064579),(1176,16913350779),(1177,9298244486775031799964),(1178,67077793128495),(1179,6530642832140206948366),(1180,1103514963975757970),(1181,1035926881885814886),(1182,1085497268139204777),(1185,16242229475),(1186,4612231017210392829981),(1187,1121528813870252208),(1188,14429339750),(1189,7651246166),(1190,8633945489401927565418),(1191,4464621029226963206169),(1192,128653062004760),(1193,7651115062),(1194,819708464468508697),(1195,96218677321870),(1198,626470808561476750534359187570),(1199,136345884762167),(1200,1117025762857148505),(1201,8053899350),(1202,1139539913509298381),(1203,114363102445713),(1204,9150639008432972570679),(1206,8053997654),(1208,1139535513248047272),(1209,1053938531213361290),(1210,1116991675178483841),(1211,4464503913093844484121),(1212,9150670534185087017089),(1213,1139543212648317098),(1214,33249260347934903093248014),(1216,1135019269840666778),(1217,1116976274834137143),(1218,436896997308817433),(1220,752135226389880854),(1222,16175112368),(1224,136355146326136),(1225,9335079437474352136386),(1227,66524816007216),(1228,3800308533151081578543),(1230,129206509420686),(1231,1139544862318485724),(1232,9335169500120178032760),(1233,8892393606303452627088),(1234,8855401009271242760281),(1235,6309142291667310993422),(1237,74962256289203563610619960),(1238,1053938531213467790),(1240,139104060407989),(1242,8855432564711244300430),(1245,265742617940377622),(1246,9187505488733100589209),(1247,1117021364273741935),(1248,62128917250065),(1249,7157994304219489812526),(1251,128658296496230),(1252,133605428011155),(1253,563016481593212990),(1254,9150620988537844391975),(1256,139104597278893),(1257,508960090381549648),(1258,136123914015001898205888760669593382567946),(1260,921064870430277027198275059762),(1261,544999334170386520),(1264,139104530301141),(1265,576523981604872254),(1266,1121528814205984976),(1267,576496490122706969),(1268,1425454),(1269,436897548205604886),(1271,74961001559291693955293276),(1275,549472143847866394),(1279,9298240006267967496396),(1280,139103993348301),(1282,7158129430352400441490),(1284,1058442681200550027),(1286,396364601467789337),(1288,129206508961863),(1289,8671005660219488985288),(1290,1085493417230188590),(1291,396364600662482969),(1292,76473745632148872733720770),(1295,1139543212648267957),(1297,10268860558),(1299,8486322025257252274310),(1300,8929151952371149709393),(1303,116004383023126),(1305,896312544523829383),(1309,914291202865094670),(1310,100615448510488),(1311,76171255940846431783010511),(1312,1139543762806513837),(1315,1058470170803421322),(1316,14765670547),(1317,9335169527061300125869),(1319,8486322025807343861928),(1320,463919145969901590),(1321,14765605011),(1323,128655075270710),(1324,1053939081573400742),(1325,75264044855604722401665196),(1327,1053941280395296874),(1328,1080992560945946667),(1329,103916064104594),(1330,1085497268072095913),(1331,8412647649397385052299),(1332,8597218666330316988586),(1333,1085463728604979342),(1335,114363102445743),(1336,576514084523597841),(1339,109413622153383),(1340,1049465169229701254),(1341,16913416315),(1345,508942495712141337),(1347,1085481323207401670),(1348,1049399193229869094),(1352,1085473625216540847),(1353,968356942811578464),(1355,8412647653798116016270),(1356,9150548929847785488473),(1357,123314639953795221704990758),(1358,752135226322731030),(1359,7158124910807975280774),(1360,13893132463),(1361,8892127876879786115216),(1363,128649303285803),(1365,4722659249284171669521),(1367,9335137998015349399721),(1369,129207784562858),(1370,62126769504303),(1371,9150512885652569923662),(1372,4243246591743059877926),(1373,4243233079294842822703),(1374,9298248946935963017264),(1376,14161174670),(1377,16980197533),(1378,100615448510550),(1379,963870386017198219),(1380,1116976276981882938),(1383,1035927976296177703),(1385,10335928343),(1389,129207784546474),(1391,8929007820690332065848),(1392,3210012722242284470297),(1394,8929021365024385925136),(1395,5030644245473768577275681973067970),(1397,98967590600762),(1398,8412526042313250930856),(1401,864790096045736000),(1402,70376932360254),(1403,9298244509318241452204),(1404,16241352800),(1405,549472143847800858),(1406,873797845257437327),(1407,9335169526511208620205),(1409,1139539913509036205),(1410,131949650665584),(1411,8929151935878408183896),(1417,10402971706),(1419,563016478237351991),(1420,1139543212648366256),(1421,544999333096521784),(1422,8486335539904828006570),(1428,96768768532615),(1434,53332488683585),(1435,576527830096527407),(1436,1139544862318485692),(1438,9298275991627162722397),(1440,129206576603278),(1441,128658296397871),(1443,136349643120727),(1444,136353804386393),(1446,1089955232597753970),(1447,106663836344454),(1448,7896134288640320413774),(1449,576527830096666686),(1450,1053959970750283865),(1451,1089954680358510679),(1452,1139516820946280621),(1453,96768768655499),(1454,128104850071694),(1455,9298280541963685331113),(1457,8855364996965891448886),(1459,84122774093878),(1460,68723839295536),(1463,114907086069848),(1465,8670996649171003588750),(1466,74960522106096258035064984),(1469,12885426239),(1470,128106460790951),(1472,1067481766359851174),(1473,15906463915),(1476,698125016411553834),(1478,14765645963),(1480,129207381909651),(1481,8634008567837344481415),(1482,932345739992227975),(1483,129206576603271),(1485,576496490391207965),(1486,68723839295544),(1487,623997044324487282614945054891),(1488,131957099815024),(1489,70376932360251),(1490,136347697217651),(1493,1135035757279698987),(1495,72846340947968886174138544),(1499,96768767647783),(1500,136353803870266),(1501,508942496181977136),(1504,797190464721084445),(1505,1058470171138965642),(1506,70376462598203),(1507,752164363649351735),(1508,4722875425365692997649),(1509,15704481888),(1514,963853889651286074),(1515,563016481660272696)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x253205dc3710c69 0x92e00d861b0c2a 0x5da0a5c14b0dbd 0x96012818700ea) (w 0x61e11a8a630449 0x1ba112c5a10ca1 0x25dc3e04037806e 0xc9a037c7290d46)) (q (w 0xdc63a886b51592 0x1d4201dc03b14d1 0x9f44ea438d9746 0x98c09386ad04e6) (w 0x1f4c3c486f504ba 0xad43f4819b0342 0x55c3a880430e6a 0xac04286510146))) (q (q (w 0x1e3c0cb81e503ce 0x230c1ba402b8046 0x10c01582150fde 0x1e3c4c887e90ea2) (w 0x28e0f6885e8057 0x28c44f89bf0719 0x2644015801b0ece 0x1d44157878f032e)) (q (w 0x4cc09b84f88057 0x239c04d8b5c8147 0x8544d180191632 0x14141b9836d035a) (w 0x29ec525851b12f6 0x126c32b85a90b3e 0x49c355413791ba 0x22c04286488343)))) (q (q (q (w 0x9ce021874e84bb 0x3bc46e42af95ea 0xdce37b86c6856b 0xdd63df81e115e9) (w 0x25b21c6c1e10f7d 0x1aac1cbcb57086a 0x1aac1cb8a70878f 0x78409481270d16)) (q (w 0xf3621a88b6872f 0x2f0a1cbc3970f7d 0x230c00b40c98192 0x10ac13b83bd0f7e) (w 0x220404686490216 0x1fcc3d78843133a 0x250c334849b098e 0x1e743e8836d0192))) (q (q (w 0xdd21cbc0ed072e 0x237413987e70a7a 0x1f9a1bac717072e 0xdd40d043978786) (w 0x1d941438ade86eb 0x2045a0440386ea 0x2e5c147440991ba 0x121c22f839706da)) (q (w 0x9cc1e080770812 0x10d41ba801b0e2e 0xaba03bc4030fda 0x2ce43fa428f8036) (w 0x14542bf82c10bba 0x150c14788dd1636 0x100c3f680770f3a 0x1c5c1398287086a))))) (q (q (q (q (w 0x1de1ba87650d56 0x25b439989070fbd 0x1c5c13985a10b3a 0x1dc3f983750eca) (w 0xdd414740778d56 0x1d941438450851f 0x1c5c2a087df06ea 0x1d94355801b1012)) (q (w 0x1c5c03b868b06ea 0x14c0c68732872f 0x6c3ce8397051e 0x1d9403b868b0d56) (w 0x2520c6c71706ea 0x7e4538880901e2 0x6c38b8071075a 0x63434583750eca))) (q (q (w 0x1de3df86ab00ee 0x1da04aca3b08b9 0x2aac3a7418d824a 0x1d940c6868b0036) (w 0x47c363871706ea 0x8fc46b407780ee 0x7e60f082ae831b 0x49c3b2811f11ad)) (q (w 0xdd609088d6851f 0x1324563889d1169 0xc0118a270b52 0xe5e04281ab10f6) (w 0x7e405d85350f39 0x89c11f85230f7e 0xe5c3b2837511ae 0x6ac04281e712ae)))) (q (q (q (w 0x2ee14787ed00ee 0x1fcc14384350789 0x7e429987df0b3a 0x9cc46b803d0f7e) (w 0x2ec14786ab0fda 0x14d44ce879c807b 0x7e43df40bb8fda 0xdd61e687f2844f)) (q (w 0x89c4ce802d0f3a 0x7ac4ab8a770176 0x8c03b828f0d56 0xf43b287bf0fda) (w 0x1ebc5ab88b68177 0x1e7429a809507c2 0x1b4048825d022e 0xedc14780770176))) (q (q (w 0x4a434587ed0f7e 0x29c204ac03d0eca 0xc1452d87f3086a 0x1f4404881df0f3a) (w 0xdd205dc1e100ee 0x1aac1138375805a 0xf641e742278f7e 0xdb45a0881d136a)) (q (w 0x69c05d82270f3a 0x4a434587bf012a 0xa3c355803d0eca 0x89e03b82c10fda) (w 0x32c5ab8a1113d5 0x14d4299879d1296 0x2540d380bb044e 0x4a4399868b0f7e)))))) (q (q (q (q (q (w 0x1aac01e87650046 0x1fb41608077051e 0x2561d487f2807b 0x2ee0f48a6b1545) (w 0x1fb2113c2f90ec9 0x154c3f6428f842e 0xd2c2988359099e 0xc43f3849d0576)) (q (w 0xe5e03b8b29005e 0x1efa113c215044d 0x13121e6c3a50dee 0x19242af80fb01c2) (w 0xa4c5c1803315f6 0x1d3c0f381e9032e 0x2441cf83a114f6 0x7b411340e180ee))) (q (q (w 0x1fb41e680e1044f 0xb2c1c6807704e6 0x3863fa874f0d8e 0xa4e3c387d10689) (w 0x2dcc0f58379169d 0x1e1c3e88afb032e 0x1dc04887e70526 0xabc29985310fbe)) (q (w 0x1fd436382cb071a 0x3863a78a7b01c2 0x279409481130fe5 0x122413983a51452) (w 0x1efc23485e70a1e 0x2bd429f87df0d8e 0x1aac3ce82730fda 0x49451486f68227)))) (q (q (q (w 0xb2c3df88c90226 0x1d3c070879d0d8e 0x44e53d838d0fea 0x267a157c8fd133d) (w 0x1d92119c51b0466 0x7b4180801b10be 0x2a6a165c74f0582 0x14cc3e786f10402)) (q (w 0xb4174885f02ae 0x79c0f4819715f6 0x1d9411987ed022e 0x8f416a82550036) (w 0x1d3c16080fb09e6 0x44c03b89430fbe 0x1922100c2cb021e 0xc040f481630216))) (q (q (w 0x2c0c44e867305be 0x43c08980771286 0x114c2fa410f8402 0x146c2828117021e) (w 0x48c089410f9286 0x80611587650bb6 0x157438184c30695 0x89a115c0770032)) (q (w 0x1eba113c07704e6 0x1fcc1a584270b52 0xe2c1de800706aa 0xd52119c4210fa2) (w 0x8cc15d82559116 0x1efc11583a50916 0x17e2119c2c10fa2 0xef443084770b26))))) (q (q (q (q (w 0x16ac25f87328597 0x1e7429f87df05d3 0x1e1c3e885510596 0x8543b281ed04e6) (w 0x1dc108820d0ce6 0xd742c986328597 0x14fc28d8b390fbe 0x1e1c3e8879d0576)) (q (w 0x1fcc3048732868b 0x17e41a585910b56 0xe821aac273143e 0xd74320847103be) (w 0x1e1c3e8835508ee 0x19cc1a282150eca 0xd1603b8211041a 0xd1428d82e90695))) (q (q (w 0x8543b288d70596 0x2bec160823303da 0x8043fa807704e6 0xba61c68ba30467) (w 0xd560a4818914b1 0x19cc270810f08b1 0x225450f8b191482 0xcac12a82af07ea)) (q (w 0x43e3c387d11116 0x1b44a18a3b0a09 0x180c03b8b5d09c2 0x6fc00842af91ba) (w 0xabc47386731606 0x130444a879d143e 0x6444583a504aa 0x1dc3c387d11632)))) (q (q (q (w 0x4601688dd0a36 0x1d943398391143d 0x7b410a820d0422 0x1dc17488dd0022) (w 0xbe2157c2010fea 0x6c1578273007a 0xba610087f50eca 0x23743f385311745)) (q (w 0x7b415787ed05d2 0x1a540d042e98036 0xbbc57282af0fda 0xb542f985910fe6) (w 0xba410782090ce6 0xa8410087f500ee 0x2b9415787ed0f7e 0x83e03b82e905de))) (q (q (w 0x252150c03d15f5 0x25639987df005a 0x1142159c2b30e9d 0x2e743a742e9884e) (w 0xd7626e8b9e85df 0xe8215bc2cf056d 0x1572167c1e916fa 0x29ea0d2c881034a)) (q (w 0x4dc37e81a50982 0xdb403b87870fa2 0x7841c9413791ba 0xd3403541a5805a) (w 0x19944ae86ab0c92 0x6942d4849b012a 0x1bf453d87d1074a 0x96403b88dd06da))))))) (q (q (q (q (q (q (w 0xdb409b87ed0d9e 0x1ae01188dd00ee 0x237453d8259021d 0xdd40d0409583f2) (w 0x1e7404a810f8fda 0x254a035c1f900d6 0x10040f08b9b04f6 0x8fc01686c70fe6)) (q (w 0x1ac3b281f90e9e 0x1ccc0298b06812b 0x443f6891304f6 0x29ec0358765031a) (w 0x25401689610fe6 0xeac147401183f2 0x1ae1c580771452 0x1d9204ac36d1251))) (q (q (w 0x9cc17c8227021e 0x7e400881ed03c2 0x4de0fc82b3021f 0x4dc08782b1041d) (w 0x43e3a7801103f2 0x19240cb80330865 0xa4c086810b041e 0xdb4048888316e6)) (q (w 0x443a7810f0f3a 0x1e1c3e881f911ba 0x132c286401180ee 0x2440f5836d1106) (w 0x20543b2410f80ee 0x1e7429a87ed042a 0x7b40088077021e 0x2e3431b8648821f)))) (q (q (q (w 0x1ebc1748b3508be 0x1fb410a85a90eca 0xd2c298809106f2 0x1dc08787e70576) (w 0x279c3b2410f8022 0x1fb446782150e66 0xaec1a585310122 0x440f080770fce)) (q (w 0x131c0dd413783da 0x18341e2418d92f6 0x233c0c6859d0fda 0x2da43fa8471078e) (w 0x244008860304e6 0x48c3b2418d80ee 0x1aac09b81ed031a 0x65c08786c7023e))) (q (q (w 0xb2c1a2418d841e 0x440f0851b05b6 0x1dc108820d0ce6 0x8543b281a1957a) (w 0x1e7429a87ed034b 0x47c3558137031a 0x83c0cb810f0d8e 0x6360f6801100ee)) (q (w 0x1ebc174836f07f1 0x31c1a586490b52 0x3ec15d889b072e 0x4403b874f031a) (w 0x241409b86aa8377 0x226c0dd800b01a6 0x3ec00880770576 0xa4a09bc74f031a))))) (q (q (q (q (w 0x1d3c0c680770122 0x1ac24541bb826e 0x1ebc5ab81bb0f3a 0x1ae0f080d301c6) (w 0x43c3f681a50d8d 0x4743ce81df0a6a 0x4403b806b1136 0x1d3c0c680fb03da)) (q (w 0x684097406b826e 0x8543b2821703da 0x1dc00885350fda 0x6ac08786c68343) (w 0x47409b8b4d023e 0x63407d806b04ba 0x1e72087c0770e9e 0x97408781a10526))) (q (q (w 0x1d3c0c6813700d6 0xa843fa406b80ee 0x1d3c14982010466 0x227c0cb860303c2) (w 0x1ac03b80110122 0x252411780ea821f 0x3841158875077a 0x1f4415780fb1136)) (q (w 0x1dc44f81970f0e 0x636167855c826f 0x2b4c09181f70ec9 0x1d3c157813701f6) (w 0xfbc0b687ed0e66 0x1f9c1a585310a72 0x65c0f48157021e 0x1dc139889f0122)))) (q (q (q (w 0x43e355806b0022 0x95209bc4c31631 0xbbc17b87f50582 0x1f44091876504f2) (w 0x1aac03581e104e6 0x1e7429a87ed0576 0x1f7a0b6c011021e 0x443ce853f0b56)) (q (w 0xdac34489a28343 0x16742d48b49002e 0x1dc0f281e900fe 0x1f7c15d806b03c2) (w 0x1e7429a87ed0a7e 0x44a0d2c011021e 0x1ac0b681a5026e 0x1f7c29a87ed0576))) (q (q (w 0x1ccc008879d0a7e 0x1fd20b6c10f0342 0x4dc514810106e6 0x65c0f287fb140a) (w 0x1e1c0b680fb0466 0x1ac30181e100ee 0x1f7c29a87ed0576 0x44087879d0a7e)) (q (w 0x65c119410f8e9e 0xaec298889f0fda 0x180c0f080770fce 0x4de3a7806b0022) (w 0x1fb401e8bc90ec9 0x65c15780e1024e 0x1d3c08f81e1113e 0x1dc03581250d16)))))) (q (q (q (q (q (w 0xf607d8137021e 0x8cc0cb810b1409 0xf43ce85350fda 0x78403b878701f6) (w 0x1d3c03580110c06 0x23e428d89a2807b 0x14d43f681250226 0x47c03580110f3a)) (q (w 0x2d32070c03d021e 0x38444f889b0356 0xf4087806b00ee 0x2d3402e8a9681c3) (w 0xaec44f80911136 0x1ac087803d01c2 0x4403b87870fa2 0xf619c8a868023))) (q (q (w 0xa42008c0110f7d 0x2bda035c31f0a4a 0x8c10a885316ea 0x20bc5db88ec80ef) (w 0x40409d40e18462 0x166c00841018206 0x20bc0e888ec821f 0x169400841138462)) (q (w 0x1ab403186a8826f 0x1a920b6c61b0c3e 0x5b435741a1849a 0x187c394416d8c2a) (w 0x5b435141a58e62 0x1be567806e82db 0x6ee35480cb0e61 0x18c530861f154d)))) (q (q (q (w 0x92a0e8c9e909ea 0x2eaa0f0c7bb0c3e 0x6c0e887430c2a 0x7460f0819f039e) (w 0x7de3c686110f15 0x7e622386151151 0x8063dc86150fc5 0x802107c5a30021)) (q (w 0x5b400d42279332 0x8ae2688aba82db 0x8c39486150e6d 0x49c0b642338036) (w 0x6c125c0cb047f 0x9b4119424d8466 0x7b4460859d0402 0x18042fe81d484b3))) (q (q (w 0x16a447141d583da 0x18c46381d502ba 0x6c01181d104b2 0x8c12588c683ab) (w 0x8c0ea80010036 0x6c0e8825900c6 0x8ec05780b283ab 0x6c011806d0b46)) (q (w 0x18042fe89cd03ae 0x2be00d80630046 0x231c057860104c5 0x8a400d802300c6) (w 0x186c41340af83a2 0x7b41148601015e 0x9640318023118e 0x2be0ea801b03a2))))) (q (q (q (q (w 0x67411b40b3854e 0x6c01188c3026a 0x238a057c0b3015e 0x8c11b40b38456) (w 0x5b209ac2450036 0x231c300812704ce 0x6c011800104de 0x8a403181350b4a)) (q (w 0x4d6057801b060a 0x75611b859b1185 0xc141228023026a 0x89a09ac0af0036) (w 0xc1413782330c02 0x4d4114801b015e 0x2be09a88c10b3a 0x4d630085fd03b5))) (q (q (w 0x75e3a1861b0ea1 0x89e3a186150ea5 0x91c00d802303a9 0x18c47681d683ab) (w 0x6c16082290bf6 0x17ec47682268457 0x2d7a11bc2c10452 0x8ac11b423b843a)) (q (w 0x2be0e880af03aa 0x75600d823b1181 0x42115c59b1181 0x7442fd822b124e) (w 0x8ae11382330582 0x80211bc5fb124d 0xc140f6859d04da 0x6c11588c10532)))) (q (q (q (w 0x89a11dc23303a2 0x864182826f0272 0x80400881d503f2 0x8ac11d859d0b36) (w 0x4e646082330036 0x25f20eac1ed04d9 0x17ca0fcc6010bfa 0x25d419582d50b26)) (q (w 0x6c03185270a4a 0x70c4ba422b911a 0x18c2fa855b1362 0x12740c1423b8036) (w 0x137c19c803f0aba 0x8ec293822b12ea 0x6c0318023051a 0x25f4471423b86a6))) (q (q (w 0x18042fe823b048b 0x4e403188c703a2 0x91e0f9801b0046 0x912125c9b112e9) (w 0x231c0e886010bfa 0x299412542458046 0x92e115801b00c6 0x574123806d0b6d)) (q (w 0x157414684d111c6 0x4e403188c70bfa 0x6c10e81f30046 0x9662fe8ab8848f) (w 0x9763ba861b0f15 0x964008858b0bdd 0x13842a688e3159e 0x6c011806309a2)))))))) (q (q (q (q (q (q (q (w 0x2d241e88a0c84b3 0x169401cc0390002 0x17ac0eb80ab0022 0x18c46381e1015e) (w 0x5b400d80230272 0x2ac00842678a1e 0x99c2f981d70b16 0x155c287812711c6)) (q (w 0x974195861b04b2 0xef41dc888d00c6 0x7cc09c81e1048e 0x50a133c01b043a) (w 0x8bc48a840702d2 0x32c0b4c413065a 0x99c2d480011692 0x231c0f0861b04b2))) (q (q (w 0xcac093816d0046 0x223400d806304ba 0x91c1de83b90272 0x5a44b1422f83e6) (w 0x11c18241698962 0x2d240658168808f 0x12c427085a912c6 0x18c12e8023118e)) (q (w 0x6c093816d111a 0x8c406f804682d3 0x11e00d821d0bf6 0x442d2858b0071) (w 0x5b401188c7008e 0x238c0eb801b00c6 0xef4195822f02d2 0x74409382470772)))) (q (q (q (w 0x18c12e81f3015e 0xe600d8139111a 0x2ac4ba81730021 0x59c2fa850f0a4e) (w 0x6c03189a10bb6 0xe40eb81e111c6 0x11e00d813900c6 0x8ec2fa83bd0455)) (q (w 0x18c12e89a1008e 0xe40f9801b0272 0x2ac11d88e2808f 0x143c1158011077a) (w 0x13c4ba89b1007e 0x4e4031825d03c2 0x186c01c81f30036 0xb544ba4039808e))) (q (q (w 0x13e093801a808f 0x11e00d82d7008d 0x4e4031803903ad 0x114c48b40398036) (w 0xcac47183370922 0x11ac11c88a70b52 0xe412e81e103a2 0x8c42b081f3008e)) (q (w 0x8c09c8063118e 0x15842d740df8036 0x4e403180df02cf 0x133a0b4c01b0046) (w 0x242c26f833902e2 0x10445388610656 0x127406f816908d6 0x7cc0e780230ac2))))) (q (q (q (q (w 0x18c023803904ba 0x126206fc1390036 0x32c4ba858d145e 0x16940008b4908fe) (w 0x8c46380af0b46 0x5b400d806304ba 0x75a027c139009e 0x18c027801101be)) (q (w 0x1572027c1390036 0x218426f83390306 0x37e011846b112a 0x12640c883f3175d) (w 0x8c22685e9060a 0x6c10e814d00c6 0xff41f9849882d3 0x168c0b4855b10c2))) (q (q (w 0x18c12e80230b4a 0x5a600d821d029a 0x231c49e8a650165 0x2ce00d80630046) (w 0x75c05580df11c5 0x9740f080b30a1e 0x4400d814d00c6 0xe40278169093a)) (q (w 0xe6057813903e6 0xd9a027c65b0669 0x76c038c0710252 0xe40e886010bfa) (w 0x4e403188c702ba 0x6a055c01b0046 0x168c471407180e2 0x6c09c80630156)))) (q (q (q (w 0xb0449381d68157 0x8c03188c70bf6 0x61420340af8036 0x17f41ca40b38036) (w 0x13840be80b3074a 0x2bc03881f911c6 0x74410e80ab0022 0x4e403188c70072)) (q (w 0x8aa055c01b0046 0x229c12e8335112a 0x2be00d8063008e 0x238c20381570269) (w 0xd3401188c703f2 0x6c03181d1015e 0x2bc1ab81390156 0x912057c1390156))) (q (q (w 0x2ce09c801b00c6 0x17f426f89370ab9 0x2cc05781d10c02 0x2254520824a81bf) (w 0x4e4031825d0ac2 0x101406f80ab0036 0x2cc10780af0166 0x6c09c806300e2)) (q (w 0x187c3a140398072 0x187c35e40ab8e9a 0x187c22340af8d8a 0x249c05540b39092) (w 0x1ee430f87dc81bf 0x1e4430f879a826b 0x9b42ce81348273 0x5a601c81ed03a2)))))) (q (q (q (q (q (w 0x167c00085e3021d 0xa7c0b680ab02e3 0x8c0b4830504de 0x8c0d280390036) (w 0x6920b4c0390036 0x5ce00d80390046 0x5f63c2861f0ee9 0x17ec2cd80df0021)) (q (w 0x5a4160803903a2 0xe601c88c302e6 0x7dc30c807d0f09 0x141a03ec4f30f16) (w 0x8c41134169934e 0x8cc0ae860104c6 0x167c0088001049a 0x8c2ce82010b36))) (q (q (w 0x5b20b9c01b00c6 0x4093818395c2 0x166c00882310c02 0x4d40ae859f0156) (w 0x6c0118173034a 0x97444a41738b3a 0x146c45385f5030b 0xe44618aaf008e)) (q (w 0x6460b988c10036 0x17ec2b5823103ad 0x2ce42bf8023118e 0x8644ba84db0022) (w 0x2abc02388a704aa 0xe4460851b0036 0x5a20e8c1731186 0x7cc03881d1091e)))) (q (q (q (w 0x136c0c884df15ce 0x7b410c83fd12ea 0x229c2fa82551672 0x6c3008aaf008e) (w 0xe4460851b04ba 0x952038c1731186 0x8c46388a703aa 0x65c03888e30036)) (q (w 0x5cc46088c312f6 0xe40e786f30072 0x5a60b988c11186 0x17f44b88a891279) (w 0x230c01c88c10a36 0x5cc46388e302ba 0x5a4247801b0046 0x136c4bc419180e2))) (q (q (w 0x12a44a1819104aa 0x230428d807102d2 0x6c01c81731186 0x85412e804e8073) (w 0x180401c801f1186 0x26340c2404f8036 0xe400f801b042a 0x22d2038c8c30c02)) (q (w 0x10441e88871158e 0x2e0406588cd169e 0xef42d480011692 0x231c03884df0aba) (w 0x263412a825d0046 0x25d414b816d042a 0x7c00d804f0a4e 0x17cc46186010072))))) (q (q (q (q (w 0x149c4ba88bb04a2 0xe400f801b009e 0x2e02038c8c30c02 0xe400f80231222) (w 0x954038801b0c02 0x7c00d8215131a 0x13c29386010072 0x230c45d81991186)) (q (w 0x6c3008039003e 0x1c62cf8000809f 0x5b45ac826f02e1 0x180401c801f024e) (w 0x8c0278063034a 0x13c03180ab0036 0x67405941698036 0xe400f87d902d2))) (q (q (w 0x6c02780630c02 0x13c1818a5a82d3 0x180401c801f0036 0x3c40304171914e) (w 0x1054209827d07aa 0x1dcc341803708f6 0x69406587b50dc2 0x121201bc01b0046)) (q (w 0xdc030c61f134a 0x6c011800102da 0x6c0938060806f 0x2acc0ef8b4080c3) (w 0x1841d2849301e3 0x180401c801f0426 0xeba030c6690036 0x2012078c3a501e2)))) (q (q (q (w 0x5ce559836d03be 0x4e41988127006d 0x1843de80f102e6 0x2ac2ce8669026a) (w 0x22542cf80af0002 0x17cc0be845f08e6 0x7b4453823d0b22 0xc142cd80110426)) (q (w 0x5c43008039003e 0x8c0b4804f00c6 0x18c3ec80b30036 0xe400f801b009e) (w 0xdf403240378c02 0x142c2fa81110132 0x148c0f381cd109e 0x5a401b8209034e))) (q (q (w 0x6c3008039003e 0xdc47e88c2806f 0x4406f81a4809f 0x8c2fd80630b36) (w 0x65c00d80370582 0x13c0a6897480c3 0x6c01b82d505ae 0x230c5ae8b18809f)) (q (w 0xdc16a82d712ea 0x180401c801f0036 0x2094030804e80cb 0x13a030c0370bda) (w 0x17b441285070cd2 0x42027c061006e 0x20c411c40618ae2 0x223426083c906f6))))))) (q (q (q (q (q (q (w 0x230c28d899f00fa 0x230c00c888b0136 0x792032c04f00ca 0x7c16085fb109a) (w 0x8c401b86010072 0x1f6032859b0022 0xc442e689bd0305 0xd6c56d850d0bd6)) (q (w 0x1f40ab81e30312 0x296c16a8aed0462 0xdc16b804f111a 0x19a43008039003e) (w 0x6c011859f0002 0x2ac032859b0022 0x304032801b00c6 0x180401c801f0046))) (q (q (w 0x8fc00d404f8036 0xb0411b80aa80fb 0x4402781e7032e 0x19403180370b36) (w 0x180401c801f0036 0xe400f80230182 0xdc180801b0c02 0xc0401b404f8036)) (q (w 0x18b417540658036 0xfac25385b50486 0x15bc2b581330336 0xb042ed85fb11da) (w 0x8c40708491006e 0x5ec0f082c10bf6 0x155c5c0816511c6 0x19402788c306aa)))) (q (q (q (w 0x11c3008039003e 0x28bc2be4099806e 0x2d2406589bb0452 0x55c2f5812702da) (w 0xd542ab8b810c9a 0xb5c03282d5008e 0x1694000804f006e 0x7c46180990022)) (q (w 0x6c01186010072 0x166c00e8010808f 0x276200ec037008e 0x4c40af86fb0cc2) (w 0x8c42d885db0bf6 0x7842ce81350922 0x3fc027859b0022 0x18c057801d01fa))) (q (q (w 0x6c01b82d9008e 0x44300823104c6 0x11c03e80cb0b36 0x1e0c30f8772803b) (w 0x74121847a806f 0x32c01b859b0022 0x6c023806300fa 0x124411885fb0ad6)) (q (w 0x440f0859d026a 0x13c02380630b36 0x8c02380710036 0x18c0d2401d8036) (w 0x7400d8023118e 0x7403180aa803b 0x7600e81d70036 0x85415340379182))))) (q (q (q (q (w 0x6c3008039003e 0x741534047803a 0x1962ce8036809f 0x1945278b1d1265) (w 0x8c023804f0246 0x6c3008039003e 0x166c01b4047803a 0x4411b822680cb)) (q (w 0x11c0cb82c100ca 0x155a00ec01d0466 0xa6406a80658b92 0x85400e88bb0fb2) (w 0xe400f801b009e 0x6e02380370c02 0x1fc08e401d95ea 0xe613f84a4806f))) (q (q (w 0x552023c01b16a5 0x13e0bf823104e2 0x2f12038c01b1745 0xf7c008407d8036) (w 0x26e2d380108133 0x42055c4970021 0x6c17d40af8aee 0x35600d82f48167)) (q (w 0x121a06fc01b0915 0x161c00840f18036 0x3fe00d85bc81fb 0x16ea088c01b0b7d) (w 0xf6c00841318036 0x4d62b083e68267 0x4209cc3e50021 0x15ec008415587c6)))) (q (q (q (w 0x5a600d848882bf 0xbda0b6c5750021 0x158449c41718036 0x5f62b0894282e7) (w 0xf4a0bfc9e10021 0x158451f41838ac2 0x6264e48010830b 0x24220c8c01b13cd)) (q (w 0x6c4f1419d8036 0x73600d81d8834b 0xe220e8c56105c5 0x6c40441d58ac2) (w 0x76600d82c483af 0x29ea0edc01b13dd 0x158452041e18ac2 0x7de2b08af883e7))) (q (q (w 0x5a0fcc5610c5d 0x158411c40178036 0x8262b082848403 0x1dea10ec56112c1) (w 0x6c5cd42278036 0x8be00d832e8457 0x1ca061c01b0185 0x158402040738036)) (q (w 0x2a600d80a88083 0x420dcc5610371 0x1584110403f807e 0x8ce00d841c8443) (w 0x4211bc8310021 0x15841354011836a 0x6de00d81b6836b 0x2cda033c01b00cd)))))) (q (q (q (q (q (w 0x6c05642398036 0x8ee00d83c2815b 0xad211ec01b06bd 0x6c538423f8ac2) (w 0x6e00d82b68487 0xda42b1822d0655 0x80e15687b10406 0x74116c2e516f5)) (q (w 0x91e0a4891e848b 0x72125c0910791 0x5a43e1424d8f62 0x2140d58a2684a3) (w 0x40c45a40858006 0x1cfc29d874a8207 0x182c29e801e84b3 0x1cbc298873084bb))) (q (q (w 0x9ae22f80f084cf 0x72136c8b70e85 0x11a44a2427191e2 0xdac237818284e7) (w 0x23dc00e4183864a 0x1d6c44c823c84fb 0x70c03085f0847b 0x54444a85270cb6)) (q (w 0x8b412d823c84ff 0x7343a8423d845e 0x25ec11e87e904ba 0x86410688bf038a) (w 0x149c0a88149029e 0x96c000865b08be 0x9fc0a888950a4e 0x120c14841c5826e)))) (q (q (q (w 0x43c58319041e 0x117c0e28775026e 0x4b20e2c52704b6 0x7142fa81c3041e) (w 0x692096c10f0a4e 0x4c2ce8027013a 0x4b40f98244813b 0x150c00341a5805a)) (q (w 0x1554106880306c2 0x225427281a50cb6 0x149c0a8825b013a 0x27609681f3045a) (w 0x155c1c585cb000d 0x3ec33641a5816a 0x25ec0d2801c838b 0x70c0df802d02fa))) (q (q (w 0x2742fa89d1085e 0x4b40f9822d0a4e 0x1ce408a8170813b 0x1d8415587da834b) (w 0x8c447680930f1e 0x7e41b0813d034a 0x8b412d817d15fe 0x2740e882c103e6)) (q (w 0x44c06a41f9825a 0x96c1b0878f04f6 0x4f411888ed045a 0xb040e180e081ab) (w 0x44e096809d03a2 0x354089827b0055 0xb040f9866d11da 0x8c409e809d03a2))))) (q (q (q (q (w 0x23cc1b040d5825a 0x8c406a87610126 0x6fc16081f304b6 0x70c29381f90aae) (w 0x694096809d03a2 0xb040f9822d04b6 0x24e096809d03a2 0x155c0df84bb0a0d)) (q (w 0x70c04981f90a4e 0x24e096809d03a2 0x95204ec4d10221 0x171c2ae40d5842a) (w 0x10843dc80df074a 0x44e3ed853b000e 0x1d7c13c85a10e59 0x182c05982ad00c6))) (q (q (w 0x18c3af811303da 0x21843774113855a 0x1a9422089bd087e 0x1df43e380070226) (w 0x1f6c29d82ad016a 0x38e0718a928227 0x32096c3a501bd 0x20bc12c41a596ba)) (q (w 0x7465a480f08387 0x7ce39485e30e85 0x1cc20fcc45f03b5 0x2d443c8420d8a6a) (w 0x2fe05f86828433 0x8f61d289470641 0x19e2122c5310039 0x9fe0948743086e)))) (q (q (q (w 0xa160c0863f0ed1 0x1d1a146c5cf0039 0x150450a428f8086 0xca419184a90406) (w 0x5340a8893b0ef2 0x2a64078429382a6 0x5340a9810f026e 0x228a14bc7b702a2)) (q (w 0x16742d487d5045e 0x54c14b807d0526 0x117c3db8151029a 0x54c07c8747111a) (w 0x12b425785f102a2 0xa3408740f9911a 0x5440a6815301f2 0x7b43748746852f))) (q (q (w 0xc8c2548203131a 0x22a43db87790652 0x54c0a6815101f2 0xa5e2ce82970533) (w 0x5340a980f90519 0x1d74149829f82a2 0xa5e087859d052e 0x228414e82410071)) (q (w 0x276c240842d0c96 0x1ddc37285cf03aa 0x5440a680f91152 0x1f341d987d502a6) (w 0xe63db83a5080a 0x284c3e585d10039 0xc8c49d8039026e 0x5440a680f91152))))))))) (q (q (q (q (q (q (q (q (w 0xeac3ca829702a6 0x1edc1d284050f9a 0xe4146820e8073 0x54c0a8814d01f2) (w 0x228a120c0230e56 0x54c2d4828d8612 0x1f543db8151029a 0x4dc146429d852e)) (q (w 0x1edc120829f051b 0x1f540a98151029a 0xa343db4241852e 0x54c0a682970faa) (w 0x135c098428d82a2 0x16b439588330036 0x11943d384310c8e 0x5e418480df08c2))) (q (q (w 0xa7449d828d03aa 0x1edc3bb86e5093e 0xa5c3ea80f91152 0x54c0a6824115e6) (w 0xe4395401b82a2 0x6c14f820f0136 0x1f2c0c287948037 0x14c429a820f0b52)) (q (w 0xc8c25487cd0406 0x54c0a687790652 0x54c54c84d48073 0x15541d2814d02a2) (w 0x1f5425684ab0072 0xa6457940398f6e 0x5440a681530526 0x16a401c41318036)))) (q (q (q (w 0x3e414b801b0262 0x109c1e2401b851e 0x10a400b403984f6 0x2d9c4488693158a) (w 0x21c014806d05da 0x6e4107401780f2 0x67c00b893b0b52 0x4fc57580c90ca6)) (q (w 0x21dc0a281470286 0xe2c048808700f2 0x113c05883130052 0xd3c3dc40178036) (w 0x1e619e87f68053 0x3e614281810e71 0x18f443684911205 0x21841ac41318ca6))) (q (q (w 0x16c00e41438036 0x29a0a2c0530716 0xc4c533414781d2 0x103a02cc0590036) (w 0xa1c112414d968e 0x31c196840e82a3 0x28f40a3842907a2 0x560eb801482a7)) (q (w 0xd1c00f815312ce 0xcec0a8838b00b6 0x4b405880e5147a 0x4b60a38a3d0852) (w 0x37c5a4859d036d 0x14c1c5805b074a 0x2fc06f41518446 0x5320a9c3a50782))))) (q (q (q (q (w 0xdbc1d1414d8b3a 0x54402c801e82f3 0x21c06c838b00b6 0x189202cc0e9025a) (w 0x51c1e880c7029a 0x16406c838b10ee 0x21e05880e901ca 0x2c402c836f10d5)) (q (w 0x5e4196808701ca 0x39402c887710d6 0x104202cc0b10716 0x21e1e880c7168e) (w 0xdb41f880071249 0xe2c09a8041089e 0x50c1f8800681b3 0x362072c3130716))) (q (q (w 0xdb449240d982e6 0x36407e85ef06fe 0x2c422787c301ca 0xe2c02d824481cb) (w 0x4cc23d874281d3 0x1eec07487bd0286 0xc4c063836d09ee 0x3942ed80590e52)) (q (w 0x2c420080eb010e 0x164394875b04f2 0xdbc07140878d46 0x21e02c80870002) (w 0xf44063818b0001 0x15c00a40e380b2 0x29bc1d08967003e 0x1064095838b00b6)))) (q (q (q (w 0x6c058831301ce 0x75c5c9801e802b 0x2b1c017835902a6 0x16c00a800101d6) (w 0x21c02c80b10716 0x7c0db80c2802b 0x4cc2a9813d07ae 0xfd42ce85cd08aa)) (q (w 0xbc0a1835907e2 0xe2c02d800101d6 0x1640588313018e 0x5413781930836) (w 0x1b5200ac08700b2 0x2017c01506de 0x1a6c38f802f0dda 0x21c02c83d1002a))) (q (q (w 0x2a0c00f401586da 0x1b541cc83471122 0x2c41c5805b0c9e 0x541b780e700b2) (w 0x23fc0908072805f 0xe94087813501b2 0x23404383a101c6 0x2c402c80eb0062)) (q (w 0x243a00ac015005e 0x16740398729017a 0xe841d280e3000e 0x23401883d10716) (w 0x4f4058805901d6 0xbc47f83a0805f 0xc404683f10266 0xbe058805901d6)))))) (q (q (q (q (q (w 0xbc09a810f01c5 0x2c41b681230252 0x4c44484015802a 0x2641b7813d0b52) (w 0x39c02c80b107a2 0x21b200ac36d002a 0xd1c329825d039a 0x2c406b836f06da)) (q (w 0xc4c54b4015802a 0x116c00b801b002a 0x541d14017802a 0x200ac0170236) (w 0x541968419082a 0x5602c83d1018e 0x248a00bc01b0655 0x6c44a402f8036))) (q (q (w 0x15e00d8a188063 0x264a02cc01b1379 0x6c43040878036 0x2f600d8aec8133) (w 0x23f2061c01b08d9 0x6c13b40d98036 0x37600d80dc81c7 0x296a006c01b0019)) (q (w 0x6c45f40e58036 0x3a600d83ba81cf 0x72207ec01b0981 0x6c33e411b8036) (w 0xd600d80348257 0x322096c01b16e5 0x6c12a40c98036 0x35600d80d48263)))) (q (q (q (w 0x9f200dc01b0349 0x1d0c0218bcb042a 0x50e021827c826b 0x211c3dc835d113d) (w 0x24c15480710a72 0x50c01187290f76 0x22d419f80ea828f 0x6c4466800b04ae)) (q (w 0x3ae048889f03d2 0x2d6c02a8ad31311 0x20a6c1b104ae 0x20bc4bb80b902aa) (w 0x55c57e8119022e 0x1f040a681e503ce 0x2f40728a91049e 0x205c09386a3028e))) (q (q (w 0x1ca4021877504de 0x2f2c3a181430046 0x4dc00040b9826a 0x10c07082610196) (w 0x137452740bd8582 0x257c0318b5f15ee 0x1ca40f28157017a 0x49c35183050046)) (q (w 0x1d0c09a81430172 0xd740bb40bd9796 0x386011806316be 0x55c070895f04c1) (w 0x95c5ad805515a6 0x10c05e81b10006 0x1d0c0a180230e52 0x1c202ac1351796))))) (q (q (q (q (w 0x1540df889f108e 0x4d40a180b9060a 0x7202ac7431796 0x1543de85311796) (w 0x2e63a180430f76 0xe7205ec1f30001 0xb0409840e58592 0x9ec059839d03da)) (q (w 0xc342eb89028233 0x109c3b941358616 0xc1c1a04143881a 0x43c3c487730616) (w 0x1cec09a81370ede 0x2ae05580c8826b 0xc1c2d681430edd 0x1e2409a87210616))) (q (q (w 0x4d609a87210b42 0xc3c19c8369002d 0x50e06e855a802f 0xe8a0a3c4531361) (w 0x1d320a6c36d0dce 0x1a643a887490752 0x54602187430e3a 0x1cc43f780e50e99)) (q (w 0x2b2072c7f10ec6 0x10c3a640ad839e 0x1d4413f805a82a7 0x10c03181271592) (w 0x1ad20aac0430e86 0x4a4091867907ba 0x10c0aa87530e86 0x167c0a8415580b6)))) (q (q (q (w 0x8c0aa85a9024e 0xc845ea80de82a3 0x16c1c581290e86 0x49c021815102aa) (w 0xdc0b58b1282a3 0x10c38e807f14d6 0x5445bd883f045a 0xdc1448678806f)) (q (w 0xcc43a18413018e 0xde02d80430e92 0x16c01b826d02a5 0x16b438e40378086) (w 0x16e0a8822d0086 0xdc2d080431771 0x10c38e805b014e 0x1c742d58151045a))) (q (q (w 0xde0a8822d0086 0xeb405f4043803a 0x97a02dc0730152 0x15040214073806e) (w 0xdc582801c817f 0x5461b68086803b 0x42c22c845f045d 0x1ef43f787ad0272)) (q (w 0x1ec209cc10f026e 0x13645e141538b56 0xf4409c8b050016 0x4e411f827082ab) (w 0xab403e417381de 0x1d3409c810b01de 0x2c1413841798b56 0x3ba0c0c0370272))))))) (q (q (q (q (q (q (w 0x8c4085818102aa 0x25ca0aac1390e9a 0x2c43894181953a 0x2b020aac1550163) (w 0xffc00f406d80da 0x16ac3984185806e 0x6145e1815502fa 0x2c400f800b0396)) (q (w 0xdc03681390e9a 0x8c0aa8730803f 0x2c4138401f803e 0x1b601b8139160a) (w 0x7c03680810259 0x5cc00fc10b0026 0x602036c0370216 0x2c44d8091018e))) (q (q (w 0x1b4085801f01de 0xdc09c874d0462 0x1b615680428017 0x2c398801f02f1) (w 0x7600e81388017 0x1eb200fc0370499 0x743d881bb0b52 0x9e423d80b18016)) (q (w 0x1cc43a6813901da 0x8ac2ce816081db 0x3b4354811f0d8a 0x2c00e87b10e9a) (w 0x54c00e40ed8ec6 0xa0423d40ef8016 0x1d3409c86a90162 0x3bc2ce87ef0e62)))) (q (q (q (w 0x49c005801d0f62 0xe72005c0ef01da 0xdc059401d806e 0x2ce01b841e8163) (w 0x5c2076c03704c1 0xdc13140ef806e 0x55601b89208273 0x18a20b0c0371395)) (q (w 0x4d43224171826a 0x5e609a831682e7 0x128a025c1350095 0xdc4bb4135826a) (w 0x61601b84428303 0xf120c5c0371775 0xdc1fd419f806e 0x6de01b8238834b))) (q (q (w 0x11a0dcc0370475 0xdc0374047806e 0xe601b803880df 0x39208cc0370231) (w 0xdc05640e5806e 0x2b61148072806f 0x11720ddc8cd14b1 0xdbc08682ff002a)) (q (w 0x4365a18042802b 0x1b20a4c14902ed 0x4f402141c9827a 0x75649880428397) (w 0xb820f2c2471265 0x5409f80151722 0xb402141f394a6 0x89604e855c8407))))) (q (q (q (q (w 0x1faa116c5430085 0x8e63a9853f039a 0x108c025837704a1 0xcc41c787d7084a) (w 0x13cc06f853f0f66 0x1ca025c3ad0472 0x3fe13d80ff0aca 0x10a11cca8705f9)) (q (w 0x7b4058423b8e82 0x90625c8042847f 0x1d02122c5950085 0x27da123c59516d2) (w 0x7ca026c8ed009a 0x193a126cb9706da 0x13c2127c8df0a6a 0x2b4a128c4cf0b3a))) (q (q (w 0x65c0ab81391712 0x153c28241398462 0x944267897303d2 0x4e4188830f0632) (w 0x83c09d81b5027e 0x1a7209cc86d1122 0x1e2c1408175024e 0x5d6433858117ae)) (q (w 0xc443c584d110ae 0x93c0214251827e 0x93c041892a849f 0xc6c188830f0632) (w 0x24c0ba424f836a 0x1e2c12782510362 0x78c267859d09a2 0x4ec187813f0272)))) (q (q (q (w 0x291c0d9413984b6 0x6ce2d480a682eb 0xc4409f813902e9 0x16ac39141398276) (w 0x4e6107813b0272 0x4fc09d831102e9 0x4ec550876c82eb 0x5244b9417582ea)) (q (w 0x109c4e941498362 0x193c09b83ab10b6 0x3d401688570f16 0x117c188813f036a) (w 0x2224082847900e2 0xc74436886b0da6 0x5d429f813b0636 0x71a07ac1390c7a))) (q (q (w 0x1a8209cc6a903ba 0x10f415f413b8356 0xb240aa413f9042 0x2b241cd869882ab) (w 0x7b40c541ab8ea2 0x1d440b087528317 0x7760f08042836b 0x27a20f1c53700f9)) (q (w 0x1c40da424f92e6 0x9463fd89e8836b 0x27a212ac5330085 0x16040794257842e) (w 0x1fa42cf8b5484bf 0x98609386a7086a 0x98409482430d0d 0x12131c0150f32)))))) (q (q (q (q (q (w 0x270434340ad815a 0x84e10a82130fca 0x6fc0e080651175 0x2d7c52780658362) (w 0x84c0e582ad00c6 0x984011810f0b3a 0x2dbc2ae41bf84c6 0x84c3ed81850fca)) (q (w 0x27413081bf0fd2 0x49c35387e90502 0x9840df80230e5e 0x1bb4353409d8b52) (w 0x706011872f024e 0x194c0b7808b1359 0x7041e884591492 0x9ac04e87ab04c6))) (q (q (w 0xec33a408b84c2 0x60201dca6906aa 0xec2ab8b8102ae 0x61452887e50f32) (w 0x32c04587db0426 0x1fa4130809d0f56 0x1cbc09386a7037e 0x32c039403b8046)) (q (w 0x49c35382810f56 0x1411480230e5e 0x4f40df87e9026e 0x16745a1403b8076) (w 0xec4f4847d0086 0x22e09186c280e7 0x2d0a04ec5811635 0xec02189e90b52)))) (q (q (q (w 0x8c39780cb0f56 0x4da0dfc1270d4e 0x32c3d581bf027a 0x49c35380230e5e) (w 0x2b614080ac837f 0x5cc32c88ab0085 0x5cc1a480de82e7 0x274452f817b0222)) (q (w 0xa0401d89e90afe 0x1fa40df80ad086a 0x1cbc09386a700e6 0x119c23187c90046) (w 0x11a43f5845f007e 0x10d41408b1b0116 0x49c35380730fd2 0x10d407880230e5e))) (q (q (w 0x49c35380730fd2 0xec23d874a8077 0x1cc3f48281037e 0x8c39781270d4e) (w 0x2c40f682248077 0x67c3f280df074a 0xfe09e803b0ec2 0x1812039c5310085)) (q (w 0x2644021408b88be 0x3fe07f841082e7 0x13a0bdc8b71031 0x13e5b4847b05e6) (w 0x4c18880f50a19 0x67e452872c8027 0x82a0dfc5290085 0x7060b48423084a))))) (q (q (q (q (w 0x82e3f085390fd1 0x392109c5390e5d 0x85c0a140e58072 0x79e0f389e8842f) (w 0x1f0a112c2c70039 0x2e743e14261962e 0x9b622f89b084c7 0x1d32138c2871739)) (q (w 0x2ee2023c73f008e 0x109c0d942778b52 0x5e1f480168367 0x67213ec2070161) (w 0x94c021419d840e 0x8b62eb822c84a7 0x9fe07e80310499 0x1c92142c0f90039))) (q (q (w 0x8bc3a1420d841a 0x5bc4b942878ea2 0x14c43f7408f811e 0x4643a8416f8fd2) (w 0x5660be81588513 0x10a109c2130e59 0x1f43a1428d974a 0xa4e1d38042851f)) (q (w 0x502059c21f0165 0x224c021414188be 0xa5e04c83a0843f 0x267c2fa80af0de5) (w 0xd4414840af8a36 0x27a2148c51b10aa 0x2bc22b429985e2 0x640a1803106f6)))) (q (q (q (w 0x2be28d817f1116 0x9320a1c21713d1 0xc2410bc45f074a 0x2e544f4422f845e) (w 0x2c6c2ee801c853b 0x20d429988d4853f 0x3f432082388543 0xdb409b851b04fe)) (q (w 0xa9e29f86b88473 0x372154c2490085 0x37628d84cd02fe 0xabe3a885d30fed) (w 0x4c2158c76b0ed1 0x1bcc4bd8097037a 0x146c50089a2812f 0x6f601d8bca8263))) (q (q (w 0x632159c2210085 0x99c12e8215059a 0x1ef215ac0230e5e 0x1e7a15bc7910a6a) (w 0x6f215dc7ef0a6a 0x1eea0dec0430bb2 0x28cc513403b8076 0x20c0c642bf8746)) (q (w 0x150403e40838782 0x8cc4f442c58e5a 0xb2e11c805e8467 0x442166c17d0191) (w 0x3c00942818502 0x190444040138012 0x3f607e827f0a36 0xb4213fc2b7051d)))))))) (q (q (q (q (q (q (w 0x71c351428f842a 0xb4601180c0859f 0x37c5ea859f1591 0xb5e3a68679076e) (w 0x59c06480910299 0x22b4367414d82fa 0x60c06482d98122 0xb861b6859f0cd2)) (q (w 0xb5a171c08d0411 0xb5e094812700fa 0x14144ff83850d9d 0xb62172c36d0192) (w 0x102c32742d986da 0x32429b84c70016 0x16a40c182d913d2 0x5401182e1029a))) (q (q (w 0x26d40f9418386da 0xba61b68091111e 0x14dc00582e30c9d 0xb940be82e913d2) (w 0x4a400a82d70306 0xbae2d4880e85c7 0x60e0fb81830085 0x1f044f4853702c1)) (q (w 0xb940be859d05d2 0x1ef409481830f86 0x1b3c4f4416185c6 0x7de047864e8307) (w 0x20ec298800b002a 0x4f401d804311e2 0x2d2406f416182c2 0x1ec42ce85a905c7)))) (q (q (q (w 0x4a4190812705ae 0x5860b0827f02c2 0x3c606f821701e1 0x58409381371692) (w 0x1d441d48748842f 0x43c10b42d78d32 0x4dc5a4421782c2 0xc8409380df05d3)) (q (w 0x43c0b082170252 0xf440a8421782c2 0x32c43f8411103a 0x4dc0538b4900de) (w 0x1be35187750716 0x4dc0538331038d 0x1a8c011806f1356 0x1ee44af87c1024e))) (q (q (w 0x1bc044818480df 0x83c3e087bd0f72 0x1be0b08217021e 0x1bc15681bd05ad) (w 0x2e840214151824e 0x54603782ad02a2 0x43c0a88161041d 0x1be03780b902c2)) (q (w 0x2e6213826b143d 0x2c6400d86570495 0x85416a80191116 0x1d4200dc09701aa) (w 0x9aa06ac6990502 0x18424d899f1692 0x24c031801b02fa 0x546094812700de))))) (q (q (q (q (w 0x2a20b0c1e10369 0x58409b8b4901e2 0x5440918129024e 0x1d442c081aa82c3) (w 0x42c0ba41858ea6 0xbc0648ab3012a 0x5f4017c38b002a 0x2560a8802302ce)) (q (w 0x59e13982a70d81 0x61404a8741032a 0x5840a88123024e 0x4dc09381d0812b) (w 0x4cc04c4161812a 0x117c444824d1046 0x76404a806f02c2 0x4a404a8137014e))) (q (q (w 0x2ea04ac1510246 0x2ee4f480998122 0x220c13480330131 0x167c0b0c36d0192) (w 0x48c093806f02eb 0x2520c2c17d012a 0x16c10c41b58b3e 0x6140da80a70152)) (q (w 0x5440918129024e 0x3f202dc095021e 0x9e279851b004e 0xd0c2638a9f0191) (w 0x26040858117133a 0xdb400a892f0506 0x1bc091805b004e 0xf2c0fc8a1e804f)))) (q (q (q (w 0x24c0318aaf0036 0x1bc02d8129024e 0x17943fb4095804e 0x76405340a98d5e) (w 0x9c09181290b52 0x16c2ce805b012a 0x16e10a889e804f 0x8c10a80910319)) (q (w 0x9c0e540958466 0x16c00a8148822f 0x97410a80910376 0x9c01d8023022e) (w 0x2b208bc06f0126 0x1a643a880430196 0x6f40378063004e 0x29c33a805b04ba))) (q (q (w 0xec0498117026e 0x45e093806f004e 0x1dc0f2841709dd 0x1d4a03bc2150122) (w 0x45c0ea414986e2 0xc0324151804e 0x26402d807701c2 0x45c0a8825d042a)) (q (w 0xec03781270246 0x2b241214003804e 0x4d2032c6790e7e 0xac55c846704ea) (w 0x203c14a83ed0336 0x28c06f866d11da 0x22ec28783a50582 0x20bc0cc893d0aba)))))) (q (q (q (q (w 0x6ec0ab817714f2 0xec011821514b2 0x8c40ed80930246 0x4a4037806300ca) (w 0xc01380b5024e 0x18c032803b0466 0x9c093812900de 0x3dc34f402b8006)) (q (w 0x1ac48c40658dda 0x4dc053806507a2 0xac17480df074a 0xc01181db08be) (w 0x18c0948127004e 0x32c053402b80de 0x26444a880ad026e 0x1bc031802b027a))) (q (q (w 0x1cfa015c127004e 0x1d4c33c86b507ba 0x2d401581d480c7 0x29a001c0270006) (w 0xbac5a4402b8302 0x9bc07581c280cb 0x59409582d51176 0x97410a8a5902ae)) (q (w 0x8c093820f0086 0x24c00180270076 0xe9404a406b80de 0xec032814901be) (w 0xc151806b0962 0x48c093806f004e 0x752032c0030b3a 0x9c00182a300d6)))) (q (q (q (w 0x2adc19389be80ef 0x8f437b40958f42 0x1943d086b9012a 0x1dc29d825d042a) (w 0x1ac09381290246 0x9c01d80030546 0xc0406c400380de 0x5f4030899f1672)) (q (w 0x4a43ba80930036 0x224021401b80aa 0x5f40178160804f 0xec09b802a8077) (w 0x15044f4809902ae 0x1ee435187c1004e 0x43c0be8174804f 0x6c02a8127004e))) (q (q (w 0x6c04481bf0246 0x257c2d480bc8037 0x1a8c00d859d041e 0x8c0378003024e) (w 0x3c188860e8007 0x134c09c400f862a 0x9e0d389e88037 0x27a2015c16b13d1)) (q (w 0x7a44f4403b82c6 0x18610889e880ab 0x6b2032c21513d1 0x7ac4f4406b839e) (w 0x1de0e7880680df 0x27a203fc07f13d1 0x918122 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14362787926),(1,1581111),(2,15704932475),(3,1139547611097399374),(5,16107331696),(6,810744151738220686),(7,15772278979),(8,66528104685657),(9,15772434627),(10,1695883),(11,8671010159970490048597),(12,1139543212648169648),(13,4868347819559760242018890292060215),(14,66524816048183),(15,131956832059514),(16,113812339810368),(17,1581239),(18,1035919732711039073),(19,129204227498030),(20,128658296397920),(21,100616522227758),(22,2039931),(23,1135036313881993423),(24,139103053611202),(26,8744711567872341065870),(27,131956831371311),(28,36876702119272117585846327),(29,92919940833326),(30,1085494517682487497),(31,70726625077493882205962296),(32,1139528367362121843),(33,999534),(34,1116977929001156728),(35,131955220758586),(36,37178933357983199677308966),(37,76170222400688170847559697),(38,549472143847866379),(39,20771662172869205277412538938439352342),(40,9335151512112028336334),(41,13893034107),(42,96768164479022),(43,9335174027360312295618),(44,1121515617918664857),(45,1085481322603208874),(47,138550679920694),(48,132503030800430),(49,9298086840444423774266),(50,132504104607790),(51,1117019165787209808),(52,130302598029450),(53,94569476735023),(54,131957100691578),(55,93469629595694),(56,8188182587),(57,8188207211),(58,1035928528602734689),(59,131956831281199),(60,1135043459901522009),(61,1040428282691068039),(62,7718420539),(63,9731956782),(65,8892262988718240293009),(66,1058472368484507787),(67,1139526168003281090),(68,16912441440),(69,995363144124260377),(71,8634116671821191397511),(72,13892706350),(73,139104395567159),(75,1139543212648317102),(77,1499250),(78,4612231017210728611896),(83,1753174),(84,623996738809016473547245576247),(85,1058472919918035058),(87,626470506329931763337900966002),(88,4362534960),(89,8486150854382591680572),(90,128658297176175),(91,129206173704365),(92,76473450479714249659392087),(93,8892262979920804905006),(95,8188125231),(96,12215246902),(97,111064097464474),(98,1080990367291924544),(100,129207784562862),(102,1139531664017686696),(104,549499634188820539),(106,9150269664883808616503),(110,76473450479721399706591346),(111,6510280784),(112,616566985978696676300192800902),(113,1058459725308936346),(114,343045836792429032425254453091492264681527),(115,98967926169768),(116,954878033860771985),(118,30790016876566),(119,4362567736),(120,129206508593240),(121,544999333096513592),(122,94018043199622),(124,138551351279677),(126,1139543212648161474),(127,36574249190844086058672150),(128,873792346491412614),(129,96217804750987),(131,138552290533454),(132,128655746359360),(134,128658296487983),(135,2039922),(136,66527433523256),(137,9335174026262544769126),(138,1116998272918437945),(140,9335137998007966375991),(141,76473745654670719161221198),(150,1058459724905922702),(152,76473450479738994375917712),(153,14295916658),(155,1761394),(157,129758144094347),(158,15704481907),(159,3549773292486901275267282929860634),(160,8154023897061214658619),(161,8892393609601316167726),(162,13893034094),(163,1139540461721395355),(165,1080969475833340048),(166,76473708734158225400053875),(169,131955221258351),(170,563016478237351992),(172,9335137998015282405491),(173,1035941176878776384),(175,14161436786),(179,4665464287288788970168875716714555),(180,6510313552),(182,16443138162),(183,1117024664687673455),(184,1823976541990764550),(185,136355146301550),(188,1769969634775760968),(189,7600612564352004530264),(190,15436898419),(191,139104060350578),(193,114363102478382),(195,66497635499878090183688332),(196,120956816351346),(197,97314362892344),(199,138548666654744),(200,35737819283481),(201,1116998272919207993),(202,1117019165250486383),(206,508942495980429329),(207,1035941176207597622),(208,1035941174194331672),(209,737849139562564882072722587692),(210,67078330368065),(212,138548129783824),(213,9150269671481482362935),(215,128653330440220),(216,128654404575370),(217,127001713975385),(219,8188207151),(220,8188157999),(224,2231327529916736806836706237603910),(226,698121168188039223),(228,131957100691571),(229,15704416366),(230,7382851643),(233,34760712756848120325087279),(234,16913350766),(235,35737886384145),(238,16912375918),(240,16912441459),(241,63229502382127),(243,96768432914478),(248,616566986052519645101991477318),(249,1058466872604311686),(251,594281949540758091152044933232),(254,132505044328583),(256,1139547061341495411),(257,2039918),(258,698125016478736426),(260,8670902055433397133427),(261,1117021365884354671),(262,1080977172481302582),(263,1892466),(265,1053968768856612918),(270,1117010363587387481),(271,105560834687040),(272,100063813460022),(273,13960339595),(274,544971292999606301),(275,53332488609809),(277,35738087784477),(278,63227220680751),(279,1058459720006508631),(282,100067639189650),(283,9039967574837121597554),(284,76473450479741193466429554),(285,1135033563760001146),(287,11878801464),(288,126457662619695),(289,53332220174353),(290,126457662619706),(291,9298194954321056505904),(292,1053968769527701568),(295,1053933581800390702),(296,132502560841774),(297,131957099806778),(298,8188207207),(299,132503030603822),(300,128656685785146),(303,4612231017210728603704),(304,9297704001485446537271),(305,1134959887018057784),(306,873798944500670602),(307,1080992565644091446),(308,72846267097939447437975686),(310,139104060088413),(312,563016478237351961),(313,4612231017210728374301),(315,136354944720954),(318,62126769504273),(319,131955220701280),(322,9298023790048096821303),(323,136345616572474),(324,76473708761182562412871735),(325,1116991675178483832),(326,136347495850094),(327,1085494516742742151),(328,76473708761182573487063239),(329,1117024664419254392),(331,8892285520461749043342),(332,1053956124540198958),(333,9335137998015349252265),(334,932345739991900206),(335,309522188754847181956343857207),(336,594280739175862720002720768059),(337,15705366651),(338,37783433390982034291654685),(340,1053968769527791680),(341,4464575972337149952047),(343,138555109105784),(344,9298023766407858618427),(345,100063276548150),(346,4746596412766665243356840548032566),(347,131955220668512),(348,105561304449071),(349,1117024662808625263),(350,7896071221203106922560),(351,69520872489714885332385934),(354,8486321992264453636143),(357,4888642615819389154586574971617334),(358,1058472370162221171),(359,5608355186745012699191),(360,12953444406),(361,66526963695641),(364,8855495615106161959056),(366,1080981568514555993),(368,76473745650167119734767731),(369,1117010365533397072),(370,1135039063265132751),(371,37178269275195446353330223),(388,66526963753040),(400,131955220938833),(409,9298244509318241714379),(410,1139540461520175292),(419,932341339932147846),(434,1135035764393869423),(448,111611974123661),(449,1085495068377850032),(451,128658296397882),(468,4464621029226963197977),(479,1053968767111782428),(485,124806650757288),(507,138553901146214),(540,130307833077937),(548,96217603448967),(570,131957100494959),(573,517946396499173398),(586,194621209395299),(604,126457662529583),(627,544997683829071951),(631,1117020816129196200),(648,79173092532240),(654,132506923409578),(660,126457662529632),(674,118478862892864009660907566),(705,8854982143716417265711),(714,126457662529594),(753,4243142982560129671193),(786,8486466158039661658246),(790,15089887040847405711394),(798,1035908187906162790),(811,132506923581645),(817,544997681681326127),(822,517946946456313882),(824,117655865073722),(826,8634112172072002486443),(832,131956831281210),(856,7158160955548516860042),(877,10067533966),(891,68725986951197),(894,932356185352691847),(896,8892195431967533416464),(915,138554572234864),(928,1135033563760001135),(976,1135035762783256687),(978,4464580493531110973495),(984,131956832059503),(994,1053955575388168256),(1029,4058747620858488348719),(1038,129206509445262),(1047,517946396499173414),(1051,1035941176878686272),(1066,1139543212648366288),(1067,1139543212648317130),(1070,819733752497750062),(1089,113813011087535),(1090,83571139043352),(1093,1139543212648112304),(1095,1040445326933483655),(1097,105561371598912),(1099,1117010367546597430),(1101,113811198787734),(1103,113811266068650),(1132,927847083804196911),(1142,549472143847866410),(1144,131957100232815),(1146,128650310320175),(1176,16913350779),(1178,67077793128495),(1191,4464621029226963206169),(1194,819708464468508697),(1195,96218677321870),(1202,1139539913509298381),(1204,9150639008432972570679),(1213,1139543212648317098),(1216,1135019269840666778),(1217,1116976274834137143),(1218,436896997308817433),(1224,136355146326136),(1227,66524816007216),(1230,129206509420686),(1233,8892393606303452627088),(1238,1053938531213467790),(1247,1117021364273741935),(1248,62128917250065),(1249,7157994304219489812526),(1251,128658296496230),(1268,1425454),(1284,1058442681200550027),(1288,129206508961863),(1291,396364600662482969),(1295,1139543212648267957),(1297,10268860558),(1299,8486322025257252274310),(1323,128655075270710),(1324,1053939081573400742),(1333,1085463728604979342),(1335,114363102445743),(1339,109413622153383),(1360,13893132463),(1370,62126769504303),(1376,14161174670),(1377,16980197533),(1379,963870386017198219),(1380,1116976276981882938),(1401,864790096045736000),(1407,9335169526511208620205),(1410,131949650665584),(1417,10402971706),(1419,563016478237351991),(1434,53332488683585),(1436,1139544862318485692),(1438,9298275991627162722397),(1440,129206576603278),(1441,128658296397871),(1457,8855364996965891448886),(1470,128106460790951),(1483,129206576603271),(1486,68723839295544),(1488,131957099815024),(1504,797190464721084445),(1507,752164363649351735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2400052 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x23c204ac1df13d1 0x220c4f44099839e 0x2b64ab89e88147 0x27a205eca2713d1) (w 0x2bfc4f440d99542 0x3de44d89e881d7 0x27a208bc6b113d1 0x29bc4f4412b8dfa)) (q (w 0x4e613489e8826b 0x822064c1cf0191 0x73c04b4149839e 0x54650489e8812f) (w 0x27a203dc07b13d1 0x227c4f4400d801a 0x30606089e882c3 0x27a20b1c44913d1))) (q (q (w 0x29ac4f440218042 0x21604289e882cb 0x27a20b5c34713d1 0x26b44f441038206) (w 0x5de52c89e882eb 0x27a209dc13b13d1 0xa6c4f4418185a2 0x2be0e780ae830b)) (q (w 0xb32055c1cf0155 0x20c4f4418d839e 0x16e02d89e88107 0x27a20ccc1f713d1) (w 0x223c4f4408f811e 0x69e15f89e88337 0x27a20d6c28f13d1 0x4fc4f441b585b2)))) (q (q (q (w 0x4e18a8012827f 0x3f439889551381 0x1a5c09486770e52 0xc0118723024e) (w 0x49c16986968377 0x19dc0dd8725075a 0x8c00187290252 0x6f605f872c8377)) (q (w 0x6ec39a802d0b3a 0xc011872f0302 0x1ca44aa80f08303 0x3c4113872481e3) (w 0x1ca40c0873708d2 0x4a433b81230d66 0x8c39781270d2e 0x73438e40f18006))) (q (q (w 0x60607880230006 0x407082b50e69 0x2ec02d8065035a 0x84c29e85a910ba) (w 0x1ca41c5818104ce 0x8c00181270246 0x90a02dc0f109e6 0x49c34b802312aa)) (q (w 0x4a433b805b0e4a 0xe01180030e52 0x2011c05f0085 0x96c0a6405b8f4a) (w 0x196001821e80bf 0x49428840bb8f62 0x9541d4827d110a 0x9ec3a187490e9a))))) (q (q (q (q (w 0x17c3d8807d0176 0x2ee02f87b1051a 0x4fc06380fb01ed 0x20dc03840e188f6) (w 0x3c600187391126 0x3ee05d805f0512 0x2ec02f811901e1 0x2ec0ca80708177)) (q (w 0x17e02f80fb0bae 0x205dc6810085 0x352078c137045e 0x19e43a181251592) (w 0x96c08a873904fa 0x1d243a884d30006 0x3c43ad40d58e9a 0x17c12d80030ece))) (q (q (w 0x96c02f80f081f7 0x18940c5812a8247 0x48c3de813706da 0x24407d827b00be) (w 0x3ec0918582824f 0xb7c2fc4123824e 0x3a401a814b046e 0x9c019813300aa)) (q (w 0x69c3128031010e 0x20745a0899d1586 0x3c001813706da 0x3e02f825b0122) (w 0x1fbc0fd82e7036d 0x3ec09187e1001e 0x270433d400f81aa 0xea434d8011024a)))) (q (q (q (w 0xc3af875b0ec6 0xc609b805a804f 0x16e269803584b6 0xeac02f813700cd) (w 0x9c02d800f0f2e 0x9f4341405b80be 0x49416787a2810f 0x4dc3d18331010e)) (q (w 0x9ec02d87b90f22 0x16e02f800f004e 0x37c19081250035 0xd400881370002) (w 0x9c02d87bd0fba 0x4612d800f00be 0xb8c08f822b0d91 0xeac0018767026e))) (q (q (w 0x3c3f787c10f3e 0x3e008875100be 0x47c346819d0d91 0x1d440078983024a) (w 0x443f780030ece 0x4609b82bc801f 0x1d6a00dc2910269 0xb0400e80030612)) (q (w 0x6c1d283bd066a 0x4dc00080130a36 0x6e12d805f001e 0xe941d687010031) (w 0x1d6c3ab842701be 0x400d81190006 0x96c02f800f026e 0x6e00982388033)))))) (q (q (q (q (q (w 0x1a341d681c101bd 0xcc43e9817f0286 0x1e7c009851b09e6 0x1f043f0801b032a) (w 0x96c09b80010032 0x4200cc00f00be 0x12d42688855074a 0x5742a08097091e)) (q (w 0x1d9c3ad80030ebe 0x3c00c805f0006 0x4408c800e8023 0x2bc0f682e6804f) (w 0x1d443f0801b017e 0x4c02f8011004e 0xac2007c00f0032 0xc39c8763018a))) (q (q (w 0x3c0be82e48023 0x407280108033 0x3c0018019026e 0x9ec05d826304b6) (w 0x6a200cc00f0022 0x9f4312812b013e 0x1c9c09b836d1682 0x9ec048801903c2)) (q (w 0x1c9a00cc00f0022 0x9ec00c8037156a 0x1d8a008c00f0022 0x3c00187390562) (w 0x6a200cc0110f62 0x253c13e818f024a 0x7c044872707ee 0x3c008801904f6)))) (q (q (q (w 0x4415782928023 0x174c0214011801e 0xc39c800f0ed2 0x642a080208033) (w 0x174c0ad80030ebe 0x3c00187390ed2 0x13bc28085568033 0x7f4019803b0146)) (q (w 0x3b406380f70202 0x3e40b0805502ae 0xc4cb80ef03da 0x6413d8011001e) (w 0x202a00dc09101b2 0x20bc1968655092a 0x7d416183a10c5a 0x3bc1e0808103de))) (q (q (w 0x5742a0868f132e 0x1be43eb87e303ae 0x1d22013c27b0ea6 0x6c0138b17017e) (w 0x64008800f09e6 0x4dc338829e8037 0x9e0f0827b0ea6 0x96c00d81e101e1)) (q (w 0x3c11d801b801e 0x6400d8245162e 0xd60f081368067 0x3c01980270031) (w 0x4840348558804f 0x9408880a109a2 0xe9412b807f02ca 0x1e402580df0352))))) (q (q (q (q (w 0xfdc0838085006a 0x12400e40258ba6 0xfdc013802502ba 0x3c12d801b0066) (w 0x4600c827b0022 0x4b40d381970409 0x9843a1401b86da 0x4600780190022)) (q (w 0x6a00ccb9d0fed 0x96c02181950122 0xabc3fb82c90f16 0x443b3800f0ea2) (w 0xabc3f080bf0006 0x1b12007c00f0022 0x80c00740118456 0xa8409280b28037))) (q (q (w 0xc0628681023e 0x9e42f1401d8036 0x14cc00e86a5004b 0x3c2cf8001021e) (w 0xc062868104b6 0x494170401d8036 0x284450b4027821e 0x7401386a905ba)) (q (w 0x400d87b10122 0xdc12d800f0b3e 0x1ec200ec00f005a 0x5f400e801b05ca) (w 0x46a00dc00f021e 0x76009838b12ca 0x4e428285510255 0x2441b6802f1682)))) (q (q (q (w 0x6c0be801d004f 0x95c041401d801e 0xce0f68190805f 0x634007801d021d) (w 0x2ce200ec00f021e 0x18407382c10b22 0x15c0cb888b11da 0x4c32b851b12f6)) (q (w 0x13cc3c9804e806b 0x15c1b181f08077 0x4c32b851b10ae 0x47c09280628093) (w 0xcc44c286990092 0x1d0c3a4873f0b2a 0x167c000817d003a 0x12612d801b001e))) (q (q (w 0x18ec12381ff0345 0xec05280cf02e2 0x4279866d009a 0x1d04164825b0b3e) (w 0xb40be8231006a 0x1b640018837001e 0x7400d81250cfe 0x124007802d0086)) (q (w 0x10c41b80250d3e 0x124001801d005a 0x96c007859f0002 0x1bdc08f86c08077) (w 0x1a940928685075a 0x1d04012803b0a7e 0x10c2948837006a 0x167c00080490462))))))) (q (q (q (q (q (q (w 0x3c016825b0006 0x43c0be801d0036 0x74120401b801e 0x3e00d800f005a) (w 0x2440b5810b0259 0x541b680130336 0x7656381028037 0x116200dc01b001d)) (q (w 0x2b0444280010116 0x270c58981250b52 0x144403f815100f6 0x11c05881ed040e) (w 0x1d0c39c81150e9a 0x1f4012c0030e7a 0xd6007801b04b6 0x1d5a01dc5a9001d))) (q (q (w 0x1d9c3ad876309ce 0xadc18482ba808f 0x6c0908321006a 0x9ec01c80108093) (w 0x12401a82b70576 0x942eb8001008e 0xc007801b04b6 0x47c0d540118076)) (q (w 0xa9435a401b8e86 0x160400d81e101f2 0x1d4439c81190ea6 0x6e00880030e86) (w 0xb6c59c857f01e5 0x6142d48af30002 0x2012c25b0126 0x942d4876904be)))) (q (q (q (w 0x47c0c9402584b6 0x963b3825b004a 0x16a457980b90001 0x96c0018093030a) (w 0x9cc3b44035801e 0x1d6c01286b7006a 0x44001800f0ece 0x47c05440258036)) (q (w 0x16a4000827b02aa 0xa1201ac25b0232 0xc00780350232 0xd6012801b0022) (w 0x6141458473143d 0x47c4c1403b8126 0x268a00cc03b0032 0x1f0407e82011782))) (q (q (w 0x8ac4c181250a36 0x5c0bc403b8d92 0x1e7c2a28183026a 0xe941d883ad076a) (w 0x260c092868d02d2 0xec3fb8b3d173a 0xd43e987c10032 0x13cc00d802500fa)) (q (w 0x442a3800f0962 0x198c3a640118026 0xc00887510e72 0x440f18762802f) (w 0x1c200cc0170006 0x9ec2eb80b103a6 0x6400b801b8022 0x640db87ee8033))))) (q (q (q (q (w 0x5e00b85d70022 0xdb4082803d0185 0x3f43b482730d6e 0x443ad806511b2) (w 0x3c3b38739002e 0x4640ee40198006 0x6400b807d0ea2 0xd607e873e804b)) (q (w 0x9dc01a809d0ea5 0xc3a881150e86 0x46407e879e806b 0x5c01285430032) (w 0x414061403b8022 0x1260468148808f 0x14741c180b700d5 0x1140718981097a))) (q (q (w 0xf4023804903e6 0x1e7c00a836d0192 0x96c01a803b0036 0x150c00c8017001e) (w 0x460098011004a 0x1674008820f001d 0x42c07b400f801e 0x4e00781c88023)) (q (w 0x1d8200bc00f0395 0x4f4001876300e6 0xe43dd4019801e 0x47c00e401b8a62) (w 0x2c00a8198803b 0x40b7813d0036 0x4c00784750b52 0x167400b801904b6)))) (q (q (q (w 0x264021400b8026 0x2e007813d0016 0x3c1294013821e 0x271c26980308033) (w 0x26443a687390016 0xc016825b001e 0x2c3a18019041e 0x6e007806c8033)) (q (w 0x3bc1638121035d 0x176413d827d0d0e 0x6c08489911742 0x660018019001e) (w 0x2e00c800b041d 0x61c11a814f0701 0x41456181890242 0x4c005401988e6))) (q (q (w 0x2440ba80f68017 0x19401087c48027 0xaa200dc00f0006 0x3c084801b041e) (w 0x4243b081b90006 0x5aa00dc003001e 0x24400a8a23011e 0x79a012c00f0043)) (q (w 0xb600781b10066 0x16a400080cb01fd 0x96413b80250d32 0x6c12d8017070e) (w 0x382012c751001e 0xc6048827b0462 0x4f400d820b016a 0xce00b8025001e)))))) (q (q (q (q (q (w 0x2c0498bc702ed 0x6c13d8025001e 0xd600d827b047e 0x8ac016801d0d91) (w 0x16a401081930d5a 0xcc01a89bf0122 0x2c049825b0006 0x5c012800f0036)) (q (w 0x3342298162802f 0x2b409780bd034e 0xc048802f0cea 0x2c049800f04b6) (w 0x14422f8286803b 0x5b40af8019003a 0x3c3a881a5000a 0x4dc000820f0036))) (q (q (w 0x612d800b002e 0x4d414b843902fd 0x79c056806f14ee 0x96c04880d90cea) (w 0x4dc1078093001e 0x64002401d8016 0x5c021800f04b6 0x10c11281ae8033)) (q (w 0x400c8173001e 0x7405a801b001e 0x600b800f041e 0x400d82ab138d) (w 0x1600780050452 0x10c002800f0545 0x83a002c00f02e6 0x6cc3f48969007e)))) (q (q (q (w 0x2d0c29e88f50fd2 0x40078003000a 0x4a002c2030003 0x20bc23d8157018e) (w 0x2d41c38b43001e 0x4e000800f021e 0x1a9c21f804100b1 0x1e04087801304f2)) (q (w 0x2d429f8539000e 0x3c00182490226 0x1600280010016 0x6002859d0001) (w 0x82a002c00f03aa 0x9240008365162e 0xd92003c3870006 0xc1248001173a))) (q (q (w 0x93a009c00f070e 0x4d41998b7d0446 0x11a40b483a50306 0x9e4353811f077e) (w 0x2c12d80130122 0x41b280030492 0x5e00780b51686 0x18f200cc1c501ed)) (q (w 0x34c09c80bd00ba 0x1a9400c80db01ae 0x9e404880170a72 0xe1c05a82c90026) (w 0xd9401482491686 0x2c12d8003000a 0x12005c00f0002 0x43a003c00f000e))))) (q (q (q (q (w 0x272003c0070016 0x1d4408a874304ee 0x1c000825b0ea6 0xc43fb400b8006) (w 0x844df40138f42 0x4c5ce827b1306 0x1c00780011262 0x4e005801b000a)) (q (w 0x1fac3f4896902a9 0x6c00580130a7a 0x14000800f0006 0x410780068003) (w 0xa72000c0070b3a 0x6d45a08625013e 0x25942d6809106da 0xb9400080c102fa))) (q (q (w 0x302002c1c902fa 0x1600280010136 0x16ac003c0010181 0xaca002c0050017) (w 0x444e1400f8002 0x3640488015022e 0x4e0ac80048023 0x4c008c2990021)) (q (w 0x9c0024013800e 0x1c008801302fa 0x1600580070136 0x439a80f10e51) (w 0x460028077001e 0x140088053006d 0x452b82b88023 0x4400280770006)))) (q (q (q (w 0x460028077028a 0x4e00280010379 0x1c8c52b82210595 0x4600880130002) (w 0x1d43dc4013828a 0x1400985410fc2 0xe9403340158022 0x1400985410b5a)) (q (w 0x43400a8b970022 0x460088053000a 0xc38f82211269 0x1cc400280ab0002) (w 0x442d580110002 0x7cc0a087368027 0x14024836d01fa 0x1c8c38e80030e3e))) (q (q (w 0x1405580010e6a 0x42009c0130022 0x12009c0130b56 0x452b872f0372) (w 0x4600885ab0026 0x14087859d0589 0x168400880010e3a 0x83415940058022)) (q (w 0x5ea008c0050002 0x16b40028043043a 0x4400281530022 0x2c142d5801e8027) (w 0x168400280110026 0x46002827f0022 0x43c39a4013826e 0x140008b630612)))))))) (q (q (q (q (w 0x26c00980a70022 0x26c39440138022 0x4600880010026 0x4e0028001033d) (w 0x3d200ac0010566 0x9440a882650db6 0x1fc02a80150056 0x72a00bc01104ae)) (q (w 0x1400b8019816a 0x340a3811c802f 0x4c404a826500c2 0x146c42b897b0276) (w 0x36008800501d6 0x65429481670e81 0x1408f81dd0b2a 0x1d0413881a08037))) (q (q (w 0xc41b8595032a 0x6c0f08043000a 0x5c00a817d001a 0x772006c0050032) (w 0x12e40be8011012e 0x72a00ac00d000a 0x3400a80050972 0x1c92005c00b001b)) (q (w 0x14000871d045a 0x16ac006400b8016 0x1684007400b8016 0x1684009400d8016) (w 0x2e005859d001a 0x86c1e5826d1669 0x2bc28d809701ba 0xeb433b80d114ae)))) (q (q (w 0x4409b889701be 0x1ca400380050e4a 0x438e80030e3e 0x4c00080230016) (w 0xc005809a8007 0xc005820e8007 0xc005810e8007 0x14fc101878a8007)) (q (w 0x242d5877d00ea 0x143b680010e46 0x30eea 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h79 h80 h93 h95 h109 h111 h112 h123 h125 h128 h184
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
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
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2400052 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1197,Z2170,(R u63 Z3236 63)⟩,⟨(R u79 Z335 79),Z1404,Z2446,Z3907⟩,⟨(R u79 Z645 79),(R u80 Z1646 80),Z2736,Z4019⟩,⟨(R u18 Z985 18),(R u98 Z1938 98),Z2966,Z4094⟩⟩,⟨⟨(R u65 Z115 65),Z1228,Z2223,(R u63 Z3273 63)⟩,⟨Z402,Z1440,(R u34 (R u18 Z2551 18) 34),Z3929⟩,⟨(R u80 (R u79 Z805 79) 80),(R u98 Z1736 98),Z2787,Z4036⟩,⟨Z1043,(R (R Z2009 u111 111) u119 119),(R u127 (R u123 Z3051 123) 127),Z4113⟩⟩,⟨⟨(R Z189 u66 66),(R u18 Z1299 18),Z2265,Z3633⟩,⟨(R Z507 u66 66),Z1500,(R u123 Z2628 123),Z3955⟩,⟨(R u18 (R Z900 u2 2) 18),Z1790,(R u63 Z2824 63),(R Z4054 u93 93)⟩,⟨(R u82 Z1109 82),Z2047,(R u123 Z3099 123),(R Z4139 u112 112)⟩⟩,⟨⟨Z249,(R (R Z1366 u59 59) u155 155),Z2341,Z3842⟩,⟨(R u79 Z550 79),(R Z1551 u93 93),Z2680,(R Z3999 u112 112)⟩,⟨Z948,Z1850,Z2912,Z4074⟩,⟨Z1161,(R u109 Z2103 109),(R Z3198 u190 190),Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1210,Z2183,(R u63 Z3244 63)⟩,⟨Z342,Z1421,(R (R Z2459 u16 16) u176 176),Z3914⟩,⟨(R u109 Z653 109),(R u34 (R u1 Z1666 1) 34),(R Z2749 u119 119),Z4023⟩,⟨(R u82 Z1000 82),(R u98 Z1950 98),Z2995,Z4099⟩⟩,⟨⟨(R u65 Z125 65),Z1235,Z2230,Z3325⟩,⟨(R u1 Z426 1),Z1445,(R u98 (R u82 Z2577 82) 98),Z3936⟩,⟨(R u80 (R u79 Z811 79) 80),(R u98 Z1742 98),Z2795,(R Z4041 u112 112)⟩,⟨Z1059,Z2016,(R u127 (R u123 Z3061 123) 127),Z4118⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1322 82),(R Z2272 u112 112),Z3642⟩,⟨Z520,Z1504,(R u123 Z2635 123),Z3959⟩,⟨(R u82 Z906 82),(R u34 Z1811 34),Z2862,(R Z4059 u93 93)⟩,⟨(R u82 Z1120 82),(R Z2059 u112 112),(R u123 Z3106 123),Z4143⟩⟩,⟨⟨(R Z298 u66 66),(R u123 Z1382 123),Z2345,Z3854⟩,⟨(R u79 Z557 79),(R u63 Z1566 63),Z2692,Z4006⟩,⟨Z953,Z1881,(R (R Z2933 u59 59) u185 185),Z4078⟩,⟨(R (R Z1180 u95 95) u119 119),Z2117,Z3220,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1215,(R (R Z2193 u59 59) u171 171),(R u63 Z3265 63)⟩,⟨(R u79 Z346 79),Z1427,Z2499,Z3918⟩,⟨(R u80 Z712 80),(R u98 (R u65 Z1692 65) 98),Z2755,Z4028⟩,⟨(R u82 Z1011 82),(R Z1981 u167 167),Z3004,(R Z4105 u112 112)⟩⟩,⟨⟨(R u65 Z129 65),Z1248,Z2240,Z3488⟩,⟨(R u65 Z447 65),Z1456,Z2594,Z3943⟩,⟨(R u18 (R u1 Z833 1) 18),Z1763,(R u63 Z2808 63),Z4046⟩,⟨(R Z1074 u93 93),Z2026,Z3071,Z4122⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1329 82),(R u109 Z2309 109),Z3765⟩,⟨(R Z534 u15 15),Z1515,Z2647,(R Z3985 u93 93)⟩,⟨(R u82 Z912 82),(R u98 Z1828 98),Z2901,(R Z4063 u93 93)⟩,⟨Z1130,Z2064,(R u63 Z3126 63),Z4148⟩⟩,⟨⟨Z310,Z1395,(R u109 Z2364 109),Z3896⟩,⟨Z585,Z1607,Z2699,Z4011⟩,⟨Z964,Z1894,(R u123 Z2940 123),Z4082⟩,⟨Z1185,(R u98 Z2145 98),(R (R Z3225 u125 125) u128 128),Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1223,Z2211,(R u63 Z3269 63)⟩,⟨(R u80 Z381 80),Z1433,Z2537,(R Z3924 u93 93)⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z1730 98),Z2776,Z4032⟩,⟨Z1025,Z1991,Z3015,Z4109⟩⟩,⟨⟨Z172,(R Z1286 u93 93),Z2253,Z3521⟩,⟨Z455,(R Z1470 u157 157),(R (R Z2620 u59 59) u179 179),Z3949⟩,⟨(R u82 (R u65 Z859 65) 82),Z1778,(R u63 Z2817 63),(R Z4050 u93 93)⟩,⟨(R u18 Z1087 18),Z2040,(R (R Z3092 u59 59) u188 188),(R Z4135 u112 112)⟩⟩,⟨⟨(R u65 Z237 65),Z1337,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3799⟩,⟨(R u79 Z544 79),Z1542,Z2670,Z3993⟩,⟨Z922,(R u98 Z1838 98),(R Z2908 u119 119),Z4068⟩,⟨(R Z1154 u151 151),(R u109 Z2091 109),(R u63 Z3139 63),Z4152⟩⟩,⟨⟨(R u79 Z331 79),Z1400,(R Z2381 u112 112),(R Z3902 u93 93)⟩,⟨Z615,(R (R Z1630 u16 16) u160 160),(R Z2722 u181 181),Z4015⟩,⟨Z969,(R u34 Z1922 34),(R u123 Z2952 123),Z4090⟩,⟨Z1190,(R u98 Z2154 98),(R Z3229 u128 128),Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1199,Z2172,(R u63 Z3238 63)⟩,⟨Z336,Z1407,(R Z2456 u176 176),(R Z3909 u112 112)⟩,⟨(R u79 Z646 79),(R u80 Z1649 80),Z2745,Z4020⟩,⟨(R u82 Z997 82),(R u98 Z1942 98),Z2990,Z4095⟩⟩,⟨⟨(R u65 Z116 65),Z1229,Z2224,(R u63 Z3274 63)⟩,⟨Z406,Z1442,(R u34 (R u18 Z2557 18) 34),(R Z3931 u112 112)⟩,⟨(R u80 (R u79 Z806 79) 80),(R u98 Z1737 98),Z2788,Z4037⟩,⟨Z1046,(R (R Z2010 u111 111) u119 119),(R u127 (R u123 Z3055 123) 127),(R Z4115 u112 112)⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1303 18),Z2269,Z3635⟩,⟨(R Z509 u66 66),Z1501,(R u123 Z2629 123),Z3956⟩,⟨(R u82 Z901 82),Z1791,(R u63 Z2826 63),(R (R Z4056 u93 93) u112 112)⟩,⟨(R u82 Z1113 82),Z2053,(R u123 Z3100 123),(R Z4140 u112 112)⟩⟩,⟨⟨Z261,(R (R Z1367 u59 59) u155 155),Z2342,Z3847⟩,⟨(R u79 Z551 79),(R u63 Z1557 63),Z2681,(R Z4000 u112 112)⟩,⟨Z949,Z1852,Z2920,Z4075⟩,⟨Z1167,Z2106,(R Z3199 u190 190),Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1211,Z2188,(R u63 Z3245 63)⟩,⟨(R u79 Z343 79),Z1423,(R (R Z2460 u16 16) u176 176),Z3915⟩,⟨(R u109 (R u79 Z657 79) 109),(R u34 (R u1 Z1668 1) 34),(R (R Z2750 u119 119) u125 125),(R Z4025 u112 112)⟩,⟨(R u82 Z1007 82),Z1958,Z2997,Z4100⟩⟩,⟨⟨(R u65 Z126 65),Z1236,Z2233,Z3327⟩,⟨(R u65 Z434 65),Z1452,(R u98 (R u82 Z2583 82) 98),Z3937⟩,⟨(R u80 Z814 80),(R u98 (R Z1745 u66 66) 98),Z2802,Z4043⟩,⟨Z1065,Z2019,(R u127 (R u123 Z3062 123) 127),Z4119⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1323 82),(R Z2274 u112 112),Z3661⟩,⟨Z522,Z1510,Z2636,Z3960⟩,⟨(R u82 Z907 82),(R u34 Z1813 34),Z2869,(R Z4060 u93 93)⟩,⟨(R u82 Z1121 82),(R Z2061 u112 112),Z3111,Z4144⟩⟩,⟨⟨(R Z299 u66 66),(R u123 Z1387 123),(R u109 Z2361 109),Z3866⟩,⟨Z562,(R u63 Z1568 63),Z2693,Z4007⟩,⟨Z960,(R u109 Z1886 109),(R (R Z2934 u59 59) u185 185),Z4079⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 Z2125 34),Z3221,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1216,(R (R Z2195 u59 59) u171 171),(R u63 Z3266 63)⟩,⟨Z349,Z1428,Z2511,Z3921⟩,⟨Z722,(R u98 (R u65 Z1694 65) 98),Z2761,Z4029⟩,⟨(R u82 Z1012 82),(R Z1982 u167 167),Z3010,Z4106⟩⟩,⟨⟨(R u65 Z130 65),Z1264,Z2241,Z3491⟩,⟨(R u65 Z449 65),Z1457,(R (R Z2615 u59 59) u179 179),Z3944⟩,⟨(R u18 (R u1 Z836 1) 18),Z1768,(R u63 Z2811 63),Z4047⟩,⟨(R Z1075 u93 93),Z2028,Z3083,Z4123⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1331 82),(R u109 Z2311 109),Z3771⟩,⟨(R u79 Z539 79),Z1516,Z2652,(R Z3986 u93 93)⟩,⟨(R u82 Z914 82),(R u98 Z1829 98),Z2904,(R Z4064 u93 93)⟩,⟨Z1136,Z2067,(R u63 Z3128 63),Z4149⟩⟩,⟨⟨(R u79 Z328 79),Z1397,(R u109 Z2365 109),Z3899⟩,⟨(R u80 Z597 80),Z1617,Z2700,Z4012⟩,⟨Z965,(R u109 Z1898 109),(R u123 Z2941 123),(R Z4085 u112 112)⟩,⟨Z1186,(R u98 Z2148 98),(R (R Z3226 u125 125) u128 128),Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1224,(R u123 Z2212 123),(R u63 Z3270 63)⟩,⟨(R u80 Z388 80),Z1436,Z2538,Z3925⟩,⟨(R u79 Z761 79),(R u98 Z1731 98),Z2781,Z4033⟩,⟨Z1032,Z1997,(R u127 (R u123 Z3045 123) 127),Z4110⟩⟩,⟨⟨Z175,(R Z1287 u93 93),Z2257,Z3524⟩,⟨Z488,(R Z1471 u157 157),(R u123 Z2622 123),Z3950⟩,⟨(R u82 (R u65 Z862 65) 82),Z1779,(R u63 Z2820 63),(R Z4051 u93 93)⟩,⟨(R u18 Z1094 18),Z2041,(R (R Z3093 u59 59) u188 188),(R Z4136 u112 112)⟩⟩,⟨⟨(R u65 Z238 65),Z1341,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3813⟩,⟨(R u79 Z545 79),Z1545,Z2673,Z3994⟩,⟨Z926,(R u98 Z1839 98),(R (R Z2909 u119 119) u128 128),(R Z4070 u112 112)⟩,⟨(R Z1155 u151 151),(R u109 Z2096 109),Z3177,Z4153⟩⟩,⟨⟨Z332,Z1401,(R u63 Z2388 63),Z3903⟩,⟨Z618,(R (R Z1631 u16 16) u160 160),(R Z2724 u181 181),Z4016⟩,⟨Z970,(R u98 Z1932 98),(R u123 Z2954 123),Z4091⟩,⟨Z1191,(R u98 Z2157 98),(R u63 Z3232 63),Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1200,Z2177,(R u63 Z3239 63)⟩,⟨(R u79 Z340 79),Z1412,(R (R Z2457 u16 16) u176 176),Z3912⟩,⟨(R u109 (R u79 Z648 79) 109),(R (R Z1654 u95 95) u128 128),(R (R Z2747 u119 119) u125 125),Z4021⟩,⟨(R u82 Z998 82),(R u98 Z1943 98),Z2991,Z4096⟩⟩,⟨⟨(R u65 Z117 65),Z1231,Z2228,Z3317⟩,⟨(R u1 Z417 1),Z1443,(R u34 (R u18 Z2560 18) 34),Z3934⟩,⟨(R u80 (R u79 Z808 79) 80),(R u98 Z1739 98),Z2793,Z4038⟩,⟨Z1052,Z2011,(R u127 (R u123 Z3056 123) 127),Z4116⟩⟩,⟨⟨(R Z193 u66 66),(R u82 Z1316 82),(R Z2270 u112 112),Z3639⟩,⟨(R Z510 u66 66),Z1502,Z2630,Z3957⟩,⟨(R u82 Z902 82),Z1796,Z2829,(R Z4057 u93 93)⟩,⟨(R u82 Z1114 82),Z2056,(R u123 Z3101 123),Z4141⟩⟩,⟨⟨(R Z295 u66 66),(R u123 Z1376 123),Z2343,Z3848⟩,⟨(R u79 Z555 79),(R u63 Z1560 63),Z2690,Z4002⟩,⟨Z950,(R Z1877 u45 45),Z2922,Z4076⟩,⟨(R (R Z1177 u95 95) u119 119),(R u109 Z2109 109),(R Z3200 u190 190),Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1212,(R (R Z2191 u59 59) u171 171),(R u63 Z3246 63)⟩,⟨(R u79 Z344 79),Z1425,(R (R Z2461 u16 16) u176 176),Z3916⟩,⟨(R u109 (R u79 Z659 79) 109),(R u34 (R u1 Z1669 1) 34),(R (R Z2752 u119 119) u125 125),Z4026⟩,⟨(R u82 Z1008 82),Z1964,Z2998,Z4102⟩⟩,⟨⟨(R u65 Z127 65),Z1239,Z2235,Z3328⟩,⟨(R u65 Z441 65),Z1454,(R u98 (R u82 Z2586 82) 98),Z3938⟩,⟨(R u80 Z815 80),Z1746,Z2804,Z4044⟩,⟨(R Z1070 u93 93),Z2020,(R u127 (R u123 Z3063 123) 127),Z4120⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1325 82),(R Z2275 u112 112),Z3697⟩,⟨Z528,Z1512,(R u123 Z2640 123),Z3982⟩,⟨(R u82 Z909 82),(R u98 Z1826 98),Z2897,(R Z4061 u93 93)⟩,⟨Z1126,(R Z2062 u112 112),(R Z3123 u128 128),Z4146⟩⟩,⟨⟨Z300,(R Z1388 u95 95),(R u109 Z2362 109),Z3868⟩,⟨Z565,(R u63 Z1571 63),Z2696,Z4008⟩,⟨Z961,(R u109 Z1892 109),(R (R Z2935 u59 59) u185 185),Z4080⟩,⟨Z1182,(R u34 Z2128 34),Z3223,Z4162⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1217,(R (R Z2196 u59 59) u171 171),(R u63 Z3267 63)⟩,⟨(R (R Z378 u16 16) u136 136),Z1430,Z2513,Z3922⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 (R u65 Z1695 65) 98),Z2767,Z4030⟩,⟨Z1021,(R Z1983 u167 167),Z3012,Z4107⟩⟩,⟨⟨Z139,(R Z1282 u93 93),Z2242,Z3495⟩,⟨(R u65 Z450 65),Z1464,(R (R Z2616 u59 59) u179 179),(R Z3945 u93 93)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1769,(R u63 Z2814 63),Z4048⟩,⟨(R u18 Z1077 18),Z2029,Z3084,(R Z4133 u112 112)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1332 82),(R u109 Z2320 109),Z3774⟩,⟨Z542,Z1539,Z2655,Z3988⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1836 98),(R (R Z2906 u119 119) u128 128),Z4066⟩,⟨(R Z1151 u151 151),Z2080,(R u63 Z3135 63),Z4150⟩⟩,⟨⟨Z329,Z1398,Z2374,Z3900⟩,⟨(R u80 Z608 80),(R Z1628 u160 160),Z2704,Z4013⟩,⟨Z966,Z1901,(R u123 Z2942 123),(R Z4086 u112 112)⟩,⟨Z1187,(R u98 Z2151 98),(R (R Z3227 u125 125) u128 128),Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1226,(R u123 Z2216 123),(R u63 Z3271 63)⟩,⟨Z395,Z1438,Z2539,Z3927⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1732 98),Z2782,(R Z4034 u93 93)⟩,⟨Z1037,(R (R Z2005 u111 111) u119 119),(R u127 (R u123 Z3049 123) 127),Z4111⟩⟩,⟨⟨Z187,Z1288,Z2258,Z3613⟩,⟨Z491,(R Z1472 u157 157),Z2623,(R Z3952 u112 112)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1781,(R u63 Z2821 63),(R Z4052 u93 93)⟩,⟨(R u82 Z1103 82),Z2043,(R (R Z3094 u59 59) u188 188),(R Z4137 u112 112)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1363 u59 59) u155 155),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3820⟩,⟨Z546,Z1546,Z2678,Z3995⟩,⟨Z935,(R u98 Z1840 98),(R (R Z2910 u119 119) u128 128),Z4072⟩,⟨Z1156,(R u109 Z2097 109),Z3184,Z4154⟩⟩,⟨⟨Z333,Z1402,(R u63 Z2390 63),Z3905⟩,⟨Z624,Z1643,(R Z2726 u181 181),Z4017⟩,⟨(R u18 Z974 18),(R u98 Z1936 98),(R Z2963 u125 125),Z4092⟩,⟨Z1192,(R u98 Z2160 98),(R u63 Z3234 63),Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1202,Z2181,(R u63 Z3240 63)⟩,⟨(R u79 Z341 79),Z1413,(R (R Z2458 u16 16) u176 176),Z3913⟩,⟨(R u109 Z651 109),(R u34 (R u1 Z1663 1) 34),(R (R Z2748 u119 119) u125 125),Z4022⟩,⟨(R u82 Z999 82),(R u98 Z1948 98),Z2992,Z4098⟩⟩,⟨⟨(R u65 Z118 65),Z1234,Z2229,Z3318⟩,⟨(R u1 Z421 1),Z1444,(R u34 (R u18 Z2561 18) 34),Z3935⟩,⟨(R u80 (R u79 Z809 79) 80),(R u98 Z1740 98),Z2794,Z4039⟩,⟨Z1053,Z2013,(R u127 (R u123 Z3057 123) 127),Z4117⟩⟩,⟨⟨Z194,(R u82 Z1319 82),(R Z2271 u112 112),Z3641⟩,⟨Z512,Z1503,(R u123 Z2634 123),Z3958⟩,⟨(R u82 Z903 82),Z1799,Z2859,(R Z4058 u93 93)⟩,⟨(R u82 Z1115 82),(R Z2058 u112 112),(R u123 Z3105 123),Z4142⟩⟩,⟨⟨(R Z296 u66 66),(R u123 Z1377 123),Z2344,Z3849⟩,⟨(R u79 Z556 79),(R u63 Z1562 63),Z2691,Z4004⟩,⟨Z951,(R u109 Z1880 109),Z2929,Z4077⟩,⟨(R (R Z1179 u95 95) u119 119),Z2114,(R Z3201 u190 190),Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1213,(R Z2192 u171 171),(R (R u63 (R Z3247 u59 59) 63) u191 191)⟩,⟨Z345,Z1426,Z2488,Z3917⟩,⟨(R u80 Z700 80),(R u98 (R u65 Z1689 65) 98),Z2753,Z4027⟩,⟨(R u82 Z1009 82),(R Z1979 u167 167),Z3003,Z4103⟩⟩,⟨⟨(R u65 Z128 65),Z1247,Z2236,Z3422⟩,⟨(R u65 Z446 65),Z1455,(R u98 (R u82 Z2587 82) 98),Z3939⟩,⟨(R (R u80 Z829 80) u112 112),Z1751,Z2805,Z4045⟩,⟨(R Z1071 u93 93),Z2021,(R u123 Z3068 123),Z4121⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1328 82),(R u109 Z2307 109),Z3756⟩,⟨Z532,Z1513,(R Z2643 u119 119),Z3984⟩,⟨(R u82 Z910 82),(R u98 Z1827 98),Z2898,(R Z4062 u93 93)⟩,⟨Z1129,(R Z2063 u112 112),(R u63 Z3125 63),Z4147⟩⟩,⟨⟨Z307,Z1394,(R u109 Z2363 109),Z3895⟩,⟨Z574,Z1606,Z2697,Z4010⟩,⟨Z962,(R u109 Z1893 109),(R (R Z2938 u59 59) u185 185),Z4081⟩,⟨Z1184,(R u34 Z2134 34),(R (R Z3224 u125 125) u128 128),Z4163⟩⟩⟩,⟨⟨⟨Z88,Z1218,(R u123 Z2210 123),(R u63 Z3268 63)⟩,⟨(R (R Z379 u16 16) u136 136),Z1432,Z2525,Z3923⟩,⟨(R u80 (R u79 Z752 79) 80),(R u34 (R Z1729 u2 2) 34),Z2768,Z4031⟩,⟨Z1023,Z1988,Z3013,Z4108⟩⟩,⟨⟨Z146,(R Z1283 u93 93),Z2252,Z3496⟩,⟨(R u65 Z452 65),(R Z1469 u157 157),(R (R Z2619 u59 59) u179 179),Z3946⟩,⟨(R u18 (R u1 Z840 1) 18),Z1777,(R u63 Z2815 63),Z4049⟩,⟨(R u18 Z1083 18),Z2031,Z3085,(R Z4134 u112 112)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1334 82),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3794⟩,⟨(R u79 Z543 79),Z1541,Z2656,Z3992⟩,⟨Z917,(R u98 Z1837 98),(R (R Z2907 u119 119) u128 128),Z4067⟩,⟨(R Z1153 u151 151),(R Z2086 u45 45),(R u63 Z3137 63),Z4151⟩⟩,⟨⟨Z330,Z1399,Z2375,Z3901⟩,⟨(R u80 Z610 80),(R (R Z1629 u16 16) u160 160),(R Z2721 u181 181),Z4014⟩,⟨Z967,(R u34 Z1910 34),Z2946,Z4088⟩,⟨Z1188,(R u98 Z2152 98),(R Z3228 u125 125),Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1227,(R Z2218 u111 111),(R u63 Z3272 63)⟩,⟨(R u80 Z399 80),Z1439,Z2541,Z3928⟩,⟨(R u80 (R u79 Z804 79) 80),(R u98 Z1735 98),Z2783,Z4035⟩,⟨Z1038,(R (R Z2008 u111 111) u119 119),(R u127 (R u123 Z3050 123) 127),Z4112⟩⟩,⟨⟨(R Z188 u66 66),(R u18 Z1297 18),Z2259,Z3632⟩,⟨Z498,(R Z1473 u157 157),Z2624,Z3954⟩,⟨(R u82 (R u65 Z866 65) 82),Z1789,(R u63 Z2823 63),(R Z4053 u93 93)⟩,⟨(R u82 Z1107 82),Z2044,(R (R Z3096 u59 59) u188 188),(R Z4138 u112 112)⟩⟩,⟨⟨Z244,(R (R Z1364 u59 59) u155 155),Z2329,Z3823⟩,⟨Z547,(R Z1547 u93 93),Z2679,Z3996⟩,⟨Z937,(R u98 Z1841 98),(R Z2911 u128 128),Z4073⟩,⟨Z1158,(R u109 Z2102 109),Z3194,Z4155⟩⟩,⟨⟨(R u79 Z334 79),Z1403,(R u63 Z2399 63),Z3906⟩,⟨Z626,(R u80 Z1644 80),Z2732,(R Z4018 u93 93)⟩,⟨(R u18 Z981 18),(R u98 Z1937 98),Z2965,Z4093⟩,⟨Z1196,Z2166,(R u63 Z3235 63),Z1196⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
