import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2574520 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 14362124374) (lf 155659) (lf 155659)) (lf 132503030849681) (lf 1761367) (lf 3309861)) (node (lf 5570256915) (lf 106115288719541) (lf 1008927826794610844) (lf 3514795)) (node (lf 15100797081) (lf 1679561) (lf 15839543466) (lf 100065759117336)) (node (lf 11879653513) (lf 44535523106831) (lf 1693419988130267192) (lf 117659421818926))) (node (node (node (lf 11342651529) (lf 16107044965) (lf 11342651529) (lf 11342651529)) (lf 4094074931) (lf 53332287348809) (lf 3359031)) (node (lf 118208171548823) (lf 4094124083) (lf 133056343867619) (lf 3309933)) (node (lf 1008911880251736216) (lf 14430052551) (lf 62129722695729) (lf 100066027552796)) (node (lf 3020251149) (lf 62127843434513) (lf 8389566557) (lf 15369420854))) (node (node (node (lf 1171471) (lf 16241361010) (lf 1171471) (lf 1171471)) (lf 16443154581) (lf 136903762043081) (lf 3227973)) (node (lf 32437673631771) (lf 68723839311931) (lf 1612345298024710182) (lf 3506553)) (node (lf 1876141) (lf 14027399367) (lf 7852679251) (lf 100066161770526)) (node (lf 1433647) (lf 123709085524113) (lf 3162371) (lf 136351925076026))) (node (node (lf 13892968591) (lf 100617260679318) (lf 14765670554) (lf 3162451)) (node (lf 1302559) (lf 1441187618913452080) (lf 108807751456828358694338600) (lf 95667175669776)) (node (lf 12282355879) (lf 6241755211) (lf 66528306159701) (lf 12482723875)) (node (lf 35737416622121) (lf 5973385299) (lf 3178773) (lf 827459)))) (node (node (node (node (lf 1237129) (lf 133055269191766) (lf 1237129) (lf 1237129)) (lf 1466419) (lf 1540279456911474710) (lf 3162411)) (node (lf 1237015) (lf 106115288719513) (lf 193520556802136) (lf 3309923)) (node (lf 10537345169) (lf 1876173) (lf 1941613) (lf 113259898847256)) (node (lf 8560118009301034123400) (lf 1504245711217672206) (lf 16712114393) (lf 126455514972206))) (node (node (node (lf 2885804043) (lf 16643981413) (lf 2885804043) (lf 2885804043)) (lf 7852204085) (lf 66526426882073) (lf 3522871)) (node (lf 12282224791) (lf 3959840795) (lf 958565) (lf 3441009)) (node (lf 352291) (lf 15503843527) (lf 1657386792527724592) (lf 113260167282716)) (node (lf 7315267629) (lf 123709085573325) (lf 8389369917) (lf 136351656640566))) (node (node (lf 43433863553039) (lf 1396146674501828630) (lf 136903762026649) (lf 3211591)) (node (lf 10671595675) (lf 35738221912093) (lf 127558852821158) (lf 3219847)) (node (lf 30239724216359) (lf 15638077641) (lf 7718199347) (lf 113260301500446)) (node (lf 1360113478899417102) (lf 8855446076609906933904) (lf 3293443) (lf 117660629778496))) (node (node (lf 10035389090457605750796) (lf 66524279136309) (lf 1810525) (lf 3359063)) (node (lf 157232243359758) (lf 1441187618913452080) (lf 132506789404841) (lf 9664225296)) (node (lf 1384489) (lf 5436448781) (lf 66528305913909) (lf 14362001443)) (node (lf 62125695688721) (lf 7852466261) (lf 3391773) (lf 16643981379)))) (node (node (node (node (lf 1368207) (lf 15369764960) (lf 1368207) (lf 1368207)) (lf 133602945179827) (lf 972895731106496662) (lf 3359023)) (node (lf 47830836387863) (lf 136901614297241) (lf 15101305041) (lf 3457383)) (node (lf 15100780689) (lf 56630151028807) (lf 13429734148748914294828) (lf 126454038577176)) (node (lf 102816082665643) (lf 113813011087502) (lf 16711884985) (lf 11677958190))) (node (node (node (lf 5033517067) (lf 131956831289446) (lf 5033517067) (lf 5033517067)) (lf 12416622771) (lf 53332287234073) (lf 3408193)) (node (lf 1253401) (lf 103366643826858) (lf 2007269) (lf 3539313)) (node (lf 434217) (lf 5436416071) (lf 16175177937) (lf 15369207836)) (node (lf 11611234445) (lf 132505178595529) (lf 14020088509751603462204) (lf 113262180548666))) (node (node (lf 43433863667727) (lf 101717107957911) (lf 9150593986187843240136) (lf 3293515)) (node (lf 1286173) (lf 106115557187765) (lf 66528037642343) (lf 3375485)) (node (lf 10846928735012546469922) (lf 1663051) (lf 134706483585203) (lf 15369224222)) (node (lf 97318524477583) (lf 47834460741651) (lf 3482023) (lf 126456722931776))) (node (node (lf 1543675923) (lf 31339772715033) (lf 53332555702301) (lf 3539287)) (node (lf 10671579279) (lf 1581241) (lf 8855486620552901755048) (lf 126453501706256)) (node (lf 3825606697) (lf 14832738507) (lf 134706483601589) (lf 16241279011)) (node (lf 106114751783085) (lf 14832804051) (lf 3440927) (lf 13825253454)))) (node (node (node (node (lf 1630375) (lf 136354475212896) (lf 1630375) (lf 1630375)) (lf 133053122248883) (lf 118211594469526) (lf 3522863)) (node (lf 47832446984211) (lf 7084382990303170461848) (lf 1859683) (lf 3211625)) (node (lf 15101075609) (lf 12027736550504451858498) (lf 15906480301) (lf 10201563160)) (node (lf 102266259734699) (lf 53331750412361) (lf 1024059) (lf 113261912113206))) (node (node (node (lf 112711552868493) (lf 133057014022256) (lf 112711552868493) (lf 112711552868493)) (lf 12685090997) (lf 119311441764505) (lf 3522881)) (node (lf 7969822186296669536392) (lf 1548349) (lf 57731273252903) (lf 3375481)) (node (lf 1417385) (lf 5973352521) (lf 16174948529) (lf 136349911810076)) (node (lf 12684992653) (lf 132505178595473) (lf 1974497) (lf 15369453626))) (node (node (lf 96217938927759) (lf 101167352135846) (lf 14832787611) (lf 3440975)) (node (lf 10478164998020038606868) (lf 103916399599773) (lf 66527500754985) (lf 3383707)) (node (lf 127005338443943) (lf 1679563) (lf 134156727763122) (lf 136350046027806)) (node (lf 96218677297294) (lf 16309199059) (lf 3326217) (lf 12885917760))) (node (node (lf 1812127763) (lf 66524816023605) (lf 15101305037) (lf 3408225)) (node (lf 12953313437) (lf 680003) (lf 15906660523) (lf 9664692240)) (node (lf 11879653543) (lf 15906611405) (lf 66528306077753) (lf 102266258800686)) (node (lf 97318524493969) (lf 16443449557) (lf 3178789) (lf 133054732320846))))) (node (node (node (node (node (lf 548875) (lf 15369683030) (lf 548875) (lf 548875)) (lf 132503030833297) (lf 48934106587159) (lf 3326245)) (node (lf 5570453523) (lf 101717107974297) (lf 1843297) (lf 3539297)) (node (lf 12953313425) (lf 1745097) (lf 15839346858) (lf 102264782405656)) (node (lf 15637815465) (lf 1504246261309063238) (lf 1693419988130136120) (lf 123156980039726))) (node (node (node (lf 13490135177) (lf 16108003440) (lf 13490135177) (lf 13490135177)) (lf 7852171315) (lf 66526963769431) (lf 3424567)) (node (lf 12282175639) (lf 4094124075) (lf 827491) (lf 3342701)) (node (lf 1008911880251736208) (lf 15503794375) (lf 62129722499121) (lf 102265050841116)) (node (lf 7315234859) (lf 62128917192781) (lf 8389566525) (lf 126456051843126))) (node (node (node (lf 17043571204107) (lf 16644014200) (lf 17043571204107) (lf 17043571204107)) (lf 1499191) (lf 119311441666201) (lf 3260741)) (node (lf 32437673615379) (lf 68723570860061) (lf 128108608643271) (lf 3539321)) (node (lf 1876149) (lf 14564270279) (lf 7852679219) (lf 102265185058846)) (node (lf 26941189316623) (lf 132505178546321) (lf 3187075) (lf 12483264570))) (node (node (lf 113811198828687) (lf 1515577) (lf 14765605018) (lf 3277139)) (node (lf 17044242358287) (lf 175926223011896) (lf 108807751488355205353373736) (lf 100065222246416)) (node (lf 127005875364007) (lf 7315497035) (lf 66528306159669) (lf 12885426211)) (node (lf 62125695688745) (lf 7852433491) (lf 3424537) (lf 15435874371)))) (node (node (node (node (lf 1368201) (lf 136353804124246) (lf 1368201) (lf 1368201)) (lf 63225610018867) (lf 1540279456911376406) (lf 3244331)) (node (lf 17044108140563) (lf 136902151184567) (lf 193520556802128) (lf 3342691)) (node (lf 12953297049) (lf 125358554317000) (lf 68727060930637) (lf 117657945423896)) (node (lf 1400875) (lf 114363102478534) (lf 16712114361) (lf 131953073193006))) (node (node (node (lf 5033287691) (lf 16644874360) (lf 5033287691) (lf 5033287691)) (lf 4094074901) (lf 66526963769429) (lf 3277117)) (node (lf 14429708439) (lf 3959775259) (lf 1876195) (lf 3457393)) (node (lf 417827) (lf 15503909063) (lf 1657386792259289136) (lf 117658213859356)) (node (lf 7315365933) (lf 132505178595533) (lf 68727329366077) (lf 12214829110))) (node (node (lf 25840603750411) (lf 1396146674501730326) (lf 136904298930377) (lf 3227975)) (node (lf 12550643867) (lf 68723839311917) (lf 127558852591782) (lf 3277179)) (node (lf 56628003282983) (lf 15638143177) (lf 63228563054643) (lf 117658348077086)) (node (lf 1360113478899384334) (lf 8855446076609772716176) (lf 3326211) (lf 123158187999296))) (node (node (lf 10035389090457605750792) (lf 35737953558569) (lf 68725987057749) (lf 3424599)) (node (lf 157232243326990) (lf 12953559225) (lf 136904835915977) (lf 113259361976336)) (node (lf 3288670247) (lf 7315628109) (lf 112434676543674628493180980) (lf 15033172003)) (node (lf 62126769446957) (lf 5973385237) (lf 3522845) (lf 1015875)))) (node (node (node (node (lf 1630351) (lf 126458870415456) (lf 1630351) (lf 1630351)) (lf 133603213615283) (lf 118761685926038) (lf 3440943)) (node (lf 47832447000599) (lf 136901614280857) (lf 1843421) (lf 3506535)) (node (lf 15101075613) (lf 56630687899719) (lf 13429788191944442740780) (lf 131951596797976)) (node (lf 11745468587) (lf 1712209) (lf 136904835801273) (lf 102266795671606))) (node (node (node (lf 42333143965709) (lf 133056342933606) (lf 42333143965709) (lf 42333143965709)) (lf 12685058227) (lf 66526963769369) (lf 3440961)) (node (lf 10330573028832560988180) (lf 103366643826842) (lf 1892455) (lf 3178869)) (node (lf 434221) (lf 5973286983) (lf 16175177905) (lf 126454307012636)) (node (lf 15906218155) (lf 114912858284177) (lf 2040049) (lf 117660227125306))) (node (node (lf 10671497359) (lf 101717107859607) (lf 8265118743802991411352) (lf 3342667)) (node (lf 33537051025429) (lf 106115557187757) (lf 62129454243913) (lf 3391869)) (node (lf 10847144912192706764834) (lf 1486229663507824650) (lf 133605898215603) (lf 126454441230366)) (node (lf 96768768688294) (lf 12470512450370236071954) (lf 3514795) (lf 131954281152576))) (node (node (lf 1812111379) (lf 66524279136297) (lf 68725987057693) (lf 3244381)) (node (lf 87421510402190) (lf 1581233) (lf 9150634525732254580904) (lf 131951059927056)) (node (lf 3288670217) (lf 15906480331) (lf 1117027413064843444) (lf 16643981347)) (node (lf 97318524526737) (lf 16443416787) (lf 3473695) (lf 15369617486)))) (node (node (node (node (lf 891803995751956616) (lf 15033401440) (lf 891803995751956616) (lf 891803995751956616)) (lf 133053390684339) (lf 1777753) (lf 3277107)) (node (lf 47832447049751) (lf 9150449853405433594024) (lf 13060754226330580041762) (lf 3309929)) (node (lf 15101075601) (lf 118211393167559) (lf 132507057627309) (lf 86871887822876)) (node (lf 1417261) (lf 62127843434569) (lf 942139) (lf 117659958689846))) (node (node (node (lf 112711552966797) (lf 136355548954736) (lf 112711552966797) (lf 112711552966797)) (lf 16443187381) (lf 123709622509769) (lf 3547567)) (node (lf 1269787) (lf 35738222026805) (lf 1612345848116297798) (lf 3424633)) (node (lf 1482921) (lf 7047094345) (lf 1085497268139327664) (lf 10469998620)) (node (lf 15906349229) (lf 123709085556881) (lf 1974465) (lf 126456320278586))) (node (node (lf 113811198713999) (lf 101167352135830) (lf 14832722075) (lf 3457359)) (node (lf 10478164998020038606860) (lf 864795044384964764) (lf 66528037642313) (lf 83572547584016)) (node (lf 12282306727) (lf 1695947) (lf 133605831098546) (lf 10604216350)) (node (lf 1450033) (lf 16309215443) (lf 3457297) (lf 13825065027))) (node (node (lf 3422740499) (lf 35737953443865) (lf 15101304989) (lf 3440993)) (node (lf 15100797085) (lf 811075) (lf 15906463915) (lf 85772107743256)) (node (lf 12416524455) (lf 15906480269) (lf 66528305946681) (lf 105564793733166)) (node (lf 132503030849705) (lf 16443482325) (lf 3195173) (lf 136353267253326))))) (node (node (node (node (node (lf 1161964990027153418) (lf 126458199326806) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 132503030800529) (lf 48934106488855) (lf 3162407)) (node (lf 10182981059645553156114) (lf 136901614297269) (lf 53332555800657) (lf 3162467)) (node (lf 15100797073) (lf 1876169) (lf 129757540335786) (lf 105563317338136)) (node (lf 15637881001) (lf 1504246261309063182) (lf 1693419987324829752) (lf 11677769774))) (node (node (node (lf 92919001391241) (lf 16241279077) (lf 92919001391241) (lf 92919001391241)) (lf 4094107701) (lf 53332287348761) (lf 3473719)) (node (lf 14429659287) (lf 4094124059) (lf 860261) (lf 3285391)) (node (lf 1008911880117485712) (lf 127008023109831) (lf 1657386792527921232) (lf 105563585773596)) (node (lf 4094042157) (lf 62128917192777) (lf 8389501021) (lf 131953610063926))) (node (node (lf 25840603766799) (lf 31339772698647) (lf 136903762043033) (lf 3293509)) (node (lf 32437673615371) (lf 35738221977629) (lf 128108608643239) (lf 3162491)) (node (lf 125356406571176) (lf 15638012103) (lf 64329148424243) (lf 105563719991326)) (node (lf 11142049619144025096206) (lf 8265082710607389065360) (lf 3227907) (lf 12885450816))) (node (node (lf 927837191354318991) (lf 35737953558581) (lf 120960373571738) (lf 3293523)) (node (lf 1288046537603203086) (lf 175926223011888) (lf 136905372803303) (lf 102264245534736)) (node (lf 15503581351) (lf 5167996941) (lf 68727597867093) (lf 548899)) (node (lf 35737416622097) (lf 5704933397) (lf 3522841) (lf 16107044931)))) (node (node (node (node (lf 1630345) (lf 14362312790) (lf 1630345) (lf 1630345)) (lf 92487031319405306755432466) (lf 1540278906820018198) (lf 3309867)) (node (lf 30238247673875) (lf 101717107875993) (lf 193520556769360) (lf 3359079)) (node (lf 15100780697) (lf 1630279) (lf 68727060930605) (lf 123155503644696)) (node (lf 25841543503883) (lf 114363102478478) (lf 16712016089) (lf 133052584837166))) (node (node (node (lf 2885902347) (lf 1015909) (lf 2885902347) (lf 2885902347)) (lf 7852236853) (lf 53332287332377) (lf 3350935)) (node (lf 118209782210711) (lf 103916399583387) (lf 1908965) (lf 3482023)) (node (lf 811043) (lf 1035945575865450695) (lf 13577312604388730732592) (lf 123155772080156)) (node (lf 11879686315) (lf 114912858316945) (lf 68727329235005) (lf 105565599039546))) (node (node (lf 43432789794827) (lf 1396146124410372118) (lf 136904298930329) (lf 3162443)) (node (lf 12550660251) (lf 68723839311901) (lf 127008761233574) (lf 3309947)) (node (lf 56628540153895) (lf 15638012041) (lf 134706483716307) (lf 123155906297886)) (node (lf 1360112928808026126) (lf 1728595) (lf 3350935) (lf 12885729344))) (node (node (lf 11879456911) (lf 35737953558553) (lf 53332555767837) (lf 3473751)) (node (lf 1288046537603203086) (lf 12953559217) (lf 136904835915945) (lf 117657408552976)) (node (lf 3825541159) (lf 100344827939109294114947084) (lf 136905641320661) (lf 15435874339)) (node (lf 62126769446953) (lf 7852499029) (lf 3359007) (lf 117661569302606)))) (node (node (node (node (lf 1368215) (lf 131956428636256) (lf 1368215) (lf 1368215)) (lf 133603213631667) (lf 972895731106496662) (lf 3457327)) (node (lf 30238650327059) (lf 136902151184537) (lf 1843417) (lf 3539303)) (node (lf 12953264273) (lf 56630687948871) (lf 16175177933) (lf 133051108442136)) (node (lf 12550774955) (lf 53331750412365) (lf 1121530463204868280) (lf 105565330604086))) (node (node (node (lf 42334217707533) (lf 136354877866086) (lf 42334217707533) (lf 42334217707533)) (lf 12148170901) (lf 123709622509781) (lf 3473729)) (node (lf 10330573028832560988168) (lf 103366643761306) (lf 57731273482311) (lf 3309941)) (node (lf 827437) (lf 7047028807) (lf 16175145169) (lf 131951865233436)) (node (lf 12685025453) (lf 132506252353743) (lf 2040033) (lf 123157785346106))) (node (node (lf 11745239183) (lf 100617327796375) (lf 9150593986187708924056) (lf 3457357)) (node (lf 51129237069837) (lf 106115557187741) (lf 62129454243881) (lf 3416479)) (node (lf 100617059377319) (lf 13893214411) (lf 134156727894226) (lf 131951999451166)) (node (lf 96768768688270) (lf 14430150867) (lf 3547567) (lf 133053792796736))) (node (node (lf 3422724115) (lf 66524279136281) (lf 12839492372788570325020) (lf 3318163)) (node (lf 10671595673) (lf 581699) (lf 9150666052578913616040) (lf 133050571571216)) (node (lf 7046832169) (lf 14832771277) (lf 2039929) (lf 1015843)) (node (lf 132503030849709) (lf 14295916693) (lf 3490079) (lf 126457662455886)))) (node (node (node (node (lf 1188989886728962057) (lf 15435874405) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 1482805) (lf 53332287348821) (lf 3309875)) (node (lf 10671562903) (lf 9150449853405299277976) (lf 13060808269526108487714) (lf 3342697)) (node (lf 864778000343957648) (lf 13893181639) (lf 1080994217999302828) (lf 10469269532)) (node (lf 3288703019) (lf 62128917192783) (lf 207816020082746) (lf 123157516910646))) (node (node (node (lf 94568470151309) (lf 16107143280) (lf 94568470151309) (lf 94568470151309)) (lf 12685058197) (lf 136904298930391) (lf 3178821)) (node (lf 17044376608787) (lf 35738222026797) (lf 1612345848116297766) (lf 3449251)) (node (lf 1876137) (lf 7047159881) (lf 1990771) (lf 10603487262)) (node (lf 15906218125) (lf 132505178579089) (lf 1843393) (lf 131953878499386))) (node (node (lf 11745353871) (lf 828762948696850582) (lf 14161633435) (lf 3490127)) (node (lf 10537361557) (lf 1581121) (lf 66528037642281) (lf 85771570872336)) (node (lf 127005875314855) (lf 1679437) (lf 2007157) (lf 11677319203)) (node (lf 35737416622125) (lf 133055269994707) (lf 3490065) (lf 14362001475))) (node (node (lf 5570224147) (lf 66524816023593) (lf 14832803997) (lf 3473761)) (node (lf 10671562897) (lf 696397) (lf 15235375275) (lf 86871619387416)) (node (lf 15637749927) (lf 8707854109071898132620) (lf 66527500640313) (lf 11677491246)) (node (lf 106114751783057) (lf 14832803989) (lf 3227941) (lf 13825441870))))) (node (node (node (node (node (lf 1171593) (lf 131955757547606) (lf 1171593) (lf 1171593)) (lf 8855301943827363070096) (lf 1540279456911474758) (lf 3309863)) (node (lf 116560313417877) (lf 106115288719529) (lf 1585320401323098192) (lf 3260771)) (node (lf 15101075615) (lf 1745101) (lf 15168258218) (lf 10201096216)) (node (lf 15637749897) (lf 1504246261309030414) (lf 16712114409) (lf 15369355310))) (node (node (node (lf 1812062219) (lf 16242221170) (lf 1812062219) (lf 1812062219)) (lf 3825639445) (lf 66526426882121) (lf 3506487)) (node (lf 118209782161559) (lf 3959840811) (lf 893029) (lf 3375473)) (node (lf 319523) (lf 14430101703) (lf 1657386792527921200) (lf 10469531676)) (node (lf 3288702989) (lf 62128917192721) (lf 8389500989) (lf 133053121708086))) (node (node (lf 43432789811215) (lf 1396146674501828646) (lf 136904298930389) (lf 3342661)) (node (lf 10404224881745549475850) (lf 68723839311925) (lf 127558852821190) (lf 3187075)) (node (lf 1368103) (lf 14564335817) (lf 7718330419) (lf 10603749406)) (node (lf 1360113478899417126) (lf 8855446076609906966672) (lf 3285391) (lf 113262583201856))) (node (node (lf 1187857) (lf 31339772813337) (lf 14094516378) (lf 3342675)) (node (lf 157232243359766) (lf 175926222979120) (lf 132506789404873) (lf 105562780467216)) (node (lf 15503646887) (lf 7315529805) (lf 68727597867061) (lf 13825064995)) (node (lf 62126769446959) (lf 6241853525) (lf 3244315) (lf 16241279043)))) (node (node (node (node (lf 1237135) (lf 15033213024) (lf 1237135) (lf 1237135)) (lf 102816619602099) (lf 118761685926086) (lf 3326251)) (node (lf 30238650343447) (lf 136901614297257) (lf 15101305049) (lf 3424615)) (node (lf 12953297041) (lf 47834058006599) (lf 68726792233005) (lf 15369175064)) (node (lf 10994520700901422022666) (lf 114363102445710) (lf 16712016057) (lf 136351119769646))) (node (node (node (lf 5033385995) (lf 1876092) (lf 5033385995) (lf 5033385995)) (lf 7852171285) (lf 66526963769417) (lf 3375425)) (node (lf 14429905047) (lf 102816351084699) (lf 1941733) (lf 3506545)) (node (lf 368681) (lf 1646665) (lf 16175177961) (lf 10469810204)) (node (lf 12684992683) (lf 123709085573321) (lf 68726792364093) (lf 12482797626))) (node (node (lf 43433863536651) (lf 101717107957927) (lf 136903761928345) (lf 3244363)) (node (lf 102265185861787) (lf 95509714816837451367415836) (lf 1908841) (lf 3342715)) (node (lf 56628540203047) (lf 8560262142083443769480) (lf 134706483716275) (lf 10604027934)) (node (lf 97318524510375) (lf 63227757764691) (lf 3449251) (lf 15369502784))) (node (node (lf 7674638247921714299016) (lf 66524816023607) (lf 68725987057741) (lf 3490135)) (node (lf 10671579287) (lf 1581245) (lf 9150666052579048063144) (lf 123154966773776)) (node (lf 2751782921) (lf 14027432139) (lf 136905641320629) (lf 16107044899)) (node (lf 62126769446929) (lf 14564368595) (lf 3408159) (lf 123159127523406)))) (node (node (node (node (lf 1630359) (lf 133055940280416) (lf 1630359) (lf 1630359)) (lf 102266796671155) (lf 118761685827734) (lf 3506479)) (node (lf 47830836371475) (lf 136901614182553) (lf 1843409) (lf 3178857)) (node (lf 15100747921) (lf 12027664488512367419458) (lf 16175177901) (lf 136349643374616)) (node (lf 12550791339) (lf 62127843434573) (lf 1024115) (lf 12214362166))) (node (node (node (lf 95118293082253) (lf 15436054630) (lf 95118293082253) (lf 95118293082253)) (lf 16443154611) (lf 136903762043093) (lf 3506497)) (node (lf 14564139161) (lf 102816283967642) (lf 57731273482279) (lf 3252619)) (node (lf 10773348927599370633250) (lf 4899528713) (lf 16175145137) (lf 133051376877596)) (node (lf 15906250925) (lf 123709085573265) (lf 2040001) (lf 12483076154))) (node (node (lf 13892722831) (lf 828762948696850582) (lf 14832787659) (lf 3359055)) (node (lf 51131384569877) (lf 103916399665309) (lf 66527500755017) (lf 3506557)) (node (lf 11745435815) (lf 13893214411) (lf 134156727894194) (lf 133051511095326)) (node (lf 96768768655502) (lf 133605092925651) (lf 3383707) (lf 136352327729216))) (node (node (lf 5570207763) (lf 35737953542169) (lf 15101305045) (lf 3375457)) (node (lf 10671595665) (lf 614467) (lf 15906660555) (lf 136349106503696)) (node (lf 7046897705) (lf 15906513101) (lf 66528306077785) (lf 100067235512366)) (node (lf 106114751783081) (lf 14832836821) (lf 3522847) (lf 131955220676686)))) (node (node (node (node (lf 10268844169) (lf 15436914790) (lf 10268844169) (lf 10268844169)) (lf 3825639475) (lf 66526426882133) (lf 3326259)) (node (lf 100615985504407) (lf 1531963) (lf 16309346531) (lf 3244397)) (node (lf 1008893188419813520) (lf 127008023060679) (lf 1974385) (lf 95667980976156)) (node (lf 4094009387) (lf 53331750412305) (lf 8389566573) (lf 12214640694))) (node (node (node (lf 112161730035853) (lf 136355683172466) (lf 112161730035853) (lf 112161730035853)) (lf 16443220149) (lf 123709622509721) (lf 3195205)) (node (lf 17044376608779) (lf 35738222026781) (lf 1612345848116068390) (lf 3473785)) (node (lf 1482925) (lf 5973286921) (lf 7852679267) (lf 95668115193886)) (node (lf 8707709976289488486540) (lf 132506252353737) (lf 136355549806784) (lf 133053390143546))) (node (node (lf 13892837519) (lf 101167352037526) (lf 14765670602) (lf 3539279)) (node (lf 121506572230805) (lf 35738222010417) (lf 108807456308923179341512744) (lf 86871082516496)) (node (lf 15503532199) (lf 5436448843) (lf 68727597867123) (lf 12214255651)) (node (lf 62125695688749) (lf 1744981) (lf 3522833) (lf 15033172035))) (node (node (lf 3422773267) (lf 66524816023577) (lf 14832738461) (lf 3490145)) (node (lf 12953313433) (lf 11953940565911115726914) (lf 15839543498) (lf 95667712540696)) (node (lf 12416589993) (lf 1695823) (lf 1693419988130267224) (lf 113261375242286)) (node (lf 132504104607919) (lf 16443416725) (lf 3260709) (lf 123159664394326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e0a422c3db081d 0x144a423c6ef03d2 0x212e1b38849894e 0x21360f481ef0ef5) (w 0x213437081e70dcd 0x21461ce8382909f 0xe32429c3470615 0x14aa42ac3910682)) (q (w 0x1140e44857909e 0x216e36c868c90b3 0x1b642f6485d8c5e 0x39c430c62f10bf) (w 0x219635e861290c7 0x13040e388678d1e 0x134440c4869829e 0x1b64317486b9026))) (q (q (w 0x21be43082e490db 0x16c438c3ad0719 0x21d62ea863890e7 0x1af42f8487785ce) (w 0x174c31b48798d1e 0xaca43dc5f505ce 0x1af435d487d8176 0x1aa2440c63310ff)) (q (w 0x1152441c6bb0d7a 0x127c2634885868e 0x2226221830a910f 0x1ae2445c6d90c21) (w 0x1af433d488d90be 0x1234448c6bb111f 0x15fa44ac5831127 0x217c33b489789a2)))) (q (q (q (w 0x123444dc0eb1133 0x227e36c86b8913b 0x22862e786bb0b05 0x1232451c6d90ced) (w 0x216c35c48a59132 0x191433a8600914f 0x22ae17f88a9826e 0x22b62c1888105cd)) (q (w 0x39a457c5d10d21 0x21b430848b1914a 0x22ce44f862090db 0x117a45ac2470b02) (w 0x5f427a48b786b6 0x22ee1ed845e9173 0xe3c45ec36f10a5 0x230636c86a6917f))) (q (q (w 0x230e1d683b30615 0x17da462c6770919 0x1adc34f48c78baa 0x144e09b85130bfa) (w 0x7622eec6810bb9 0x53c0e348c9832e 0x233644586a69197 0xac2467c0bb0569)) (q (w 0x79c17348d1842a 0x185435685f291a7 0x235e186839091ab 0x236639f81970e85) (w 0x105a46dc3a70919 0x22fc1c848dd814a 0x132c0c28258917f 0x134442b48df82ba))))) (q (q (q (q (w 0x23860b284ca90af 0x3ca471c3b7071d 0x9bc12348e5815a 0x23a611d857291cf) (w 0x23ae1a08347082d 0x1a3629288c10d19 0x3a2476c8830a4d 0xae443e48ef91aa)) (q (w 0x18bc2f982e301d2 0x184430a85d70ba2 0x21f604780ea8c23 0x1ca2478c231042d) (w 0x18540e548f386b6 0x3ac2f988f58ba2 0x23e60b184c891ef 0x23ee172886101d5))) (q (q (w 0x18dc47ec6810cfd 0xb94480c48b11ff 0x2416356865a9207 0x185c483c6810cb9) (w 0x242e2e786229213 0x18c2486c8990915 0x191a487c6d30daa 0x244630182ff0b9a)) (q (w 0xe2a489c3af0615 0x11e44894915864a 0x222621c88889227 0x185248bc8ff05c9) (w 0x23d431a46158ba2 0x24661d4830a91eb 0x160a48dc6d90c41 0x21d4172491d9102)))) (q (q (q (w 0x248648d862e923f 0x174c31349238496 0x249e2fa824b124b 0x17c4494c6bd0cd5) (w 0x19a2496c40b1257 0x24c635c892f8db2 0x17b629588c10bd9 0x1ac2499c90b0be1)) (q (w 0x18e449ac52b0baa 0x17d4492824c8c73 0x17562ea8618926f 0x24a432c49398396) (w 0x24f61c3840b1277 0x1f243cd826f1015 0x25060b18260927f 0x1e743cd84230f51))) (q (q (w 0x251649786769287 0x1b4a4a3c48b0816 0x174c2fa46d38daa 0x1f2c13788188beb) (w 0x19fc24549498f3a 0x171c30d45d38ba6 0x5122e3c5ff041a 0x18f417f494b9006)) (q (w 0x253e4178144929b 0x173609b85cd0c05 0x180e17f82271151 0x155a454c657070d) (w 0x254e25589518962 0x25560e5888b0ced 0x74a4abc0cd01e5 0x175c4544959832e)))))) (q (q (q (q (q (w 0x22a60cb85028baf 0x122c2ebc5d70ced 0x257603180f292b7 0xb924afc49f0a01) (w 0x1b6432b496191ea 0x3924b2c67712c7 0x139441e40e59266 0x24142f94967906e)) (q (w 0x19b24b5c38712d3 0x2194311496d915e 0x1dfc4b580ea8c47 0x24b407548658e7e) (w 0x25be35e865892d7 0x24f63a5893d0e91 0x1d0a4b8c1630995 0x165c2cc8757042a))) (q (q (w 0xafc39d49738eb6 0xb343c849758582 0x134425f49778e3e 0x25ee43d80ea92f3) (w 0x196c20583870fd9 0x17cc2e785d10cd6 0x173e49e80eb0be2 0x37e1fe80df010d)) (q (w 0x15521fec235010d 0x14ea49ec4ab0962 0x1aaa28dc3ab0a36 0x108c3c7497d8ba2) (w 0x139c1a7497f8f02 0x6bc0dd85029303 0xc0c18383ca9307 0x261e194838e930b)))) (q (q (q (w 0x119a4c4c1e505cd 0x26361a8898b879a 0xc2a4c7c8890821 0xc9c1c8499187aa) (w 0x8c411c82b29327 0x265e15987b2932b 0x17024ccc6230399 0x4dc00285f90d8e)) (q (w 0x267626785809337 0x1c324cfc4330b05 0x20644a480ff04ea 0x21b417249a18486) (w 0x170400249a38392 0x5c1c745c18b86 0x92c45985848b87 0x269e1f88480934b))) (q (q (w 0x1c5a4d4c2b905c5 0x1dea4d5c26d04de 0x11824d6c77704de 0xec418549af819a) (w 0x26ce13a85829363 0x13024cfc275133d 0x12ac25049b5829e 0x26de1ad83908943)) (q (w 0x26e6173892111cd 0x26ee1d381e90a55 0x14ac460c8c10cad 0x1aac2e88634937b) (w 0x1d124dfc2e70ba3 0x1040e449c184de 0x271649082489387 0x39412449c785c6))))) (q (q (q (q (w 0x752072c275011e 0x7524e4c1af036a 0xf6422f49cb82f2 0x273e0fc806e939b) (w 0xada466c8cd0391 0x1b1c33049d1819a 0x19324e9c63d0cc3 0x11dc489464d8d8e)) (q (w 0x27561ad84669227 0x1bca4ebc4cf0b09 0x79c4ecc78b03ca 0x213c4ec49db8382) (w 0x277624b838e93b3 0x3ca4efc2750fad 0xf6c23349e1802a 0x279635e868e93c7))) (q (q (w 0x118a4f3c3250721 0x11e418549e988f2 0x27b623c845e93d7 0x1062161c2c30e49) (w 0x27c600a89ef8032 0x104c4f9c3f70615 0xe324fac37511d6 0xc6c1c549f780c6)) (q (w 0x27ee02f87c693f3 0x118244fc89f0cad 0x4fc10349fd86e2 0x10d421d830a93ff) (w 0x280e19384189403 0xc2a502c623038d 0x125420b4a078896 0x282609c829c892b)))) (q (q (q (w 0x27aa505c05f0721 0x10a42c14a0d88ee 0x284610381d6941f 0x2462509c209056d) (w 0x23342944919875e 0x186649a8618919b 0x15ca49ac90b0491 0x12642ab4a15847e)) (q (w 0x286610a8260942f 0x1c4250dc215056d 0x245c2444a1d829e 0x288634086ae943f) (w 0x104a511ca190eed 0x222446e4a2587b6 0x11841fd855491bb 0xd6c1c54a2787b2))) (q (q (w 0x1dfc515c9191453 0x1e1c24f8789062a 0x11ec2304a2d861a 0xb8c07389770176) (w 0x1222517c6330be2 0xd0c2094a31884a 0x24841734a338832 0x1dec3c789ad0492)) (q (w 0x171c09b4a358eee 0x28de11185430b8f 0x28e6073892b0811 0x11a407388990911) (w 0xf6c4f1845f0176 0x27f64fe84669477 0x156a51ec09101cd 0xd042654a3f842a))))))) (q (q (q (q (q (q (w 0x127c2aa4a418692 0x92449980ea9487 0x291e16682e2948b 0xaca48ec91d05c5) (w 0x25942434a49819a 0x29364a2848c9497 0x13540a84a4f8816 0x281a528c4c10976)) (q (w 0x8fc1584a07888e 0x22940744a53846e 0x295e023839f14ab 0x134421988930b09) (w 0x244212892c9127 0xc9420c4a59947a 0x272e4e581d894b7 0x19fa52ec84f05cd))) (q (q (w 0x8542ab4a219442 0x134c1d2852494bf 0x149c0bb82e694c3 0x1a9c317877b03da) (w 0x4dc1f4891094c7 0x1d743be8a630912 0xe941d186770f0a 0x278c20e878087d3)) (q (w 0x19141ad80cb05fe 0x25dc33a878d0ef2 0x16c430085970b32 0x1e4453183e9026e) (w 0x1dec3c2875d0efa 0x12241d283a30da2 0xfa61ce877f0cee 0xb1c2d8822905c5)))) (q (q (q (w 0x122c1f486d10c5e 0xfa633b877b0f22 0x1b462cb83db0f19 0x15b40a2851709e9) (w 0x25941c149118ae2 0x19ba532c48d14c7 0x8241244925924a 0x29a6499824894cf)) (q (w 0x223e335888f0911 0x29b604d8a6b8816 0x29be204892b01d5 0x39a538c39d0a49) (w 0x29ce04d892d925a 0x123253ac4e90991 0x16643c84a778732 0x29ee1cf86e094f3))) (q (q (w 0x97a53ec5990ef1 0x149253fc15b051a 0xbfa540c4891442 0x2ec07346478c8e) (w 0x2a1623484889507 0x1de2543c1170dc1 0x57c53a4a8994f2 0x1322545c1450a3a)) (q (w 0x2a3e2638a8d8032 0x15c454581391222 0x2446183849f0aaa 0x4ec2ca85b309e1) (w 0x1882548c21711e2 0x92424488a39146 0x12ea549c777135a 0x26c075468d8d1a))))) (q (q (q (q (w 0x2a5e0498a4e952b 0x1a3254cc6770915 0x19ba54dc4d1073a 0xe845434a9d8d02) (w 0x220e4418524950f 0x1e243c584d1112e 0x1a0c43a8a46953f 0x1dec4d6871f1543)) (q (w 0x2a8e07f80f50912 0x18a2552c39d14c9 0x5c20946298c76 0x4c1c54aa7881e) (w 0x3c1c84aa9871a 0x1bfa555ca03064e 0x1a32556c449152e 0xf2c02b8391061a))) (q (q (w 0xf2e2688aa90726 0x98c550caa10911 0x16dc278877b0b2a 0x1c7c3c3851d0272) (w 0x2a6a557c5b30f22 0x1e2c1e5877f062a 0x15e417143cb8f06 0x1a4c36b84bb0b62)) (q (w 0xc5433f86810c6e 0x2aa44bb877f0912 0xf2c2dd85310ef6 0x1e3c3c187910a12) (w 0xf2e3c18789155e 0x33436bc09b0e7d 0x18843bb8a910492 0x165436c82630522)))) (q (q (q (w 0x4e40cd84f107d2 0x16cc2db878b0a3a 0x1bfc10485090f0e 0x12641e5897f084a) (w 0x2a9c2aa85590f02 0x11dc1fb83fb0f06 0x119c22f846908fa 0xe7454f43cb860e)) (q (w 0x25dc48e43e98f16 0x26b410b80cb0c43 0x8545444a918ef6 0x25fc1f485bb1522) (w 0x15742b8856d0f1e 0x26c51743e98a12 0x33435d873f0d7a 0x1ddc4d682170b02))) (q (q (w 0x85453e46bb8ef6 0x16f43c584d10d76 0x1e041f487830b72 0x15b4553878f0f22) (w 0x1dfc2ae857107f2 0xd6c2aa855b144e 0xf2e3c483cb09ee 0x2aa21f4c01701e5)) (q (w 0xabc0cc46bb876a 0x2a145418460945f 0x1b6435e86770be2 0x26c20586690cd6) (w 0x1bfc0498a6a8cd7 0x33423084691546 0x19ae3bb866b0e7e 0xf2e3c389110795)))))) (q (q (q (q (q (w 0x3a2488c39d0915 0xe742944a6b9132 0x2a7e00a825a9537 0xdcc22f4aa384b2) (w 0xf2c1858aaf86f2 0xe9c24543cb8f0e 0x1ab433e848a9563 0x19f42464ab38d56)) (q (w 0x1aae29286ab0d5a 0xe7455aca4d080d 0x2ae604d80e6956f 0x18ec34985f714a2) (w 0x122c33f86830d02 0x32c39f871f08e6 0x12742cc8779019a 0x191433a86890c0e))) (q (q (w 0x2adc210841d05fe 0x2aa43bf839d062a 0x14f43c2875d0efa 0xf6c3c08789079a) (w 0x14543c5837706ba 0xde41b984630176 0xf2c1ec830b0f22 0x16d42fbc7830f0e)) (q (w 0x2ade08b86fe94a3 0xbfc34286c70c79 0xe6c2b2849d0c7b 0x1a4c29288970976) (w 0x1b6434086a70d72 0x134420386690cde 0x1274346466f862a 0x1b8433a83a10d12)))) (q (q (q (w 0xbfc37f81170c8a 0x19bc213841f0852 0x1e04554877f062a 0xdcc1bb87910da2) (w 0x1e143ae877d06ba 0xf2c1e685090a7a 0x1e3c3c584d10bee 0xc2a2fbc78914a2)) (q (w 0x1e1c2fb866f87b2 0x145433745f78796 0xf2c3c385f714a3 0x2aee26884ba8bef) (w 0x102255ec17f04bd 0x96255fc67b1252 0x14640a24ac1850e 0x2b0e1f9856f0616))) (q (q (w 0x1322562c15d0991 0x2b0c563c4ed02be 0x17dc24f83cb0f0e 0x141c51784629587) (w 0xc2c1b983790a32 0x155c517c49f07b2 0xf2c2fb849f1586 0x190417f4ac38f0e)) (q (w 0x2b2619484cc8c83 0x22e626388b90999 0x15cc09d84f51519 0x22e41ec8a2f0aae) (w 0x127c1e587871586 0xf2c3c38a510bee 0x2240478a228797 0x1de4066873f1476))))) (q (q (q (q (w 0x2a9c20d859913e2 0x1e4455384450dfe 0x1e1c18589fd06b2 0x17dc2da87828bef) (w 0x26c4868a828bef 0x16643bc80cd0e7e 0xdd4554877f073a 0x27f41ac845f08d2)) (q (w 0x1e043c587870616 0xd5c5544a238eee 0x28ee1858919145f 0x1e0c4f6c35913d9) (w 0x1e1c1858a2314a3 0x13c2511c7910bee 0x28c12d4a8d82fa 0x296437f8ac38522))) (q (q (w 0x1de410a80cd0e7e 0x27f405d87810b32 0x1dfc18a87870616 0xd6422f83751552) (w 0x17dc3c087870616 0xc2c5288a230f12 0x2aaa2fbc7910f0e 0x288e3c3830b06ae)) (q (w 0xc44322c64505fd 0x126430084bb0cea 0x159c0b88555026e 0x1614295855d0aca) (w 0x1b0434986af112e 0x121c286867f0d02 0x29461ce84d11502 0x11a4565c35908bd)))) (q (q (q (w 0x1dfc553841b14a2 0x1d743be87831446 0xc2c1ae87890f0a 0x17dc3c7878b0f0e) (w 0x156c11b85729447 0x27b45114acd8aaa 0x2942511c7870616 0x2aa43c1877f12fe)) (q (w 0x117c234837508f2 0x1d743be8a2306b2 0xc2c1ae87890f0a 0x17dc3c7878b0f0e) (w 0x288e13f82e28bef 0x1e42528c9ad05c5 0x22442bf45f78bee 0x18dc50c8a50959f))) (q (q (w 0x2b464b2848a94a3 0x17cc0744ad3870a 0xe1c56ac65b0d5a 0x1a045284ad7808e) (w 0x2942cc867f0ef2 0x27c420d84550912 0x11a42d9878f154e 0x11fc38f8791059a)) (q (w 0x1dec22f84790f06 0x1e1c18583590b76 0x274c17f4a518bee 0x135c03883e507a6) (w 0x12ec06c84070816 0x1b6434985eb0cd2 0x1a0c33b86810c76 0x1dfc24483150cfe)))))))) (q (q (q (q (q (q (q (w 0x29443c08aa912fe 0x1c7c3c1877b059a 0xdd423c87910b76 0x117c05d846908fe) (w 0x14f43c2877d13fa 0xd6427f849906ba 0xc2c2fb85b30f1e 0x17de3c483cb0f0e)) (q (w 0x21422ebc5d70919 0x2a9a334c6d90cae 0xabc53e49d3886e 0x2b66281846714a3) (w 0x122a556c41b1559 0x3342308adb88d2 0x98c124809b0e7e 0x8543bb8aad0b2a))) (q (q (w 0x12ec2cc84cf0ef2 0x1a0433b86250d26 0x196c32e86d90d5a 0xc541ce88510cae) (w 0x2b641a8835b0efe 0x1e4410485550932 0x274c3c0856d0ab2 0x16d42d987830f16)) (q (w 0x196e2fb87890796 0x293a4e9ca4b10a1 0x26c1244a4b8122 0x1de410a8777155b) (w 0x225a56ec2090b32 0x299244fc851113e 0x9fc3104adf8726 0x51c12c46218852)))) (q (q (q (w 0x1e2455d878a95c3 0x161444082e295c7 0x26b456e873e95cb 0x1ab410a80cd0c4a) (w 0x2b8c2cc86910ef2 0x118445b877f062a 0x16e42de84770f22 0x155424c85590f12)) (q (w 0x1dfc1ad8ad88d23 0x1de410a866a95bb 0x2b74335c3150b32 0x1a443c1897f0f22) (w 0x1e3c2fb83cb0ab2 0x1a463c087890cb6 0x26b424c8a3f14f9 0x1ae4349858115c6))) (q (q (w 0x195c32e86d90d02 0x1e243c584d10706 0x1bfc08886208caf 0x195c1d08a870dc2) (w 0x16e42de878b0ef6 0x18863c483150f22 0x6d42798adf0a75 0xac406582db0272)) (q (w 0x156c2cc84fd0ef2 0x1e3c1e587870cd6 0xc541a887910cb6 0x227c3c585bb0f12) (w 0xc54310878312fe 0x118445b83510efe 0x15742b883fb08be 0x196c3c785f70d22))))) (q (q (q (q (w 0x1a3a310c7810f12 0x2b8c428865792de 0x10d4553465d8f16 0x2ac458873e886b) (w 0x197418684190112 0x117c23083510176 0x2a9c1ce841b07ee 0x1e0c32d878f0efe)) (q (w 0x12642fb8621086a 0x1e42335c78b0aaa 0xf2c335835b15b2 0x1684549466b8ab2) (w 0x1ddc548873f011e 0x1de41098215019a 0x222423086ff0b32 0x1e1c553841b07ee))) (q (q (w 0x16ec3c88209060e 0x196c3c785590cd6 0x17dc31084350f06 0x10d41fc8aa6886b) (w 0x22da21ac5f70c42 0xb5415945f788ee 0xc541ce89d28c43 0xd441ad84690efe)) (q (w 0x225a32dc46708c2 0x19fc34086c10b3e 0x2142335ca81090e 0x2944230467f862a) (w 0x15542ad83fb0f22 0x1a3e1ac830a8d03 0x127c27f87870d02 0x10d61e5843512be)))) (q (q (q (w 0xe1a340c04701d1 0x9b41734691861a 0x227e25888e88db3 0x13ba2b9c4b10ae5) (w 0x12b427844ef895a 0x13d625684f489e3 0x13ca28ec4af0a39 0xb744ec44f3895a)) (q (w 0x25be1fd8a1491d3 0x15aa26fc4a509bd 0xbd418c456b8952 0xd4e17b83528633) (w 0x13820c7c129031d 0x129427144e1894a 0x836095820c89c7 0x14420a8c12702a1))) (q (q (w 0xbe41e94511894e 0x54e093815287a7 0x126a18bc2f5062d 0x4b424e449b825a) (w 0x274e0518a7e893b 0x2a5a254c4a9146d 0x172400249d9884a 0x172e2e580048b93)) (q (w 0x4da002c5c50009 0x17ec09b45c58bf2 0x17ee2fe81368bf3 0x4da2fec5ff026d) (w 0x18fc17f41378c02 0xbfe32182fe8bff 0x16721b6c65506d9 0x1b342ce46018d96)))))) (q (q (q (q (q (w 0x190e367859c8c7f 0x17a22cec6c50b39 0x1af42f145e98daa 0x176e35685da8bc7) (w 0x177a1b6c6ad06d9 0x18ec2f245df8c76 0x17ae31d85ea8bcb 0x181231dc6c70d09)) (q (w 0x1b1c30446058d8e 0x1676363859c8c13 0x17fa2fcc6c90bf1 0x1adc32545ff8d92) (w 0x1635b80048c97 0x19022fdc6b70bf5 0x1a9434346418d6e 0x17f635285fc8cab))) (q (q (w 0x194217fc6a505fd 0x19d433246518cea 0x172633a85c88ccb 0x1762322c6750c89) (w 0x18b430745d98c5a 0x187e316861e8c1f 0x126a2e5c62d0b95 0xbec24e449b85f6)) (q (w 0x126e251849a893b 0x25ba24ec4a30939 0x4ac25444a38962 0x18b62578a8a8953) (w 0x19ba33ac96d0975 0x1912342c4350f0e 0x215a343c427083e 0x12721ddc3930776)))) (q (q (q (w 0x45c01e46a58d12 0xeec214837d0dfe 0x1aa40658195080e 0x1a4c4f28779153a) (w 0x1e2c3c78ae30b32 0x1e242de85b90b6a 0x1264281847908c6 0x28b43c8835909fe)) (q (w 0xf6c1ac878109fe 0xc1c21a83cd0796 0x59c10b403d8d0a 0x1e1c1ac866e8777) (w 0x127c27f866f886a 0xf601e83cb0d5b 0xb9a35bc2bf05c5 0x136445546bd84fe))) (q (q (w 0x174429446c589ae 0x172430e46c785ca 0x160c49884088d93 0x1b3631482488d97) (w 0x156a367c93b0711 0xe2236ac55707e6 0x3a439f485795aa 0x3ac04b85ca92df)) (q (w 0x28b616585cc942b 0x28de427897705c9 0x13d2528c97d0a51 0x22042c24a7f830a) (w 0x2b541c24a8785ce 0x2a4602383a11517 0x1de250bc209142d 0xb8c38f82c10196))))) (q (q (q (q (w 0xf342304a93948e 0x24451e84090176 0x2b660488a3895ab 0xe0a56ec32b0831) (w 0x24c3654adf861a 0x2b9e43082e28d97 0x1472574c50909fd 0x2bb62838aeb8366)) (q (w 0x22420b4aef89fe 0x243e48785b095e3 0x1b2a579c0930811 0x191434d46cb84ea) (w 0x10a40488a6e95eb 0x144432286a095ef 0x17e434c84de8a23 0x2be621488a08d43))) (q (q (w 0x118a57dc35b08c5 0x150c2c04afd819a 0x2bfe485887f0492 0x2aa2580c30d136d) (w 0x165c3c84b0388ba 0x2c1e01e8b058f1a 0x2c2612485450b05 0x1bfc39f804715ed)) (q (w 0x22aa57bc119020e 0x118a455c50d0a16 0xd4422f4b0b8176 0xd6c5774b0d879a) (w 0x18e631c82e695df 0x1dec42786bd0dfd 0xe0a35ec113021a 0x44435e4b0f92c6)))) (q (q (q (w 0x2c4600984188d7b 0x18dc589c8fd0919 0x2c5e3c38144962b 0x104a58cc17709bd) (w 0x28420b4b1b8142 0x199633286888143 0x13fa58ec49f1599 0x8a42b54b1f893e)) (q (w 0x132a114c57f0b0a 0x5442604b21863e 0xe0c01585ca82a3 0x1f41e94b23870e) (w 0x199a592c4070816 0x102c03e83d31646 0x139c443407d880e 0xcbc17f4b278796))) (q (q (w 0x2c941e68663086a 0x1e343be8785080e 0x15fc58c85828cc7 0x190433984749633) (w 0x14541ac84fe88eb 0xe0c01583528ce7 0xe742464b29870e 0x2b760578adc9657)) (q (w 0x1a72596c3db154d 0x139c3564b2f8b9a 0x101a356c887164e 0x223e18683cd111e) (w 0xb8c598c8ff0911 0x2c7418184349667 0xd2c2074b358f0e 0x2cde21a831f110e))))))) (q (q (q (q (q (q (w 0x62259cc30d1569 0x2c8c3294025804a 0xe12591cb290313 0x118c0208b3b86a2) (w 0x1cfc59ec0cd01e6 0x1cfa59fc0890136 0xf3423080cd1506 0x258c4978b3f0812)) (q (w 0x2cfe3418677118e 0x2d0658f83230795 0x2d041ac83230d09 0x168c17146ad8d5a) (w 0x6cc180851c9683 0x127c58f85070796 0x1024498857e9687 0x1cfc243809b0b42))) (q (q (w 0x543bb80f3167e 0x133426781670022 0x11743428323110e 0xf343bc8b4306b2) (w 0x1e3c3c88b350b32 0xe7424f897f0f02 0x1ab658286ad0f16 0x102259fc3230999)) (q (w 0x59c59f4b45949a 0x133400889e0968f 0xd6422e86850646 0x2c9c5a14b49893e) (w 0x2cd422b888f163e 0x1ab4234897f0f02 0x154415946ad960a 0x2afe55f8488911f)))) (q (q (q (w 0x294c21a83030ae5 0x85451f855909fa 0x2c9c5398776964f 0x117c05d80cd0e7e) (w 0x2a243c4831508c2 0x1e044bf8b050d5a 0x128c06582b29513 0xc0418185590902)) (q (w 0x16643bc8435042a 0x2c9e24184a38f22 0x29ee07b8a7b14c9 0xc5453d8a6d0e7d) (w 0x1e242348b270eee 0xd443c0897f0d5a 0xc0c24080cb08ce 0x2a2458284350602))) (q (q (w 0x1e442cc87790906 0x29ee11f857294db 0xacc15b84fd0aae 0x1222544c21508c6) (w 0x32c38f8b2788e6 0x26b45a085829697 0x1ae433888750ef6 0x19fc3c585bb125e)) (q (w 0x1e3c2318a8906a2 0x19b44828b0507b2 0x1e442cc87791696 0xf3420389290cf6) (w 0x1ab43c4831514da 0x19ec542897f0f02 0x29b41e684071252 0x1e043568789062a))))) (q (q (q (q (w 0x22420c46ad92fe 0x105a5a6c30d14db 0x8cc10c4b4f8656 0x105a5a8c2b7056a) (w 0x19dc5a54b538642 0x224073879110be 0x106c21a83430832 0x33439f80bb165a)) (q (w 0x29e43bc83db08c2 0x39a5a5c6ad160a 0x18a45334b55921a 0x16ec5098a3494cf) (w 0xd2c044853b03b6 0xc842078419068e 0x32c4f184fd09ee 0xc041818acd0902))) (q (q (w 0x120c3c384a3086a 0x9d44494a1387b6 0x103c22186ff146b 0x278c1a8865d061a) (w 0x2b3424084990196 0x2cdc18083030f12 0x1e1c2518777086a 0xe741ed84830f1e)) (q (w 0x1de45828a130f16 0x110e3568b4b14f2 0x128e18383dd13d9 0x101a32ec30d098d) (w 0x28dc3bd46ad862a 0x2adc4bb8a229427 0x1e22509c77b1426 0x65428e4a37910e)))) (q (q (q (w 0x1af635e8a1294f3 0x284e22185b90f05 0x1e1c5a184571639 0x141c53c84fe956f) (w 0xb4c0ca82b494f3 0x2d2436b824a966f 0x51c5448777135a 0x2c7424f8b3f08ba)) (q (w 0xc0c3c787871686 0x26b628585248daf 0x101c3438a89872e 0x12745668689079a) (w 0xc542688ae30932 0x1e143c386d70f12 0x16643bc87810efa 0x165c3c6803d0606))) (q (q (w 0x216c497891b0f22 0x1af431a897d0c5e 0x110c3c18a130f16 0x159444b46d78f1e) (w 0x1a2454486870cc6 0xc542688ae3093a 0x25f436b8ab70f12 0x18d4497885b10fe)) (q (w 0x1e1435e862f0c66 0xc0c3c0878f0efa 0x1e442cb878d007a 0x284c3c584430f06) (w 0xc5459a87888d7b 0xe8457b8865079a 0x1bfc3708091008e 0x41c08c811b0e7e)))))) (q (q (q (q (q (w 0x1e34509878b0d7a 0x1e3c1bf87810b2e 0x1af63c884430f06 0x2c1401e843b1659) (w 0xf622187830d7a 0x122a221c21504b1 0x11f418546bd88e6 0xde457546d788fe)) (q (w 0x2d3a432c4ff0a0e 0x2ac20b4a138156 0x2b8e326894c956f 0x2bde1b08aeb9652) (w 0xe7433f8421062a 0x2bd42704b3587ce 0x2d2e46085289693 0x86a5abc019098d))) (q (q (w 0x2d66130825f0462 0x3cc20b80410d21 0x22f61f788bc96b7 0x2d7622084370615) (w 0x13fc28385190331 0x2d860578b4e96bf 0x2d8e235841d090d 0x2d9622784490615)) (q (w 0x214e1fb837510a5 0xb8a5b3c3dd08bd 0x5d45a44b698582 0x2d262928529067a) (w 0xac25b5c2c105c9 0x172c3294b6d8432 0x2dc6023897a96df 0x1dea583c303160d)))) (q (q (q (w 0x127c5474a5d94ba 0x10d41a2840e96e7 0x8540ca82b096eb 0x2dd61ed8b7496ef) (w 0x19be275866f1685 0xc2a5bcc08f01cd 0x8541594b7b86ea 0xf6c220843496fb)) (q (w 0x2ca25bfcb05007a 0x126427f4b81873a 0x101c33688af0976 0xd6458f8789062a) (w 0x10d41e58685079a 0x2c1420d84cf0696 0x196a1e5cb7f0f02 0x1bfc525873f019a))) (q (q (w 0x292e20d8435089e 0x16945948a6115c5 0x19fc2438b6306c2 0x24a4482897d0cf6) (w 0x292c1e684070cda 0x1e141ce85990ef2 0xc5420d87830efa 0xf41e58b730f12)) (q (w 0xf2e5bf8781160a 0x292e2b782130ab1 0xf2c571c5b30f15 0x2d8c03e43cb807a) (w 0xf2e1e5879096ff 0xb8a5c1c0cd0569 0xc5451b4b85858e 0x10843204a37861a))))) (q (q (q (q (w 0x28dc59486630c9e 0x2e1e29e877d0f0a 0x28dc5c384850cc5 0xf440c44b878a7a) (w 0x24bc3318b29080e 0x2a0433b850b12c6 0xe743ae877d090e 0x2bac5598a888313)) (q (w 0x18f631e849c9567 0x279435384bb1512 0x1074559865912c6 0x1e2418a81890842) (w 0x1e1428f839d0cde 0x133c3c8853d0efa 0x2dfa0c4cb750f02 0x258c49788fd166a))) (q (q (w 0xc5429286a70d5e 0xe740c487890b4a 0x1e042d9878b0cde 0x1df43c284cf16ea) (w 0x6263c8853d0eba 0xbf41e88b6f06a5 0xe1c03e84070056 0x19dc4b1892f10a2)) (q (w 0xad2015c39d090e 0x2c5c54981951306 0x98c14982970ef6 0x19be3c885950b6e) (w 0x118c233854d10c9 0x16dc3bd82df1526 0x14a4337855d0b62 0x19e443a897d0da6)))) (q (q (q (w 0x147c3c886830cfa 0x2bac1a8850b0916 0x10841ce878510a2 0xac21286ff083a) (w 0x1df43ae853d146e 0x16643bc8b2d0f02 0xf2c3c181890f22 0xe74568803d160a)) (q (w 0xae01e8ae30f06 0xd445308b430f11 0x24144be885115d6 0xe7428f877d0f0a) (w 0x994221877694c3 0xb8c0a385cd04c6 0x1dec26a84c103d6 0x14942948b49093a))) (q (q (w 0x279435386890b6e 0x19644b186470c8a 0x19b43318b870842 0x1e141ce8a610c6a) (w 0x14f42ba875d0efa 0x16942d485990ef2 0x1e0451b846f08d6 0x6243c8802b165a)) (q (w 0x2c1401e87830796 0x2a8a015c03d15c6 0x18ec2e24189842a 0xaa51bc49d0797) (w 0x2d9a015c03d0b6a 0xf65778865060e 0x25ba530c3ef116d 0x6624b7c04100be))))))))) (q (q (q (q (q (q (q (q (w 0xfcc45b4a938366 0x109457943f387f6 0x2b4655886e09567 0x285607480bf1429) (w 0x2e201ec35b0079 0x14a2571c017001a 0x1b5c2314af39442 0x29861fb8a60962f)) (q (w 0xd6c45b8b0308c5 0x101c4b788d69607 0x22dc23183cd0176 0x224424448d786b6) (w 0x25be2ff86489123 0x297259ac6d11555 0x15342ca85b704c6 0xecc24080cb0cb6))) (q (q (w 0x214c34283030692 0x235c554886506ea 0x1e243c587830f0e 0xac3bf835b1686) (w 0x1de41ad8b350f02 0x21d4463892f0b32 0x1dfc3c886830cee 0x10d232dcb050056)) (q (w 0x196c24444358636 0x155232dc78f0f06 0xdc44f948d787b6 0x1dfc1ad8b4294bb) (w 0x2aaa59acb050056 0x1dfc5a1c3db06b6 0x198a5a4cb050056 0xe4c1d1838b061a)))) (q (q (q (w 0x225c2cf85651502 0x19dc33d892f10fe 0x1b82331c35b09a2 0xe4c1d3838d00ae) (w 0x1dfc1ad8663090e 0x1e243c5853d0056 0x1e4459a8b490f02 0x196e32d8b050f06)) (q (w 0x4da331c2910311 0xb8c322826504d6 0x1b862d3850d0a16 0x25dc065888f08cd) (w 0x1e442ae85b10572 0x223e1c98aa88f13 0x1e2433784cf0a4a 0x1dec33187770dc2))) (q (q (w 0x107421286ff0b6e 0x2d0c1ad87810842 0x25f436985990ef2 0x1a0c33e867910ea) (w 0x1dfc3ae877d0f0a 0x1e3c20d878b0056 0x1e0c582865b0f22 0x19be2b685548cc7)) (q (w 0xe3a21ac435081d 0x15c1d98679863a 0xe341d686848dc3 0x2b441ad80570dc2) (w 0x1e0c58286630f16 0x10d21d6c02b0efe 0x106c2ba897f0da2 0x196c1d6802b0efe))))) (q (q (q (q (w 0xeb63c88783160a 0x26c221ac35710e1 0xec44fc465b8756 0x1b461ec85548cc7) (w 0x1142370c8770d05 0x2aa2228c301060e 0xeac34246ff86b6 0x1a16015877f0dfe)) (q (w 0xc740158a290efd 0x1a14015877f0762 0x10621d6c3ad160a 0x108c246468587b6) (w 0x59c19484ca8ebb 0xac57d877e8ef3 0x1e140658a7c8f0b 0x1e0c3c884730e3e))) (q (q (w 0x22e21d6c3ad08d2 0x12323c2c4c70696 0xddc1854789959e 0x1e3e510852a8f17) (w 0x282438c3a711b6 0x134429540a19112 0x24642498b0290ef 0xac3bf83ad160e)) (q (w 0x11e45b3402b8f0e 0x103a1d6ca07087a 0x291218dc3db0636 0x2bcc46d477f811e) (w 0x1e3c2464787874e 0x25fe24e84ba92ef 0x26c61a5818309e9 0x27e62b385651155)))) (q (q (q (w 0x3ca503c49f1171 0x11cc3d54a7d8156 0x2b3e19384169503 0x2b462e28609031d) (w 0x76c0f381d70eed 0x134426587a295e7 0x25f429584cf1607 0x1ea44a1848d0cfa)) (q (w 0x2a043904b058f3a 0x2a061cf86e301ee 0x1e4a583c5970f55 0x123259ac2b9056a) (w 0xfac30146e18dc2 0x3640b881a706d2 0x142428140db81b6 0xb945b58b34834f))) (q (q (w 0x69e1a881a686d3 0xfae2cc80cd0f25 0x105a301c18b0391 0x247c32f4b35887e) (w 0x124c3908b3d059a 0xe842cc879301f6 0x1e543d587a513b6 0x1b8c3bb85bd0b72)) (q (w 0x17543018368923f 0x16ec3ca436990ea 0x180e0f481e50f4a 0x16dc2dd8b050f49) (w 0x2cf62348462960b 0x1a0c1c2848b06a2 0x2c143ca83690cbe 0x1eac20083eb0f3a)))))) (q (q (q (q (q (w 0x247c3ce839f0c06 0x4c3cc87770dc6 0x17c02e80530022 0x2a8248fc041001e) (w 0x11cc50f4aa188e6 0x9fc3d44b43859a 0x1e9452385b31693 0x287c34181e710ea)) (q (w 0x1e5416684730912 0x3dc08187010e42 0x4c24a4b6781fa 0x125648f879b001e) (w 0xda43418b3d0915 0xd2c58143698f56 0x1ea43d284550a56 0x2c0e2db85bb01fe))) (q (q (w 0xd4458183690f29 0x19f44b1897d070a 0x44020848d0cee 0x106420b83ef0836) (w 0x4c48f879b001e 0x1e7402f8799073e 0x14c3718603092a 0xc342eb436981e2)) (q (w 0x125620984190836 0x1dda48fc197056d 0x1eaa1b4c36900ba 0x127c28343eb87d6) (w 0x2cf61c787989607 0xc9c20b83ef117d 0x10cc5b34b6f9406 0x1e942d987ab0f52)))) (q (q (q (w 0xda40eb8af30eee 0x3f438081030f2a 0x13744554af383b6 0xabc2ac44db89b6) (w 0x2dd62cc879296cf 0x75c3bb86031609 0xe9c0558015002e 0xbcc3ce87a50dc6)) (q (w 0x3cc2de85bb0206 0x1eaa301c36907d6 0x7bc17287870b4e 0x1a0c43a86030f2a) (w 0x274380842511b6 0xfac07980ab0f36 0x19841e94b0586d2 0x1dc2af80850bc2))) (q (q (w 0x10242c1822f07ca 0x1794497887f0166 0x123434186770cf6 0xe7c59e4077884a) (w 0x1ea413f80770726 0x2c143d285b30f56 0x224033812501a2 0x1e6c00b86030f2a)) (q (w 0x3cc04e87010156 0x1de241836907d6 0x21d4166827f05d1 0x16cc34187ab0f52) (w 0xe7454087a50912 0x1e541c9838f0f32 0x1c0421280170c06 0x2ac3cd8af3013a))))) (q (q (q (q (w 0x3dc39080f3002a 0xda41f580770dc6 0x8be16682e4810b 0x5457986030f2a) (w 0x1dc37180f70e42 0x214246868310ea 0x1e6c04e8701084a 0xda41f580f30156)) (q (w 0x159c26d40778f56 0x160c2c285290aca 0x18cc31a887f12fa 0x7bc3cc82e90742) (w 0x1c84166842904fe 0x1ea43d286e3071e 0x41424b80fb0f56 0x1dc3ce85b50b72))) (q (q (w 0x27400b879b0e02 0x1e7c3af87970156 0x1e541b483eb01e6 0xd6c1c640778c06) (w 0x10cc13f8b32810b 0xda643681c885d3 0xf9606180c50b95 0x17121f5c2791709)) (q (w 0x4da24bc1dd03c2 0x119a26dc1dd03c2 0xae417245e1819a 0xad411982b68c07) (w 0xfe41f785549503 0x2bce02a81d687f3 0xad2582c0e3149d 0x12842834b3d832e)))) (q (q (q (w 0x2e1624f83f896ff 0x27aa5c3c01903b1 0x2444b549eb87ee 0x2e2610982b092d7) (w 0xe1242ec85d0979 0x1e840a24b8b92ca 0x79c2688a86971b 0x161445384be950f)) (q (w 0x19ae268866a914f 0x2bb658f849f15d9 0x2e3e109856f0aad 0x74a5c8c15903a5) (w 0x15aa5c9c1d50022 0x187435a820d0b32 0xd8c29242238446 0x1a4c48383970706))) (q (q (w 0x205a1b1c85b0d4e 0x16642cb87b5042a 0x2524222870c8ad7 0x15c1c7461d84da) (w 0xec41c546b5864e 0x2e5e2848528972b 0x26925ccc015082d 0x131c26684cf028e)) (q (w 0x186630c81ca9737 0xb6a5cec36f0789 0x248c1734b9f8466 0x118c1f88b7a9247) (w 0x2e861a08b7b88ce 0x156c2aa8237042d 0xe3c45e84169747 0x2e9643f8580917b))))))) (q (q (q (q (q (q (w 0x156a5d3c3db0ab5 0x2ea61ed8555046e 0x156a5d5c19f1335 0x2ea61ed8ba9042e) (w 0x265a5d6c16304bd 0x248a4cbc2b90582 0x18743ce492384da 0x280c1f784168c3b)) (q (w 0xee43774baf864e 0x2ec60f381e5102a 0xad415b82d10431 0x141c54984fe9767) (w 0x2ed61a584ca9527 0x2e861c88ba10719 0x141a18fc31f0615 0x14c42814bb786b6))) (q (q (w 0x2eee30485c49773 0xc5e17a896f062d 0x1b624b7c1e71245 0x22f452d46d983ce) (w 0x71a45ec32513ce 0xd1420b49e790da 0x246c1234bbd8696 0x13c42ca4bbf8c5e)) (q (w 0x118c1bc85049783 0x6ec28e4bc386b2 0x4400984cc978b 0x2f2615c89a2978f) (w 0x13325e5c41b082d 0xbbc1594bcd802e 0x2f4605480f2979f 0x270a5e9cb5f15dd)))) (q (q (q (w 0x2a412f49c38316 0x2f5e1f883dc97ab 0x261a5ecc14f1025 0xdcc2834bdb80be) (w 0x166441e43738a02 0x16643fe4bdd8f7a 0x1d0c1d08ad697bf 0x1b7a5f0c7b10dca)) (q (w 0x1baa5f1c04900a2 0x2f8e5f18749008a 0x14aa5f2c315070d 0xe743554be78742) (w 0x2f665ec879c8d57 0xe745c5cb8b0919 0x2fae0f3897a97d3 0x25aa5f6c09b11f5))) (q (q (w 0x26c2044bef862a 0x79c0a7892297e3 0x27a61ac89e897e7 0x1ec43a480c10e51) (w 0x1d54060873497eb 0x166440d4bf78f7a 0x14025fdc7b517f3 0x26c5224bfd8a2e)) (q (w 0x30061ce838497ff 0x300e157845d0a0d 0xdcc2808bc50569 0x30164328462978b) (w 0x301e3e380510e89 0x155c2aa8c031789 0x14245a588509807 0xe74283850106a2))))) (q (q (q (q (w 0x30262e4860c9697 0x302e37a81fd0fa9 0x512606c8270289 0x3032607c1f703e2) (w 0x512608c1f703e2 0x6445c94c138f72 0x305e3a88145182b 0x51260cc7510289)) (q (w 0x1b5444f4c1b8f9e 0x2dc58d489f8aae 0x22464488582816f 0x5ec118824f0535) (w 0x2c6e24f84cc8537 0x30763e883150f91 0xac260fc49f0991 0x5ec0e94c218472))) (q (q (w 0x25942464c2382fe 0x30960c981d892cb 0x309e0c889c90569 0x1fda610c2311841) (w 0x1bea614c39f074e 0xe12615c7390866 0x1740794c2d92c6 0x982618c0ab185f)) (q (w 0x258c1c44c3382c2 0x30de4f48a00986b 0x30e6055801301e5 0x1e8a61dc3150f31) (w 0x65c2834c3d862a 0x251e2128946987f 0x2f1c620c16503ad 0x31160ab8af29887)))) (q (q (q (w 0x75a623cbbf05c1 0x3062624c00f002a 0x6543a14c4b8366 0x4fc60b4c4d8b32) (w 0x7260bc1b70272 0xc041e4401d867e 0xc1c1e2433f878e 0xf262688526878f)) (q (w 0x24ec1c14c4f83ce 0xf0c1854c51880e 0x3156065846098a7 0x164c0c2834b09e9) (w 0x315e2cc87428b27 0x31661a58343110d 0x85a62dc4ed0991 0xf642aa857112e6))) (q (q (w 0x1d4419183590616 0x289c1854c5d893e 0x127c3a88c5f86b2 0x317662e82af0646) (w 0x317436a83230d1d 0x72a62ec49f0ea2 0x2ff427a4c619212 0x15c43168a8f0272)) (q (w 0xc2c28083d90aaa 0x1d4462e83730646 0x15c43164c5d893e 0x18b618383d90aaa) (w 0x193c20f84270c81 0x258c4978b29080e 0x1b7c1d085250d4e 0x2b340c183cd00de)))))) (q (q (q (q (q (w 0xdec1bb875509ea 0x18b4185835d0ce6 0x2a3c2678bc7001a 0x1d3c3a387510e96) (w 0x1d641948749061a 0x141c58f81b30a12 0x107e195849f18ba 0x18b63a185990eb5)) (q (w 0x107a365c4290d95 0x13b4625441f8646 0x1a3c5478373163e 0x127c3a883230616) (w 0x1a3e20f856f0ada 0x312e24f8b8f18ad 0x85c62ec58f04bd 0x318e24f8a8f0aae))) (q (q (w 0x306463181951805 0x2a3c27684e51896 0x1d6c3478019002e 0x2f1220fc41f093e) (w 0x139c185468f8b66 0xc045764c038a2a 0x662601cc0309ea 0x318e5c78c4b82ca)) (q (w 0x312e2ab82131895 0x318c62585711805 0x1d440d984fb1832 0x221c24f84cd02fa) (w 0x11741594c03883e 0x8fc6018b1f0332 0x8dc3a88571159a 0x133409f8c631896)))) (q (q (q (w 0x236211bc49f083e 0x1d6c11b81c10b32 0x8dc6268c18846f 0x221c24f84cd02fa) (w 0xeec2664237883e 0x8de11b875a847f 0x4fc0b18c17042d 0x127c20f823e8777)) (q (w 0x9a41398bba847f 0x72c1238029031e 0x1ac42ea8629038e 0x1bc36f81e90a4e) (w 0xa7c10a8741178e 0x8241dd873f047e 0xd241a685730aae 0x1cf43ac84f50606))) (q (q (w 0x5f40a384cf0e9e 0x142420f8887099a 0x6dc0cd813f0eaa 0x14041b9851d037a) (w 0x1b4211fc49f046e 0x221c275830b0ada 0x127c11b8373083e 0x221c297823f0ea2)) (q (w 0x127c11b8501083e 0xedc02d838c846f 0x1f042148702847f 0x1ea421487008777) (w 0x108c214870c883f 0x1c5c21288188da3 0x10cc385473f8da2 0x1cfc4058c038ffe))))) (q (q (q (q (w 0x1c2421287ec982f 0x318e1c9868c9897 0x1f5a632c21b04b1 0x8dc3ab4c678846) (w 0x60c0be81d6846f 0x31ae46380ea98d3 0x1182636c315149d 0x16942944c6f88d2)) (q (w 0x258c33b86a7090e 0x31ce2d2848698e3 0xd4c0c7860f0ca5 0x17540e485990062) (w 0x142c2868c730d06 0x4d40c74c738a52 0x193c32986410c1e 0x121c018846f06a6))) (q (q (w 0x23f40e4859916c6 0x31cc35886af0baa 0xe141c382f7061e 0x294a09ac39d18e2) (w 0x1443cc46af832e 0xafe15f890294a7 0x2a32481c43b13d5 0x1b4460149eb895a)) (q (w 0x760b7801c8da3 0x30ca0b7c5430445 0xb7430e4223815e 0x2a3649e8acc8c3b) (w 0x27e2455c4a71155 0x129436249f9894e 0xeb622383ac8d8b 0xc541cf8049070d)))) (q (q (q (w 0x1b542b98556888f 0x2b360078b108dab 0x2e8211fc35b047d 0xe7c37c4b6386b6) (w 0xe7c3944c038ffa 0xc5425f4c338dba 0x31ce2cc880c98e3 0x20da63ac31518a1)) (q (w 0x97a63bc7fd062a 0x195c1c34c79801e 0x132459f84f48caf 0xc541ce838698f7) (w 0x20dc268884298fb 0x32060cc850098ff 0x2f52270cb2f09c1 0xe843f74b2f82c2))) (q (q (w 0xdcc28e4c838dde 0x20ac0a24c858a02 0x2e5e4be8b96990f 0x3226404855f1019) (w 0xfa645c19303a5 0x85444f4c8d86f6 0x32462558144991f 0x1fe2649c20f0289)) (q (w 0x18aa64ac6f50742 0x107c3cd45fd8bfa 0x18ae2688580883f 0x172a64bc1971725) (w 0x118a64cc0bf017a 0xb6415a4c9b8196 0x76264ec2b71926 0x5c12f4c9f80aa)))))))) (q (q (q (q (q (q (q (w 0x56c649825a9943 0xd0c4f94ca3802a 0x2f9a4f9c4130832 0xae41584ca5899e) (w 0xc542064ca78412 0x31e60088c789953 0x1402655c16103b1 0x1b7a656cc85036e)) (q (w 0x58c12c4caf83d2 0x32ce1e68c6e9963 0x96c12f815d1925 0x32de2cb8756996b) (w 0x1d2265cc1f71721 0xc5403e4cbb862a 0x32f62cb823680fb 0x269265cc1971971))) (q (q (w 0x269613a84290126 0x32fe6108c231921 0x3306142828f1921 0x13340c280171969) (w 0x2582661c15d0992 0x1c3c0a24cc5859a 0x72443682e0998f 0xa1c64886d49993)) (q (w 0x1fcc0a2428b8516 0x1fd40a787989997 0x219e43384bc999b 0x1fe257acaf509c5) (w 0x23c3854ccf8092 0x2443d94cd18136 0x1e6a669c7030e86 0x335666887010122)))) (q (q (q (w 0x335e0a7808f0e21 0x51266cc8110289 0x53c47b4cdb903e 0x724484838499bb) (w 0x1ea40a788349213 0x27f44f9846099bf 0xd2c4224ce187b6 0xd1c4224ce3868a)) (q (w 0x29745964ce58682 0xf6c23089e319c6 0x2444028889a99cf 0x33ae0f282e499d3) (w 0xc54676c0510711 0x33c604d824a99df 0x3362502ca05048d 0x7540ec8c2702f2))) (q (q (w 0x8ce15b82b50466 0x12f242ec85d05c1 0x157450b453f8a7e 0x27942c088e7097a) (w 0x239a50bc87f1216 0x26fc5f34cf38412 0x33d61ed87fe937f 0x297a67bc27f150d)) (q (w 0x1f2a67ccc8f0b16 0x16cc2db881517d6 0x2fac60b896a97d7 0x1e0c3f78051062a) (w 0x1d3438688c9136e 0x3c00a80170ffe 0x22405780a90146 0x165c40b818904c6))))) (q (q (q (q (w 0x2fae5fc87b51036 0xbac1408b770515 0x1ffc60b8ad88517 0x15643a683cd07b6) (w 0x8ec05d80cd0e1a 0x215a175c9950506 0x1d343ff8051062a 0xd6405d80cd11ba)) (q (w 0x65428182b706a2 0xbac14e8cd90a2e 0x1e0c0ad88110b7e 0x444db87ef02c2) (w 0xa2c5f582610032 0x165c40b856b0312 0xbae5fc87b51036 0xac415b845d1305))) (q (q (w 0x162c6608559032a 0x15ac0c48cf905d6 0x165c40b8bf90f6a 0x218455c42eb9036) (w 0x1cb43a68a470ad7 0x260e05d80cb019a 0x2b660288b630fdd 0xd6c02b8bb10719)) (q (w 0x74a5d8c1e50dde 0x2fb25f5ccbf036a 0xae40e9874d03b6 0xad4020801100ba) (w 0x15ac17242338466 0x1cb43a681db059a 0x2ec06580cd1726 0x27c446442338466)))) (q (q (q (w 0x1ffc5f6c3db159a 0x1fba119c1970466 0x39c02880891406 0xb8c317885f01d2) (w 0x334396874d059a 0x14ea660c0bb0196 0x1444bd84f703b6 0x1fbc3a68a8d0b7e)) (q (w 0x2ac42983f716ba 0x11844fe835b0112 0x33044f18ce119ce 0x20441ed8b2d0c3a) (w 0x1e743e582330f06 0x231c54a4cc19036 0x33ee0288cef0cbe 0x16cc54e873f0815))) (q (q (w 0x25bc12588150c4e 0x22404e870d04da 0x197c0f289388e7f 0x10402983890dde) (w 0x33ec3a6873f01e6 0xd441ad87ef062a 0x8cc3c1814f08ce 0x33043ff879d0f96)) (q (w 0x206c2cb881705d6 0xb9249ccbf90f6a 0x2054317896f83ce 0x26c07385b310be) (w 0x1cb43a68949059a 0x2ec06580cd1306 0x2b624c1c7cb0f3a 0x1fba56cc8110082)))))) (q (q (q (q (q (w 0x17c45d889291952 0xf340a780eb11ee 0x260c56c809b1272 0x8cc3c18cc10ffe) (w 0x205c175879d0f96 0x206c5fc87b50b2e 0x10466249398e9a 0x27407a80f30e5a)) (q (w 0x1c340498922998b 0x1cfc0794cc5998a 0x1bbc3f78053062a 0x24e466281e51762) (w 0x53c66087ff1306 0x1ed43e582330f06 0x206c2cb881717f2 0x2812119c2eb0f3a))) (q (q (w 0x65c3c18847029e 0xacc15a82090316 0x33417789a10206 0xbac3ce8bf90f6a) (w 0x8cc2dd88150b6e 0x2a343438cf48e7f 0x167c51386890afe 0x149c24c849d06ce)) (q (w 0x279435384bd0a56 0x72c309888b10fe 0x205c40787df15b2 0x2054268881b0b2e) (w 0x8cc2db88190b76 0x1e740a7873f0e9a 0x2e9c3ff493985d6 0x14042bf8687055e)))) (q (q (q (w 0xd9c284859f0d12 0x14ac2938499093a 0x21fc4f286a7097a 0x203c3ef86131116) (w 0x165c40b8bf90f6a 0x16ec40a84d11036 0x318a4c1c5b71032 0xe3418684990a12)) (q (w 0xd6c4db85070a06 0x62c02080510fde 0x24e44c181c70396 0x20642dd881509a2) (w 0x1cfc3a682330b6e 0x24e6175879d029e 0x23c13a892716f1 0x206405d81150e1a))) (q (q (w 0x62c24c8bc49307 0x185445781cd097a 0x91c04a84a89343 0x27ca502c5810496) (w 0x27f404d87ff0112 0xb42a980ed08c2 0x62c0c782b7178a 0x12f434a85d5039a)) (q (w 0x17143458609093a 0x189450282690b9a 0x2b644d086bf0be6 0x77c42381e31306) (w 0x20440e0814f1272 0x2fe43da876b101e 0x1e7440d8597102e 0x16ec40a84d105d6))))) (q (q (q (q (w 0x1d3411985b71032 0xbb45c942eb8e7e 0x2e4a304c1970562 0x65c3048213181e) (w 0x204411982eb0f06 0x165c40b8bf90f6a 0xee429d42339036 0x182613682e285d7)) (q (w 0x1cfe28085331959 0x2a407982f118f1 0x203e651825e8ed7 0x23da49cc0510fdd) (w 0x144075498380a2 0x206c2cb88169343 0x794022897a940b 0x276c42787d295b3))) (q (q (w 0x2ec610a855893b7 0x271613689c50db1 0x2032504c13f1411 0x55c0eb4bf996d6) (w 0x330602280e898c7 0x1f225b5cb6b0f91 0x16e42de8807189e 0x33d644f8aa2998b)) (q (w 0x85467dc5990f65 0xd4424c8ae899fb 0x155c2c58aa295d3 0x33f6406849919fa) (w 0x126467fc18b0a0d 0x28bc5774d0186a2 0x340e1c9839d0fda 0x222c3538d058a52)))) (q (q (q (w 0x33f43cd814f038e 0x1ffc24c8ae91a02 0x16cc40381e70b6a 0x201a67ec5b70f92) (w 0xd6c3f64d039a06 0x142442884ff1a0f 0x340c2958529096a 0x185c44589070d4e)) (q (w 0x201c3e481e7038e 0x16d42d985b70ffe 0x34263cd814f0932 0x3322685c30d1451) (w 0x20343e4893f0b4e 0xe741c087ff0b7a 0x14ac1c98d0b0fda 0x279435384bf0a4e))) (q (q (w 0x53c0e386131116 0x332640584d10f36 0x1b542b382091169 0x173410e8269101a) (w 0x134466481e303be 0x1e6c0a787691002 0x18a447348b59016 0x1604664c2090d86)) (q (w 0x173410e85670daa 0x126429e849d0d16 0x34362cb88089a17 0x202c3b488011a16) (w 0x342e2dd87c9101a 0x1734163890f07d5 0x243e2cb849d0d16 0x253431d85970939))))))) (q (q (q (q (q (q (w 0x343e21584d708de 0x18bc3f68393161d 0x2ba452382eb0a76 0x424487872b0a12) (w 0x1f742bb8c171a1e 0x1ffc40587691002 0x16ec3e4880d0b72 0x160a175c4b5099e)) (q (w 0x8742b386d51992 0x202424e868b0b9a 0x53c68582eb0b2e 0x1da4400879b127e) (w 0x1f24406880b0932 0x85467a42eb8b76 0x166440487b3096b 0x243e40685778b2e))) (q (q (w 0x7740f286ed05d6 0x16ec3e4849903c2 0x159c51b42eb83b6 0x325c3d94a378abe) (w 0x1f2440682c115d3 0x16645744b0f8b76 0x33263c08ae9901a 0xbae40381db05d6)) (q (w 0x33ea67ac46b0c89 0x342e574873f032e 0x34464068d0f8932 0x83448d807b0495) (w 0x344e1708c470c5e 0x32c3148cf3132d 0xb342c0872b0d86 0x1a2c30f8d130b46)))) (q (q (q (w 0x243c24e87b30f36 0x136413e85970b32 0x202c24c81310296 0x201c2dd87c9101a) (w 0x4c6688878105d6 0x344c104821d0da9 0xb1c5164c47988e 0x53c30f8c47145b)) (q (w 0x12743cd893f0d16 0x165c2cc890f1012 0x203424c87691002 0xbac40385bb0f92) (w 0x4c60988d110f02 0x159419c850b0c79 0x160429585270abe 0x18cc31a887f12fa))) (q (q (w 0x220417042eb85c2 0x1cfc5c945658b0a 0xb043d98881832e 0xbae175856499e7) (w 0x20043ee890f127e 0x203416e880b0932 0x1596405813109a2 0x168c2d388ed0b01)) (q (w 0x4c4268880d11db 0x24fa2b2c5651016 0xb7424c8565121e 0x76c0f38cc88acb) (w 0x159609885651a2b 0x18f24d6c3a31359 0x1604215842f0abe 0x342c406463d8b0a))))) (q (q (q (q (w 0xa44b18c009a2f 0x1fb4292818f0d4e 0x32141ad85090336 0x62c68085070a02) (w 0x345c3c0890f116a 0x12743458d030c1e 0x20342cb85991012 0x15943e485bd0ffe)) (q (w 0x4c4268851f0932 0x297c64441319016 0xa40c745658aba 0x72c28681c7116b) (w 0x340c2958529096e 0x14f424e868b0c1e 0x1ecc44087811a1a 0x18d4445897d18e6))) (q (q (w 0x16d43ff84990c5e 0x4c42d98807101a 0x3406686880c896f 0x62c2e6819b1909) (w 0x1e6c684826504d6 0x33f424e868b0312 0x1da44008d010a7a 0x22043c082e704c6)) (q (w 0x1f2425b8bf90f66 0x126409885b30b6e 0x79c6858780896f 0x16dc3e48807096e) (w 0x4c440684990b66 0x11bc23586468263 0x66c0c58c8488d7 0x330c49f8580896f)))) (q (q (q (w 0x51c2648c7b099e 0x14040c58195038e 0x4c440284991006 0x222c2dc85b51016) (w 0x2fe6319887f0c5e 0x132416584cf05d5 0x91c0a48147146e 0x155c3cd893f0412)) (q (w 0x1f742ae8c890aca 0x4c440287691002 0x1e042da880b05ba 0x201c24c8cfb1102) (w 0x6444342eb8b72 0x20242678c898992 0x2fe428485970a4e 0x18d448d897d05d6))) (q (q (w 0xb7409888050c5e 0x126467d88810f02 0x32d25fcc5b9100e 0x1c2c2e6819b0146) (w 0x9f449f827f04f2 0x1da4401880104c6 0x126c34582dd100a 0x330e2da880b0262)) (q (w 0x22d60e388b50395 0x21fc48582eb0b01 0x31ec0a388b50c26 0xb2c2e6816909ba) (w 0x2fe466182e1058e 0x33ec14f88810f02 0x201424c87691002 0x4c424d868b0c1e)))))) (q (q (q (w 0x16d440585b9100e 0x13762178a7685d7 0x2a3a53bc46f19e9 0x167c2938bf9899e) (w 0x51c62d894a9987 0x143428088b5032a 0x183c40284990a12 0xa7c098849b0d16)) (q (w 0x29da67ac5b3100e 0x33d42d88529074a 0x16cc5c788071986 0x201424c88010fba) (w 0x222c098849b0d12 0x25f431886d30c5e 0x165c40487810c6a 0xc2c0a38b3e9987))) (q (q (w 0x1e6c49f83d91a26 0x15742b385650aaa 0x4c440284991006 0x202c404829f05ba) (w 0x10bc0a484de8acb 0x24fc2c18581188e 0x19cc2b284b50f36 0x330c40585bf0a3e)) (q (w 0x343c3c085971012 0x1a2c30f82dd0932 0x4c424d863b0d2e 0x33ec14f82eb0ffe) (w 0x175c63310fe 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1787965338231652362),(14,1188999232510689289),(18,70124486732194071539032209),(21,1425454),(30,1090003066387349711),(59,12215115830),(62,465561775529117575319551556915063255744546),(66,13960339598),(80,8412683683694915084441),(91,968389381022015641),(109,25942769225122153660684405521167855167062856146970),(111,121508115734677),(114,36572035410387666129330190),(152,117654657196118),(154,2535581004225035443403865492676622),(155,14905419600110310195234),(168,886453927976544622506295017512),(169,1324114369164148775),(183,1819518576525467666),(196,133603213639863),(199,1342104577746755594),(211,11409399883),(262,11289920815357093109778),(273,118209782366383),(276,931043344219167655751412547668),(279,1441220604597764125),(281,15033229408),(283,127004197142558),(287,123708951093393),(325,8965986917367678427314),(333,1116998273120755879),(351,29319845686888028321480733),(353,7084252354570109820987),(372,4464548965583463874585),(373,794822187364695441219944677424),(383,14794739153262386675778),(395,30226318708691662164000839),(396,1468229559387750471),(397,1094493471136932041),(399,8523422700980582056135),(415,1080987069898670224),(425,181424519471114),(433,13245271208861257801798),(436,1445681871819456526),(438,128452353245149422426865676),(441,15168282794),(470,9187568545176607203530),(477,9150422813659485626426),(483,8265100726655300206736),(484,13577348635934797389872),(485,13097638680886774136866),(489,1522279351851835410),(498,15089733922307694649371),(500,109412078534798),(501,1441220608355999797),(505,16443416783),(508,133605831155925),(510,116560246309013),(527,9150548930945954291766),(538,113813211979918),(545,1094477526137757862),(547,100949106403997718168330257),(552,1117015867454570701),(565,123315045737123898500644930),(570,307039356319737415769300418588),(586,64987511112390551941013518),(587,117269494144196338226946082),(589,23757373539),(590,23757471843),(592,16242229475),(593,133056008208589),(596,4316799350066922192914),(602,1117026313418793143),(603,131956562305067),(621,122105197422654854925770786),(622,1585333595798102089),(623,13282160193960348811304),(624,2434149150677748454006948261855266),(625,13282196226605859799080),(631,1117024664621465768),(632,1080992019110232232),(633,1117020816129196200),(634,1117024664621220008),(648,277331515718236839119298248748),(649,307042076661049923723839471650),(653,8892375592454766067885),(654,131957301805228),(671,13208395741161340067878),(693,1445703312832978970),(697,136355885252788),(699,9150602991735749451862),(713,131957033476281),(718,213863334035514),(736,1751936541212688394),(737,114363102060686),(738,14315123789751604543522),(739,2312442300355490579888528234397714),(740,1823994135250616330),(741,1842008533760098314),(742,15089887040847405711394),(743,529900602323420399103912361998),(744,3023169),(745,235851754471504),(746,3547439),(747,3579064711052628901902),(748,3350793),(749,3481873),(750,3514641),(751,3547409),(752,115462278439071),(753,3449113),(754,3547417),(756,3416349),(757,3547421),(758,1292595222442278960),(762,3514655),(763,123709354033359),(764,14499591230488700059682),(765,14647165183078376472610),(766,11695686131284848214050),(767,14499591248083033849922),(768,219910647988282),(769,175934544551984),(770,3186983),(772,1441187618913443865),(775,3350827),(776,91583030719768198914498574),(778,3481903),(780,34155991687194967395319822),(782,67707852753721205614714937),(783,3350835),(784,869297544366366874),(785,2548015),(788,3547447),(789,13872496542763753201720),(790,12483543070),(796,4169432579004432842800),(797,3187043),(798,62476251402704427753448656560152133688),(799,222109671243834),(800,14647165200672710262850),(801,224308694499386),(802,14942313105852063088706),(803,15052993570294320398402),(805,3252551),(806,3187019),(808,3318091),(810,3285347),(811,1616836251993292814),(813,1085492868750647503),(814,127558852821063),(816,3187027),(817,1085485721589465289),(818,2908499),(820,15237519564973598654534),(821,309521583996816496009782427728),(823,1121529913046376658),(825,16175087821),(826,1544791853705740358),(828,114363102470286),(831,100949475365906288218857546),(832,1288072926217846801),(834,133605092802710),(835,122408203798455938494070850),(838,34156139369264188121284678),(839,1121520564579942554),(840,1504311682318065678),(848,2271889873848535090615370251567138),(850,27112915043),(853,4169450606599229603919),(854,12618036865563303231567),(855,134702725243055),(858,118211460325521),(859,1441187618846343197),(861,132506252337354),(862,1585335794821365789),(866,2454431560583041301546289728946210),(867,4169450593402942357552),(868,1382641371768307722),(869,4464634531228745654297),(870,1950089428668399638),(871,1544778107864006670),(872,1008923974476701785),(873,3416445),(874,1117026313418735794),(875,125359158263965),(876,11806425149669825175577),(880,3579064711051689263152),(895,1704143),(927,15168053418),(942,1585333595798167632),(949,106115154305178),(956,127558852665527),(959,2066283061724846432270),(962,74962256293719262833090758),(963,4169450602750334599185),(964,4464634540575601393744),(965,1067478470241165512),(967,1589832797848731696),(1031,8412557571909225906326),(1058,133605160050886),(1059,8264925050529462878257),(1060,1639378441399271468),(1061,1639378441399312428),(1062,864786793550454801),(1063,864786795631353905),(1064,12322934001327489499206),(1065,125359158403281),(1066,113813011112078),(1067,2914918868503522131982),(1068,11142049619144025038865),(1069,3383655),(1070,257522661627068779292225044518),(1071,3383583),(1072,2629919),(1073,176473696845846),(1074,131956563747018),(1075,1364647868610920486),(1076,31133455732197362028109866),(1077,9150621011627119288416),(1078,2629935),(1079,157784281153584),(1080,4169432588351825117201),(1081,932357836364963985),(1082,3547457),(1083,13577348635934461657136),(1084,2941215),(1085,157784281120816),(1086,1288059732078305294),(1087,3449209),(1088,15168135343),(1089,1697919189174255696),(1090,9150593986187708997784),(1091,133606233923782),(1092,1026940026482163865),(1093,3383599),(1094,3088671),(1095,13893189713),(1096,4464634536726975152184),(1097,36574175471427284195803161),(1098,4464634536726706651192),(1099,13872496542763753201752),(1100,2892063),(1101,194065882857486),(1102,3579064711049407283214),(1103,1117026313418776754),(1104,1896081971361808440),(1105,2892087),(1106,157786428866640),(1107,36573843430029008950460454),(1108,129755929600175),(1109,2535581007851665260734022372622370),(1110,4464634531777360625712),(1111,3481959),(1112,3579064711049407315990),(1113,3088695),(1114,91284893901607603404111910),(1115,14765670607),(1116,74962256293719262832951494),(1117,133605428486346),(1118,8523422700980246069390),(1119,8412692695292820635790),(1120,3023183),(1121,1026937277300465809),(1122,226505905602640),(1123,3547423),(1124,102816082608270),(1125,11142297321521979711530),(1126,34156139261147557071765518),(1127,103366643761179),(1128,1094478076094898346),(1129,1441214007528063023),(1130,2482463),(1131,134156727894231),(1132,770202401591640094),(1133,1585329197751664657),(1134,1026938926232289433),(1135,1040440377856114857),(1136,127558852591791),(1137,1013423728900579470),(1138,968374535870169230),(1139,11437526296992653131814),(1140,1080959577744744497),(1141,118211527385238),(1142,37783396483986936012668976),(1143,166578092195854),(1144,102266998014131),(1145,111610899841052),(1146,1445681871819423758),(1147,1771099121151404851214),(1148,1044962122311065775),(1149,2398346971950243561486),(1150,3514721),(1151,2892097),(1152,176478126571600),(1153,1026944424931434711),(1154,3481935),(1155,3514703),(1156,24181431311148993462222862),(1157,3449143),(1158,157786428899408),(1159,1117016966764617814),(1160,1585329197751697487),(1161,1026944424931369167),(1162,1040449725382910154),(1163,194068164870192),(1164,1026944424327389391),(1165,3383607),(1166,4464634531777360658488),(1167,102816284008602),(1168,2629943),(1169,2398324453952576495638),(1170,2810167),(1171,1292563883072208918),(1172,3449175),(1173,2810143),(1174,3247018808625449877526),(1175,3383639),(1176,3088727),(1177,2547999),(1178,1896046233139953686),(1179,1292563332980850710),(1180,8265069139324829949967),(1181,2810191),(1182,16309330130),(1183,9150548936445525671993),(1184,1040432131183337622),(1185,9150593984536427307062),(1186,2892119),(1187,29319845718421472788291606),(1188,9150593972441799458873),(1189,963869287847886934),(1190,14315123807345938333762),(1191,98967590600828),(1192,133606032556210),(1193,16309330098),(1194,1589797059895279630),(1195,102815008735374),(1196,102816149790886),(1197,3579082725451138383886),(1198,932341340804694166),(1199,133606502359210),(1200,2398346971951317434382),(1201,3383631),(1202,184174707933264),(1203,1121524408642306150),(1204,2744607),(1205,3247018808625449869326),(1206,2941271),(1207,1441214007528095791),(1208,1044962120432017583),(1209,100617327722526),(1210,85766269542459),(1211,4169432588351825379376),(1212,13208413754460270542886),(1213,2398328957551734079502),(1214,3481969),(1215,13209463093723271061574),(1216,72846304000435343800713352),(1217,2914801762269296582678),(1218,1080987070167130256),(1219,127007553347726),(1220,1441187618644942865),(1221,13557252179),(1222,10335445067),(1223,68916704763853643288092822),(1224,1026938926702100680),(1225,118211393175694),(1226,102816753819802),(1227,64684099083895969310842941),(1228,1400645325454360590),(1229,247607957051759260403119570954),(1230,1693481561117065272),(1231,13872496542762679066649),(1232,1288072927291629590),(1233,2398346971951317467150),(1234,4464580488031405129753),(1235,1008927826727501980),(1236,175934544551992),(1237,1116976274834137143),(1238,13577366650333038387277),(1239,120960373448863),(1240,1117024664621359281),(1241,13872496542762075086873),(1242,13208332681418425950255),(1243,13893157006),(1244,36572404372303933834919974),(1245,13577312602189237444625),(1246,1508768004556062768),(1247,34155991682700714220847121),(1248,7084261359569871495198),(1249,1360181105307025455),(1250,34154552728568326877552662),(1251,2398346976349900914710),(1252,103915594293390),(1253,96218677321870),(1254,133605428469962),(1255,62870599741574576577020040),(1256,102816283967647),(1257,12282306713),(1258,14094557338),(1259,1693481561116835896),(1260,3579060207452397428761),(1261,8855301942176215605295),(1262,123708951281806),(1263,9150449786876590481433),(1264,91819892490382),(1265,133605092835482),(1266,3449191),(1267,1445681871819456550),(1268,15101173914),(1269,1080992019110232231),(1270,15101214925),(1271,118211594215574),(1272,14430126247),(1273,8412710711340798935190),(1274,8412710711340798976150),(1275,936862535503962271),(1276,2535600817311215543840439949131810),(1277,864778549226750016),(1278,14094540954),(1279,8855301946026721869968),(1280,1026944424662982860),(1281,118211594543254),(1282,16242180192),(1283,74962367014717751138255046),(1284,1116998273120706712),(1285,113813011087519),(1286,125359426871496),(1287,13872496542762007986201),(1288,594269253753459171456334299278),(1289,127008090284191),(1290,1012721393541574235948121825294),(1291,8539496118570289373311757392994342),(1292,1094477526070509718),(1293,1094477526070542490),(1294,8486186851289478258712),(1295,3579082729848245289008),(1296,3023201),(1297,1441218405574606873),(1298,133605160050838),(1299,133605831123098),(1300,13960339654),(1301,1026944424327372998),(1302,123617277192009961460531234),(1303,13960339661),(1304,1585320401323089945),(1305,118211594494102),(1306,36574175471427284195794969),(1307,309521584144376938896866738210),(1308,3247018815222519644182),(1309,1026944424327373000),(1310,1288077324264357913),(1311,1094498968359362743),(1312,127007620407462),(1313,134156727935186),(1314,2066283061724846407694),(1315,1441220604597829661),(1316,103366643826847),(1317,1121529911972421813),(1318,188572754444368),(1319,3579064714900986707990),(1320,1914091971287842864),(1321,7600878243190485016591),(1322,3579064711049407315982),(1323,3579064710499651502097),(1324,3579060201952221806617),(1325,1040449725517127830),(1326,1026942225639629000),(1327,1099011914909311159),(1328,14564368591),(1329,1589814654229102662),(1330,3579064711052628934726),(1331,1950157048700657686),(1332,1292563883072307222),(1333,194065882890254),(1334,118211594469399),(1335,3247018815222519611406),(1336,13577312604388730871887),(1337,3247018808627060531226),(1338,1085494518957285542),(1339,122408351372412926619615298),(1340,1080988169074720955),(1341,136355885252797),(1342,118208171557006),(1343,1117024664621220025),(1344,102816485294234),(1345,157240564899862),(1346,193528878342232),(1347,36574175471422335386845231),(1348,13577366650333038239821),(1349,2951834876848101343246),(1350,1117026313418997970),(1351,15571149026),(1352,4169319985712931749905),(1353,124258371453102),(1354,1288077325875011598),(1355,29319698144468883112124441),(1356,226505905635408),(1357,13577312604388260962352),(1358,3514711),(1359,101167352135847),(1360,4612122915974116999197),(1361,12349530290),(1362,4169401058206027432006),(1363,14497276114),(1364,13960339658),(1365,118211594543306),(1366,11437373169657520209951),(1367,15906521293),(1368,1585329197751697425),(1369,12618009843415447429145),(1370,3579064714901121007686),(1371,118761685827743),(1372,1288077325875011610),(1373,13208413754460270772294),(1374,824256049930616982),(1375,3579082729849721864214),(1376,869295345343209638),(1377,136901480038553),(1378,1044962122311065769),(1379,136904701657257),(1380,127008761307302),(1381,14765670605),(1382,14430126223),(1383,118761685901462),(1384,247605539200120032794440384522),(1385,3579082725451138416654),(1386,103373710105501258672758809),(1387,2951834874649078087697),(1388,2398328957001978265617),(1389,193528878342224),(1390,127008023134391),(1391,1504311682318065738),(1392,101167352135719),(1393,972886933268275348),(1394,4464580488581832212536),(1395,157784281153592),(1396,117659556765782),(1397,6774572421017909044438524787998786),(1398,1094506666350182602),(1399,131956563632332),(1400,118761685827607),(1401,96768768655505),(1402,2434166482744992868098160277864488),(1403,55497297295262840561903855236347904066),(1404,15532703509395867631641),(1405,14765645978),(1406,120959836577951),(1407,127243907144476693860114454),(1408,13892698183),(1409,133606166577322),(1410,240186967199489090452912824335),(1411,12214755382),(1412,7626953570371634206016490371997718),(1413,14765604891),(1414,14764630091),(1415,8892294510617029165117),(1416,118211594076303),(1417,235851754438736),(1418,176478126538832),(1419,1026931779137937562),(1420,931039717331005828323848421448),(1421,133606166544550),(1422,9150679562278284198098),(1423,133606502359242),(1424,1044962121573015718),(1425,826968127673954191921234853906),(1426,103375628089503363965288518),(1427,1585335794821431325),(1428,12323911273100780077126),(1429,1585329197751664719),(1430,16309223639),(1431,101167352111263),(1432,176478126571608),(1433,3579082729848245289016),(1434,1013428126947156118),(1435,106115422855322),(1436,7342241038884607246416),(1437,1504313881341321230),(1438,103366643802266),(1439,127008761258150),(1440,1441220608087564344),(1441,4612122915974116933661),(1442,3579064714901121007638),(1443,127008761258167),(1444,9150404751430072582169),(1445,68310581210171699127435312),(1446,118211593429015),(1447,127008090284182),(1448,1089973926376063130),(1449,118761685852310),(1450,3579082725447916797974),(1451,127558852821159),(1452,1089973376687325334),(1453,827009236169709322316370542671),(1454,1121521666105204940),(1455,1017926229285093550),(1456,127008090284215),(1457,125358218363022),(1458,1121521666105114777),(1459,9003105598140983894171),(1460,1441220604597854264),(1461,96721961640393735368302640),(1462,8929070911221921120426),(1463,1026938926433222798),(1464,23878683266346477934526481),(1465,16309354727),(1466,102266796220470),(1467,1094478076094898349),(1468,1288059732078313497),(1469,1026935627563204762),(1470,1094478076094898330),(1471,133056343654570),(1472,100957481297870273901068358),(1473,103366643761311),(1474,133606166700245),(1475,109413152407694),(1476,1094478076094881962),(1477,3579064711052628934670),(1478,819754099772031030),(1479,1121529913046163637),(1480,1040428282691272873),(1481,11812593834),(1482,1085481323207401670),(1483,1914160141344309296),(1484,118761685827751),(1485,571996609764109550677930729494),(1486,8265082710607321956496),(1487,864795044317855900),(1488,1026934528051200142),(1489,1094498968359354550),(1490,1896081971361939512),(1491,133605831139506),(1492,1094498968694898870),(1493,2028404386888390116774549011972106),(1494,1040432681274695830),(1495,118211795869846),(1496,1099011913835569335),(1497,8929093429220057890970),(1498,1040450824424702118),(1499,15168299178),(1500,132505178554538),(1501,11031603344631304355874),(1502,128107534688406),(1503,1445686270402904102),(1504,616567892894588971334980010152),(1505,124258572648602),(1506,1080988167933608090),(1507,15503999119),(1508,6973162020229423120398),(1509,118210788769881),(1510,127008760971415),(1511,106115422896282),(1512,100615985512590),(1513,8855455082709381497006),(1514,101167352037535),(1515,133055739773139),(1516,8486511180284925698087),(1517,127007553347743),(1518,16107651184),(1519,13825065019),(1520,510087517066008461280727744538),(1521,927828394320977935),(1522,12322888959833724805134),(1523,13577312602188029493265),(1524,4169401058206027431950),(1525,68613513974664914764382374),(1526,133605092712623),(1527,31133086873890274500878350),(1528,12617969311018801094687),(1529,34155954726156673856249878),(1530,7600896314770914394139),(1531,8855274911783164182555),(1532,15503999081),(1533,15033909344),(1534,132506319167658),(1535,3209985700644520189966),(1536,12322934001327489499150),(1537,927820696397815889),(1538,131956563591322),(1539,7600923336362504347663),(1540,1346612574749343754),(1541,8929021365024385925136),(1542,1089970077414260850),(1543,1026926829993599151),(1544,8929093425371431690354),(1545,837768498281513018),(1546,102816149790893),(1547,1117015867252736089),(1548,810742502202261534),(1549,864790096045736000),(1550,8486466149785069477952),(1551,133606233923750),(1552,102816753819818),(1553,101716571013289),(1554,96218878623886),(1555,842269349196808334),(1556,1080977166776803345),(1557,9150287705671201398812),(1558,1860030631871332366),(1559,96217939001494),(1560,118209245339802),(1561,7600761199081552486428),(1562,1860030081779941390),(1563,1026944424662982810),(1564,118210855952538),(1565,7600878270131204579382),(1566,8486321976872633163830),(1567,124258371461295),(1568,127005405601934),(1569,127008761053359),(1570,96768768680081),(1572,11812593815),(1573,7896134288640320413774),(1574,779216754383495198),(1575,111225640025577860217970735),(1576,26599578134329822517215302),(1577,8892357580805304320145),(1578,120960373448861),(1579,102265185607710),(1580,133606166700233),(1581,1121523315976249510),(1582,1121524412602171542),(1583,8966144564796321235098),(1584,1508732266602610702),(1585,96768768680078),(1586,8929061902373466046630),(1587,9150449805020680085568),(1588,128104850071694),(1589,238046347968526),(1590,31133418919791602235465750),(1591,14094123101),(1592,13208337187767973437478),(1593,14362001467),(1594,31133086873891927057096778),(1595,1035941172315086919),(1596,12349530255),(1597,9150666051479267508390),(1598,100949475365906288218857486),(1599,1117019159747502185),(1600,1062973769357050028),(1601,8265069165717538734161),(1602,131956563345578),(1603,1116991675178483832),(1604,133606233923810),(1605,96768768712870),(1606,130303671894157),(1607,9150679559526753444023),(1608,124806650757288),(1609,8412557571359201657000),(1610,8929151952371149840465),(1611,12550799535),(1612,15089733908563597959195),(1613,120959836577949),(1614,68915671624569631903293594),(1615,96218677297297),(1616,109413756493990),(1617,8412557571909225906343),(1618,13577853039091116277777),(1619,102815746203699),(1620,12618036865013211848726),(1621,100617059385486),(1622,131956563386538),(1623,5829819707764255350814),(1624,1040432681274720431),(1625,10335526995),(1626,69823878640316744065187990),(1627,133051511185438),(1628,1040437629345456297),(1629,7600770183740147687454),(1630,127004197232670),(1631,8375664084311025746090),(1632,1288055334031802385),(1634,911191878887144663699973390383),(1635,810742502202212376),(1636,117659556036654),(1637,927840490828922958),(1638,8486430115490425069607),(1639,8929151935873978343439),(1640,963853886832238615),(1641,7896044219949998620695),(1642,963870386016215063),(1643,69518842685763405895426071),(1644,1008905284121591904),(1645,1035926881885814886),(1646,31131869213123432016953358),(1647,9150620988537844391975),(1648,1094500068206264470),(1649,133606300901577),(1650,133605092892873),(1651,1094502817858248858),(1652,34155733486838173420216342),(1653,1441187618913378321),(1654,12322780866295170981919),(1655,100949106358957323512569887),(1656,11437373169657520111647),(1657,68312204802888756097458237),(1659,36574175471422335386771481),(1660,1094498966815842487),(1661,117660227444822),(1663,15168258091),(1664,16242098262),(1665,8855455086550624944209),(1666,7464521013674876222200774142902320),(1667,117661367976014),(1670,133055269281878),(1672,117659489034326),(1674,963832448436150321),(1675,124259176669270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574520,get4 s2574520 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574520 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5240658b7d0f35 0x17342cb88b51012 0xb3416587810e56 0xbac15c8cf3058e) (w 0x1da4400862f1116 0x126c345860f0932 0xbae67d829f0262 0x15960b380a304bd)) (q (w 0x9ac13d879b0e16 0xb9416382cb0b9a 0x1da440082e704c6 0x126c345880505d6) (w 0x79c3c042eb8262 0x137a385c8071102 0x9e448e8581085e 0x7840ee8497146e))) (q (q (w 0x1a5c3b488011992 0x76c098849b0c76 0x202c28f863310fe 0x1c2c2dc87ff0b66) (w 0x16643d9849905d6 0xb1c24b8780988f 0x1ecc3858c47161e 0x12643b488010b32)) (q (w 0x76c098849b0c76 0x58c49f4c4785d6 0x65c58781d305c6 0x202c1f584970f02) (w 0x16643d9870b0b66 0x12643b48801188e 0x126c31d82dd100a 0xbae17581db0262)))) (q (q (q (w 0x2032385c1651591 0xe8c29642eb85d6 0x31a463d452d8c7a 0x142c31e4c478992) (w 0x9a42e6452d8a5a 0x32842664cc384e6 0x33ce028874a9993 0xca407981c90fda)) (q (w 0xabc0c58bc7002e 0x4ec09c86d5190a 0x4c440284cd18f6 0x126444087810b6e) (w 0x33d617587c90b76 0x92c099807b0419 0x33d40a388b5048e 0x165c40484b50f36))) (q (q (w 0x20342db888b1236 0x126c345861f0c1e 0x1ecc44087810262 0xbac3e4849918e6) (w 0x1ae45fc852c8267 0x20043ee81330d4e 0x1ffc09888050932 0x16ec403880d0b7a)) (q (w 0xbac3e485b71016 0x330c25b81c68267 0x12d467a879b028e 0x200444585971012) (w 0x16dc405880d0ed2 0x4c424d868b0266 0x31cc3d988810f02 0xbac3e485bb0932))))) (q (q (q (q (w 0x149c2868cc28a5b 0x132466484cf0f36 0x201424c87691002 0x16ec403880d0262) (w 0x187e13185b71016 0x12de0e384b71169 0x143429384cf16ad 0x202425a879b1986)) (q (w 0x14b4353861f0b2e 0x1ecc24d81330d16 0x12643b4880118e6 0x201c4068131100a) (w 0x1f242db880b0b76 0x2e043f6413385d6 0x1afc4be8329135a 0x132418684cf0b02))) (q (q (w 0x8241238147099a 0x173451b821d0daa 0x19443cd81e303be 0x1a2434584b50f02) (w 0x1ecc24d88091102 0x1da44008c730b2e 0x1ffc09888050932 0x16ec403880d0b7a)) (q (w 0xbac3e485b71016 0x14b64b1891b0266 0x1e043cd81df1985 0x202444084b50d16) (w 0x14b42cb87b30936 0x12643b4880118e6 0x16ec403880d0262 0xbac3e485b71016)))) (q (q (q (w 0x26b431e452d8266 0x126440087dd17f2 0x16f43ff8131100a 0x202c2dd8807101a) (w 0x1a9c17587c90b6e 0x1e6a296c52d0d72 0x1e040ef8cc30aee 0x200424d868b1a22)) (q (w 0x203409884990ed2 0x16dc40585bb100e 0x4cc29682eb0f92 0x31ec0098c688263) (w 0x4ce47c8163099a 0x1fb4376805b0109 0xbae1c9839d074e 0x165c4048cf90311))) (q (q (w 0x1a3a24dc5990f66 0x2444683452d8196 0x341428485a509fe 0x18d431b897d11fa) (w 0x16d43ff851f05ca 0x252c56388048aef 0x20240e38b8f029e 0x14b42cb818b032a)) (q (w 0x14b63cd87811116 0x14b435385a71a09 0x1ecc2da87ff0a3e 0x15dc166872b0582) (w 0x14ac19c89f88a5b 0x2a3c26785810b0a 0x71c0a78149100a 0x1f7428485010316)))))) (q (q (q (q (q (w 0x21fc3cd87810ed2 0x15de31a897d0c66 0x33142938bf91009 0x1e0431a897d0aee) (w 0x187e0658afa8aef 0x133c2688a8f1009 0x15dc17088ed0c7b 0x16ac29345779116)) (q (w 0xb8431e85ab8b02 0x15dc31786a70d72 0x14b4405893f0b7e 0x345c3e4851f0936) (w 0x14b61ad8a928937 0x62224dc49b1019 0x23445c981b5197e 0x1ecc0cb85971012))) (q (q (w 0x15de3c0880d18e6 0x11a4239861f0e55 0x19462d2848a8c7b 0x23f431a897d0a52) (w 0x32c395468f8c6e 0xae416682b50d7f 0x1ffc175868f05ca 0x167c2934881832e)) (q (w 0x18d443f897d0b02 0x134447682e10c66 0x165c404849f100a 0x22042da880b127e) (w 0x1f244068c730f66 0x126c3c085770936 0x1bb402b80848aef 0xe4c1ce83a70fda)))) (q (q (q (w 0xb3435f89969103 0x22d6440868e8d7f 0x51c2c082630885 0x134466284bd0b3e) (w 0x22d43ff85b51016 0x18cc31a887f12fa 0x20142cc87b30262 0x22d62cb8809093e)) (q (w 0xb84476c2630311 0x1ecc10a86bf116a 0x216c2cb85991012 0x180c5c148b5901a) (w 0xe74028874b0d1e 0x26dc2da87ed0ffe 0xc340c580411016 0x13040e381cb09a2))) (q (q (w 0x127c402814f097a 0x165c2cc88090f66 0x4c440688b50f36 0x216c445849b0f92) (w 0xccc59445778aee 0x11bc31e846b0fda 0x20043ee848d0916 0x23b417348b58ca6)) (q (w 0xe344e1850291db 0x265e02b898691f3 0x20342bb862f16d5 0x28de24f8d0c9387) (w 0x122a563c80d0936 0xb9444085290b5e 0x24fa57dc5b50ffe 0x23b63e482e711da))))) (q (q (q (q (w 0x1ecc56384a115f6 0x126c3e4880d1386 0x15dc35386770c5e 0x15de0ed8ae88937) (w 0x126e3e48d150935 0x20324e1ccfb1019 0x252a51bcd17146e 0x7dc0f882b10426)) (q (w 0x12f40a381d305da 0xbac29586a710b6 0x13442cc87b3032e 0x345c51b88050942) (w 0x20342de87ff0262 0x15dc24d85b71016 0xbb621588aa85d7 0x1bb42bbc1030e95))) (q (q (w 0x15da455c04900a2 0x16f43ff8c0100a2 0x13fc1bb8aa88aef 0x72251bc35b15de) (w 0x62c2ea80f319e6 0x1b5464286b1055e 0x4e45e380170a56 0x31ec26684cf0276)) (q (w 0x1e042db851f0992 0x1fb41ce849f05d6 0x2b1e24d85bd0ffe 0xd440c588ab1211) (w 0xbac3c084ff0a02 0x126c2de87ff073a 0x2d2c32583189157 0x13d40c5860b065e)))) (q (q (q (w 0x2a3c0e384b702fa 0x142429486b10baa 0x147c56381471156 0x1ecc25982eb0f02) (w 0x1fb41ce849f0b6e 0x12de24d85bd0ffe 0x1b4466880510b9d 0xabc07981150e96)) (q (w 0x2f1c00b86d5190a 0x133409d8139061a 0x12d43cd880b18f6 0x1ffc3f6839d0b6e) (w 0x12dc0f486ed0b7a 0x1ecc24f851f146e 0x20342cc85971012 0x173e17587810936))) (q (q (w 0x87419782ed0afd 0x19644a588b910fe 0x6542bb815f0032 0x167c27f850106a2) (w 0x200c3ee85090a42 0x202c2de87ff0ed2 0x127c51b87ed0b6e 0x16643d985971012)) (q (w 0x1bb40f1851f101a 0xd442bb42ed83d2 0xc043538aed12c6 0x133c0be84f514e2) (w 0x1bb42e782ed16e6 0x28dc3f684b703d2 0x165c2cc8809093e 0x16f43ff85b70a3e))))))) (q (q (q (q (q (q (w 0xbac3c0849b101a 0x10ac217831682fb 0xc5e1a88c0085db 0x10ac2178cc30c8d) (w 0x16942cf866b0b02 0x26b4295852503be 0x12f442d86a70d72 0x243c3cd8d03029e)) (q (w 0x4c43b488010fba 0x20342de87ff0a3e 0x201426882eb0f02 0x10be24d85b71016) (w 0x1a9c176885b0975 0xdfc440852b0cd6 0x201426881311002 0x1e6a176c5a50a16))) (q (q (w 0x51c0a782630886 0x216c43f84bd0b02 0xe7429586a70d52 0x4c42cf82ed0fda) (w 0x1ecc250880509a2 0xa2c22142ed8b32 0x51c0a7879b042a 0x134417685268887)) (q (w 0x148c32842ed900a 0x12de40685bd0ffe 0xbb425b88810a49 0x1a4c42d88fd0d4e) (w 0x16643d98443097a 0x2014268842f0942 0x16f43ff813102fa 0x126c2db880b101a)))) (q (q (q (w 0x2aa20bec2eb0f02 0x247a175c35b1772 0x84c357855908ba 0x14cc0fa894b0a06) (w 0x201c5c9819703f6 0x31cc3d9819702fa 0x10be4068d0d05db 0x122c27c839311f1)) (q (w 0x203431e82eb06b6 0x18dc47e862f1116 0x16e43ff85b311da 0x110e0be88070b76) (w 0x1d2c3cd80cd17a1 0x71c0208051029e 0x22d224dc18b0392 0x1ec01483810b96))) (q (q (w 0x92c0e381cb0982 0x1e6c49f814f11ce 0x203409887690fba 0x10bc3c085b31016) (w 0x16e43ff85bb0f92 0x3a2014c17d100e 0x2ec066874b00a2 0x126c0148215056e)) (q (w 0x216c47e84430fda 0x217c445891b12c6 0x1ecc476862f0c6e 0x16cc24f880518e6) (w 0x1e040be88070b76 0x62c1754131885e 0x53c01481c70fda 0x1e6c2178781100a))))) (q (q (q (q (w 0x216c4b1891b1116 0xb9c31b88fd0c5e 0x31cc3d984b5127e 0x16ec3e485b30262) (w 0x261a014c17d100e 0x2b240a381c50082 0x14bc54741c58316 0x122c1c981c50a02)) (q (w 0x222c21787810c7a 0xb9c31b88fd0c5e 0x31cc3d984b5127e 0x16ec3e485b30262) (w 0x201c40685b90ffe 0xfa20e2c02902fa 0x51c3a584cd019a 0x7240e3804100a2))) (q (q (w 0x14bc64442eb8316 0x7143f682eb0a02 0xb9c317888b0052 0x31cc3d984b5127e) (w 0x16ec3e485b30262 0x10bc3c0817d100e 0x5840eb40299a02 0x1bfa0e2cc790263)) (q (w 0x79437682eb8772 0x1f2401482ed0f02 0xe060be88070b76 0x14442e685670b61) (w 0x12241ca842b0c8e 0x137431886d30916 0xd3a1f4c63711fa 0x133c1e1802315be)))) (q (q (q (w 0xc2c20d8c17090a 0x24742c0835106b2 0x315413c846307b2 0x11ac39585cd0196) (w 0xfa423485a108e6 0x258c43f88fd09ba 0x200c31786330c6e 0xe043f681e50dda)) (q (w 0xbb43c081e103ba 0x1f242d9880b0052 0x1da42dc87ff0b76 0x201c40687dd1002) (w 0x24fa176c9c302fa 0xbb417182630312 0x16ec3e489c30b66 0x29d2176c17d100e))) (q (q (w 0x51c0a78805093e 0x10ac36284de8703 0x122426e8581072a 0x246c47e86b90916) (w 0x1fb41c088e70c4e 0x1e6c0ca894b05d6 0x82410a8213056a 0x168c2d486bf0196)) (q (w 0x78437685cd0d3a 0x1f74587878103ca 0x16cc40587691002 0x16e43ff89c303b6) (w 0xb7c16582c70572 0xbb4166872b0052 0x201c40685bb0f92 0xa64068d0d02fa)))))) (q (q (q (q (q (w 0x1aea0bec0c50b81 0x56462d42df86b6 0x140a176c49f05d7 0x140a1c0c51506ae) (w 0x27da1e1c51506b2 0x7bc5f343e98726 0x110e0a388e6885f 0x39a242c55d1339)) (q (w 0x24d224dc85f0552 0xa8607385f10542 0x2de442f862f0c11 0x13e61ce8892896f) (w 0x12f4260833509c5 0x5f6061817c89c7 0x73204ac0950b81 0x1274271450b8c2a))) (q (q (w 0x144666a874a89c7 0x140a28ac8d50391 0x314a290c1ad036e 0x31245d643bd877a) (w 0x14960c28ac48a47 0x14be0f280490391 0x1c822bbc26f05c5 0x1b2410645cf84de)) (q (w 0x18c62d0891c8c13 0x1ae417185ad0b05 0x192e54a87948c7b 0x160c17185ad0911) (w 0x246c47e862f0d72 0x24cc67846518c4e 0x1aee2d084888d5f 0x1fea35fc0cb1939)))) (q (q (q (w 0x12242458423073e 0xadc0d782da8d93 0x179c06346d18566 0x165c39b40c7800a) (w 0x732376c2150bcf 0x62c3b4c0eb11aa 0x1e6e2cb883e8f03 0x10323ffc86101d1)) (q (w 0xaa400c2f505f2 0x75c0154803832e 0x1040a381c3100b 0x1fc30441c383b6) (w 0x232401546098256 0x22065c9802a9017 0x22ae04d8a691571 0x23ea167c5fd059d))) (q (q (w 0x146428145fd808a 0x235613284da916b 0x1ca2476c47316a9 0xc544da48f9859a) (w 0x18fe322863e921f 0x65c15a8b9f056d 0x24d626687329267 0x293a49fc197193d)) (q (w 0xc3e18784210732 0xd6445ac1951169 0x26b603081d8933b 0x1bda2fec1e50bf9) (w 0x1b2636484890846 0x270e39c8c330eb9 0x11cc4218c030eb9 0x1bca364c6c91386))))) (q (q (q (q (w 0x270e61486eb073a 0x922276c4ed0995 0x6ec5cf48a39146 0x2b162cb875a94eb) (w 0x7cc0ea4ac78eae 0x24c4e24ac98322 0x294e529874095bf 0x2ba64d58b490e01)) (q (w 0x277e4d589df0e09 0x100466a80930df9 0x2c3e0ca8bfc95f7 0x1c52594c5970e31) (w 0x2444d04b498b2e 0x2d5e5a487189697 0x2dae0fc815503ad 0x1f525c0c597129d))) (q (q (w 0x2cfa5cfc597110e 0x8140a2415f82be 0x24f44134bb98406 0x184630881cc927b) (w 0x2f4637b826f0dc5 0x2a6a528ca510be5 0x1243734a9b83ce 0x28844884bfd8f8e)) (q (w 0x1e3c4884a219536 0xb3441e478f873a 0x23fc4694c338e6a 0x11b43234c539222) (w 0x188c4734c5b88e2 0x165c40d4c73839a 0x32762cc87b49913 0x31860a78c6117c9)))) (q (q (q (w 0x2cce211826f1665 0x111a041c0830951 0x30240c744a992c6 0x5746324c09805a) (w 0x327e131825e98cb 0x72c1738cc5828e 0x33464908cf09993 0x16a43184cf385ce)) (q (w 0xb8c4698c328c63 0x33ee04d87aa99eb 0x6fa67ec4730e6d 0xcac2654d018572) (w 0x235646a82e29a07 0x932542c8fd1509 0x145c0df49999332 0x1f201bc037032a))) (q (q (w 0x160a03ec963125e 0x53c63841bf8b42 0x9bc211858498e3 0x341e18a84c09a0b) (w 0x1ce247fc8ff1221 0x9bc3fd45cf8b9e 0x9bc6434d098f32 0x8241264b8d971a)) (q (w 0xf342324d0b8562 0x34362cc87ac88cb 0x1d5a0d6c1ad0289 0x3040744d0f81fe) (w 0x3a465787549a23 0x32be2ea88c70396 0x344e3d880510e85 0x142a68acbdf0f61)))))))) (q (q (q (q (q (q (q (w 0x253a285c5f3029e 0x2102609cc130b32 0x1efa68bc59b0b32 0x346668b87c30b2e) (w 0x23360c585091199 0x1b7265eccbd0eb5 0x2fdc0f486e50182 0x346e411814497ef)) (q (w 0x34765a5839d1149 0x1f0268fc3151061 0x6cc58f4d218866 0x10cc4214d239606) (w 0x34843814d258e32 0x1c645a5875a9a43 0x43c5f180ea9a4f 0x16643d84d298122))) (q (q (w 0x1d0c5a587029a57 0x1a0c4638d270b32 0x1c245fa8a3c9a4f 0x34b6239873897eb) (w 0x1ff2697c5990e45 0x1b92698c72908e6 0x11cc39a4d338b32 0x10944064d35907a)) (q (w 0x34b44214d378e32 0x1d5c62688d09a5b 0x165c6064c4d8b2e 0x343668687d89a73) (w 0xe7c699810f1a5d 0x34ae239848d1a56 0x2c43a48d2917e9 0x1a0c46380b11a4e)))) (q (q (q (w 0x1bfa693cd2b17eb 0x349e6938d298726 0x24bc34188c715a9 0x315c56ac48d0cee) (w 0x1222693c4691a4e 0x102a5facd2717ea 0x122433b892f1602 0x231c04880eb0082)) (q (w 0x2fd469384890d06 0x16ec41e4bf598ae 0x2b5262bc7fd1a3a 0x1045d04ad59a52) (w 0x28f4075835b0176 0x11a42448683118e 0x1d6c0488c5715aa 0x227256acbf5105e))) (q (q (w 0x20e25facbe31386 0x349e21287f91a3a 0x1ef256ac42515a9 0x62268ec7b11a3a) (w 0x2862145c2150516 0xa2c56a4d2b801e 0x349e2cb8d268517 0x349a5f7c05117dd)) (q (w 0x349e2128c570b76 0x34ee2558c931545 0x22c408f8393132d 0x34ec59b80bb0196) (w 0x223c458411f8906 0xa046488b370176 0xd6c01e84a1023e 0x10040588d270b76))))) (q (q (q (q (w 0xa2c56a8091084a 0x16ec2cc8d1c823f 0x2b02145c42518ae 0x154c4324ac182b6) (w 0x28a256ac46308ce 0x2964458830d0726 0xd6c5608ad50176 0xa2c2dd8091084a)) (q (w 0x3194250428b823e 0x16ec01e4a598276 0xa2c52c84011a4e 0x622145c11f050e) (w 0xa2e145811f050e 0xca452ccc79136d 0x10042dd803d0942 0x47c1458d27050e))) (q (q (w 0x47e4f7825e807b 0xfe4546428b815e 0xa41ed828a87f3 0x2dba145c2f1007a) (w 0xc1c22a49ef8022 0x2a0e4638a829583 0x1bd262bcd39129d 0x210a632c7f9073e)) (q (w 0x349e3e08d1d8b32 0x34e641e85971071 0x34ee0288bdf1a25 0x1445f44d3d8396) (w 0x35062cb87fc9a7f 0xd6c5e94d438ff2 0x35161458d1897a7 0x2272087c10f1a61)))) (q (q (q (w 0x1fb444ec051073a 0x12b42634d47900e 0x352e0b3825e9a93 0x231c07480bb166d) (w 0x34e41ce848d0d06 0xa0462b8d4300a2 0x16ec01480af1a96 0x353601e828b1a8a)) (q (w 0x28a26a7c0af0051 0x296c20b83ef110a 0x35346a78029064a 0xf405884830b6e) (w 0x2240578d469a9b 0x29e26a3c5bb007a 0xc0459bcb3708ba 0x6420b83ef08aa))) (q (q (w 0x97c08f820f18ae 0x128405884831546 0xd4445a8a789a9f 0x350c62b8d391a7e) (w 0xa42db8d4f0502 0x12846a2803d1a8e 0x351e2dd8d4d0516 0x97a6a7c20f18ad)) (q (w 0x353c0a080af13de 0x6545db49ef9546 0xa44f7828118ae 0xf46a684a11a8e) (w 0x203a4f7cd450516 0x4f41438029015e 0x351401e89ef0272 0x27be2cb880c807b)))))) (q (q (q (q (q (w 0x30b633b839f1859 0x34926a2c325082d 0xa2c05885b70f36 0x115201ec03d0866) (w 0xa2e20984190686 0x18b222ac325117d 0x62465b4d47807a 0x32de01e875b1a8e)) (q (w 0xa1c60c82d31899 0xf43ad8cb70502 0x166438c403d9a8e 0x32de01e8c4d8e06) (w 0x2fdc69e4d47822a 0x231c12f80e9028e 0x2fd434180890baa 0x13444dd4bf5891a))) (q (q (w 0x2fde053811e9377 0x2fd269ec10b196d 0x2b525facbe31386 0x2fd4551835b019e) (w 0x97a5fac5bb1a7a 0xa405384170032 0x2fd420d8d270846 0x351c68c85b7196e)) (q (w 0xa246264bf58c5a 0x21c25fac03d17ea 0x26ec3ac487183d2 0xf42db8716996f) (w 0x351e14481889a7b 0x34f42db88430f36 0x6245a4479b97ea 0x34f601e871917ea)))) (q (q (q (w 0x331c1698b771691 0x2fd469e8281050e 0x1322140c03d0e32 0x1592143c15d0306) (w 0x7225a4c2810512 0x1cc40a248ef91de 0x118c4d38466998f 0x2ec3fc835b134f)) (q (w 0x231c4b180e9088e 0x11424486830cee 0x1cdc41986f508e6 0x19da69ec4830b2e) (w 0x1b243fe84a98952 0x108c69e88370df2 0x2fdc0144d3d8aea 0xdcc5778b371a7a))) (q (q (w 0x83c0858c57032a 0x12842dd82891546 0x1e6c1408b491a8e 0xa044e9811517ea) (w 0xb403c80c68503 0xa240c48ac686e7 0xa045fa803d0dfa 0x1cd2140c0f9007b)) (q (w 0x1eca144c6dd074e 0x16643cdc703084a 0x1be4438883c9547 0x2cde0568d4a90e3) (w 0x1ec40f480490269 0x2d262cc86e50f7a 0x133c024865d070d 0x2d2437c88710ffa))))) (q (q (q (q (w 0x270c364867712c6 0x305c24f81c117a6 0x16ec2418b370052 0x197614085b7007a) (w 0x1eec1d384730cd5 0x1b9439187bd0f82 0x31fc4384b378b32 0xa042db8b37107a)) (q (w 0x2892140c5bb0cba 0xa0420d8c17015a 0x34642db803d0906 0x19760b38bd48503) (w 0x3fc01e81030501 0x1fea140c2f1007a 0x1bd2438c6f70092 0x6f46464b37999e))) (q (q (w 0x276e0e089da837b 0x2bea5a4c4ad19cd 0x80c01b4afb8486 0x138625284e0806f) (w 0xe1201bc2d9006d 0xc0c1e34bd3873e 0x3343b5803c878f 0x281401ec03d0502)) (q (w 0x14ac4608be48503 0x188606586208ed7 0x1ec25faccbb0ea5 0x1b925fbc7bb062a) (w 0xc543fd4c578b36 0x32ee4828be4991b 0x333e16982d11819 0x1f72673c3a117c9)))) (q (q (q (w 0x21c467348019002 0x7dc01548718dee 0x351e0b18c7a9a7b 0x1ece3d984230f69) (w 0xaa6a3cd470055 0x108c4064d4b8a46 0x165c41e4d4d9036 0x35462cb88429a9f)) (q (w 0x1cb26a9c11b0df1 0x46c40d4d559856 0x27b45008aa68237 0x1144774d5787b6) (w 0x1e4401e881a9ab3 0x321c2118cd88f23 0x108c40a4c879296 0x1f0266cc83b100e))) (q (q (w 0x14243464d5b8f66 0xac2de82809abb 0x3272140c2f10312 0x1e44140802b007a) (w 0x6440a2403d8b7a 0xf417981c48503 0x164092403d85e2 0x1e464ea87c685e7)) (q (w 0xacc5e4c18b1791 0x2e5c2814c9d856e 0x279e4f382e4972f 0x118c1e68469157d) (w 0x21d44694abf88ce 0x35862cd87d49abf 0x106c21184130051 0x35962cd87b09ac7))))))) (q (q (q (q (q (q (w 0x1c626b3c4231011 0x5540e94d698212 0x30743e3415583f6 0xe2e32d838a9ad7) (w 0x2fde63b859917ed 0x35b63ec84730e49 0x35be1e6846908bd 0x215a69dcd3b0c59)) (q (w 0x2dec5144d7186a2 0x8e412b4d7386b6 0x35de19484a09aeb 0x75c0ec817f0501) (w 0x97465a821a8503 0x13d42c9813b0272 0x16ac170421b895a 0x216c43a86a70d72))) (q (q (w 0x79c47a425d8d2a 0x35243c2459391a6 0x1e160f385268b57 0x18e21aac3551401) (w 0x31245d748f583de 0x32d6088871a9893 0x10ba288cafb0a21 0xc7c4224d4992fa)) (q (w 0x35e60f786e4863f 0x35ee25584af09fd 0x1e524efc9df0f29 0x1d1460387d119ba) (w 0x4c007841699bb 0x35fe02386f89afb 0x7bc047826d16e1 0x4443d687030dca)))) (q (q (q (w 0x35e2089c113021a 0x9d45cd4b7181ee 0x124616848a9af3 0x24343404c2d873e) (w 0x5341254d81873e 0x23f4488427384e6 0x36160478ce89b07 0x23726c3c4d1085d)) (q (w 0x8040eb4d898642 0x363649380e69b17 0x363e3a4839d0ea9 0x1d4a5a9c0af16a5) (w 0x126c3664d919576 0xb9a366c6830cee 0x23e43fe4d9395d2 0x1c4c13687a491f3))) (q (q (w 0x1bc40a786e29b2b 0x36660528b4e9b2f 0x13b2579c16515e5 0x2cc436c44ed82b2) (w 0x1f1c3fb87990e12 0x23c4d04b318fde 0x367633b8b2a9b37 0x22a26cfc1db1725)) (q (w 0x285a6d0c37906e2 0xfdc5534a1784de 0x1443084da387e2 0x26ee4dd87a28c23) (w 0x1e92433c49910cd 0x185a6d2c831029e 0x23c4914da79b06 0x249e49389a09b53))))) (q (q (q (q (w 0x26fe26881ef137d 0x36ae02381ef12f5 0x276c1d080490c31 0x249a6d6c7d30dce) (w 0x367c1734daf811e 0x36ce0a78dae9b63 0x36d60478275124d 0x7626dbc86112dd)) (q (w 0x32aa6dcc255001e 0x7540154cab801e 0x36f654a87569b77 0x144666a85110e81) (w 0x328233ac675080d 0x1444b54ca18032 0x3706495840c9b7f 0x3aa6e1c14f1305))) (q (q (w 0x371e4638dc5808e 0x372621684310c8d 0x1a9c245836b0a51 0x2b3a6e5c3a30cee) (w 0x1441c34dcd815e 0x37464b48c009b9f 0x11428ac51501d5 0xb40b68baa9ba7)) (q (w 0x3a40e581c900f2 0x89446385d501d6 0x1e401685ca9757 0x222c4d080e90392) (w 0x926eac05110be 0x960ae84e9051a 0x13820aecb151311 0x16bc42044e182ee)))) (q (q (q (w 0xb9c5d582e48b5f 0x1cc0734bab90ea 0x72a039c08b0166 0x17546644cc5998a) (w 0xddc2814cc990ea 0x272e0cb89ca9baf 0xe7458a4dd98056 0x376e1ac8b5c962b)) (q (w 0x140c0c58b0b11dd 0x190a6eec50906a2 0x37540e480e90556 0x1ac435385d5118e) (w 0x1dc43f38ddd0a52 0xe742eb4ddd870a 0x377e08287568baf 0x21926f0c2cd12dd))) (q (q (w 0x10cc244445788ae 0xd1c1a18a289bc7 0x21660f48858868f 0xb9c171816b1459) (w 0x37960b088c882d7 0x96a6f3c16104bd 0x37040764de98506 0x1c5c08b86f69bd7)) (q (w 0x37be4d0802a9bdb 0xaa6f8c00d00dd 0xa4c0a24df38396 0x17c0914df5852e) (w 0x1c1404987949bef 0x277e57489de9bf3 0x1a026e3cdc70cbd 0xe226fdc38512d2)))))) (q (q (q (q (q (w 0x24a4482840d161a 0x2a5404d85f10be6 0x37fe022802a9bfb 0x1f1a277c18309dd) (w 0x7bc2944d099a12 0x5b401985129c03 0x1a429482250592 0x378446982e50396)) (q (w 0x21d42ea85df0d4e 0x3a2019c65f12c6 0x235447d42c990f6 0x177e075885f0c5e) (w 0x21ee0c881f11725 0xda246ac1b712bd 0xda60f388d300a2 0x132a701c85f0d01))) (q (q (w 0x7640c180410d22 0x36a20acc1591722 0x2244ab469183ce 0x2dfe29e8b7e9c0b) (w 0x36c2703c1150a21 0x5944d64db1832e 0x382e47e8ab09c13 0x110a0bac1750d41)) (q (w 0x28b417144438412 0x383636b861e8d43 0x186a2ecc5d918b5 0x1ec106849d0caa) (w 0x53c123824b097a 0x83655d87d080f7 0x186e20e84210c8d 0x86232ac0471bf5)))) (q (q (q (w 0x10942464dfb87b6 0xbf41e88b229c1f 0x258c497807d080e 0x1f618a848d0cee) (w 0x5cc0d2822b1335 0x2d417380730166 0x5ce1df8a0c816b 0xe341c7834314b9)) (q (w 0x308c0da8d1a834b 0x1a02115c23903a6 0xb9c317885f119e 0x98c0e9822b03b6) (w 0x1743aa80610fee 0x58414080550de6 0x1f4c4118de7041e 0x5841308197007a))) (q (q (w 0x2d605a82e28457 0x8aa17ec42912d5 0x8ac12988c9001e 0xefe43182e284a7) (w 0x36e40b0825304b1 0x218a115c1970456 0x9bc3d642538176 0x36f43d343d18f82)) (q (w 0x71e0f381c690c7 0xf4a467c1fb1721 0x266e205840d07c2 0x39a2e8c5d11535) (w 0x2ec1e6830d1b82 0x2c8e231845f0722 0x268a5c8c1170de9 0xb9268dc8ef054a))))) (q (q (q (q (w 0xa8c15587ff8ffe 0x3a26dec0511a36 0x294602283a714a2 0x2d52708c04d0129) (w 0x79c6de4e138136 0x385e2348d849c2b 0x25ba70cc5b5107d 0x8c05c45d18ba2)) (q (w 0x38760ec802a9c37 0x242270fc35b10a9 0x2eac3414e218316 0x388e02881e71222) (w 0x3896136808f12f5 0x1d5a713c06310c5 0x10a467b4e298202 0x2eac32f8ddc9c57))) (q (q (w 0x20943f3877100a2 0x26e613789b89bbb 0x23ba716c26d0efd 0xac405d8e2f8316) (w 0x196c0324e31993a 0x36dc0744065877a 0x327471880bb0572 0x176400e4db783ce)) (q (w 0x1ac245848d066e 0x176c47e81cb070e 0x18d431b888b12c6 0x1b2a00ec39f0c5e) (w 0xd4a035c5430a92 0xe5c1b486530062 0x92a19bcdd519da 0xcdc6e7439784da)))) (q (q (q (w 0x79c173862f12c6 0xa0c107825a866f 0x76c0f388048bb3 0x26c6e08a948d97) (w 0x373e5f287fc9b83 0x512437c86f0d01 0x5540e98dd583ea 0x31dc6df4e31841e)) (q (w 0x1d6c69b880d0e32 0x350a6dfc37f1036 0x26dc5ab8425113a 0x16cc01489731a72) (w 0x94463c8089042a 0x2a400b80af0146 0x34e410a8a049a73 0x94463c82551016))) (q (q (w 0x9562e5861a84a3 0x281637c8a910ff9 0x9421b7c36f1bad 0xae415a42518b6a) (w 0x1bc416685fc9a73 0x350e3e888370e66 0x375e3e98c3305c9 0x38ce41e81e70fb1)) (q (w 0x25a64d0896919d9 0x270e4e18c831029 0x140271ac5970fb1 0x8446f44e37832e) (w 0x38e618a85d69bd3 0x1f0c39d8d110eb5 0x38ee2cc88369a23 0x7cc0154e3d8f76))))))))) (q (q (q (q (q (q (q (q (w 0x39061d083869c7f 0x51219dc33b09c1 0x102a721c17b132a 0x391e2128e458126) (w 0x19e648c86791475 0x205442388f70e99 0x28ee128825e908f 0xb6639482d916ed)) (q (w 0x98c1418aa11922 0x1f1c25a89d30312 0x1fb421187fd007a 0x16cc3fd85b90fde) (w 0x286c27e8abe9c93 0x56c50c80890196 0xa7406589949c97 0x1ca40c484b51c96))) (q (q (w 0x3924384827f1542 0x16e43f787ed0846 0x1fec3fe803d0f8e 0xf6c4f84e498b66) (w 0x392410a80af04c2 0x392e11988129c93 0x26da675c87519d5 0x5c50c4e4d801e)) (q (w 0x444db4e4f8032 0x39447268a189ca3 0x39267248e4d9c9e 0x1fea695c0111a55) (w 0x237c14787f51c56 0x2df44ca81af1996 0x217c51e80bb1436 0x232401588d30c5e)))) (q (q (q (w 0x2a438487ed0e92 0x85450c80a3015e 0x34ac0c482631c9e 0x237e01e87c70fee) (w 0x62c52f8867038d 0x2172433cc210476 0x2ddc67c82b90932 0x1fec26888671996)) (q (w 0x1f1c0f387f504c6 0x2a8416c485d807a 0x332c5cc87fd1896 0xa142c882910fde) (w 0x98c727885d0b6a 0x51c3e387f70312 0x59c0b0802b02b6 0x392401e8e4d11be))) (q (q (w 0x390c648895085b3 0x5ec10a8a1b035e 0x96c1308b7d0472 0x2d9470d41af842a) (w 0xab45c942398522 0x217608a86f4855b 0x2eba433c423112d 0x1446db48df815e)) (q (w 0x2e665df88d292a3 0x2eaa5dfc4230911 0x28ec12c4ccb80a2 0x38ae02f80f29477) (w 0x95a6fec3151bf9 0x3926051815b051a 0x39361858b5d16a5 0x39460ad828f1475))))) (q (q (q (q (w 0x14fe44b84d10a7d 0x1ac244bc1610055 0x15c0914e539996 0x1443b44e5580be) (w 0x1d843d780c69caf 0x2cc152802701a6 0x179417180eb00e6 0x10243388875118e)) (q (w 0x92069c0911472 0xc046c44025840a 0x5d62528174840b 0x5aa51cc2af1b71) (w 0x7a4528416b824e 0x76024801c94a3 0x8120eac19703a9 0x28c11c4205860a))) (q (q (w 0x86e1a5821a8473 0x1ffa182c43f1659 0x2cb21a5c04503ca 0x18459147ff888a) (w 0x102404185829647 0x3626028802a8107 0x2ae26dcc1e51ba5 0x11c6e04e5990be)) (q (w 0x1846314e5b862a 0x30be04e8c2e98c7 0x1d603a864502dd 0x34a0b7c4231121) (w 0x37404340d38852 0x37466e880ea9cbb 0x5d24e0c9c10e81 0x398613c8e5f83ba)))) (q (q (q (w 0x3702654c09b1951 0x9c3044e63862a 0x2a5455c8aad058a 0x21d4463862905c6) (w 0x399e0e18cf09ccb 0x2e26acc1e51ab1 0x230c35a40dd81ba 0x39ae13a88909cd3)) (q (w 0x1e2e42a878b0719 0x1441368ae710f9 0x35fe6bf875a95cf 0x1243ad81030df1) (w 0xc544b44e6d80a2 0x216c5fb84ba9cdf 0x39ce2128a649ce3 0x378e3a68de30eb1))) (q (q (w 0x210c38c899f0f55 0x9fc3e04e759036 0x2b240154e778e06 0x39ee0c98b929cf3) (w 0x1f1a55ec1791579 0x6440ec4e7d8f1e 0x39fe0208be30056 0x39fc73cc0511cf1)) (q (w 0x27043ac4e7f8082 0xf461e887929d03 0x1e943e9826f1075 0xe146008c829d07) (w 0x18dc2d28e0a9907 0x382e0f782e50d8e 0xac2717ce2f0a05 0x1d324d4c62f1352)))))) (q (q (q (q (q (w 0x1443fb49399272 0x9d427c4e858eaa 0x1c8c16687c289f3 0x7ec6ea4e8792ea) (w 0x118c5eb84669bab 0x246448989cc97af 0x34324e6ca2906b6 0x5c4db4e89819a)) (q (w 0x2576031895d1d17 0x24942064e899d12 0x640eb4e8d849a 0x347c3fb4e8f80c6) (w 0x1e8c04d87529a3f 0x2a5e1ce8a969d23 0x251a6cec92f1b39 0x35843d649478126))) (q (q (w 0x3a4e0ab802a9ac3 0x243c5bacb750f55 0x38f45fb86749d2b 0x1e8c04987108ceb) (w 0x27ca74bc6ad0812 0x115c2aa4e9987b6 0x424551871888af 0x122c51884891386)) (q (w 0x126473886770052 0x16d4119848108ae 0xc0c18085b308d2 0xd245148e3d099e) (w 0x34646718029068a 0x34cc37c423389d6 0x115e4c5840c868b 0x262e41685990f6d)))) (q (q (q (w 0x38f2119c5870465 0x2a8e24c849f0976 0x338e3e9839d0f8d 0x2fdc01484411089) (w 0x34ce68c830d110e 0x20f4738c39d12b5 0x39c43de4e9b97f6 0x39c65fd8e9b0b32)) (q (w 0x70c17285a70a51 0xd4443284990982 0x258c42d897d10a2 0x1a0c33b867d10ea) (w 0x1ef43d6839d1222 0x39a74dc4690f86 0x324173862d048a 0x130423381c30176))) (q (q (w 0xd4443284990a9a 0x231c4b1885b10a2 0x2444341867710ea 0x3a6c2cc883d0fb2) (w 0xc8c4434e9d88d2 0x12047388e9d1c7a 0x16542db85b517f6 0xc042d984691a32)) (q (w 0x34541198d330606 0x251c1ce8bdc9d3b 0x11046268bfb0052 0x11a474e844f0896) (w 0x34541198d330b66 0xd4402083888897 0x18b4064846701e6 0x101c0448091079a))))) (q (q (q (q (w 0x19dc4b1892f0816 0x11042448c4d0052 0x1302227c41b089e 0x219424c854f15c2) (w 0x258c42d885106a2 0x20f41ce848b0cee 0x11a468c8e9b0b32 0x2d1a4a3c03d0b66)) (q (w 0x39c44a38e3d093e 0x2fec240844f0b2a 0xc042d984691a32 0x34541198d330606) (w 0x2d52225c44b16ea 0xe4c5ba8e1b15f6 0x18b45548c79001e 0x275405d80df0192))) (q (q (w 0x16542a680290ade 0xd1c577831b10aa 0x2fec240844b06b6 0xc0418182330b6a) (w 0x8ce2d984691a32 0x4ec10b8bd5019d 0x16542ac84f113d6 0xc2c4d383d907f6)) (q (w 0x219425586d7093e 0xdd451743fb86b6 0x214c55443fb87f6 0xd6c43284ab07f6) (w 0xfee11985b31a32 0x112e3ec8e33057d 0x1c42e082270b89 0x304073804d01b2)))) (q (q (q (w 0x1fac4c5862d1a22 0x1c62cc873b0eea 0x31341368b2f16e9 0xb8c03880d981fa) (w 0x1be443a88c70bd6 0x7bc0f681eb0d06 0x3a1c15f802b1222 0x1cec2db87d90896)) (q (w 0x11a42cc882f0dae 0x16cc5ee839d0466 0x1c61fd8d1517f6 0x382c01580d90dc9) (w 0x2f742db87ad1bc2 0x77c29440d98f86 0xe7406c42278a1a 0x244434188750e46))) (q (q (w 0x16dc3d640d997ba 0x364225ca47057f 0x1a0c43a87230f86 0xafa06ccbdd1222) (w 0x172206cc0d91d0e 0x3a205fc0bf017a 0x171405f8b551c22 0x2dd205fc265026e)) (q (w 0x7ac01580bf038a 0x388c17181db03da 0x16dc3d68e8705ca 0x21d446380d90c5a) (w 0xe744c589110d06 0x1d8468a8bfb17ba 0x1ee436b87230f5e 0x16cc23483fb00e2))))))) (q (q (q (q (q (q (w 0x34a43fe40718466 0x18dc47e89110916 0x16dc3ec8e8705c6 0x1b5c2d98bdd08d2) (w 0x2834038826317f6 0x16dc3ec40bf905e 0x2fe2cc80be81b3 0x2dd404582911899)) (q (w 0x2d5402680950b92 0x3dc316404d81d2 0x4dc2e286f9009a 0xaec15e81ef03da) (w 0x262c17182e7054a 0x98c2cc87750fd6 0x1a0c4638875073a 0x16645ee80d91222))) (q (q (w 0x16cc234848117f6 0x2fc11983030602 0x2114014404d9a2a 0x132045c30d17ee) (w 0xe8c12a404d8b6a 0x122c24480c3018a 0x18dc42f88fd01d2 0x16c37c40958c5e)) (q (w 0x234c173802b03de 0x28c424d8676838b 0x2dd4626851117fe 0x7143ec803d052a) (w 0x1fac4c580e1012a 0x10413185990eea 0x17c31640958052 0xc6c2da8bfb012a)))) (q (q (q (w 0x1341ad834710aa 0x11a468c80bf0466 0x22a026c5b317ba 0x2f941c380290882) (w 0xe74488867712c6 0x3464020805f1a2a 0xb9a04ac4b317ba 0x2444341887516e2)) (q (w 0x1ec205fc0f90f5a 0x19a205fc0bf1c3e 0x2bb433b8d3306a2 0x345471e891109d6) (w 0x1b5c05f805f012a 0x2f742348d1908fe 0x2fec02687b90b66 0x112a04ac07104c6))) (q (q (w 0x244405fc68310ea 0x17c0e2c7c31a2a 0x2fc24541eb97ba 0x1f0c23480850726) (w 0x1c41318bfb009a 0x25439181eb038a 0x1342d98bdd08d2 0x256038826317f6)) (q (w 0xa4669889b1461 0x11045968d18838b 0x18b423481c503d7 0x1ee436b8bfb012a) (w 0x1b5a0e2cc4d009a 0x7ae02687b903d6 0x179451e80270169 0x28c43418875118e))))) (q (q (q (q (w 0x7ac0148cd30f36 0x1d844c58c4d038a 0x2fec31682630f5e 0x1c404a85b70f5a) (w 0x171a0e2c04d08d2 0x92416381ed00fe 0x21d431482e305ce 0x1ec41c9808480ff)) (q (w 0x39a0f6c9110916 0x7b434188c700fe 0x1040f580290136 0x1d844c58d190a7a) (w 0x2fec31682630f86 0x2f7404a85b70f5a 0x2dd402684690b66 0xa5c609819b0522))) (q (q (w 0x1fe03881c50526 0x3ac01480891d31 0x16c37241eb952a 0x2ac40f6802b0f62) (w 0x18bc33b88d31222 0x2dd403f81eb10be 0x16dc3d681c50522 0x2f742348d1908fe)) (q (w 0x18b413187b90b66 0x1345fd8071012a 0x1f0c317844a80b7 0x16c391807104c6) (w 0xd644f1407f809a 0x2ec54a81eb0052 0xa4466941c581d2 0x2240e28ce116ea)))) (q (q (q (w 0x346407480eb0176 0x1c404a862d0f72 0x1fe03f885f009a 0x1fc02080bf03d9) (w 0x1c4131805b0e46 0x16cc5ee846917f6 0x1362da804d0f86 0x304a02dc39d0f79)) (q (w 0x1c60a1813d0282 0x101c18689b717ed 0x12340208677125e 0xec067407f94aa) (w 0x38403f839306fa 0x146468c8d2317f6 0x118c05d845f079a 0x270a01dc359009a))) (q (q (w 0xdf401c81b10786 0x14641ac8393145e 0xc345058bf68073 0xec3168039156a) (w 0x106c026845f079a 0x11345fd84450052 0x2d941ac8d191a46 0x2934356403980e2)) (q (w 0x38f401dcbfb1a2a 0x18459c839080ff 0x117c1e68bfb00fe 0x3464176804d06b2) (w 0x2562d98bdc80ff 0xe4c37f8d15073a 0x2fec014807f017f 0x3674356407f9826)))))) (q (q (q (q (q (w 0x38f45178d15038b 0xd6401481991606 0xf3468c85b317ba 0x7ae026835908be) (w 0xddc0f6c1990a05 0x106c01c807f03d6 0xd642268bfb088a 0xea01cc07116ca)) (q (w 0x284201dce3d0726 0x21cc1c880190b6e 0xf3401d80610cb6 0x4ec038804d08be) (w 0xddc0f68d19163e 0x2f7201dc359027e 0x24bc33b85b31656 0x117c1e68e3d0d5a))) (q (q (w 0x1fe68a804d06b2 0x2fec03f858d16e5 0x11140148d19089a 0x2aa40388b650836) (w 0xa41ac80390076 0x1114224844d16ca 0x1ab201cc41b00e2 0x38f201dc67f161a)) (q (w 0x258c497803b16e6 0x346468a8b2b0cee 0x2f742c6841b009a 0x1fe2da8bfb0b66) (w 0x1fc1a38a6108a5 0xe620080390b6a 0xe40148ddb1175 0xe6038804d1a32)))) (q (q (q (w 0x76412c8e950055 0xe0c32c89e50b16 0x2cb4014834f0726 0x22c27e849906a2) (w 0x2400b800f0072 0x1c41ac830b002a 0x127c71e85590ada 0x161c1ad8d151a32)) (q (w 0x386a03fcd190ab2 0x24a47238c4d1cba 0x2fec5ba867f0cb2 0xa42da858b04b6) (w 0x118468a8351165a 0x127c0458e3d009a 0xc2c2b7803906b6 0xd6468c85590ada))) (q (q (w 0x1fe04a807f00e2 0xe7404ace731899 0x23c45ee8bfb0522 0xa42ca85b30b6a) (w 0xd4468c8039165a 0x2fea0f5c35b1a2a 0x16cc2da8bdd10a2 0x7b61ad8d1506a2)) (q (w 0x133c5518693120e 0x22c03f854f03d6 0xd6c01c8d19093e 0x34541a8809480ff) (w 0x8e204acbfb06b6 0x13ac69942339cba 0xe4596802917ee 0xe7404a42399a32))))) (q (q (q (q (w 0x16cc2da8bdd17f6 0x15bc1198239012b 0x19bc2aa8ba30616 0x2cb4014807100fe) (w 0x34541ac8d190072 0x1fe026846106b6 0xe459680950051 0xf6418582391a2a)) (q (w 0x1c41ac8d1900fe 0x32941a7409586b6 0xcfc1a2884f0026 0x345407e80f3185e) (w 0x7aa011c02317ba 0x51c2a884bf099e 0x159412f825b1c7a 0x18b404d8b750522))) (q (q (w 0x1a9c20680890046 0x19644b1892913ca 0x16cc2db85b503da 0xf3401c8b2d0052) (w 0xf64185823908ba 0x1c41ac8d1900fe 0x1cea011c09506b6 0x256391807f8b32)) (q (w 0x109422f83cd1569 0x2cb40148bfb017e 0x8c68c804d0072 0x133205fc5b5189a) (w 0x13945768b5f02ca 0x18b20f5c49f110e 0xe4c020805f14aa 0x7ac0458a290722)))) (q (q (q (w 0xc3401184630176 0x2fc2da8bfb084a 0x13401c8b2d0052 0x38ba05fcc4d1a32) (w 0x18b452881e90a12 0x17c5ee83450056 0x230c02081ed80c2 0x22c51483910cb6)) (q (w 0x117c05d83d903d6 0xc342da8bfb08c6 0x3464026803900e2 0x7b45fd408b8046) (w 0x27341c588c30082 0x7b60388a290722 0x26c6e08b231bfd 0x21a2119c3450c5a))) (q (q (w 0x165211cc02b109a 0x30946fa820718d2 0x2dd411982391d1e 0x154c0c585b704c2) (w 0x13fc28184990a9a 0x5c461878b068a 0x2f7455480130032 0x22c05f802900e2)) (q (w 0x2cb40f68e3d079a 0x2ec22f83d90072 0x3464011804d08c6 0xca40f542338b66) (w 0x8ce0118d190466 0x304c2b782350aad 0xbac00680170172 0x348c0f58a931bea)))))))) (q (q (q (q (q (q (w 0xe40388d19093e 0x14720f5c023017e 0x13fc11cc1b30b66 0xe4596832d0602) (w 0x7ac1198d190046 0x34ec04d8dea84ab 0x15bc2ca42958c5a 0xe468c8c1309e2)) (q (w 0x27402e801a8577 0x11c4e78344813b 0x22406e42bd8082 0x18b406782bd1bd6) (w 0xaec0ab8021013a 0xc041bb867306f6 0x2a4c0d982391bea 0xa4038825509fe))) (q (q (w 0x2fc68c8039165a 0xf3423180bb0116 0x3454026802308be 0x195a010c1eb0466) (w 0x31a41ce8aa30082 0x16d42ca8bfb099e 0x16cc14b819917ba 0x2fc01c8d190272)) (q (w 0xbdc428409d8116 0xd8c20e890715d6 0x2a8c33a832f0d26 0x133c2788bdd073a) (w 0x16d42ca85b317f6 0xe459680291316 0x8cc68a83cd0116 0x117c2a6849903d6)))) (q (q (q (w 0x37668c804d0046 0x73402480fd0689 0x53c14a86950baa 0x2dd40c9802b121e) (w 0x27406e82911bea 0x62c01084990a9a 0xe4596802900e2 0x2ec04580bf1a32)) (q (w 0x8c22f83cd08c6 0x38f41198d15009a 0xbdc575402183d6 0x122c04ec38306c2) (w 0x2fec210841d073e 0x18b407e83450202 0x23f4203840d0136 0xa44c58907153a))) (q (q (w 0xf340458039165a 0x3464026802308be 0xa445ba82331a2a 0x14845c94157817e) (w 0x55c349890f0056 0xa4c1488c1316ea 0xe4596802901ba 0x38f41198d15017e)) (q (w 0x3464011849903d6 0x140c1ce8d5c81bb 0x16d42ca8bfb099e 0x3742d9829717ba) (w 0xe468c84990a9a 0x8c22f808b017e 0x38f41198d15009a 0x8c010850703d6))))) (q (q (q (q (w 0x1fdc63088308043 0x2fc461d8e908047 0x101c5fa8409080e 0x12341cc846a8073) (w 0x9fc3ac404d8912 0xce406d408b8dfa 0x108c5968028817f 0x13443b540db8836)) (q (w 0x1240f48c6081bb 0x1f4443b87d682af 0x2cf401541b38fa6 0x8ce0208e7883d7) (w 0x1d543ac8bf51b21 0x9561d08e008473 0x1bf2149c1e70a51 0x1c9214ac7590852))) (q (q (w 0x9d413f8721007a 0xaf614885648577 0x6c60dc81b111a1 0x1bea0dcc68f05cd) (w 0x5b425e42bb8576 0x16a42ef42bf82ee 0x35403442c794ee 0xe9c2ee88fd1562)) (q (w 0xbae2928c7a81ab 0xbb61eb84390825 0xe7c0238cbb0be5 0xd1c185431b9b8a) (w 0x38d43ea436394c2 0xf5e1ed8acc86fb 0xf5c6b5849f178d 0x11a4020895b06fe)))) (q (q (q (w 0xfee3e586e7073e 0xfea21cc0ab19c1 0x1f3c21c43fb80a6 0x124c1fd89fa8873) (w 0x1f5c0d7802087f7 0xe840ab80dd0f2a 0x112e37387d313b6 0x108c226c5b30fad)) (q (w 0x24a435685b90f96 0x307422583890cb2 0x4c02984cd0fa2 0x174015800f0022) (w 0x118c2308351079a 0x27ec3e4804107f6 0x111c2dc87ca87f7 0x1e544878693120e))) (q (q (w 0x1f4422586e71a56 0x174015800f00a6 0x127c686804113f6 0xf5c3e483fb0932) (w 0x2ec6b940f181e2 0xe4c20d834714aa 0x286c01043479452 0x2a540d9818b0f2a)) (q (w 0x1754463897d10b2 0x1f4c4ed86830cfa 0x35cc2348b950916 0xe4c373835b08c6) (w 0xd1c42287c91452 0x6ce3e789cd0f96 0x842348c9b0245 0x108c33b87d70916)))))) (q (q (q (q (q (w 0x2ec0748a5510be 0xd1c42287c90366 0x28a43e5802b0726 0xd6c4e6806100ae) (w 0x3c43a287cf0082 0x6ce00880131636 0x2f9420d88450f91 0x3a42f9890514aa)) (q (w 0x11a45df844c868f 0x286401043fb88be 0x370421187950fae 0xd441fd83cd0d5a) (w 0x1b9c02a802b19de 0x19dc1a38ce3073e 0x17cc42f8929120a 0x3c02080e90be2))) (q (q (w 0x1f443e480f10e8a 0x2c6c1eb8d6b0f8e 0xd1e0d980110026 0x186c1a986cf0d59) (w 0x8463343fb8ca6 0x2f9432c89290d5a 0xf9406283fb072a 0x37043ca8a190f5a)) (q (w 0xfee3b187c50f9a 0x19dc07584030911 0xe2432f8963118e 0x119c230835108d2) (w 0x2ec1fd844b879a 0x1d140078041068e 0x1f1c3e887c901e2 0x4c58d83d71ad6)))) (q (q (q (w 0x192a1a3c1b30022 0x197c3d688c71a56 0xd443ec83890b32 0xf5c3e4804108ce) (w 0x1e5450c8d0c87f7 0x11ec067444d9b82 0xd443ca845f1432 0xfec05d885714e6)) (q (w 0x3c020844d079a 0xf5c3e487450022 0x18ec4bf444f8f96 0x28341a7894d099e) (w 0x117c1c9835f0672 0x2794482835117ca 0x2ec2f885f310ae 0x100c1f083fb01d6))) (q (q (w 0x1f3c29e8041079a 0x1d1400387c50f9a 0x106c3e587d10f92 0xf5c6b58347089e) (w 0x2c6c07881b30f8e 0x35ac22680110026 0x1d1400780410366 0x2c6c1eb87c901e2)) (q (w 0x3702078c0110026 0x2240d741b38082 0xce654a80eb0f2a 0x141a1a3c2d11711) (w 0xc2a1fdc4ff119a 0x117a201cb8518b2 0xf6c1e28b9d06ea 0x2d9c281444d99ca))))) (q (q (q (q (w 0xf641ad83f313aa 0x16642cb87ad0faa 0x1040988794889f 0x1a0c4638a551572) (w 0x4c63eb8423091a 0x2534287803506d9 0x17042e585c508d6 0x20402182690626)) (q (w 0x2a546788a4f04e6 0x1e541a8809b17e2 0x51c00c81610722 0x1f343e8806103ae) (w 0x19f43ec87630f8a 0x24bc3418629118e 0x1f5c211848d0cee 0xf343c840358262))) (q (q (w 0x1e5404d8bf11b8a 0x231c05d81d702c6 0x123433b892f0d06 0x4c4b840438846) (w 0x10c0208a950f2a 0x108c2468683118e 0x1843e340438726 0x19dc4b1804117ca)) (q (w 0x1f443eb8423091a 0x2a540b087948103 0x108c2468683118e 0x20604081d70fae) (w 0x1f1c32d83df0069 0x4c40218081008e 0x14e41c987cf0e8a 0x1f5c2dc87cb0a6a)))) (q (q (q (w 0x1eb201ac6e70b66 0xf342cc83510bc2 0x1f1c6b586ad0706 0x258c3e884010fb2) (w 0x10e2468677125e 0x1f5c21183931d12 0x9a62dc87cb0b66 0x9a6134805d1881)) (q (w 0x9a201ac539006a 0x2c1404042698a72 0x1d140988af31ad6 0x108c01a83b904d2) (w 0x1f2c29c83930802 0xd62d987d70b72 0x1540eb83d513e1 0xef401a87c90a72))) (q (q (w 0x11343ea40818f9e 0x16e404081318b2e 0x20601a87c90fb2 0x2043e78c490cb5) (w 0xd629c80350f92 0x2adc040cb9f1ad5 0x19dc4b18387061a 0x1c144428433091a)) (w 0x1f1c5fe83c701ea 0x1f643eb87cb0726 0x2698056 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1787965338231652362),(14,53337301812014360908795231627752177681),(16,2039994),(17,39881505337821465389931389586980069390),(18,8892371075658583056529),(20,1753174),(21,1425454),(25,455997149047937053395895111328681188007950),(26,1085482422047727680),(27,1085470326144606353),(28,846820507706706249576388157522),(29,6937411094890203425902949361705039),(30,1581239),(33,4665464298170375617196314463961152),(38,1010265462141132823407404638274),(45,8855274878243026100282),(50,72846193301957050977468559),(53,4464630027627306311705),(56,1876154),(57,86448526675474818955157523),(58,289708195437664667597495754773),(59,12215115830),(61,59489240640633882158943991383558881327),(62,2312449739784081361135499582390306),(63,10469466140),(64,574468863360716206870100500544),(65,511841506800300719987525046715560516452374),(66,13960339598),(69,9150296712868308394014),(74,12483526684),(78,826974172819597133426425659462),(80,8412683683694915084441),(90,29233222134314316329596799643072931737703702249482),(91,968389381022015641),(95,3166841946426044148030950735741819418986127386),(99,19949415999091713996111882),(105,460550267830307604527801688089),(106,1062186709440144928164131512334),(108,16711123008),(109,133598783742041),(110,299615645461887276137289482254),(111,121508115734677),(114,36572035410387666129330190),(120,133603548848192),(135,7600927832817521107022),(137,557129238521819793298523873311),(141,106112603881568),(143,968389380955103382),(152,554662125074321519369559973952),(153,9150666051479267631279),(154,2535581004225035443403865492676622),(155,14905419600110310195234),(168,886453927976544622506295017512),(169,1324114369164148775),(170,1085468127255675049),(171,279805581928444819058503049233),(172,100953829121806994521063503),(174,29319698112935438443733009),(175,127008761258153),(181,123624471534807940591976487),(183,4464634536726975143992),(185,1085492869623161041),(186,277330306866150144393750085666),(190,14351864159359312584731),(196,133603213639863),(199,1342104577746755594),(210,8412710712440176369806),(211,11409399883),(214,1026919682966642856),(215,1094477526070411414),(216,1094477526070567053),(217,5276160663333187805215),(220,37783101264010968750817328),(222,15906078861),(223,13872514559909699452984),(225,3288653839),(226,34155954870290006558785615),(227,11142342363015744405542),(234,102816149790862),(245,103366643630126),(246,73450065893432162042462234),(258,14430052505),(262,886434588447054839993682411584),(269,5030636817228774789258891844960406),(273,118209782366383),(275,13577366650331427364909),(276,931043344219167655751412547668),(277,1080966727188471920),(279,1441220604597764125),(281,6899861486022802268175),(283,127004197142558),(284,7261716728910819167369514036420638),(287,123708951093393),(296,1121499123834839191),(297,176482018385942),(298,13577312604387052888081),(302,888878731603387024313852297264),(308,337598660141225990737141328487618157084736),(320,68915671633582329186009230),(323,1040455771018895529),(324,8855139796093801996316),(325,74961665925842512922214550),(329,13577312604387119996975),(330,9150296712869919252510),(333,1116998273120755879),(336,18438295717155610424459286),(342,851283145722814619),(349,702645112874147868),(350,136904701304985),(351,1612345298024603689),(353,7084252354570109820987),(355,11419096710952617680895407207501310943936278347790),(356,2398328957551734112270),(359,2515266397298923014271456770277404),(364,133603213631566),(367,16175079631),(372,4464548965583463874585),(373,74962256293718160569720998),(374,1094492921246458006),(377,67706930236360894685839503),(382,4464503917490280275982),(383,14794739153262386675778),(386,133605764030617),(391,436896997912944662),(395,12323339334091253866510),(396,1468229559387750471),(397,31133418915283601272782865),(399,73450766964290252902662348),(411,2292107900897482954227978934173727),(412,5801370843538809553450458266460174),(413,297137347494756763937762803746),(415,1080987069898670224),(418,12483428368),(419,1094480824873951402),(421,2398346971400487780369),(425,181424519471114),(426,8412728726839155613899),(433,125358889885900),(436,34155069282441685553725471),(439,14027432106),(441,19949416039627409244512279),(446,16241918016),(448,132505044361386),(453,8892357580805170086086),(459,11437274089914821189654),(470,9187568545176607203530),(477,9150422813659485626426),(478,1085492868750647441),(479,2398346976348290105366),(481,16174915754),(484,13577348635934797389872),(485,13097638680886774136866),(488,9150449853955188408377),(489,1522279351851835410),(491,16309215375),(498,15089733922307694649371),(500,932356185285451857),(501,1441220608355999797),(505,16443416783),(508,1117026313419038930),(509,68311761801783068609339406),(510,116560246309013),(513,1094501718346637516),(527,9150548930945954291766),(535,13577312602188029632529),(538,113813211979918),(540,8966085999306514579520),(545,11437787561850562945079),(547,100949106403997718168330257),(549,381314851761130090456357789710),(551,8707822583323877679168),(552,1117015867454570701),(554,69823878775441777262977166),(555,12618482758210296528918),(562,120959836307539),(565,123315045737123898500644930),(570,307039356319737415769300418588),(578,1693488165703065656),(586,64987511112390551941013518),(587,117269494144196338226946082),(590,23757471843),(592,16242229475),(593,133056008208589),(596,106691504047167206748184593),(602,1117026313418793143),(603,2398346975798534291481),(621,122105197422654854925770786),(622,1585333595798102089),(623,13282160193960348811304),(624,297137347494716231541116469282),(625,7302553929377092452842147573727270),(630,1121523314097250473),(631,1117024664621465777),(633,1117020816129196200),(634,1117024664621220008),(636,36574175471427284128686105),(645,10588894999310626013198),(648,963870386419859479),(649,307042076661049923723839471650),(650,1771099123350428106766),(653,8892375592454766067885),(654,131957301805228),(656,13557440685),(657,1040432681274704047),(662,124258706997422),(663,11142189240628413808657),(671,931039112868091517959456620582),(690,127005942538393),(693,1445703312832978970),(697,136355885252788),(699,1441218405574606903),(713,4169256925423617753102),(718,213863334035514),(725,9150666051479267909830),(727,1089933789302071357),(736,1751936541212688394),(737,114363102060686),(738,14315123789751604543522),(739,2312442300355490579888528234397714),(740,1823994135250616330),(741,1842008533760098314),(742,15089887040847405711394),(743,9150404801458388541468),(744,34156139337725794375401519),(745,235851754471504),(746,3547439),(747,4169401058206027399182),(748,842273747780182166),(749,3481873),(751,67128042189048957772431842428108062734),(752,115462278439071),(753,3449113),(754,3547417),(755,133051376967708),(756,3416349),(758,1292595222442278960),(762,3514655),(763,123709354033359),(764,14499591230488700059682),(765,14647165183078376472610),(766,2398346971400487747601),(767,14499591248083033849922),(768,219910647988282),(769,175934544551984),(770,3186983),(772,34456821090472030252523530),(775,3350827),(776,3793251326415531231001928995749919),(778,3481903),(780,34155991687194967395319822),(781,123314123386405015691821122),(782,67707852753721205614714937),(783,120960172122269),(784,106115422896285),(785,2548015),(788,3547447),(789,13872496542763753201720),(790,12483543070),(792,4612231005115496538168),(796,4169432579004432842800),(797,3187043),(798,1020159311048953521966351392824),(799,307043587818360484003345612858),(800,14647165200672710262850),(801,224308694499386),(802,14942313105852063088706),(803,15052993570294320398402),(806,3187019),(808,93998594706044732853198904),(810,2951834876848101343249),(813,1085492868750647503),(814,127005942538399),(816,3187027),(817,1085485721589465289),(818,2908499),(821,309521583996816496009782427728),(823,1121529913046376658),(825,16175087821),(826,569514684613642303519270297682),(828,1026944424327372942),(831,100949475365906288218857546),(832,1288072926217846801),(834,133605092802710),(835,122408203798455938494070850),(838,34156139369264188121284678),(840,34154552728566677006180377),(848,1012731670813146649329471389730),(850,27112915043),(853,4169450606599229603919),(854,12618036865563303231567),(855,10588822942266880737311),(858,118211460325521),(859,1441187618846343197),(861,1585335796163682392),(862,1585335794821365789),(863,8412557571358597644445),(866,2454431560583041301546289728946210),(867,4169450593402942357552),(868,106394622638975222121504855),(869,747675611052908593),(870,13023667059206975119382),(872,7084391996402779259034),(873,3416445),(874,1117026313418735794),(875,125359158263965),(876,11806425149669825175577),(880,3579064711051689263152),(886,6899906540715941797916),(895,1704143),(901,127008761307311),(927,15168053418),(942,1585333595798167632),(948,1734183115005848895502),(956,127558852665527),(959,2066283061724846432270),(960,6308998163283954548750),(962,13577312604388730609711),(963,4169450602750334599185),(964,4464634540575601393744),(967,4169432588352093806640),(985,8265105217604838694970),(1023,136905506873497),(1024,188030850195478),(1025,12550758446),(1026,96768164479022),(1029,102815478431790),(1031,8412557571909225906326),(1058,133605160050886),(1059,39881383564149585715570954143646531598),(1060,1639378441399271468),(1061,1639378441399312428),(1063,864786795631353905),(1064,12322934001327489499206),(1065,125359158403281),(1066,113813011112078),(1067,2914918868503522131982),(1068,11142342353119804121105),(1069,3383655),(1070,1089977222964330512),(1071,3383583),(1072,2629919),(1073,86447125146319662665621518),(1074,131956563747018),(1075,113643491678320666228826199),(1077,9150621011627119288416),(1078,2629935),(1079,23878683284360876444041233),(1080,55500299371676765250809424672625123375),(1082,3547457),(1084,2941215),(1085,106115422871725),(1086,1288059732078305294),(1087,3449209),(1088,11812552750),(1089,1697919189174255696),(1091,133606233923782),(1092,1026940026482163865),(1093,3383599),(1094,3088671),(1095,13893189713),(1096,4464634536726975152184),(1097,36574175471427284195803161),(1098,4464634536726706651192),(1099,12282290222),(1100,2892063),(1102,34155733468823774910734358),(1103,1117026313418776754),(1104,1896081971361808440),(1105,1589801458478759958),(1106,157786428866640),(1107,36573843430029008950460454),(1108,129755929600175),(1109,3209985700644520189978),(1110,4464634531777360625712),(1111,3481959),(1112,3579064711049407315990),(1113,3088695),(1114,112713499369645),(1115,14765670607),(1116,74962256293719262832951494),(1117,133605428486346),(1118,8523422700980246069390),(1119,8412692695292820635790),(1120,3023183),(1121,1026937277300465809),(1122,226505905602640),(1123,3547423),(1124,102816082608270),(1125,11142297321521979711530),(1127,1085494515534741673),(1128,1094478076094898346),(1129,1441214007528063023),(1130,1094501714923724970),(1131,134156727894231),(1132,770202401591640094),(1133,1585329197751664657),(1134,1026938926232289433),(1135,118211795869879),(1136,127558852591791),(1137,1013423728900579470),(1138,968374535870169230),(1139,11437526296992653131814),(1140,1080959577744744497),(1141,118211527385238),(1142,37782510891612475928821782),(1143,1771099123350428139534),(1145,111610899841052),(1146,4169432579004432842769),(1147,1771099121151404851214),(1148,927827290380312637),(1149,2398346971950243561486),(1150,3514721),(1151,1445717609303212111),(1152,176478126571600),(1153,1026944424931434711),(1154,3481935),(1155,3514703),(1156,24181431311148993462222862),(1157,3449143),(1158,157786428899408),(1159,108202661326189092844003375),(1160,1585329197751697487),(1161,1026944424931369167),(1162,1040449725382910154),(1163,194068164870192),(1164,1026944424327389391),(1165,3383607),(1166,4464634531777360658488),(1167,102816284008602),(1168,2629943),(1169,2398324453952576495638),(1170,2810167),(1171,23878351220449002249248790),(1172,3449175),(1173,2810143),(1174,3247018808625449877526),(1175,3383639),(1176,3088727),(1177,7084391993653597536410),(1178,8338820125312871612444),(1179,1292563332980850710),(1180,8265069173412978876431),(1181,2810191),(1182,15369650290),(1183,102816082608273),(1184,1040432131183337622),(1185,9150593984536427307062),(1186,2892119),(1188,9150593972441799458873),(1189,963869287847886934),(1190,14315123807345938333762),(1191,98967590600828),(1192,56523849616824347482513439),(1193,16309330098),(1194,1589797059895279630),(1195,102815008735374),(1196,102816149790886),(1198,113811198828698),(1199,133606502359210),(1200,2398346971951317434382),(1201,3383631),(1202,184174707933264),(1203,1121524408642306150),(1204,2914918868504595914774),(1205,3247018808625449869326),(1206,2941271),(1207,1441214007528095791),(1208,1044962120432017583),(1209,100617327722526),(1210,85766269542459),(1211,4169432588351825379376),(1212,13208413754460270542886),(1213,2398328957551734079502),(1214,3481969),(1216,72846304000435343800713352),(1217,2914801762269296582678),(1218,1080987070167130256),(1219,127007553347726),(1220,1441187618644942865),(1221,1523813),(1222,10335445067),(1223,68916704763853643288092822),(1224,1026938926702100680),(1225,118211393175694),(1226,102816753819802),(1227,127007553347729),(1228,16624574905800796888285198),(1229,103375628089502813068115986),(1230,13758849197),(1231,13872496542762679066649),(1232,1288072927291629590),(1233,2398346971951317467150),(1234,4464580488031405129753),(1235,1008918480274292890),(1236,15200959387734932725816),(1237,1116976274834137143),(1238,113811198918822),(1239,120960373448863),(1240,1117024664621359281),(1241,13872496542762075086873),(1242,13208332681418425950255),(1243,13893157006),(1244,4464404830053416173606),(1245,7464496241572475404430595062095889),(1246,1508768004556062768),(1247,36574175471417387584520209),(1248,7084369466306188484638),(1249,1080987069696835665),(1250,34154552728568326877552662),(1251,2398346976349900914710),(1252,103915594293390),(1253,102816082632846),(1254,1094500068877787334),(1256,102816283967647),(1257,12282306713),(1258,14094557338),(1259,1693481561116835896),(1260,3579060207452397428761),(1261,1080969473349263407),(1262,123708951281806),(1263,1116998272919207993),(1264,91819892490382),(1265,133605092835482),(1266,3449191),(1267,2398346971951317467174),(1268,15101173914),(1269,1080992019110232231),(1270,15101214925),(1271,14362239062),(1272,14430126247),(1273,8412710711340798935190),(1274,8412710711340798976150),(1275,936862535503962271),(1276,2535600817311215543840439949131810),(1278,14094540954),(1279,8855301946026721869968),(1280,1026944424662982860),(1281,118211594543254),(1282,62264992930955112015454234),(1283,74962367014717751138255046),(1284,1116998273120706712),(1286,125359426871496),(1287,13872496542762007986201),(1289,127008090284191),(1290,1012721393541574235948121825294),(1291,1042418959786412277015595376678),(1292,1094477526070509718),(1293,1094477526070542490),(1294,8486186851289478258712),(1295,3579082729848245289008),(1296,34156139337732942140547119),(1297,1441218405574606873),(1298,133605160050838),(1299,133605831123098),(1300,13960339654),(1301,1026944424327372998),(1302,123617277192009961460531234),(1304,1585320401323089945),(1305,118211594494102),(1306,36574175471427284195794969),(1307,16107978959),(1308,6899906540717217112215),(1309,1121499123901980838),(1310,1288077324264357913),(1311,1094498968359362743),(1312,127007620407462),(1313,134156727935186),(1314,2066283061724846407694),(1315,1441220604597829661),(1316,103366643826847),(1317,1121529911972421813),(1319,3579064714900986707990),(1321,7600878300365559554063),(1322,3579064711049407315982),(1323,3579064710499651502097),(1324,113812742537399),(1325,1040449725517127830),(1326,1026942225639629000),(1327,1099011914909311159),(1329,1589814654229102662),(1330,3579064711052628934726),(1331,1950157048700657686),(1332,1292563883072307222),(1333,194065882890254),(1334,118211594469399),(1335,3247018815222519611406),(1336,13577312604388730871887),(1338,1067458677488115868),(1339,122408351372412926619615298),(1340,1080988169074720955),(1341,136355885252797),(1342,118208171557006),(1343,1117024664621220025),(1344,102816485294234),(1345,238054669541398),(1346,235860076011608),(1347,36574175471422335386845231),(1348,13577366650333038239821),(1349,2951834876848101343246),(1350,1117026313418997970),(1351,15571149026),(1352,4169319985712931749905),(1353,124258371453102),(1354,1288077325875011598),(1355,279803768576640410460558385177),(1356,226505905635408),(1357,111225344855148633803726895),(1358,3514711),(1359,101167352135847),(1360,4612122915974116999197),(1362,4169401058206027432006),(1363,14497276114),(1364,13960339658),(1365,118211594543306),(1366,11437373169657520209951),(1367,15906521293),(1368,1585329197751697425),(1369,12618009843415447429145),(1372,1288077325875011610),(1373,13208413754460270772294),(1374,100617193595030),(1375,7453178213453494149142),(1376,9150593986187239162008),(1377,136901480038553),(1378,10604142622),(1379,16241639454),(1380,842269349196734606),(1381,14765670605),(1382,14430126223),(1383,118761685901462),(1384,247605539200120032794440384522),(1385,3579082725451138416654),(1386,1094506664403820698),(1387,2951834874649078087697),(1388,2398328957001978265617),(1389,193528878342224),(1390,127008023134391),(1391,34155364430346315352104985),(1393,972886933268275348),(1394,4464580488581832212536),(1395,23878683284364725808521241),(1396,1116992773347090489),(1397,6774572421017909044438524787998786),(1398,1094506666350182602),(1399,131956563632332),(1400,118761685827607),(1402,2434166482744992868098160277864488),(1403,55497297295262840561903855236347904066),(1404,15532703509395867631641),(1406,120959836577951),(1407,127243907144476693860114454),(1408,13892698183),(1410,240186967199489090452912824335),(1411,12214755382),(1412,7626953570371634206016490371997718),(1413,14765604891),(1415,132506319282349),(1416,118211594076303),(1417,235851754438736),(1418,1445717609303179343),(1419,1026931779137937562),(1420,931039717331005828323848421448),(1421,133606166544550),(1422,9150679562278284198098),(1424,1044962121573015718),(1426,103375628089503363965288518),(1427,1585335794821431325),(1428,10201489432),(1429,1585329197751664719),(1430,16309223639),(1431,101167352111263),(1432,39881383643388025501506792008601681967),(1433,36573585126071831024336951),(1434,1013428126947156118),(1435,8929151952371149299727),(1437,1504313881341321230),(1438,103366643802266),(1439,127008761258150),(1440,1441220608087564344),(1441,4612122915974116933661),(1442,3579064714901121007638),(1444,133606300901530),(1445,10551929466763308425241),(1446,118211593429015),(1447,127008090284182),(1448,1089973926376063130),(1449,118761685852343),(1450,3579082725447916797974),(1451,16241590296),(1452,1089973376687325334),(1453,827009236169709322316370542671),(1454,1121521666105204940),(1456,127008090284215),(1457,125358218363022),(1460,1441220604597854264),(1461,824254950418817166),(1462,8929070911221921120426),(1463,1026938926433222798),(1465,16309354727),(1466,12483739702),(1467,1094478076094898349),(1468,1288059732078313497),(1469,1026935627563204762),(1470,1094478076094898330),(1471,126457394577523),(1472,98967590600819),(1473,103366643761311),(1475,109413152407694),(1477,3579064711052628934670),(1478,74960116241692341310070841),(1479,1121529913046163637),(1480,1089994815150374928),(1481,11812593834),(1483,15680642283243920031792),(1484,34154552733074675485499430),(1485,571996609764109550677930729494),(1488,1026934528051200142),(1489,1094498968359354550),(1490,1896081971361939512),(1491,133605831139506),(1492,1094498968694898870),(1493,8782530966338704686193726175043598),(1494,1040432681274695830),(1495,118211795869846),(1496,1099011913835569335),(1497,8929093429220057890970),(1498,1040450824424702118),(1499,15168299178),(1500,1085492866602901649),(1501,11031603344631304355874),(1502,128107534688406),(1503,1585333595798208599),(1504,616567892894588971334980010152),(1505,124258572648602),(1506,1080988167933608090),(1507,15503999119),(1508,6973639411135840378894),(1509,118210788769881),(1510,127008760971415),(1511,106115422896282),(1512,9150404794861318774800),(1513,12322861933837510909966),(1515,133055269912730),(1516,8486511180284925698087),(1517,127007553347743),(1518,16107651184),(1519,13825065019),(1520,510087517066008461280727744538),(1521,927828394320977935),(1522,12322888959833724805134),(1523,13577312602188029493265),(1524,4169401058206027431950),(1525,68613513974664914764382374),(1526,133605092712623),(1527,31133086873890275574669337),(1528,12617969311018801094687),(1529,34155954726156673856249878),(1530,8486430102296889712670),(1531,1035941176475836487),(1532,15503999081),(1533,15033909344),(1534,7600923328665922953231),(1535,3209985700644520189966),(1536,12322934001327489499150),(1537,927820696397815889),(1538,131956563591322),(1539,7600923336362504347663),(1540,19949416044135957076860946),(1541,8929021365024385925136),(1542,1089970077414260850),(1543,1026926829993599151),(1544,8929093425371431690354),(1545,102266662387880),(1546,102816149790893),(1547,1117015867252736089),(1548,810742502202261534),(1549,864790096045736000),(1551,133606233923750),(1552,102816753819818),(1553,101716571013289),(1554,96218878623886),(1555,842269349196808334),(1556,1080977166776803345),(1557,9150287705671201398812),(1558,3579082724901046837265),(1559,96217939001497),(1560,118209245339802),(1561,1080949679992610877),(1562,1860030081779941390),(1563,1026944424662982810),(1564,118210855952538),(1566,8486321976872633163830),(1567,124258371461295),(1569,127008761053359),(1570,96768768680081),(1571,74962256293718159898493070),(1573,7896134288640320413774),(1574,12483493912),(1575,111225640025577860217970735),(1576,26599578134329822517215302),(1577,34155733486838174628380719),(1578,120960373448861),(1579,102264246001680),(1581,123314123386407213708361757),(1582,1121524412602171542),(1583,8966144564796321235098),(1584,255041945181199821217651351566),(1585,113811266068649),(1586,8929151952371149709393),(1589,238046347968526),(1590,31133418919791602235465750),(1591,14094123101),(1592,108202698242195238399959087),(1593,299601136580997818180438376462),(1594,31133086873891927057096778),(1595,1035941172315086919),(1596,12349530255),(1597,9150666051479267508390),(1598,100949475365906288218857486),(1599,1117019159747502185),(1600,1062973769357050028),(1601,827011653689239581708784320526),(1602,131956563345578),(1603,74961665921321318558793817),(1604,15033327712),(1605,96768768712870),(1606,9150512868060786516039),(1607,9150679559526753444023),(1608,124806650757288),(1609,8412557571359201657000),(1610,8929151952371149840465),(1611,12550799535),(1612,15089733908563597959195),(1613,120959836577949),(1614,56523849801464234482458638),(1615,100616455241785),(1616,13356171447),(1617,8412557571909225906343),(1619,102815746203699),(1620,103366957998188231465033759),(1621,100617059385495),(1622,131956563386538),(1623,1072128615400135867292757213198),(1624,1040432681274720431),(1625,10335526995),(1626,1013396787307986972),(1627,7464540800160039567491540285898769),(1628,1040437629345456297),(1630,15503441950),(1631,8375664084311025746090),(1632,1288055334031802385),(1633,123617129618052973334986786),(1634,91280651564806763794784270),(1635,810742502202245148),(1636,130872972157190267312922638),(1637,8782530970267750569991162705494047),(1638,8486430115490425069607),(1639,8929093430319905046642),(1640,11843201539279130247199),(1641,7896044219949998620695),(1642,963870386016215063),(1643,69518842685763405895426071),(1644,9150666047630171045977),(1645,1035926881885814886),(1646,4665464298171224442130085615886358),(1647,9150620988537844391975),(1648,1094500068206264470),(1649,8855365002463449587776),(1650,133605092892873),(1651,100949475365900790123339790),(1652,34155733486838173420216342),(1653,1950094376806244369),(1654,12322780866295170981919),(1655,100949106358957323512569887),(1656,11437373169657520111647),(1657,26296534905579585715617823),(1658,11806997156850951454767),(1659,36574175471422335386771481),(1660,1094498966815842487),(1661,819723307741077527),(1662,8928926761944420720733),(1663,15168258091),(1664,8707655931444491026493),(1665,127558852731046),(1666,113643491624268673533354039),(1667,13208332681419566997542),(1668,9150512907648506642489),(1669,93698687838172068329078806),(1670,12886425664),(1671,1089977222964330526),(1673,7600896314764337471503),(1674,13825949774),(1675,1982523),(1676,1982650),(1677,19647221500737045271928846),(1678,16643981371),(1679,8855473096552094556231),(1680,9150422813660022513722),(1682,1116976278793887833),(1683,16644522104),(1684,1695825),(1685,133603213631631),(1686,1116978477548707933),(1687,102265051389980),(1688,927827291655610446),(1690,1080949679992873053),(1691,963853891463290969),(1692,102815746965565),(1693,927843788423290895),(1694,106114751733806),(1695,34155733468823776722804767),(1696,13825368142),(1697,569510452266649154075951882262),(1698,1040450275608486038),(1699,74962256293718160435380270),(1700,15680241426590918516753),(1701,1040432681274703918),(1702,1008923972597653593),(1703,16107069552),(1704,16643981427),(1705,123708011151376),(1706,9150593952648576835612),(1707,133605965439191),(1708,2398288421856552894481),(1709,9150593984536695742522),(1711,1950120765420929071),(1712,133053793386560),(1713,945838393240854617),(1714,113262180851790),(1715,8929187968523784953945),(1716,86321394581528),(1717,8486466157489234174016),(1718,864776896872423488),(1719,13556752467),(1720,7489733916781627785230),(1721,1026934527917342874),(1722,6973693518111768363158),(1723,133056142368967),(1724,571996609764109550677863374870),(1725,1876170),(1726,14497276047),(1727,711647914283884559),(1728,3579082724898160984081),(1729,1932106369059225679),(1730,279803768724178321057532600345),(1731,111225640025575109828288529),(1732,95662813470735),(1733,1085463728604979342),(1734,2066283055127776673814),(1735,8855364983771751915550),(1737,11807033199947460124720),(1738,8855256894083166642233),(1739,8486322008206566809616),(1740,127008090284185),(1741,10551893424772149927961),(1743,11745443889),(1744,121509793718447),(1745,14832820437),(1746,8855473083357954695207),(1747,1364652816010543183),(1748,2398324453952576544793),(1749,34155069282441684479819793),(1750,594269252609454745176567570470),(1751,23878351220449002249248793),(1752,1441254696840339512),(1753,31132754692872166214721561),(1754,36572920876629999223037977),(1755,56523849616816649693028366),(1756,2398288421856552861713),(1757,96768432914478),(1758,2914878330060702867487),(1759,569520125813091461547399176239),(1760,3210102802481504575502),(1761,31132754688364718296653846),(1763,1508749307958968337),(1764,123314123386405014953541657),(1765,1855545175393804336),(1766,118761685901495),(1767,100952906554882888905129998),(1768,34155733428288628411514894),(1769,1771099123350428106769),(1770,1085492866602901679),(1771,11806997176648268120112),(1772,102815679758382),(1774,329429887464653593155921912945421123444767),(1775,1089994814613504030),(1776,11806479219254303776797),(1777,106394622720041111435591705),(1778,102816619552910),(1779,101167352111254),(1780,1094475326912929942),(1782,1117016410699268112),(1783,1288125156241432598),(1784,7674741847755775393932),(1785,1360182748199043086),(1787,8265073695708331245711),(1788,7084369463005371957271),(1789,968389930576674995),(1790,66494720499940390758244366),(1793,1860030078893899793),(1794,102815008669719),(1795,7896075758341933113367),(1796,127007485976746),(1797,37783101264010968750850065),(1798,1026934527917252765),(1799,1585320400987488281),(1801,29319845718421471781707802),(1802,4169319980767008645151),(1803,547203653097566359689537773593),(1804,133056007438450),(1806,93469629595694),(1807,13893181582),(1808,51684530623402246461054990),(1809,18777373921610477701906416211834716191),(1810,2398324453952106733582),(1811,5801368372192018433410412634103822),(1812,1089994815150374942),(1813,113810125045910),(1814,2398324455051618361358),(1816,596756014607177867081553363110),(1817,1080969472007086127),(1818,12885844032),(1819,129757540212911),(1820,34155954870290006558760974),(1821,15435874363),(1822,15436562534),(1823,97318390079534),(1824,12322933991431280402446),(1825,8412557572458243481754),(1826,12617969311017995788313),(1827,12618009843414642122777),(1828,100617260703897),(1829,15436873824),(1830,9187505487634125914295),(1831,133604018970807),(1832,136901748514985),(1833,7484456755634043662858538623189023),(1834,1008920128870645903),(1835,2914797255920890142742),(1836,1860034478551064602),(1837,31133049957884130555584529),(1839,2271889873847502041422045460684834),(1840,20106845326120700079711506580979965986),(1841,31133049957884130555584526),(1842,71946777681974904421364665488796540957),(1843,93694961005834405492809743),(1844,1026938926769234065),(1845,36574286124867380446683161),(1846,869262903105413135),(1847,31133049944370582357532694),(1850,113648177637742084650664052),(1851,9150422813657874776121),(1853,11812593837),(1854,510089328794350763810918760496),(1855,510087819850964791080725504015),(1856,9150449851754554531870),(1857,9150666030035837517881),(1858,8855364983772758269967),(1859,102265050898493),(1861,13892771982),(1862,26297162157928486757777430),(1864,8486322015906839584791),(1865,11342766126),(1867,846820506821127387566534443087)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574520 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x196c3ec8531089d 0x16e413482738f9e 0x9a601a85350b66 0x231c3d683390fa9) (w 0x1a0c05d85990b2e 0x108c2468a570627 0xce409887c88673 0x16e43e583930f8e)) (q (w 0x1143ec85b30fae 0xce601a802b0dce 0x1f3c19c844f0cb5 0x20219cc7d90a62) (w 0x2ff41c3830d0262 0x19dc4b182730f8e 0x1d141348d6d0916 0x1f2c29a83930672))) (q (q (w 0xd401587d90b72 0x165c5b987d48103 0x1f643e484230086 0x1f5406684388087) (w 0x10c2cc85970f5a 0x2312021c7d90fae 0x2684382885f0866 0xf5424a80a50112)) (q (w 0xc4c52a41318fae 0x4c43e48423091a 0x1f1c0218745180e 0xac04083b9077a) (w 0x1f2c3eb87d9006a 0x1f3c2dc85b30a6a 0x2a471540358726 0x20601e8d0c8087)))) (q (q (q (w 0xdf2098c0611bc9 0xf4040837f05b2 0x9a60228baa8103 0x9ce3f387570dea) (w 0x10a134c1e504d1 0x165c37c4043819a 0x141c0c58d590dea 0xc4e05d802b0942)) (q (w 0x3c63c8c5d14fd 0x1de452089b70a6a 0xd6c55481670652 0xd6c1898bd68673) (w 0x2040988339158e 0x10e021837f05b2 0x5c28382af04c1 0x26dc5eb84a10032))) (q (q (w 0xdfc16c835b0672 0xb34399413180ae 0x4c40214313906e 0x4c62c78a3a8087) (w 0x324a19cc423080d 0x12b412f8261030a 0xdf6141825686db 0x821e3c3a71c15)) (q (w 0x3c2e144398086 0x10e41938a58889b 0x10e621c8dcd0b22 0xb9c17181db1a01) (w 0x1edc3d78baa889f 0x287c0e482a50252 0x1a0c46380e90baa 0xa8c1a544538912))))) (q (q (q (q (w 0x124e68d82ab8556 0x2efc3e08d1b0eb1 0x12560e4861711fa 0x1bdc3e082ab0eb1) (w 0x114c15187428557 0x12541558423143e 0x1bbc24987b48547 0xf5c5b742ab8e9a)) (q (w 0xb8c1318ca088a7 0x1a0c02f8875136e 0x11f424580cf1d0e 0x34641ec88b708d2) (w 0x237c021808117f6 0xec46bd865b16f6 0xb7c1ad8aa90726 0x124e6af86c285bf))) (q (q (w 0x2bc50144958b0a 0x9fc21484948937 0x2ebc51585be892b 0xf402180af064e) (w 0x2bc22944e58872 0x11a458581ec88a7 0x273415582a3130a 0x18400988e90056)) (q (w 0x3464020805700be 0x16fa0f6c6ff06b6 0x20401481ed0cf2 0xf421c8d1908a6) (w 0x16fa040c2df09ca 0x346404083d90bee 0xb7c21c803d09ca 0x7b61ad8d7a8103)))) (q (q (q (w 0xde429d40818102 0x7d40e942a386ea 0x30520c8c1610322 0xb9c743802b03b6) (w 0x1cea155c2e319ea 0x25451d8a9f0dda 0xe3e1c7872885bf 0x179a229c91f0055)) (q (w 0x1ca2272c73b07b6 0xe4c1ce82890d6a 0x9045e044f18e6a 0x14361fa80870276) (w 0x143e0b28b1b0bcd 0xe7414489970e51 0xe4228cc7350726 0x14d602b852591e6))) (q (q (w 0x4458d45398e52 0x48a1eec3dd136e 0x14e41ee898517b6 0x16d427285b70e52) (w 0x169c51043dd8b66 0xf1c287802b0b52 0x1c9439a872d0dba 0x33a418782c68a73)) (q (w 0x3f438d80510136 0x1cbc0dc826d0df6 0x16d439687270e3a 0x79c16f87210e76) (w 0x16dc39285b30e6a 0xb1c287802a858f 0x1cb428c83dd0a72 0x16dc39d85b30b6a)))))) (q (q (q (q (q (w 0x122a1eec4e50e56 0x241433b838315ee 0x26c206866d125e 0x71438d8421083a) (w 0xf34393872f01fa 0xe7418a89d90df6 0xb7c39085b30e6a 0x139439585b50e5a)) (q (w 0x1c6c0668b3c838b 0x55c72d82b90056 0xe740e286dd078e 0x1c9439d85b50e5a) (w 0x1fc39187210b6e 0x139439583cd05be 0x26da0e2c5b30e6a 0x1ca42db85b51bee))) (q (q (w 0x14d41ee8733038a 0xf7439981c50e52 0xf76479838c838b 0x1cb41c9839d0e52) (w 0x143e2d987350b6a 0x2e4194831d0a19 0x276416386fb0e52 0x1cb449f802b0a1e)) (q (w 0x1fc39187210b6a 0xc34272872b05be 0x4c00c800d002e 0x2922163c5b3038a) (w 0xfd404383fd047a 0x276437d80b90246 0x5c00682c70512 0x1cb42d981c5061a)))) (q (q (q (w 0xb7c39085b70b6a 0x1394395807f0e46 0xe4c37f87288247 0x24bc33b848d1656) (w 0x16cc39a830d080e 0x1cac1e685b50e5a 0x71627281230836 0xa243948057117d)) (q (w 0x16d43968731073a 0x1ca211ec5b30e6a 0x7bc0158041026a 0x1b7461780f31c56) (w 0x1c6c04480fd019a 0x2acc5f884090df6 0x8f42468677125e 0x48c20d83ef038a))) (q (q (w 0x1cd41e684e50e56 0x1c8c390873b0b66 0x1cb439282df00fe 0x1c6a091c5b50b6e) (w 0x2f9454a872900be 0x2b34265872b0e66 0x1b2a09ac0410022 0x24c173824b028e)) (q (w 0x10dc37d872b04da 0x1c842d987350892 0x7162db872505be 0xec0158da10901) (w 0x2714015403b921e 0x11145f680890df6 0x1ccc01d80290832 0x156452184990412))))) (q (q (q (q (w 0x1ca42cb87370aaa 0x216c09a81c5117e 0x231c3148963125e 0x1234341867710ea) (w 0x1cc420d858d0b12 0x1c8439d85b30e6a 0x1c9416f807f0e46 0x48c2da85b70e5a)) (q (w 0x36846c4871a8077 0xd4422f85e10902 0x16d43968be50cfe 0x290a09ac5b30e6a) (w 0x4d439988870b0e 0x4d639d85970e6e 0x2ec0e2cab90e35 0x8f62348c6f135e))) (q (q (w 0xc543c785a50d19 0x133c4f587330d96 0x19bc2ca8a430932 0x1cb439283030ada) (w 0x165c39b85b50b6e 0x2a9c39585b30e6a 0x122a163c73b0246 0x258c4638677047a)) (q (w 0xb1c09a823d8cbe 0x1fc39182df0e42 0x2a9c39585b50e5a 0x1cb209ac1230076) (w 0x1ca211ec5b5047a 0x1cda09ac1350a4a 0x1ccc2cb8bc7093e 0x10472a872917ca)))) (q (q (q (w 0x2a9c395823d026a 0xb7c390873b0076 0x16d42db807f0e46 0x292c2f3403b8246) (w 0x48c05c82c7010e 0x9b437d800d002e 0x4c00c86cb0372 0x1c8c2d987350076)) (q (w 0x1cec2da872d00fe 0x16dc39282df0e42 0x165c60f8736826b 0x16341a18445065a) (w 0x9b437d837f026a 0x4c00c86cb0372 0x1cb42d987350076 0xb7c390873b0b6a))) (q (q (w 0x2e209ac5b70e4a 0x117c04280df10a6 0x1cdc4798a4b13aa 0x1bec09a87290b2e) (w 0x3436581b904da 0xec00c80170026 0x1cec2d987350e62 0xb7c03f87230e42)) (q (w 0x16d42db872d0e4a 0x15c1ee403b8246 0xe4c1ce82890e52 0x1cd42da872d0076) (w 0xf6c637403b8b66 0x122c1f4872880ff 0xaac31b88fd1222 0x16cc39a85b50e5a))))))) (q (q (q (q (q (q (w 0xec13185b70e4a 0x5ec179828081bf 0x16d43988cc7052e 0x2652091c03b0b6e) (w 0x37c0918135819a 0x65c61040df8076 0x36ac36e423d8076 0x5fc6318c450e52)) (q (w 0x1cd43908299011e 0x98c2db87250b66 0xaaa14cc6fb0076 0x10e4663872911fe) (w 0x1cd42da872d051e 0x98c2db87250b66 0x223c39442c78076 0x18dc47e89110916))) (q (q (w 0xa6414b8cc70556 0x16cc39a872d058e 0x8f401d82630e4a 0x37c38d85b70b6a) (w 0x1ca444781b881bf 0x1cec2da872d18a6 0x1c940f3803b04c6 0x1cd406f802b0b6e)) (q (w 0x25206fc0950b66 0xa5e06f846915fa 0x18bc42f823301d1 0x10e40a287290556) (w 0x16cc3988285051e 0xec13185b70e4a 0xa5c067871b0176 0x8ce06f846908c6)))) (q (q (q (w 0x22ec3178e590e55 0x165c2d4873705c6 0xa5c38d82330e42 0x98c2db87250e76) (w 0x11a423180bb0076 0x7bc0dc40df81be 0x1cb406f86dd0512 0x1cec2d987350b6a)) (q (w 0xec13185b70e4a 0x331a119c8f301bf 0x8f4564828102f6 0x1b7402080510056) (w 0x1cc41198a911516 0xd4401d85b30e6a 0x23ca119c0df0e36 0x1cb4119823d873a))) (q (q (w 0x37c2d987350b6a 0x10460088f28467 0x924390428186a2 0xa04079808904a2) (w 0x258c06686d10412 0x16d4396862f1236 0x98c2db85b30e6a 0xaa128c0df0076)) (q (w 0x94467a82ab0246 0x98c2db87250b66 0x8cc09a82330076 0x17461341358076) (w 0x4d405d89950246 0x8f40dc41238076 0x1cb4091802b03ce 0x1cec2d987350b6a))))) (q (q (q (q (w 0xec13185b70e4a 0x39fc600412381be 0x10e4317872912c6 0xa3c1278cc70556) (w 0x16cc39a85b50e5a 0x37c1a882630e4a 0x4d405d89950da2 0x48c38d85b70076)) (q (w 0x13c403f848a81bf 0x23f455680290432 0x16cc31786371236 0x82413185b50e5a) (w 0x4d405d89950da2 0x48c38d85b70076 0xaa03fc0df0e42 0xb9c67a81db192e))) (q (q (w 0x16dc39285b300fe 0xee04a803b04c6 0x1c6a03fc13b13fd 0x145c28140df81fe) (w 0x4d62cb873a8247 0x8ce15c82b51d0d 0x6ca11ecaa70051 0x14dc26441b3861a)) (q (w 0x5945e381d704a3 0xcc40b5846a8503 0xf34104840711ce 0x1c9c3978c6f0566) (w 0x1ce439684230e76 0x3340e2416b8076 0x18a4497816b0176 0x1ae415c8875118e)))) (q (q (q (w 0x160c48e88950d86 0x12d439085cf02de 0x1cb421185bb0e4a 0x34bc01d87390b72) (w 0xc3449a416b8e76 0x101c68281470972 0x246c497887f11ce 0x16ec392862f0c66)) (q (w 0x1ce42dc872d0846 0xcd40ba41c58076 0x239c2038d050972 0x19ec314892f10fe) (w 0x16b424486830cee 0x71417182e70596 0x25425a87210b9e 0x155c2aa8209079a))) (q (q (w 0x108c0b5855d0ace 0x147c01d87390e3a 0x16ec392872d0e76 0xfe4553416b8b72) (w 0xec14bc3db038b 0x14aa0b5c16b0052 0x1a9c2cc8c4f1096 0x1a7c24e84bd10b6)) (q (w 0x66c2e285fb0c76 0x8440158cc703ce 0x96c0a3816109a2 0x274c12f87230e66) (w 0x173c0c485650146 0x98c15d827904fa 0xec39c871d0e5e 0x66e0b587350a7a)))))) (q (q (q (q (q (w 0x1ce426880db0b09 0x21fc0b587350076 0x66c39682e30c66 0x108c6cc80288533) (w 0x1464246841b1aaa 0x18dc47e82990e66 0xec39c872d05c6 0x133214cc19b02d6)) (q (w 0xaae5a7832b002a 0x149a163c0151799 0x133c0b4858113f2 0x1c742648c7b0d96) (w 0x1cd401d87390e4e 0x25f4319887f178e 0x33c439041698c6a 0x1c6c0b4814702ce))) (q (q (w 0x10a421386fb0202 0x1ce420d82ab0e56 0x246c39d816b0076 0x275c26341698c5e) (w 0xaae01d87390032 0x5a415589d70991 0xec39c863310fe 0x79c0b2871e82d3)) (q (w 0x2f1c0b482e10d96 0xa640cd816b0e6a 0x25425a87208533 0x51c1718633142e) (w 0x5ac39a84d10336 0xec39c82990e66 0xb7e0ed89588557 0x1c8403d83c90e3e)))) (q (q (q (w 0x18ac25a85670b3e 0x21fc4be8599012a 0x18cc31a891b10b6 0x134439d853d0c5e) (w 0xec39c816b0e6a 0x1b7402a871e80f7 0xb8436581ef03ce 0xa6439982ab00f6)) (q (w 0x1ee0cd816b0e6a 0x1ec01d84b51d0d 0x2f1c0b28c468337 0xf240ed8c9683df) (w 0xec39c86a90b4e 0x1c6a14cc73b0e6a 0x174104872b155a 0x106c46485571afa))) (q (q (w 0x18ac2c281470aba 0xa6443f890b142e 0x3a1c0f7873309a2 0x1ce40cd87210b9e) (w 0x1ec0b587350076 0x1aa42d383c88337 0x12d4390814f142e 0x79c03d873b1d0e)) (q (w 0x1cd4268819b0056 0x1ee01d873902d6 0xa660b382eb04bd 0x616264818518f5) (w 0xa6e0c2829b113d 0x21c1fe82410aad 0x1cac4d286fb0172 0x131c1818b4f099e))))) (q (q (q (q (w 0x2c00c88b90b56 0x1c8439c8731028e 0x1ccc16382990536 0xec0b582dd00f6) (w 0x1cb40b488d28537 0x133c39584931a0a 0xa6c26684c90656 0xb1c14c87210b9e)) (q (w 0x66c015807b0e66 0x5ac39a803b0e72 0xabc62f8ad480f7 0x4e436a8c85042e) (w 0x641918c7b0276 0x1ec392803d0e62 0x22720b4c16b0076 0x108c079871b0136))) (q (q (w 0x261c395845d0e52 0xd245de8aed151a 0x5a445c83010606 0x2f1c39a87390e62) (w 0x1c7c2de872d058e 0x1c8401d816b03de 0x2a3c03d8725007a 0x53c464871e82d3)) (q (w 0x19b445784bf012a 0x26c06f86fa8337 0x1ce4211840b1c8e 0x1cb401d803d0e42) (w 0xa5c01440df8b7a 0x1c840cd80df042f 0x134403d8725007a 0x5ac39a81690e66)))) (q (q (q (w 0x64186803b0e72 0x224c37d40df8026 0x1ce427880a50576 0xe3a14bc7350076) (w 0x102a14cc393073a 0x26dc39483150336 0xec39c84d10846 0x66c14b80288337)) (q (w 0x6e39a801b0112 0x5a439980df07ae 0xf439085bd0e5a 0x66e0b5807b0e4a) (w 0x16842d2888310cd 0x1cd439984d10cd6 0xa5e01d87390846 0xe7414480570e51))) (q (q (w 0x6c0cd872b052e 0xf4390816b0e6a 0x1c942de872d0e76 0x37c0b4873300f6) (w 0xa2614b873a8337 0xa6410b85bd0e5a 0x5a406f819b0022 0x1cb40b587350076)) (q (w 0x37e03d87250b7a 0xa642668297042d 0x37c00680070016 0x1c942de873b0e5a) (w 0xec0b5873500f6 0x37e004868480f7 0x5a61a6818709e9 0x81a06fc00d01bd)))))))) (q (q (q (q (q (q (q (w 0x30940eb88e30302 0x53c18a871f0e52 0x1b2c12e84bd1576 0x1c9400387210b9e) (w 0x1ccc268873b0b7a 0x3400581690996 0xec39c85b90e6a 0x60650c809482d7)) (q (w 0x1cac03d849902d6 0x5ae004800b01be 0xa640b484cb0511 0x2c003800d0a3e) (w 0x173a0c3c03b0e56 0x66e01d826304be 0x85e00580090301 0x2efa144c8c90129))) (q (q (w 0x216c47e86b9037e 0x26dc394890f0d26 0x85c39082890e3e 0x1cac2118007001a) (w 0x66c39d803b0e72 0x61c39a85bb0e4a 0x126406f816b0e5a 0x1e005800900f6)) (q (w 0x1ec003849f0e65 0xb9c7338a94800f 0x37e43a88c70c52 0xa5c01483db1555) (w 0x127c4798aa90726 0x5ae28f807b0e52 0x11a4596841b0cd5 0x61e01d87391176)))) (q (q (q (w 0x53c15d830d114d 0x1c7c20d88890036 0x2fb459683d713e2 0x1c8400387390e62) (w 0xec24185bf007a 0xf6c03d849f0e66 0x134404a818706b2 0xa401d87390e66)) (q (w 0xe7403d849f052e 0x2802003c51f02d6 0xa41ed884513da 0xc344e68729062a) (w 0x1ec24f87330e62 0x1ce45a0862a8037 0x6242e7416b8076 0x21d435c816b04c6))) (q (q (w 0x6c55d869510b6 0x1c9404a849f0e66 0x1ce4003872d0b7a 0x1cec03d84990076) (w 0x6e10a8094800f 0x3a40c5885f1351 0x33438d80510c22 0x25416c81af0176)) (q (w 0x1c7c00d825b04c6 0x1c940c0814702c2 0x6e00387350b76 0x23243998bef0e3d) (w 0x1c6c04a82d9093e 0x2a439586fb1aaa 0x2bc00a800f0146 0x16e403d803b0036))))) (q (q (q (q (w 0x247200dc0070e6a 0x1cb439c88910b52 0x6c2e7873b0b72 0x1cd42dd87250076) (w 0x5ae2ac855d000e 0x60620d84230479 0x16e4396873902d6 0x61e00387350076)) (q (w 0x1cac06f867117e1 0x1c8406683db0e36 0x1c9401d801b0b9e 0xf3400387350b76) (w 0x108c1ed80288337 0x61c04a819b037f 0x1cd42dc872d0e72 0x1ce210bc03b000e))) (q (q (w 0xec2dc872d037e 0x1aea0dfc0070e6a 0xb8c48e863711fa 0x1cb439c82b30572) (w 0x6c2e7873b0b72 0x1cd42dd87250076 0x85c0df8095000e 0x21d45a04187830e)) (q (w 0x5bc24481bf8d06 0x173c39d8c6f042f 0x358c2dd87250036 0x1cb403d81870aa6) (w 0x1ce400387350b72 0x6fc448423d8076 0x33404a41bf8912 0x8f405d88ab0e36)))) (q (q (q (w 0x1c9400d85cf0e42 0x1cd40c382090b76 0x48211ec03b000e 0xd6404a8889019a) (w 0x1cc42348c6f08be 0x1c39a85b90b76 0x154c11e80290826 0x358c0df807b030e)) (q (w 0x1ec39c81870aa6 0x173c39d85b90e5a 0x16ec392803b0036 0x92203dc0070e6a) (w 0x1cb439c82090ca2 0x173c390873b0b72 0x16ec392803b0036 0x1ec04480070e6a))) (q (q (w 0x24bc43a863c830f 0x66c0b5423d8ce2 0x1c9415c8e870566 0x61c00387350b76) (w 0xf6c204872a82d7 0x1ec044873b047a 0x24742ae8559079a 0x6c2e7873902d6)) (q (w 0x1cd42dd87250076 0x23f42448187000e 0x1cb40b582e30c6e 0xec00d85cf0b72) (w 0x1c39a85bb0e4a 0x30ac05280288037 0x1cb403d801b0846 0x1ce400387350b72)))))) (q (q (q (q (q (w 0x4d439b40078076 0x2c544694007800e 0x2af411881ac8037 0xee0e78b2f04c2) (w 0x206203dc8c117cd 0x4d63ce870d134a 0x5ae0cb8cad192d 0xb343fc886f0de9)) (q (w 0x1cdc7048165127e 0x21045c180cb0eae 0x65c15a80bb0942 0x17cc1a88b96830f) (w 0x1fe464a86810caa 0x2ec5c187571c12 0x7f46058197056a 0x32e46678c9703b6))) (q (q (w 0x5ac250883905ba 0x11a455888168337 0xd4447e8463020e 0x7a40e489090c2e) (w 0x20e437a8c95166e 0x1fe4066878d0b76 0x73c0c58bb2839f 0x73e081803d019a)) (q (w 0x3340e7805f16c5 0x16ec41c41cf904e 0x9d42db883e83fb 0x1445b187f88513) (w 0x1e9c413877f0082 0x1e9c3c68289007a 0xf40e787570412 0xa5e2118b268513)))) (q (q (q (w 0x216447780d50c2d 0x7f406ac04503d2 0x1bd439b8b510316 0x1d5c01e81150216) (w 0xa2438a8119102e 0x29a20fec1cf0f1a 0xa260478b7904ea 0x1bd466088991561)) (q (w 0x11cc1448715022a 0x210440b8839107e 0x1cdc2de85bb0b6e 0x1d5c0fe80bb0196) (w 0x1e9c3c68209039e 0x34a43fc41cf807a 0x210423989110916 0x16f42dd88171072))) (q (q (w 0x42c39b885f0cee 0x1e34660885c83fb 0x2ec5e741fd83fa 0x73e68781cf03fa) (w 0x7f60f489551561 0x1d214cc3931219 0x2cc1f683a50746 0x10cc4cf8489091a)) (q (w 0x16f440b407584ea 0x20fc13a877f00ea 0x21fc2f186770b6e 0x23c07585f110be) (w 0xf43d388250fce 0x167c42040758e2a 0x7a41d38787112a 0x9d421981030dea))))) (q (q (q (q (w 0x41c40b85b7107e 0xf43d380750eae 0x1e3441c81cf0e2a 0x73e0f48dd280eb) (w 0x3345b18103166d 0x1d43c68041104e 0x26dc6bb8aee8537 0x14437a87f9086a)) (q (w 0x10414d8757008a 0x34642dd878d00ea 0xa6e37f87f880eb 0x2102155c6311081) (w 0x224417482bb8b46 0x1c5413f84330556 0x190a155c0750faa 0x169c0d582eb8b9a))) (q (q (w 0x1e9c04087f91442 0x1b644b7827b04ee 0x1e34412877111a6 0x20e2179c0750faa) (w 0x21d4179831d8b66 0xa6a179c021053e 0xe4c2d988391222 0x1c5417986830916)) (q (w 0x210214dc2ab107e 0x68c17542f38b52 0xbcc4f385d10b4a 0x9ec13b8a3b028e) (w 0xa7c412877104c6 0x1d43ea81e70042 0x9ee04087f90f1a 0x1f540f381b91081)))) (q (q (q (w 0x9ec1ce878d00ea 0x9ee18e80810ff2 0xaac175c5b3107d 0x1d5c05d8b7885e7) (w 0x18fa18ecafd08c6 0x6e41b5842d0862 0x1f9c1ce8a9b1656 0x1d43ea81e7104a)) (q (w 0xd6c18e41b98f1a 0x25f447e81b90ff2 0x18bc31a863710be 0x9b417988390db2) (w 0x8414f827b0f4e 0xaac41f829b08d2 0x1d43ea87150f1a 0x9fc219815c8373))) (q (q (w 0x9ee2dc881682bb 0x9fc70c429b8372 0x3462179c7d50557 0x1d5c0208b63019a) (w 0x140c0c588590392 0x25f41ad82930a12 0x262431786351116 0x209c14d883905e6)) (q (w 0x1e340f281b9102e 0x1d43ea87150dea 0x183c68b818e85e7 0xd940d083530ca6) (w 0x7241c280690062 0x18d444589630bb6 0x1f540f289890c5e 0x2cdc155878d00ea))))))) (q (q (q (q (q (q (w 0x6e440b82f30ff2 0x1f5438a86f50f1a 0x686694806980ea 0x68464a85b91071) (w 0x1a60dc881700d2 0xc3405d8c3715e1 0x268419b80e91012 0x1f9c3b880511696)) (q (w 0x234c317885f104e 0x205c3c6829b1072 0x1d43ea87150372 0x6e440b80691bbe) (w 0x10471287568343 0x20404287a7020a 0x79c0d087f9076e 0x205c3c6829b1072))) (q (q (w 0x1d43ea87150372 0x16d440b406980d2 0x1a413f883f0372 0x1a603a87d50e2a) (w 0x1f543c681e51721 0x30220d0c06900ea 0x23ec1a589a300f2 0x11411382930b4e)) (q (w 0xe4c37f8c948373 0x1bd413986b10372 0x1e3441287e70ee2 0x345c42080750faa) (w 0x3840d085b91072 0x1a47148069022e 0x11a42398ddc8343 0x1f9c3b8839d1c46)))) (q (q (q (w 0x79c0d08817104a 0x6e63c680750faa 0x1a0c42088751bc1 0x205c3c683930916) (w 0x11a403a87d50342 0x53c1318cf2844f 0xfd44198ae31012 0x89c45b8329064e)) (q (w 0x26dc1c683630616 0x1a44138e1f086a 0x1e3403a87d503ce 0x1fe404087a706b6) (w 0x6e43fc80570372 0x1cdc08480688373 0x4244d341b98372 0x1222084c0690342))) (q (q (w 0x19dc2d882e30af6 0x11cc16686d30c5e 0x3a439b85ef10be 0x142408480bb0196) (w 0x1f540d0881709fe 0x1bfc3fc805100ea 0x20e425086730f1a 0x42668c88410372)) (q (w 0xc3418a898f1011 0x209c05d845d10ae 0x20cc3c6805100d2 0x6e441c84a10ce6) (w 0x209c46e422786a2 0x2644553427380d2 0x209c44482730642 0x24ec356427380d2))))) (q (q (q (q (w 0xc54211844b19de 0x9cc404429380a2 0x4241a882270526 0x1bfc3fc81a1102e) (w 0x128433988330f1a 0x102a084c1b91072 0x2022113c3150846 0x17c44948227014a)) (q (w 0x20cc08480891342 0x1fe40d0881700d2 0x1602084c78d0dfe 0xaec11081dd02ea) (w 0x9bc52282e305ce 0x12cc02881b90ee2 0x18bc2f8887f0212 0x268442f867709ba))) (q (q (w 0x1bfc3fc88170f1a 0x88603a87d50342 0x22411080a30f4d 0x327c523427380d2) (w 0x2c3c29d8737098a 0x303428b8203006e 0x944208d190bb2 0x88442f87a70c5e)) (q (w 0x1d43ea878d1342 0x1fe40dc883900d2 0x88613981090dfe 0x98c55088dd1acd) (w 0x13141e184c304be 0x2c3c0ca853b0e6e 0x303428b8203006e 0x944208d190bb2)))) (q (q (q (w 0x205c03a87d5104e 0x6fa149c0690342 0x2d3a0dfc26f0c62 0x205c42081bf0836) (w 0x202403a87d50342 0x9cc14987a70136 0x42411081b91072 0x258c59d8bd68213)) (q (w 0x123452a86770176 0x205c1ea88090846 0x209c1de83930342 0x4241dc87f900a2) (w 0x6fe3c681b91072 0x11841a8846915a5 0x11cc54c422188ce 0x32c074873710be))) (q (q (w 0x34640df82210176 0xee43fc80511082 0x205c3c681090726 0x4260dc88390342) (w 0xd4433b8adb08bd 0x2ec0748a8b10be 0x11b431f41bf8442 0x9ce41287e708e6)) (q (w 0x6e441c810905d5 0xd2c1b989a28213 0x122c23985a911f6 0x1140f282690d06) (w 0x1dc414f88410373 0x205c3c688250fce 0x1bd40d080750faa 0xa4e68c83930212)))))) (q (q (q (q (q (w 0x1dc44208d170371 0x68440b81090dea 0x20943c680750faa 0x1bfc632429b8fce) (w 0x68440b829b0557 0x1cda084c2930212 0x3f4034429381ea 0xa4a14dc1090eae)) (q (w 0x1d43ea8293859a 0xaee084875700d2 0x4243ab80f500d1 0x1a0c67586f485d7) (w 0x1cdc239848b0536 0x68440b878d05d6 0x21041c980750faa 0x1f5403488410526))) (q (q (w 0x1a6084875700ea 0x18dc47e82ab0915 0xa6c37a81e505ca 0x1a403a87d50f1a) (w 0xbac39b84730576 0x1a642081a1102e 0x5dc19e857d15e9 0x1a9c2d7852880eb)) (q (w 0x5de17287d48213 0x23220d0c2011071 0x1a4149c015001e 0xaae13a824a8537) (w 0x5de0ed81ff02ed 0x1a215dc4291c89 0xa4412d417782ee 0xbce202838685d7)))) (q (q (q (w 0x19dc17281090915 0x7e460641098c5e 0x1efa18ec06903e6 0x9bc0348db116d2) (w 0xcc60cd8068865b 0xcd603480411c4d 0xcde0348c971a31 0x68219ecc9700d1)) (q (w 0xdfc0348c65073a 0x18dc2d285d28343 0x20e417286c71082 0x1a403382011816) (w 0xd3615c833703b6 0x6d409d82d1040d 0x258c18b88a886c7 0x10436381090a12))) (q (q (w 0x30340fb89cb0faa 0x76c034851f06c6 0x6841a681b50572 0x33f42454317866e) (w 0x303447e82d71082 0x20e40bb81fb0c6e 0xae403481a1062e 0x12820bbc337036a)) (q (w 0x1fe41ad8c3f1c12 0x5de034819702ee 0x30a43fc8e030211 0x1bd402188390faa) (w 0xc746ea8b6d1822 0x2ec19b81db104e 0x5dc5c18757167a 0x9ca021c069032e))))) (q (q (q (q (w 0xe146c0830f06c2 0x10437a87f918ca 0x51c464893f135a 0x17cc4858905049a) (w 0x1e9c04d8ab90be2 0xa7c2008043041e 0x1d5c15882090176 0x32c39b81971706)) (q (w 0x10e0348177167a 0x295c238833304e5 0x2ec14f8d8115ae 0x1cdc0cb8b830eae) (w 0x1a40bb8b3d0196 0x2e2084c3370342 0x26e438a883f088a 0x24fc0a3800b1b52))) (q (q (w 0x76c03486f51816 0x1841c841a18536 0x1e9a0fdc35b064e 0x83c61082350342) (w 0x1fe408486f5063a 0x1d5c021880903f6 0x5dc1588b830412 0x346419b8069032e)) (q (w 0x132a084c27b0087 0x24fa0bbc18302f2 0x686034817982ca 0x68464a8159040d) (w 0x6d4172862f12c6 0x5ac0cb81870572 0x20e40ed80690ff2 0x42468c83310faa)))) (q (q (q (w 0x10f44d884ca82b3 0xc9445e8d4503a2 0x209c68c829b02b2 0x20240348043102e) (w 0x42668c833d0212 0x1c5412a859f141d 0x1fe408281010dea 0x205c020833510c6)) (q (w 0x5663d3826f0086 0x51c1038cf11bbd 0x75446489cb1392 0x246c43f897d02b2) (w 0x18bc319863510be 0x16d441f832d04de 0x42402188170f4e 0x66c3ea88411072))) (q (q (w 0x32fa084cd1900d2 0x2fac5d64159836a 0x65c14d810902c6 0x4260348d1902d6) (w 0x42464b81db030d 0x34640cd816b0faa 0x10c40b85b900d2 0x1a40b58d188213)) (q (w 0x205c2dc81090942 0x308460d40438086 0x38c446781f51962 0x58c0e9803d0f9e) (w 0x32c40ac82b080d3 0x26f2084c16303a6 0xe842658385099e 0x7cc1a886e70026))))))))) (q (q (q (q (q (q (q (q (w 0x1f3c0bf8c930a42 0x74c0ed88c90082 0x1f4c0b189ad0f8e 0x31e401e819700d2) (w 0x2502034c1631192 0x1a60cb80691956 0x250400b8b1b1ac1 0x5660348163007a)) (q (w 0x60c0d688d51835 0x307c24f82111886 0x5640b1803d0f9e 0xf43bd80691ac2) (w 0x1ee03d8e4080d3 0x32c429182111ba9 0x2d5c3878d5682b3 0x61e0668c308307))) (q (q (w 0x2d6a0cdcd7d01e5 0x6860568cc90cbe 0x121a0e8cb1b0085 0x2e9c021420f94c6) (w 0x9562018b2c846b 0x9ce37180470f31 0x9ee37b80470ff5 0x1fba14dc65f070d)) (q (w 0x1e74377881502ae 0xb5e4e187831026 0x17c40c5890b1a15 0xc5e0a780eb0ed2) (w 0x204c40a84d10269 0x347a09ac81917b2 0x24c3d2431d913a 0xe7c52743258e26)))) (q (q (q (w 0x3345eb432d862a 0x26c02288468663 0x1163ce8bd90dde 0x52467881710395) (w 0x17cc30a85f11216 0x1bcc024802282e3 0x60a011c37f0f4a 0xe32199c511011e)) (q (w 0x156c0214335876a 0xcde1e684990a96 0x215a19ec1070e81 0xd44710434d861a) (w 0x1fda1b1c4ff0a02 0x11c67340238046 0x55e1d0815686cb 0x26621b5c0911b55))) (q (q (w 0x4ae094812b024e 0x1f4a1b9c02f0b91 0x2aec3dd420d841a 0x15c4521438d8f7a) (w 0x7d4645438f963a 0xe964af80428747 0x10a1e4c3db0085 0x84c02142118422)) (q (w 0xf6e2ab80428427 0x10a1eec5550085 0x127c02143e98ab2 0xfd62a9804287df) (w 0x10a10cc53d0431 0x85402143d987b2 0xfe64f18042842b 0x10a202c53d0941))))) (q (q (q (q (w 0x289c0214435947e 0x10e65468042886f 0x10a21eca190085 0x221c0214449963a) (w 0x11ae42280428897 0x128a0c4c1890085 0x281c02144818a7a 0xeb629e83ac890f)) (q (w 0x2d62249cba90085 0x2bb4021449f8a7a 0x128e5c780428943 0x10a25cc53d1765) (w 0x323c02144c3913e 0x132636a8042898f 0x10a272cb730085 0x235c02144f1965a))) (q (q (w 0x143652f80428a03 0x10a287c8d10085 0x2e8c02145199762 0x14965f680428a47) (w 0x10a29acb770085 0x339402145399692 0x153667080428a97 0x2db22a7ccf90085)) (q (w 0x14f468c45518a7a 0x15566ab80428aa7 0x10a10dc53d0435 0x22ec02144b5896a) (w 0xc7e18f80428aaf 0x10a2acca1b0085 0x2df4021455b983e 0xb6616c80428acb)))) (q (q (q (w 0x2d420d7c1af0085 0x1ffc02145678a7a 0x15be69580428adb 0x10a2b8c9530085) (w 0x14f45eb457b9c9e 0x36e06d80428afb 0x10a0d8c1b10085 0x100c0214347868e)) (q (w 0x3c607880428807 0x10a182c3050085 0xbb40214587944a 0x7160e2804285db) (w 0x10a1ebc3d70085 0x954021415982b2 0xcc629e833084ab 0x10a29ecde90085))) (q (q (w 0x213c6f94043871e 0x16265e886e6871f 0x206a2c5c3f50561 0x24dc076458d9a4a) (w 0x14a419d85268b1f 0x16466d8802a8677 0x250a2cac3011581 0x12843d1866b09e2)) (q (w 0x120c1c987a50f56 0xdd43d0885308d2 0x153470343758f52 0x268407480890176) (w 0x165c3a087a100a2 0x122c34188c70f56 0xdd2250c39308d2 0x12843cc835b0772)))))) (q (q (q (q (q (w 0x192250c7ab0b2e 0x119c5d0837507b2 0x165c0e087a106b6 0x16ec19f40658f56) (w 0x1b8c66080bb00ca 0x231c3a084830942 0xe4c234848b0d06 0x136c03c837280cb)) (q (w 0xfac66589a1070a 0x1e5443a88c712c6 0x122c03286830cee 0xe4c3cb875f0f3e) (w 0x1443d587a908d2 0xe4c2458a6b0e82 0xcfe3a0805108d2 0x1b8c03281b90f29))) (q (q (w 0x1e641ad83750772 0xa7c3d58597067e 0x1e5c3af879f16ea 0x1c82032c7410726) (w 0xee423e87a51bc2 0x1a0c37188751186 0x16dc3ca848b0372 0x194010829f0f56)) (q (w 0x1d7c3cf89130f3a 0x1d041c987a10f2e 0xfc40df433f88d2 0x6e43d286e3077a) (w 0x1e5c3af879f1c46 0x1e8423487410726 0xa7c19f8a530f32 0x1e520dcc0650042)))) (q (q (q (w 0x1eac0dc83738b6e 0xdcc3d4406580ca 0x1e8c67380dd0066 0x7a42a5844b0052) (w 0x1eac39086e30b2e 0xf041a483410f4a 0x1e74506817308f6 0xcfc3cc8a5300ca)) (q (w 0xe4c3d0875f0f3e 0x2d2c21288a48067 0x1e544ef80b480cb 0x5ce1ac855681bb) (w 0x1b8a0dcc4cf0c71 0x14446e3433f8222 0x31541a883c9070a 0x2dd4583847b1936))) (q (q (w 0xe8407d8741008e 0x11e08685b90f4a 0x1e621a0c3ef02d5 0x2dd423d80470c3e) (w 0x52c30c4047867e 0x31820a5c1e309aa 0x2ec23241e383ca 0xd0e1a18bb4867f)) (q (w 0x21a1a4ce3501e1 0x1eaa043c3ff0482 0x268442f8677164e 0xd6c14987990eee) (w 0x1c8420d85570112 0xf244d7874118aa 0x1e840b98a010f3a 0x294c42b417389e2))))) (q (q (q (q (w 0xc343cc88c90eee 0x1d040b984191406 0x2ec2ab8351135e 0xf244f883d708c2) (w 0x24fc3bb417396ea 0xc342eb8a5304e6 0x2d5453687410f32 0x2dd4066874113e2)) (q (w 0xf2452e83f90176 0x240c3ce839d08d2 0x106c3cc87a102e6 0x100c33587a28483) (w 0x1e741ce84690f56 0xc0420d87991206 0x11043d487a102e6 0x372120c7a50482))) (q (q (w 0x39c07580270b76 0x2d7444480890e02 0x1e7c22d83710a9a 0x231c43a87970ebe) (w 0x1e7424486830bca 0x11a420d87a11206 0x90403b874102e6 0x294c6c5877681bb)) (q (w 0x3a41eb89f10dc6 0x3741fc80bb1b02 0x1e6412080770e82 0x122434188c70792) (w 0x106c3d089030f3a 0x69206ec17308d2 0x5cc3d0885307ae 0x2c6206ec4f101ba)))) (q (q (q (w 0x12b454741738d36 0x312c3f741a58956 0xdc61c287ee8483 0xb0e74382c30fb1) (w 0x63a1b9c5a31665 0x16d45c643758346 0xee60a0813d0286 0x5040a1813d1701)) (q (w 0x12ac25885010783 0x53c2ad881e87e3 0x38dc473802b028e 0x2e0448d85710412) (w 0x12b425585770c5e 0x50409e8c1b095e 0x1443f943ff8286 0x38dc1ad8bff0056))) (q (q (w 0x12ac5c085710412 0x50c0a0813d095e 0x11ec64d80fb1832 0x253c1ff82cd0e62) (w 0xee42da882b00e2 0xfc44a58c1b0486 0xee609e81430282 0x14321f8c47b18a9)) (q (w 0x50425884ab1702 0xee43d0813d0286 0x5040a1813d1826 0x3a3470287508773) (w 0x53c18a804100a2 0xe7466d81e718c2 0x8241e687a10056 0x38dc3f984e51296))))))) (q (q (q (q (q (q (w 0x14042b8893d0a1a 0x12ac5c0807115de 0x12bc25683090962 0x5040a1813d1836) (w 0xc2641183b91022 0x321c4738925080d 0x16cc0a783151056 0x7b44a5802b0fe6)) (q (w 0x14343d085011c6e 0x24f410483cd00e2 0x69466d83c10ae2 0x12bc25884ab0612) (w 0x5040a1813d1836 0x31d466d40718772 0x1fcc0d28351073a 0x7b427f894b190e))) (q (q (w 0x15c449e83cd1bf6 0x12bc25585b71702 0x4f42418071007a 0x16ec41181430282) (w 0x16f4408413d80e2 0x1c6a038c071027a 0x24c42c2413d821a 0x50e0ed86028283)) (q (w 0x210a0d2c00f1d15 0x3a1c3d641ed9a9a 0x73c37c42c38586 0x1c45b141cf907a) (w 0x16142af81ec8613 0x2d7455343b98b02 0x1c418543c180e2 0xffe03888888617)))) (q (q (q (w 0x246222dc07113e9 0x1c446e446580e2 0x12ae0388a008943 0x22fa256c0711321) (w 0x1c422444af80e2 0x51603881448893 0x214a258c07116b9 0x1c436b450180e2)) (q (w 0x121e03884868a1b 0x2821d6c0710759 0x1c45bd40a180e2 0x15c60388c0e8abf) (w 0x29722d3c0710cb5 0x1c464945ab80e2 0x16be0388ca28b5b 0x203a2d8c07113e5))) (q (q (w 0x1c42a645c380e2 0x115603884548a9b 0x2c5a2aac0710aa9 0x1c41c545cf80e2) (w 0x174e0388d728717 0x2ee21aac07106a9 0x1c418f45db80e2 0x17760388a0c863f)) (q (w 0x1afa1dec0710779 0x1c470645e180e2 0x6b603881ac8bcf 0x38c22f5c0711cd1) (w 0x1c4721460380e2 0x18660388e4c8c23 0x100a30fc0711ba9 0x1c401d440380e2))))) (q (q (q (q (w 0x95603882548077 0x562021c0710085 0x1c4481415980e2 0xaae04982aa80e3) (w 0x1d62315c55d07b9 0x165c1a346398b66 0x1d0c0e0875b11b2 0x7c60fb81f11832)) (q (w 0x4fc14285af1475 0x1f7404d880083ef 0x18f60d28d448c77 0x95231fc5990f5d) (w 0x1faa12ac3ef0ce6 0x110c1ed46438b2e 0x160c267855d0ab6 0x24bc31486b91a0a))) (q (q (w 0x9bc21184070ce2 0x16e43e287e90fbe 0xbe417a85bb0b66 0x110e12a87dd07de) (w 0x192e38381010fbd 0x13c2221c6430885 0xe7c37446518836 0x2a0429d820f0bb6)) (q (w 0x10e427e84f70fb6 0x14e41fc89d50a96 0x32c234850d08fa 0xf2417b82f518aa) (w 0x1fac55087270c7e 0x16ec3e285b30ca2 0x1df2107c5b90fbe 0x53c3d782e105be)))) (q (q (q (w 0x13042cc85a3028e 0x1ae42c182fb05ea 0x19b44978875115e 0x1f7421184070ce2) (w 0x1fac1378597041e 0x16e43e287e90fbe 0xbe417a85bb0b66 0xc2216fc4430fc6)) (q (w 0x39c02082e18176 0x26c17c82f51b82 0x26c4008671118e 0x16643f544438e8e) (w 0x104464847d8f5e 0x22bc1c484c1028e 0xbdc17a866d120a 0x2245aa44f785f6))) (q (q (w 0x843f4445b88b6 0xbec17a89b48a73 0x18ec31e87da8a97 0x258c17b82f519da) (w 0x216c2a587e3125e 0x1f6c06683088bb7 0x1042da87df10a2 0x1a4c2ea89070396)) (q (w 0xbd40a7854b0d2a 0xb7c3f2877d05ee 0x2f1c16380f28c7f 0x18fc3f183ef019a) (w 0x1441ce89088c7f 0x2f14184818b0fb6 0x18ba329c7e505ee 0x2d0c6f0841b0bb6)))))) (q (q (q (q (q (w 0x1f7c32980cb0e4e 0xb7c3f281e70b6a 0x1f145e383ef0fd6 0x190c3be83ef0e8e) (w 0x1f140f386430c7e 0x176e16f87e50efa 0x994135819f15a1 0x175446582e705ca)) (q (w 0x1f8c2a5869510ea 0xc3b287e10bb6 0x1f943e281e7053e 0x1a52001c77d05be) (w 0xbec17a8abb1abe 0x176e13782df0fca 0x1604293859f0fd5 0x2fe43f482df0fca))) (q (q (w 0x18cc31a887f12fa 0x176c3f183ef05ce 0x79c00187e904de 0x1df416f87e50f8a) (w 0xf2455540038c86 0x165c2edc35b0b3f 0xfbc51b463f8fd6 0x22bc2a587e30ca7)) (q (w 0xbd421184070cda 0x1f7a32ac2df05f2 0x1fa432a86578b7a 0x165c31f87dd0b6e) (w 0x18fe001877d0fd6 0x314421185b70fd1 0xbe417b82f5073a 0x18fc3ed87dd0cae)))) (q (q (q (w 0x195600182df0fca 0x152c3f183ef0389 0x1f7c428865913ca 0x1fac2cb83c90b7a) (w 0x1f9417b82f50b6e 0x18fc3ed865505be 0x1d1a001c77d0006 0x18ec15d84230c96)) (q (w 0x1f7417c82f5080e 0x18fe1f7852c8a97 0xce2001c00308f9 0xa19cc2f905ea) (w 0x2574001464b83f6 0x2aec4b6854a8cab 0xbec17a80210fd2 0x195406682df0fca))) (q (q (w 0x1f74221864b0fc6 0x4143a344438c96 0x36c2325c63b0a97 0x9bc55d869510ea) (w 0x16f42da87c50fd2 0xb7c3f282fb05ea 0x36c232ac7e30006 0x1043e28dd1048a)) (q (w 0x1d1c00188c90b6e 0xbdc428865f10ea 0x51c17a82df0fca 0x279455d84c10fd2) (w 0x19543ef88510cb2 0xbec17b82f5030e 0xb7c3f287e30006 0x61e23e84430fb6))))) (q (q (q (q (w 0x1f7c1d0864b0dd1 0x241c54e88510706 0xb7c3f282f705ea 0xe0e0c384430fb6) (w 0x24a431d805d0e8d 0x232402083890cb2 0x110c3ed800305ee 0x13040a3818708fa)) (q (w 0xbd417d83830d26 0xd0423e41878fc6 0x61c321800305be 0xfbc1a084928007) (w 0xfbc21a847c830f 0x2a4a16fc0030f2e 0x15ec1c1c30b06b2 0xfbc0b381d1167e))) (q (q (w 0xb7c1ec80030f2e 0x4ce1f7813285bf 0x1e5c16f85b90b6a 0x50c5c942df8006) (w 0x16643d781970a1e 0x1fac55d869510ea 0x16e43f285b50fd2 0xf43e282fb05ea)) (q (w 0xb7c3f180030f2e 0x33b42a586e88287 0x20429587db0742 0x1a4c42d89070d4e) (w 0xbdc17a8abb09a2 0x1f140f387e305f6 0x1df40018797007a 0xbec2da87e885f7)))) (q (q (q (w 0x1f920a1c2df0286 0xbaa0a1c1430b72 0x200438387e90112 0x314449484250846) (w 0xbd4428839d0cb2 0xc3cb82f905ee 0x1e5c10a82d90fba 0xb7e0a187df0006)) (q (w 0xe7462884230a71 0xbae17c82f705ea 0xb7c17580810fb5 0x50c3ef80030f2e) (w 0x2a9216fc7e50fba 0xbdc17a84f10836 0x1f9416f81430fbe 0x11a41c9845a85d7))) (q (q (w 0x1f6c2ed82de85f3 0x9fc10742df85d6 0x12c41ff87e90e0e 0x1f1416f84f106b2) (w 0x155c0018797007a 0x16c423f80ce841f 0x27c4057854d087a 0x83c1e480030f2e)) (q (w 0x98c55087ea841f 0x32420d8ca10e4e 0x2b42a685870832 0xf43e283c9041e) (w 0x50c3ef80030f2e 0xbae06681ae841f 0x1c1c07a82970e4d 0xbac3d782c11446)))))))) (q (q (q (q (q (w 0x24bc43a86770152 0x1fa43f583390ce2 0x1f7c01e87c50b66 0x1f7400187970286) (w 0x2efa160c2df041e 0xb7a17dc339128a 0x8f43f544358b66 0xc3cb803d0f8a)) (q (w 0x8f619c82fb0846 0x13dc17dc6ff0fb5 0x8f413181590fc6 0x19dc246839305be) (w 0x1f742118339125e 0x1e5c0a187df041e 0x33b417d40038006 0x12341c980030efa))) (q (q (w 0x19b449789050cee 0xbdc17a84230672 0xb043a3820f0fba 0x1fa2001c1430fbe) (w 0x131a001c003086a 0x190c0014143997e 0x4e400c8c7a8007 0x5120acc3ef0a3a)) (q (w 0x28f43f6420f9ca2 0x10140b5423d8e12 0xb7e11587bc8583 0x97c1728a391a71) (w 0x217c131862f04b2 0x1040ed80e90592 0x1a40cb88c903a6 0x352217ac1630382)))) (q (q (q (w 0x1a0426585f3099e 0x2f846b28c57061a 0x384034816305ea 0xbde0e080810b36) (w 0xb7c17b82c10aa5 0x35d415842c18b36 0x554149894f05ef 0x6dc2cb82c10c06)) (q (w 0x5840cb81d31c6e 0x65c46481d300da 0x1b6202855302c2 0x1b603682f50aa5) (w 0x16142c1856302e9 0x12844ce85c2836f 0x1eac38c80af1942 0xb06131826f04fe))) (q (q (w 0x5425684e70995 0xbee553832b169e 0x3942f885431749 0x9d44f480bb01d2) (w 0x165c3ad8d510b1a 0xc6457543399652 0x17fc2f98649120a 0xe74218842d10fa)) (q (w 0xce44b385b51036 0x12cc416840106ba 0x1d6c20d863d0ffa 0xc2678b290b2e) (w 0x2bfc2f880ea8633 0xc2c2758d5104ea 0x2ca426780510632 0xa4c05284cb0056))))) (q (q (q (w 0x543ad87ab0112 0x284c5b08b4f07aa 0x1ff42a98aa70656 0xc662cb841b0c7a) (w 0x206c3ad8e171651 0x27a405580a508c6 0x165c1ea830b06b2 0x174c3fe840f0673)) (q (w 0x353c20d8597002e 0xc64202816b0056 0x1e0425c440f8aa6 0x144348842d8fb2) (w 0x2ac052875b1652 0x353c2cb87ab0aa6 0xc0457787fd0112 0x5ac015814f081e))) (w 0xc6441b8553080a 0x207c5970f56 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,67),(2,1787965338231652362),(3,1277980),(13,34155733468823776118898735),(14,53337301812014360908795231627752177681),(16,2039994),(17,39881505337842623694847602782835703855),(18,8892371075658583056529),(20,1753174),(21,1425454),(25,8154402232967904018479),(26,132505178472512),(27,1085470326144606353),(28,846820507706706249576388157522),(29,6752305564330484818070),(30,1581239),(33,1117019715275235442),(34,326709292092690155242562633906518168559647),(35,123707273224246),(38,1010265462141132823407404638274),(45,8855274878243026100282),(50,29319661219454987001913369),(52,127005874454574),(53,4464630027627306311705),(54,824254946794004506),(56,123709890961623),(57,86448526675474818955157523),(58,277330306792439746886575341625),(59,12215115830),(61,34155991682703462462791694),(62,2312449739784081361135499582390306),(63,1080969475833340048),(64,1695927),(65,511841506800300719987525046715560516452374),(66,13960339598),(67,16442949781),(69,9150296712868308394014),(74,12483526684),(78,826974172819597133426425659462),(80,968386083359547545),(90,29233222134314316329596799643072931737703702249482),(91,968389381022015641),(95,3166841946426044148030950735741819418986127386),(99,19949415999091713996111882),(105,460550267830307604527801688089),(106,34155733284155848149671953),(108,16711123008),(109,66528104685657),(110,118209714733110),(111,15975272216737939382303),(114,36572035410387666129330190),(120,105562713768000),(132,69823841746828046554751146),(135,7600927832817521107022),(137,557129238521819793298523873311),(141,106112603881568),(143,968389380955103382),(145,132504708554922),(149,247723820377620494),(152,1121524412870746278),(153,9150666051476381884530),(154,5030631862445970836595770831593519),(155,14905419600110310195234),(158,1013396787844857884),(160,1544801199621603384),(161,614074783593735162487037575282),(162,12081004712),(165,4169428075403597389838),(168,886453927976544622506295017512),(169,1324114369164148775),(170,1085468127255675049),(171,34155954825249060334985233),(172,74962256320742508388212850),(174,36573585072016539659739153),(175,127008761258153),(180,136355549880457),(181,131956563468463),(183,4464634536726975143992),(184,86743637538542289527496718),(185,1000369195234265582234898202696),(186,277330306866150144393750085666),(187,127006882013353),(188,127006143799441),(190,14351864159359312584731),(192,115456841883737),(193,123709487775768),(194,9150666051479267647654),(195,8855477605104222593138),(196,102816686727282),(199,1342104577746755594),(200,1085470326815842477),(205,972895727683584150),(208,294039691734152220993784279180682342031374),(210,1695895),(211,11409399883),(214,98967926169768),(215,842273745968218226),(216,842273747243212914),(217,7342448203917374709791),(219,511804786755282129721090455014657052999714),(220,8596691689091371565104),(222,15906078861),(223,7748069404107633582094),(225,3288653839),(226,1117016966831947890),(227,11142342363015744405542),(231,72540862397643173969256470),(232,127006881923186),(234,102816149790862),(241,2089303614924388980454844436455438),(245,103366643630126),(246,1117015867252506713),(247,1117024664487215279),(248,7121240445803802607646),(251,136901748514997),(253,14430101679),(254,34155733486820580630077454),(258,14430052505),(262,886437612163876186140134916160),(263,1121499123834847404),(264,100617462112370),(265,102816485367922),(266,102816619585650),(267,309521583406471141107037642808),(268,100067639189619),(269,5030631863352923613366808732680307),(272,7748326118632310038542),(273,118209782366383),(275,103367622153040725921095702),(276,931043344219167655751412547668),(277,1080966727188471920),(279,1441220604597764125),(281,765697708895248445),(282,124259243802738),(283,127004197142558),(284,7261716728910819167369514036420638),(286,86446092236734625036361754),(287,123708951093393),(288,8265105228602035347534),(296,1085494518957351078),(297,176482018385942),(298,132506655055986),(302,888878731603387024313852297264),(308,1072086299601892661338254336017),(313,7600878292668978028559),(317,9150512881256066441231),(320,132506655146159),(323,1040455771018895529),(324,4464359791307088150553),(325,74961665925842512922214550),(329,12550791319),(330,9150296712869919252510),(331,12987070844371909402653),(332,157793945133148),(333,1945599024791339022),(336,18438295717155610424459286),(337,1085495068377850032),(341,11437526309087280939033),(342,851283145722814619),(349,12618117929805699014681),(350,136904701304985),(351,1612345298024603689),(352,7932942193003267104825),(353,105565599793213),(355,15503999127),(356,2398328957551734112270),(359,2515266397298923014271456770277404),(363,4868347825001918953402195382108247),(364,102816619053134),(367,1080964527627829306),(368,13892698139),(372,4464548965583463874585),(373,842273746303762546),(374,968391028141899890),(377,100948589850123809736286222),(378,8523238035801189376026),(379,56524034390564292112203926),(380,66801084579530784232431642),(381,1085494518286573772),(382,4464503917490280275982),(383,14794739153262386675778),(386,123709487784050),(388,13892796558),(389,14228750536),(391,436896997912944662),(393,1035913683047817277),(395,465521975853646970280265039886),(396,127008022356057),(397,31133418915283601272782865),(398,326709291727396306575629199508018422865942),(399,8523368657785053610098),(402,8855256894083166822423),(406,31133418919791602167889937),(408,963881383482351731),(409,68008792679818029053501463),(410,1085491219147604110),(411,97863179329587),(412,35727282470368549516391227143072702511),(413,61146921975065661993044060364001869858),(414,1013416031244697630),(415,120959835725851),(416,1080990916712718450),(417,127008157278374),(418,12483428368),(419,869297544567799922),(420,12886073408),(421,2398346971400487780369),(422,7342159966390974627854),(425,181424519471114),(426,1013429227600077003),(433,71334961645915842145542158),(434,100949475365900790123454481),(436,34155069282441685553725471),(437,279800745929950888722046328849),(438,8597025012095827361942),(439,14027432106),(440,100953571006960863132860430),(441,309521584144363424252579815479),(442,1342132616232787978),(446,6752323580377926148246),(448,132505044361386),(449,1017930077441573038),(453,1085484072322023622),(454,886437612163849164542370693178),(455,91280983714334314741415950),(459,11437274089914821189654),(465,132502896615590),(466,129757875617906),(470,1121520016837656691),(476,931005871208527255603281461304),(477,9150422813659485626426),(478,132505379938449),(479,2398346976348290105366),(480,136903627784396),(481,16174915754),(483,4612194978515957284881),(484,14430134386),(485,13097638680886774136866),(488,9150449853955188408377),(489,1522279351851835410),(491,14429577330),(492,14295916658),(493,134155586650226),(494,134155586912370),(498,15089733922307694649371),(500,134154512908402),(501,1441220608355999797),(503,15504007282),(504,123709152518301),(505,16443416783),(506,124808731189362),(508,118211057238130),(509,68311761801783068609339406),(510,116560246309013),(511,119311441690777),(513,127008157302898),(514,15436898419),(519,72543482096569250300715097),(527,9150548930945954291766),(534,254561453517564200357791496417734564167694),(535,13577312602188029632529),(539,124259109388402),(540,1117016966630621298),(542,842273746773524594),(547,100949106403997718168330257),(548,1117019715409690738),(549,127558852591730),(550,13960339607),(551,96722773211589328304087096),(552,1117015867454570701),(553,102816283836462),(554,8523373161384681005198),(555,12618482758210296528918),(562,123709286916303),(565,118761685827698),(570,307039356319737415769300418588),(576,123709421101171),(578,1693488165703065656),(579,9150666051477522923634),(585,1017931725769457778),(586,36574175475925385258328089),(587,117269494144196338226946082),(589,118211594543287),(590,23757471843),(591,837770147146154099),(592,118211191816345),(593,1121520564580032626),(596,106691504047167206748184593),(597,123709622509772),(598,118211661627592),(599,977397681265098894),(600,136903762043084),(602,1117016964952678514),(603,2398346975798534291481),(609,1117016964818419826),(611,9150602976892477169778),(612,1117016964482875506),(621,122105197422654854925770786),(622,1585333595798102089),(623,13282160193960348811304),(624,297137347494716231541116469282),(625,7302553929377092452842147573727270),(626,15571148914),(630,1121523314097250473),(631,1117024664621465777),(632,14497276018),(633,1117020816129196200),(634,1117024664621220008),(636,36574175471427284128686105),(640,14832836817),(645,10588894999310626013198),(646,14832697501),(647,846779546565165170),(648,963870386419859479),(649,307042076661049923723839471650),(650,1771099123350428106766),(652,1098993770350174322),(653,8892375592454766067885),(654,131957301805228),(656,13557440685),(657,1017928976990388338),(658,118210050777202),(662,124258706997422),(663,11142189240628413808657),(666,846779546565189746),(670,824258247879999602),(671,931039112868091517959456620582),(678,118207835979890),(679,1017916332539568242),(680,6936818044912748806259),(681,1523827),(682,15101255794),(683,120960709116018),(684,842273747041992818),(685,127558852329586),(687,114912522731674),(690,846779546565034098),(691,842273197286178931),(693,1445703312832978970),(694,136903627317362),(695,102816619290738),(696,106114953126063),(697,136355885252788),(699,1441218405574606903),(701,109413957820530),(702,117661301424243),(707,118761685434482),(708,9150449851753615007760),(709,8375772172352155369586),(710,1117015863091757145),(711,16624574865262352122691598),(712,1441254689458290734),(713,4169256925423617753102),(714,1117015867454496920),(718,213863334035514),(719,118211393175666),(723,132505379938511),(725,121510599155912),(726,842273747646120104),(727,842274297670369447),(728,995413729243398294),(736,1751936541212688394),(737,842274297670369430),(738,14315123789751604543522),(739,2312442300355490579888528234397714),(740,1823994135250616330),(741,1842008533760098314),(742,15089887040847405711394),(743,111064097464474),(744,34156139337725794375401519),(745,113812876869786),(746,3547439),(747,4169401058206027399182),(748,842273747780182166),(749,14430101618),(750,15101305032),(751,67128042189048957772431842428108062734),(752,842273747042107549),(753,3449113),(754,3547417),(755,113812876779677),(756,3416349),(757,118211728760977),(758,1292595222442278960),(762,3514655),(763,123709354033359),(764,14499591230488700059682),(765,14647165183078376472610),(766,2398346971400487747601),(768,219910647988282),(769,72844680538322124993282214),(770,3186983),(772,34456821090472030252523530),(775,3350827),(776,842274846687944858),(778,3481903),(780,1121514518943989943),(781,123314123386405015691821122),(782,67707852753721205614714937),(783,132503232192687),(784,106115422896285),(785,2548015),(788,3547447),(789,124258907758706),(790,12483543070),(792,4612231005115496538168),(796,132501755330590),(798,127008090284239),(799,1040445325859733618),(800,14647165200672710262850),(802,14942313105852063088706),(803,15052993570294320398402),(806,3187019),(808,14429339737),(809,131956899176562),(814,127005942538399),(816,3187027),(817,1085485721589465289),(818,2908499),(825,16175087821),(826,569514684613642303519270297682),(835,122408203798455938494070850),(840,34154552728566677006180377),(848,1012731670813146649329471389730),(850,27112915043),(853,4169450606599229603919),(854,12618036865563303231567),(855,10588822942266880737311),(859,1441187618846343197),(862,1585335794821365789),(866,2454431560583041301546289728946210),(867,4169450593402942357552),(868,106394622638975222121504855),(870,13023667059206975119382),(872,7084391996402779259034),(876,11806425149669825175577),(880,3579064711051689263152),(895,1704143),(901,127008761307311),(927,15168053418),(942,1585333595798167632),(948,1734183115005848895502),(962,13577312604388730609711),(964,4464634540575601393744),(985,8265105217604838694970),(1025,12550758446),(1026,96768164479022),(1029,102815478431790),(1060,1639378441399271468),(1064,12322934001327489499206),(1066,113813011112078),(1067,2914918868503522131982),(1069,3383655),(1071,3383583),(1072,2629919),(1074,131956563747018),(1077,9150621011627119288416),(1078,2629935),(1080,55500299371676765250809424672625123375),(1082,3547457),(1084,2941215),(1085,106115422871725),(1086,1288059732078305294),(1087,3449209),(1088,11812552750),(1093,3383599),(1094,3088671),(1096,4464634536726975152184),(1097,36574175471427284195803161),(1099,12282290222),(1100,2892063),(1102,34155733468823774910734358),(1104,1896081971361808440),(1105,1589801458478759958),(1107,36573843430029008950460454),(1108,129755929600175),(1109,3209985700644520189978),(1110,4464634531777360625712),(1111,3481959),(1112,3579064711049407315990),(1113,3088695),(1114,112713499369645),(1115,14765670607),(1123,3547423),(1124,102816082608270),(1129,1441214007528063023),(1133,1585329197751664657),(1136,127558852591791),(1138,968374535870169230),(1141,118211527385238),(1142,37782510891612475928821782),(1143,1771099123350428139534),(1146,4169432579004432842769),(1147,1771099121151404851214),(1148,927827290380312637),(1149,2398346971950243561486),(1150,3514721),(1152,176478126571600),(1154,3481935),(1155,3514703),(1157,3449143),(1159,108202661326189092844003375),(1160,1585329197751697487),(1162,1040449725382910154),(1163,194068164870192),(1165,3383607),(1166,4464634531777360658488),(1167,102816284008602),(1168,2629943),(1169,2398324453952576495638),(1170,2810167),(1171,23878351220449002249248790),(1172,3449175),(1173,2810143),(1174,3247018808625449877526),(1175,3383639),(1177,7084391993653597536410),(1180,8265069173412978876431),(1183,102816082608273),(1185,9150593984536427307062),(1188,9150593972441799458873),(1190,14315123807345938333762),(1191,98967590600828),(1192,56523849616824347482513439),(1195,102815008735374),(1200,2398346971951317434382),(1201,3383631),(1202,184174707933264),(1204,2914918868504595914774),(1205,3247018808625449869326),(1207,1441214007528095791),(1208,1044962120432017583),(1209,100617327722526),(1210,85766269542459),(1211,4169432588351825379376),(1212,13208413754460270542886),(1213,2398328957551734079502),(1214,3481969),(1216,72846304000435343800713352),(1217,2914801762269296582678),(1220,1441187618644942865),(1221,1523813),(1222,10335445067),(1225,118211393175694),(1226,102816753819802),(1229,103375628089502813068115986),(1231,13872496542762679066649),(1232,1288072927291629590),(1233,2398346971951317467150),(1235,1008918480274292890),(1237,1116976274834137143),(1238,113811198918822),(1241,13872496542762075086873),(1242,13208332681418425950255),(1243,13893157006),(1245,7464496241572475404430595062095889),(1247,36574175471417387584520209),(1248,7084369466306188484638),(1249,1080987069696835665),(1250,34154552728568326877552662),(1251,2398346976349900914710),(1253,102816082632846),(1256,102816283967647),(1257,12282306713),(1258,14094557338),(1261,1080969473349263407),(1262,123708951281806),(1263,1116998272919207993),(1264,91819892490382),(1266,3449191),(1267,2398346971951317467174),(1268,15101173914),(1270,15101214925),(1271,14362239062),(1272,14430126247),(1275,936862535503962271),(1278,14094540954),(1281,118211594543254),(1282,62264992930955112015454234),(1284,1116998273120706712),(1290,1012721393541574235948121825294),(1294,8486186851289478258712),(1296,34156139337732942140547119),(1297,1441218405574606873),(1300,13960339654),(1302,123617277192009961460531234),(1304,1585320401323089945),(1305,118211594494102),(1306,36574175471427284195794969),(1307,16107978959),(1308,6899906540717217112215),(1309,1121499123901980838),(1314,2066283061724846407694),(1315,1441220604597829661),(1316,103366643826847),(1319,3579064714900986707990),(1321,7600878300365559554063),(1322,3579064711049407315982),(1323,3579064710499651502097),(1325,1040449725517127830),(1330,3579064711052628934726),(1331,1950157048700657686),(1335,3247018815222519611406),(1336,13577312604388730871887),(1338,1067458677488115868),(1339,122408351372412926619615298),(1340,1080988169074720955),(1341,136355885252797),(1342,118208171557006),(1344,102816485294234),(1345,238054669541398),(1346,235860076011608),(1347,36574175471422335386845231),(1348,13577366650333038239821),(1349,2951834876848101343246),(1351,15571149026),(1352,4169319985712931749905),(1353,124258371453102),(1354,1288077325875011598),(1355,279803768576640410460558385177),(1357,111225344855148633803726895),(1358,3514711),(1360,4612122915974116999197),(1362,4169401058206027432006),(1363,14497276114),(1364,13960339658),(1367,15906521293),(1368,1585329197751697425),(1369,12618009843415447429145),(1372,1288077325875011610),(1373,13208413754460270772294),(1374,100617193595030),(1375,7453178213453494149142),(1377,136901480038553),(1378,10604142622),(1381,14765670605),(1382,14430126223),(1383,118761685901462),(1387,2951834874649078087697),(1388,2398328957001978265617),(1390,127008023134391),(1391,34155364430346315352104985),(1394,4464580488581832212536),(1395,23878683284364725808521241),(1396,1116992773347090489),(1399,131956563632332),(1404,15532703509395867631641),(1406,120959836577951),(1407,127243907144476693860114454),(1408,13892698183),(1410,240186967199489090452912824335),(1411,12214755382),(1412,7626953570371634206016490371997718),(1415,132506319282349),(1416,118211594076303),(1417,235851754438736),(1420,931039717331005828323848421448),(1424,1044962121573015718),(1426,103375628089503363965288518),(1427,1585335794821431325),(1428,10201489432),(1429,1585329197751664719),(1432,39881383643388025501506792008601681967),(1433,36573585126071831024336951),(1434,1013428126947156118),(1438,103366643802266),(1439,127008761258150),(1441,4612122915974116933661),(1442,3579064714901121007638),(1445,10551929466763308425241),(1446,118211593429015),(1447,127008090284182),(1449,118761685852343),(1450,3579082725447916797974),(1456,127008090284215),(1461,824254950418817166),(1466,12483739702),(1468,1288059732078313497),(1471,126457394577523),(1473,103366643761311),(1475,109413152407694),(1477,3579064711052628934670),(1484,34154552733074675485499430),(1485,571996609764109550677930729494),(1493,8782530966338704686193726175043598),(1499,15168299178),(1501,11031603344631304355874),(1502,128107534688406),(1503,1585333595798208599),(1505,124258572648602),(1506,1080988167933608090),(1507,15503999119),(1508,6973639411135840378894),(1509,118210788769881),(1513,12322861933837510909966),(1516,8486511180284925698087),(1518,16107651184),(1519,13825065019),(1521,927828394320977935),(1522,12322888959833724805134),(1523,13577312602188029493265),(1524,4169401058206027431950),(1527,31133086873890275574669337),(1529,34155954726156673856249878),(1530,8486430102296889712670),(1531,1035941176475836487),(1533,15033909344),(1534,7600923328665922953231),(1535,3209985700644520189966),(1536,12322934001327489499150),(1537,927820696397815889),(1538,131956563591322),(1539,7600923336362504347663),(1545,102266662387880),(1546,102816149790893),(1547,1117015867252736089),(1552,102816753819818),(1553,101716571013289),(1554,96218878623886),(1555,842269349196808334),(1556,1080977166776803345),(1558,3579082724901046837265),(1559,96217939001497),(1560,118209245339802),(1561,1080949679992610877),(1562,1860030081779941390),(1564,118210855952538),(1566,8486321976872633163830),(1567,124258371461295),(1574,12483493912),(1581,123314123386407213708361757),(1584,255041945181199821217651351566),(1589,238046347968526),(1590,31133418919791602235465750),(1592,108202698242195238399959087),(1593,299601136580997818180438376462),(1595,1035941172315086919),(1596,12349530255),(1597,9150666051479267508390),(1598,100949475365906288218857486),(1599,1117019159747502185),(1600,1062973769357050028),(1601,827011653689239581708784320526),(1602,131956563345578),(1604,15033327712),(1606,9150512868060786516039),(1608,124806650757288),(1612,15089733908563597959195),(1613,120959836577949),(1614,56523849801464234482458638),(1615,100616455241785),(1616,13356171447),(1619,102815746203699),(1620,103366957998188231465033759),(1623,1072128615400135867292757213198),(1624,1040432681274720431),(1625,10335526995),(1626,1013396787307986972),(1627,7464540800160039567491540285898769),(1630,15503441950),(1631,8375664084311025746090),(1633,123617129618052973334986786),(1634,91280651564806763794784270),(1636,130872972157190267312922638),(1637,8782530970267750569991162705494047),(1638,8486430115490425069607),(1640,11843201539279130247199),(1641,7896044219949998620695),(1642,963870386016215063),(1643,69518842685763405895426071),(1644,9150666047630171045977),(1646,4665464298171224442130085615886358),(1647,9150620988537844391975),(1649,8855365002463449587776),(1651,100949475365900790123339790),(1652,34155733486838173420216342),(1654,12322780866295170981919),(1655,100949106358957323512569887),(1657,26296534905579585715617823),(1658,11806997156850951454767),(1659,36574175471422335386771481),(1661,819723307741077527),(1663,15168258091),(1665,127558852731046),(1666,113643491624268673533354039),(1667,13208332681419566997542),(1668,9150512907648506642489),(1670,12886425664),(1673,7600896314764337471503),(1674,13825949774),(1678,16643981371),(1679,8855473096552094556231),(1680,9150422813660022513722),(1683,16644522104),(1684,1695825),(1686,1116978477548707933),(1688,927827291655610446),(1690,1080949679992873053),(1691,963853891463290969),(1693,927843788423290895),(1694,106114751733806),(1695,34155733468823776722804767),(1696,13825368142),(1697,569510452266649154075951882262),(1699,74962256293718160435380270),(1701,1040432681274703918),(1702,1008923972597653593),(1703,16107069552),(1704,16643981427),(1705,123708011151376),(1709,9150593984536695742522),(1713,945838393240854617),(1716,86321394581528),(1717,8486466157489234174016),(1718,864776896872423488),(1719,13556752467),(1720,7489733916781627785230),(1724,571996609764109550677863374870),(1726,14497276047),(1727,711647914283884559),(1729,1932106369059225679),(1730,279803768724178321057532600345),(1731,111225640025575109828288529),(1733,1085463728604979342),(1734,2066283055127776673814),(1735,8855364983771751915550),(1737,11807033199947460124720),(1738,8855256894083166642233),(1739,8486322008206566809616),(1741,10551893424772149927961),(1743,11745443889),(1745,14832820437),(1746,8855473083357954695207),(1747,1364652816010543183),(1748,2398324453952576544793),(1749,34155069282441684479819793),(1750,594269252609454745176567570470),(1751,23878351220449002249248793),(1752,1441254696840339512),(1753,31132754692872166214721561),(1754,36572920876629999223037977),(1755,56523849616816649693028366),(1756,2398288421856552861713),(1757,96768432914478),(1758,2914878330060702867487),(1759,569520125813091461547399176239),(1761,31132754688364718296653846),(1763,1508749307958968337),(1764,123314123386405014953541657),(1765,1855545175393804336),(1767,100952906554882888905129998),(1768,34155733428288628411514894),(1769,1771099123350428106769),(1771,11806997176648268120112),(1772,102815679758382),(1776,11806479219254303776797),(1777,106394622720041111435591705),(1779,101167352111254),(1782,1117016410699268112),(1783,1288125156241432598),(1784,7674741847755775393932),(1788,7084369463005371957271),(1790,66494720499940390758244366),(1799,1585320400987488281),(1801,29319845718421471781707802),(1802,4169319980767008645151),(1806,93469629595694),(1807,13893181582),(1809,18777373921610477701906416211834716191),(1810,2398324453952106733582),(1813,113810125045910),(1814,2398324455051618361358),(1817,1080969472007086127),(1818,12885844032),(1819,129757540212911),(1820,34155954870290006558760974),(1821,15435874363),(1822,15436562534),(1823,97318390079534),(1827,12618009843414642122777),(1828,100617260703897),(1829,15436873824),(1833,7484456755634043662858538623189023),(1835,2914797255920890142742),(1839,2271889873847502041422045460684834),(1840,20106845326120700079711506580979965986),(1841,31133049957884130555584526),(1842,71946777681974904421364665488796540957),(1845,36574286124867380446683161),(1846,869262903105413135),(1847,31133049944370582357532694),(1850,113648177637742084650664052),(1851,9150422813657874776121),(1853,11812593837),(1854,510089328794350763810918760496),(1856,9150449851754554531870),(1857,9150666030035837517881),(1858,8855364983772758269967),(1859,102265050898493),(1864,8486322015906839584791),(1865,11342766126),(1867,846820506821127387566534443087)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574520 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x66a218c41b0825 0x369c0e6419b8836 0x118c0c5881b08d2 0xc2c1ac8bc313d2) (w 0x1d6c02884170642 0xf546a7841b0336 0x5ac015814f0862 0xc6441b8553080a)) (q (w 0x1ff20cdc5970f56 0x106c207819b159e 0x35f46f8419b8b2e 0xdbc37c837b082e) (w 0x62c0ed81e90a0a 0x17cc30a81cd0396 0x53c202841b01d2 0xdee2cb8319106e))) (q (q (w 0x105c1ea83210615 0x353c20d837b0826 0x165c51b87fd00a2 0xc64202816b0056) (w 0xd34208437b8aa6 0xdec1a6c35108ba 0x1ff402880bb0836 0x10140b5802b146e)) (q (w 0x154c066875b0632 0x16dc63f437b8b2e 0x1a444f284bd0fb2 0x163c59485f10a8e) (w 0xdec04480a501da 0x1d6c51b87fd00a2 0x53c0cd80bb019a 0x154c6a7816b0056)))) (q (q (q (w 0x1eac18c8837080a 0x16cc6a840ed8b2e 0x2ca40a787fd1b6a 0x3c052802b136e) (w 0xc6441b8293002e 0x165c2a980cd0eb6 0x62c1a685068337 0x3a42f98615039a)) (q (w 0xd3605d814f00a2 0xdee61f845d0825 0xd6c20a83d50715 0xac1a687fd064e) (w 0x3343ad819b06f6 0x1eac41b841b0aa6 0x66e18c84050b2e 0x104a1a6c3950915))) (q (q (w 0x2f2c190830b07aa 0x106c18c84050ce6 0x103e0cb856686f7 0x144216826d124d) (w 0xc24594875b0ffa 0x22400780a50156 0x103c015814f06f6 0x1eac41b85530336)) (q (w 0x3b618c80ed0b2e 0x514107828d0b19 0x26541ac89e9116a 0x105c1ea8ca10616) (w 0x165c0578b53154e 0x66e20d80ed0aa6 0x98c3398e330591 0xac650830b00a2))))) (q (q (q (q (w 0x2a9c036841707aa 0x3343ad80af16a6 0x1f643fe819b0176 0x1014076803d0102) (w 0x165c2a9841b0632 0x38cc6628cf481db 0x17320cdc03d0fb2 0x158c0ee831983c2)) (q (w 0x17c443f85830592 0x122462d82c101d2 0x16cc40d8d5109ba 0x18bc33b819b0b72) (w 0x3a42f9885f0c2a 0x2bc036802b00a2 0x32c066873b0eb6 0x3b441687750176))) (q (q (w 0x1ff401e87d90aa6 0x1b600185970102 0x35420cdc1950b5d 0x258471985b30582) (w 0x51c01e87d90466 0x98c057825f0336 0xb062a9806d0b2e 0xb040adc15b0bc1)) (q (w 0x98c057825f0336 0xd6418542c18aa6 0x59c1a183d50b9e 0xe121a1cb6115ba) (w 0x15844b18475072a 0xb8c48e82e90c5e 0x14ec27d82b50572 0xa746a7881b157a)))) (q (q (q (w 0x2ef4543843b1652 0xcbc5a9820511d6 0xd6430c830b1aa2 0xf43ec882d06a2) (w 0x20dc05780d10ffa 0x3b416080810686 0x1b42a989950b2e 0x8b444843438006)) (q (w 0xb8c0f082cf1aa2 0x21d466481dd0c32 0x11ec40d84890d06 0x1dd42cd846908fe) (w 0x34401e87d9105a 0x165c07682c1015e 0x66c0ad40d187aa 0x368c230415b84be))) (q (q (w 0x344231437b87aa 0x56c1bd834308ce 0x3460368553015e 0x154c15a8a750a05) (w 0xa8c2dc89a682b7 0xda41b68abd1a9e 0x56c0c58195028a 0x154c4ca86d1049e)) (q (w 0x2043fe803d0fb2 0x56a127c4630b2e 0x93c12d825f0336 0xf120adc553007a) (w 0x14ec1bd83bd11d6 0x18440a2836d157a 0x353c2e185b9132a 0x62c0ca84fb06d2)))))) (q (q (q (q (q (w 0xd6401e87d90aa6 0xb0406880af02b6 0x165c04087fd00a2 0x12ac090419b80da) (w 0x33b418684170942 0x8cc171862f12c6 0x56c1a883590336 0x1b401e87d9015e)) (q (w 0x14406882c101c2 0x4862cb80810ffa 0x12ac37c83a10341 0x27a40828d4f1c66) (w 0x1ff401e87d90b72 0x1d6c47280410102 0x56e03685970242 0x7944c480b10039))) (q (q (w 0x1f6441686f9024a 0x1cec04087fd007a 0x56c02980031036 0x239402082c101a2) (w 0x1b42cb81210eb6 0x308c0da8206803b 0x24fc6f3860303a6 0x247c59e80af02c2)) (q (w 0x1b400e802b032e 0x154a00ec553007a 0x34600e806d8ace 0x12dc6a785bb0fb1) (w 0x206c594805117d2 0x232425583ff0056 0x154c4f88acd154e 0xd4400e87ab01da)))) (q (q (q (w 0x1d6c1ad87fd06b2 0x2ec066845d0b2e 0x3462a982b901a2 0x17c42a1887f1365) (w 0x1446cd80e50243 0x12c40158b291aa2 0x2b3455388c907fe 0x3b405d845d13e2)) (q (w 0x1ff41ac801d0f56 0x3445c1875b06b6 0x34415a85970aa6 0x329c71640d18aa6) (w 0x1542072c05115ce 0x16ec28e813f05a6 0xac3ad80e50fb2 0x2ca43fe82930156))) (q (q (w 0xc841028e1f082e 0x2a9c6be83d50616 0x140c2cb801d0f56 0xa22072c55301a2) (w 0x3343ad8b790242 0x56e2a985970176 0x12c45948d510ace 0x1eac07680e507fe)) (q (w 0x3962a98597003a 0x1442948d9f0055 0xe7433e8a5512fa 0x1d6c05d881b1656) (w 0x2945a78b7e8337 0x35440ad8719087e 0x1bfc3fe819b0b6a 0xde46a7846315fa))))) (q (q (q (q (w 0x1eac07683c306de 0x140c2848597003a 0x346072855301a2 0x300c07c815d0fb1) (w 0x206c4d38d510df2 0x123c59484b100a6 0x28420b80f31c56 0x33457e8c390156)) (q (w 0x154c2cb81970056 0x150c45140a181a2 0x9d404788910912 0x366c0908a4481cb) (w 0x35f41c887fd00a2 0x9d4072881b0956 0x11a40cb802b01da 0x2ca4047832108c6))) (q (q (w 0x119c1ea830b040a 0x743d580d10aa6 0x3962cb80a10eb6 0x2cc46a78e231035) (w 0x16cc42a85b50fb2 0x354422085b71afa 0x11a4185820501ca 0x1dd4233846307aa)) (q (w 0xac00e80ed105a 0x1d6c0688553032e 0x39600185970142 0x2544202863d0ff9) (w 0x16cc3ec8d4f14f2 0x65c01584b10b6e 0xabc2cb80a10eb6 0x286068855301ca)))) (q (q (q (w 0xffc10284ad154d 0x2846a8815b0e32 0x743d580ed01ca 0x46c3ec40a18b2e) (w 0x2240e78951113a 0x65c015818b01da 0x165c3ad80d10aa6 0x142c41b40e59a9e)) (q (w 0x1440728b4f01d2 0xac0c5801d0f56 0x1d6c0688553032e 0x2ec15785b30b2e) (w 0x154c6be89930ffa 0x118c57e859701a2 0x101427f40e58aa6 0x1eac6a78339169e))) (q (q (w 0xc040cb802b003a 0x11646be89930ffa 0x3442a98597154e 0x16cc05080e506f2) (w 0x10425787fc81cb 0x222c47e81c91656 0x38cc36c862f0c6e 0x101419585b70fb2)) (q (w 0x62c00e87ab01da 0xc1c2a981970056 0x2ca42cb83ad1036 0x16cc6a780e5088a) (w 0x1d6a08dc0d10142 0x1f647198a9b1ca6 0x21942db850915fa 0xc416877509fe))))))) (q (q (q (q (q (q (w 0x353c08d8a370ffa 0x3941d6881b0b66 0x154c2cb81970056 0x14fc6a740e581a2) (w 0x21fc25984050ce6 0x330c351411b93ca 0x29c429581a91092 0x3a43ad4121873a)) (q (w 0x174c020805f0176 0x105c09087fd095e 0x91c12685790112 0x1eac41687750a86) (w 0xd741838301003a 0x1a9c30b85f51216 0x46c41b832b1116 0x2840728d510c26))) (q (q (w 0x56e2cb881b01da 0x442578b2b0ff9 0x133c05284cb082e 0x206c0ad857f1cea) (w 0xcac2dd85bd1a9e 0x74076811b106e 0x354405083070b2e 0x23f4309887f01ca)) (q (w 0x3ac3ad411b8c2e 0x18f4257804100be 0x161409082450ffa 0x16f42678d4f1036) (w 0x20dc19584cb0b76 0x1a9c08d8147029e 0x185c445887f0bea 0x3b441687750c26)))) (q (q (q (w 0x65c015801d0f56 0xd7418380d10b2e 0x154c0728d510142 0x35606a875a8237) (w 0x12bc2f5805f0df2 0x1cec40d832b0c7a 0x158c0d485128243 0x165c3c486ab12ee)) (q (w 0x188409087fd073a 0x353c40d813b0432 0x16ec2de84cf09ea 0x53c41b832b0996) (w 0x20b43ba81470292 0x62c00e87ab01da 0x3442cb81970056 0x2841ae83070602))) (q (q (w 0x4862a980e51aa2 0x1044c98e6d0ff9 0x62c08d8121039a 0x154c2cb81970056) (w 0x150c639411b81a2 0x11a440d80411122 0x2bf405589e901e6 0xac0c580ed019a)) (q (w 0x2840688553032e 0x1eac08d87d904de 0x3946a88597003a 0x184c2a188a08243) (w 0x56e13781cd18e6 0x56c02881210eb5 0x62c00e87ab01da 0x154c06881970056))))) (q (q (q (q (w 0x46c3ec80e51aa2 0x33453e41218b2e 0x104028875b02b7 0x66e02980f282bb) (w 0x316c16741a18156 0x206c24484dd0aee 0x324410e85cd0b72 0x72471981dd09d2)) (q (w 0x21d42ea88fd02ba 0x133c2c286c30d82 0x20dc19584cb099a 0x4840a38149029e) (w 0x3b441687750b36 0x65c01581950316 0x1f6413780d10aa6 0x165c00e87ab0236))) (q (q (w 0x39600180e51aa2 0x1cec6a780d51035 0xe2c1d4805f0df2 0x1bfc1c885eb0bce) (w 0xc1c07287fd064e 0x62c2cb80a10602 0x154c06881970056 0x206c1868b3480bf)) (q (w 0x197c38c8c030712 0x9a4044808f06c6 0x1dd43ec8db903ca 0x62c00e87ab105a) (w 0x14427d84fd06a2 0x154c06881970056 0x1be402f835b0ffa 0x2862de80030b2e)))) (q (q (q (w 0x206c5e98c0312c9 0xd4407686f90142 0x3440cb802b00a2 0x17c1ad87fd0aa6) (w 0xffc17d40a18b2e 0x366c0a78719106e 0x1442ea88c7039a 0x133441b40d58ffa)) (q (w 0x1c62072c147029e 0x3943b4808f0942 0x35432f8389061a 0x1eac0768d3f1a9e) (w 0xd641a8818b003a 0x65c015805109fa 0xd6c3fe855301a2 0x39206ac59700be))) (q (q (w 0xccc3b48969061a 0x28406a881b022e 0xd440c5801d0f56 0xac02880e109fa) (w 0x1ff42a980d1032e 0x762cb805f06b6 0x3b45c580531805 0x17c1ad87fd06a2)) (q (w 0x1d6c2a980cd01e6 0x35f2029c597003a 0x3cc029881b0956 0x743ad80cd06b2) (w 0x1042cb855300be 0x334055805381e6 0x165c2a9801d0eb6 0x17e0678462803b)))))) (q (q (q (q (q (w 0x272c6138a810289 0xd6c1fc40a1832e 0x104c1fb828a81a3 0x39625685b081ab) (w 0xfbc2ad848507b5 0x9241258209028e 0x1062076c90b10fe 0x1bca08dc32b0792)) (q (w 0xd445c541218222 0x5760fb820e8293 0x49c0968d070ed9 0x10405d80a0825b) (w 0x2c820d4ca951572 0xcac0e841cf977a 0x5d20fbc11b002a 0x83e0ee8175845a))) (q (q (w 0x1c441d8e6b1029 0x876234841b0882 0x28a2116c8b30b05 0x1bca0d9c3090366) (w 0x9b44c44233822a 0x93e0a782aa848b 0xa262bb88611529 0x12145c0030d0d)) (q (w 0xc2e440058006 0xb0600185ca8547 0xbfa167c0030c81 0xc32242d38006) (w 0xbfe001894c85f7 0x1702183c0030c8d 0xc1f243218006 0xcae00186c4864f)))) (q (q (q (w 0x29da19cc0031931 0xc0be43438006 0xd760018c5a82fb 0x1822063c003018d) (w 0xc50a43638006 0xdbe0018baa86db 0x2d21bcc0031b91 0xc30d40b58006)) (q (w 0x1f6001807c86f7 0x332a1c5c0031cc9 0xc05f43a98006 0x136001804c817f) (w 0x9a203ac00300e9 0x295c11940038006 0x13c420d8305102a 0x8ce1e48a030fee))) (q (q (w 0x106c134cb271079 0x155440a430589e2 0x2de442f8677060a 0xf43d282330e26) (w 0x155413488148467 0x224073885f0cee 0x1cd4278841b0466 0x1d52119c0cb0176)) (q (w 0xfa2119c233019a 0x12242ae868314ce 0x205441d8275043a 0x16ac03883c10e26) (w 0x106c04480a508d2 0x119c2a6846113fa 0x1e9411983c909e2 0x9c073421d807a))))) (q (q (q (q (w 0x231c2f280b510fa 0x12244d5868310ea 0x11a41e087a50e26 0x27f404480af014a) (w 0x1dbc410854d08c2 0x8ce278841b0792 0x19dc05980d70911 0x2de42f8885f0bc6)) (q (w 0x2ce136808f096e 0x35e10a80af04c1 0x15b47418aa11079 0x32c39a80b30e26) (w 0x8743e982330176 0x1e94278841b102a 0x2ce1e489f101ae 0xf5c059815b0ea9))) (q (q (w 0x16ec01a40b38aaa 0x1d62528074806b 0x320a06bc0e10665 0x10945f7415b86fe) (w 0x8ce279851a843b 0x1e943ce8ab10dc5 0xac022874c84d3 0x1b7c65b8752808b)) (q (w 0xa6454a43058eaa 0x22407541b38366 0xcce1e484608533 0x8ca1d6c0491715) (w 0x6642d981390a42 0xc041d58381122a 0x2ec164419986ae 0x167424b4233993a)))) (q (q (q (w 0x18bc39d82e3058a 0x2ec074885f0196 0x1f643e18775105a 0x36fa180c051007a) (w 0xc040d780af0146 0x1f0c16c80e10966 0xfbc41b43018906 0x98c2a782330602)) (q (w 0x14401e87d9042a 0x1f0c0c487c305b2 0x16e46db883c8467 0x1f6410a82331036) (w 0x1f0c16c8051007a 0x30840cb802b0467 0x14416c43018f86 0x3a402081d50056))) (q (q (w 0xb8c317885f03ab 0x253c29a82b9036a 0x98c01e87d90602 0x6bc05d843d02f6) (w 0xbac3ad417b8f86 0xab20bdc7c302f6 0xac448f8143036a 0x854119802b032e)) (q (w 0x2a40bd41438f86 0x27420a1c1430eb6 0x7543ad417b842a 0xb8c317885f02f6) (w 0x156415c81b50176 0xf43ec81950a6a 0x50c142828f129e 0x50e14f818904c6)))))))) (q (q (q (q (q (q (q (w 0x5ee4068d370659 0x75640687190126 0x7b20f1c04903c5 0x19dc24682338042) (w 0x30ba147c48312c6 0x120c11942eb819a 0xbac3e1859b00fa 0x1f640f1802b0eea)) (q (w 0x20341cf81d501fe 0x1d6c04d831a83ab 0x7b20eac80d03aa 0xac246816b0b66) (w 0x6bc0018677080a 0x2ec32f8963051e 0xc6c56b8be50112 0x1dd4416875b1afe))) (q (q (w 0x12cc1cf80670906 0xf43ec880d062a 0x31e20f1c1d50f56 0x1c640f689570522) (w 0x258c33b8e0f091a 0x255a119c483101a 0xe7c1198be50082 0x78c0ea87ab101a)) (q (w 0x76401d81d68467 0x2f94015804102c2 0x224119828f088e 0x7543d5880d073e) (w 0x8cc010403b83c6 0x5ec196809f03da 0x7543d581e30076 0x2c2201dc483101a)))) (q (q (q (w 0x300c370417b84de 0x79c1d4406780ce 0x78e02a8d8a83ab 0x1b9416f8cd31b55) (w 0xdac38c42338f62 0x16643fe86f9107a 0x8ce13180290466 0x2fdc68a8c350c5d)) (q (w 0x76c29082e706a2 0x25ca0c9c19303a6 0x64c0a289d30466 0x844131802902c2) (w 0x7442dc8c7904c2 0x58401e83d701e2 0x15400780130082 0x58424f806100ba))) (q (q (w 0xbdc0a24193801e 0x5840c881550c06 0x2ec17a89728323 0x5ac13082b5080a) (w 0x1746118145036a 0x3c0c8807f0ade 0x65c0e98055007a 0x3e63c81610326)) (q (w 0x75c12f817f0289 0x64411882608323 0x3c12f8161184a 0x23242a9419182c2) (w 0xd920c9c161001e 0x25cc71e83451b8e 0x13245b58d1517ba 0xa40b08c25028a))))) (q (q (q (q (w 0x9620cbc5b90b6a 0x5840cb82110986 0x44403f41978b6a 0x11ec22f4233807a) (w 0x75c0bf825907ea 0x8cc0a2425982c2 0x27740cb84fd04b2 0x22461281d703b2)) (q (w 0x16e400788c90152 0x58400b819303a2 0x1772119c191015e 0x17c248848f069e) (w 0x764464819709fa 0x13bc05780090112 0x16d400781d70b72 0x8cc0b0801703a2))) (q (q (w 0x2040c981910152 0x102465984888013 0x18bc31b892f11fa 0x5e1f78522801f) (w 0x25aa02fc39d037d 0x1c0a0c8c315084a 0x64e3e08d211cd6 0x65e0ed84db1a95)) (q (w 0xfa2119c9710055 0x1c32118c23b0462 0x188c12541838306 0x96600e85548477) (w 0xffa147c3ff0b0d 0xa462c383c9155e 0x75c0ec817f0359 0x6b6100802a82ff)))) (q (q (q (w 0x16002864f06a5 0xaa0ebc1030db5 0x21ec01541d983ea 0xb7e276802a8403) (w 0x243c1268209066d 0x7bc01542eb829e 0xba42d1816e85eb 0x19ea0b7c27f0c62)) (q (w 0x28401542f781da 0xc060d48dee8143 0x242c494817b0811 0xd04015417b90fe) (w 0x2c9433082fe865b 0xd064308db0866f 0xcfe458833f1689 0x30520d4c3410351))) (q (q (w 0x49c0e641f583ea 0x19ec5df43418252 0x7ce0f98e7a869f 0xe21abc09b16e9) (w 0x1abc54a4365925e 0xa061f7828086d7 0x22404d811b0051 0xeae08683ba8703)) (q (w 0x149a1ddc4e70895 0x1c121dec4a5094e 0x11bc24543c18576 0xde402643c5872a) (w 0xf1413b85cd07ab 0x16841a1817284ef 0x1a0c36184dd177e 0x54c01681cc82e7)))))) (q (q (q (q (q (w 0x25c302832107af 0x268407481e1092e 0x175446383a907d6 0xac689817310ea) (w 0x12cc07082430502 0x147c3e087610f6e 0x3b41a741738f86 0x1e4c1e883570c62)) (q (w 0xa46ad87c302e6 0x1ed43e0855304aa 0xd4432f8c0082e7 0x344c0f383fb06de) (w 0xe743b087b701c2 0xe0417b875c8643 0x61c3c983d10052 0xe74190802b0266))) (q (q (w 0x1f043da81730f7a 0x2efa0b9c55307de 0x19dc17d8b1907da 0x217c1cc839510fe) (w 0x5f40748a550be2 0x65c24b85f90d32 0x144259826304f2 0x61e0ee81e10846)) (q (w 0xcbc43f84df0451 0x171418586330ad2 0xb8c48e86970d66 0x2ec152817d086e) (w 0x16643ba83ef0966 0x16140ba82e282fb 0xe6443f862f0b06 0x3a452a85f110be)))) (q (q (q (w 0x7840ee818702fa 0x262c2cc8dbd0eea 0xa0401580510846 0x147c0b984b31a3a) (w 0x95401483ef0ce6 0xa9455c41758aa6 0x3b431985f10aee 0x34745ba817d84de)) (q (w 0x954014817506ae 0x2f720bac1730aa6 0x154c099802b1c2a 0x2caa0c3c17502e6) (w 0x2dd45ee826f0d9a 0xa41ab8d1d0846 0xfbc0ba81870926 0x5ce5fd81730aa6))) (q (q (w 0x34520bac2810055 0x26c0bd417382e6 0xfbc385852c82f7 0x5ce68681730aa6) (w 0x44c16141878b72 0x56409c8c808227 0xd640b381d118f6 0x4ce09983ef1526)) (q (w 0x5a0acc553030e 0x3b4319401787b2 0x44c0cbc577030f 0x1f043de879307a2) (w 0x9bc0cb41138f62 0x65e68e82c316ea 0x34740cb817d008d 0xa41ab85b90226))))) (q (q (q (q (w 0x154c0ac83ef0926 0x154c243411382e6 0x1bfc1d78329076a 0x44e68681730226) (w 0x1ed20acc3231301 0x29c20b9c7c1177e 0x1320bec4a5094e 0xf1426e83070856)) (q (w 0x65e2a68028809b 0x8a609381c70edd 0x2ec45883930899 0x956044863d0836) (w 0x11dc23c8071063d 0xa041aa85568503 0xd741a642818c7a 0xb1409b85cd05f6))) (q (q (w 0xb1601d86f8826f 0x108c1ce8b050bad 0xc86057854c863f 0xc8e23482e91ad1) (w 0x24144578cef02a1 0x1ab433a866d09b2 0x118423183cd06a2 0x1a2c303849d0646)) (q (w 0xc9c1518bf7068a 0xc8406d80290076 0xa9406180c50176 0x1cec3ba88370486) (w 0x3060408d150182 0x304061c5b91035 0x242df40c19086 0x3454062ce150056)))) (q (q (q (w 0x44c04080c1107a 0x65a060c7c30aa6 0x9bc4e380890136 0xa94060884316ea) (w 0x154c05d87c30552 0x97c108817e8183 0x54605781610446 0x65e6f3816102fd)) (q (w 0x5840cb821104c1 0x84615083be832f 0x155a111c3c90935 0x1064286830d1ae2) (w 0xc8405780cf1466 0x3454067c3c901c2 0x35bc35642618102 0x30c150c0db177e))) (q (q (w 0xa418a885706a2 0x217c494867704c2 0x345441b80e90be2 0x5846c540c38102) (w 0x1046bf8d3b0056 0x20468a80e10186 0x30c062883c8187 0x2043e188431a2a)) (q (w 0x30e06085530226 0x1d72062c6511655 0x21d435b42619a52 0x11fc24480950d06) (w 0x206c1ac855708d2 0x161c20d843f07fe 0x26c04780290e32 0x1eac13782110112))))))) (q (q (q (q (q (q (w 0x30406187c31086 0x15401540c18aa6 0x344c0a8802a80ab 0x65a061c0410446) (w 0x33bc1c4802b0082 0x2afc3368351120a 0xe8c6094151844e 0x28c0b0853d13a6)) (q (w 0xe241a882a082c3 0x217c49489050cee 0xb92108c5f10be6 0x13742d4834309b6) (w 0x18bc33b83eb02e6 0x2fec3e087610f6e 0xe244c686ac82e7 0xac0b98963125e))) (q (q (w 0x28c0a880e302c2 0xc7c0b787bd189a 0x1eec3e08bfb1ab6 0xc840148bf70f62) (w 0x1a920a8c0810176 0x102c1c68a890516 0x17cc49489e512fa 0x1eec26887b70be2)) (q (w 0xd44494845682c3 0xac4d08e6f0be2 0x2fdc3d887bb0012 0x20405d83210052) (w 0xd7c017800482e7 0xd12002cbe50712 0x1432f8003022e 0x38c66980090056)))) (q (q (q (w 0x2fdc0a8817300f2 0x38405d83210052 0x1ec43dd87610f6e 0x30c067402f8102) (w 0xbc04087b101c2 0x30e08985530182 0xaa067c21101d1 0x10469d80e3832e)) (q (w 0x356c4968089019e 0x1eec3e080e117f6 0x2040148bf70f62 0xd4c000899a819f) (w 0xd7c17f864d0cc2 0x17c4494885717ca 0x54607385f3120a 0x39c2dc816117b9))) (q (q (w 0x5860408bf70f62 0x45c161834b0dc9 0x334c004802b021a 0x30c01480cf02c2) (w 0x30408987c1005e 0x3042cc80e10aa6 0x64c2d182e8805f 0x1f043da80a5189a)) (q (w 0xe32061c4690f26 0xc34317885b0b72 0x1c4161846b0aee 0xccc24c80c308f6) (w 0x30408984930a9a 0xbc3c987c10aa6 0xdcc44840718176 0x1ed46ad80c38c62))))) (q (q (q (q (w 0x3132067c0290f82 0x11841e680d3021a 0xce433340d388f6 0x19c41848bf71336) (w 0xa2405e838b0082 0x33c06982c30e46 0x2ec03880290136 0x1f043b085530182)) (q (w 0xbc1e887930226 0x21fc328858280e3 0x39c1df85f10b46 0x1c41e887c10182) (w 0x1c8a05ec02f0aa6 0xd64550855708fe 0x106c21f83ff0f6a 0x22404785870e06))) (q (q (w 0x1e4c0608553017a 0x20a05ec02f07a2 0x53443f89290756 0x36342f882c30596) (w 0x26c55c88ab077e 0x1c405e8029019e 0x1f043dd879307a2 0x1664089802f0182)) (q (w 0x2ec55f402f8182 0xbc686407181ce 0x16e02d87b0805f 0x193c1c38311059d) (w 0x37442f98353120a 0x8401740bd81d6 0x33e0b38d028183 0x34e01e83ef0925)))) (q (q (q (w 0x7ba0a6c5530701 0x9320b0c5bb07de 0xe0a0b9c1cd054e 0x5c0b98147167e) (w 0x5ce015803d07de 0xa43ae85bb00b5 0x5cc3e087b501a6 0x217c48586150cee)) (q (w 0x268402885f10be6 0x154c2de81610056 0x2dd40108d15029a 0x226403840d3807a) (w 0x154c31f80d2829b 0x34c2a9816081a7 0x1a0c0208c6a81a7 0x11a41fb848908aa))) (q (q (w 0x18f420d82550666 0x5861e48a5b0112 0x532069c02101a5 0x5361ad82610846) (w 0x29142f8854515f1 0x9d404d8a9514de 0x64e228840282e7 0x5320cbcb870721)) (q (w 0x29462641cd8136 0x38f45ee8d2709f2 0x34c068854d0ffa 0x2a943fe41ef8042) (w 0x2afc0a6835118ee 0xa401081ed1a4e 0x26c41e80bb01a6 0x166c05d81ef0052)))))) (q (q (q (q (q (w 0x34c72541ef8b32 0x8440f78b748423 0x2a1434941ef807a 0xc341ff84bb1596) (w 0x161c20c8d63189a 0x349c1e48089011e 0xbe445b42118042 0x3141868d151452)) (q (w 0x217c4f286771576 0x349c10880e70be2 0x126471e8bdd18fe 0x34c01e84930792) (w 0x53468a42238042 0x8471e8d27044e 0x17c449480d30052 0x88c014809b1572))) (q (q (w 0x7bc5ba80d31c96 0x7be01e859b0b32 0x6ce1e684690365 0xd8a0f7c5bb03dd) (w 0x53c126824b043e 0x12641084027804e 0x26c01485530926 0x1e4c06987bb0423)) (q (w 0x87e0f787b5007a 0x87c0a681fb0051 0x7bc01087c10f6a 0xf4108879283f7) (w 0x1eec3de84d10f6a 0x7bc01087c101a6 0x12f40e1852a8423 0x126402f885b12fa)))) (q (q (q (w 0x124c1e486770cfa 0x1ec43da803d018a 0x34c3dd84d103f6 0x70e0f780210f82) (w 0x70c0148d5b18d9 0x1ec402d82110aa6 0x1ef426887b503f6 0x843e080d30f76)) (q (w 0x101429641c383de 0x344541869483f7 0x53424c8029097a 0x9c07540d18a5a) (w 0x39e463862901ce 0x1f043da81fb01a1 0x1eec015814f0042 0xd8401880bc81a3))) (q (q (w 0x22743b48dd107ce 0x1ec402d8d1319d2 0x1edc070821101a2 0x1f043de84d10f6a) (w 0x70c015814f0042 0x7bc3dd803d0f26 0xa3a02dc5bb01a6 0x16f402d40bd8786)) (q (w 0x34602b830880b7 0x244418a817d0139 0x276210841d073a 0x34e3388629049d) (w 0x38612789250575 0x13fc577837713ed 0xaa0bec35b0a5a 0x53c0e541c393ee))))) (q (q (q (q (w 0x1b74399804903d2 0x17320f7c7290e6a 0x16c31641fb84ce 0x349c51a8c4c8423) (w 0xe9c1a2421f9c7a 0x3fc0818bdd043e 0x24c17b421f8422 0x9d46148029091a)) (q (w 0xd140be84930866 0x3fc0818d27189a 0xf410f823707de 0x2fec010805b0aa6) (w 0x3a5c384417d8b76 0x41c108421f9566 0x184015421182fa 0x5960b2802a80c3))) (q (q (w 0xaa111c8e10055 0x74c015405d80ba 0x7fe0ff802a83a7 0xaa0b1c1630055) (w 0x18c015405980b2 0x7e60fc802a80c7 0x2a4a12ac8a90055 0x15c4015428b8382)) (q (w 0xa86292802a851f 0xaa152ccbf0055 0x24fc015423f847e 0x5560aa802a854f) (w 0xaa115c22b0055 0x28e401542a99c6e 0xab6156802a859f 0xaa17bccb10055)))) (q (q (q (w 0x26b401542f98c06 0xc4630f802a85ff 0xaa18fcd8b0055 0x24cc015416b82d6) (w 0xa4e149802a8643 0xaa191cc310055 0x70416b417982f2 0x426084802a85af)) (q (w 0xaa193c1c1071d 0x7c401541f583ea 0x6660e0819883e3 0xaa022c1c10089) (w 0x78c015417f82fe 0x26004802a8383 0xaa0d4c1a90055 0x7cc0154197832e))) (q (q (w 0x5f401e8b748057 0x5f4108833c82fb 0x98202dc03d00b6 0xbc316417d91fa) (w 0x16c686402f80b6 0x7ce02d85be83c7 0x1cec35b817d0c6d 0x324184417d84de)) (q (w 0x3dc161421180c6 0x18dc06d8b12865f 0x70c74383930aee 0x30a06dc35b0422) (w 0x176c0e1c0290f66 0x8462a9826f0f86 0x66433180e50aad 0xd12072c35b0156))))))))) (q (q (q (q (q (q (q (q (w 0x1a0c06888751312 0xa40be82610192 0x36c108859901ca 0x9bc0f9802f0aa6) (w 0x2a8404a40d183c6 0xc8c07780c91ac6 0x36e3e185530792 0x26d2072c26f0385)) (q (w 0x246c42d824b169a 0xb2c18c40ef829e 0x15dc17383eb009a 0x36c077862f0cee) (w 0x39424983c90932 0xbc12187610f86 0x262c2a981e304de 0x36e71e80d11a2a))) (q (q (w 0x7040ed80670689 0x358c5888019100a 0x154c05583c90832 0x3dc0de853a81cb) (w 0x2c453806f099e 0x6b402c831f028e 0x31dc03e83450726 0x39401481ed0076)) (q (w 0x1dd471e8d150aa6 0x3dc1a2400b8b32 0x18bc2bb89890586 0x124c1e4849901de) (w 0x154c137824300b6 0x396497833680b3 0x2ccc48e862f07da 0xe64197826f0aee)))) (q (q (q (w 0x31dc03e8345072a 0x16401481ed0076 0x36c2cc87750016 0x154c4c58d151c7a) (w 0x7cc017805b01a2 0x2e5fd81e304de 0x2641f1866507a5 0x102c2038583093a)) (q (w 0x22bc54e86b9121e 0xee31286271236 0x349a02cc0bf0915 0x35ac1e0400b8016) (w 0xaec214814080fb 0x1ec44df86e48133 0x23d205fc7bb0f7a 0x8fc04283450726))) (q (q (w 0x262031c1e300c6 0x15540144099862a 0x18c68a809901a3 0x2f7408084d1189a) (w 0x16e40f1826f0aa6 0x246c15580d080c7 0x313416185770c5e 0x18c0a7810101f6)) (q (w 0x16c2a98e3d03c6 0x84693802f0016 0x118c02081b28017 0xbe1ad830913aa) (w 0x1f440788b011369 0x2ae405d802e80c7 0x1d620e80748133 0xbd2068c35b0af9))))) (q (q (q (q (w 0x2cfa06dc3ef02ea 0xd645e3830b13c2 0x5c224828b08ba 0x16c089823701b6) (w 0x154c121800b07de 0x51c267855a8017 0xfbc0b48a8e802f 0x2e010800a81b7)) (q (w 0x1b6a089c5090675 0x2c5ba4141885e 0x33220bec08102d3 0x40473b4199813e) (w 0x16c01085be8367 0x306060862c837b 0x1da0e0ccc90535 0x2b408d400b8016))) (q (q (w 0x2a402e80e28237 0x1f040d980be81c7 0x6ce2cd817d037a 0x1ec43dd8d870dc9) (w 0x3020e1c17d0f82 0x2400540c180b6 0x302005c1bd0182 0x78c0d981bd020a)) (q (w 0x1240cc41b38182 0x2fc37286b11cee 0x1ef43e087b10386 0x276c0b480c102fa) (w 0x2f7a05fc05b0016 0x78c08280bf02fa 0x5020ccc1bd0182 0x21c408084d1092a)))) (q (q (q (w 0x18bc31a896312fa 0x25d44b7414182fa 0x2c06081bd0282 0x78c05f81991c76) (w 0x41407d85550052 0x20f40de80c10366 0x78c08280bf0b32 0x4cc01080c1037a)) (q (w 0x2e01081690aa6 0x70205fc3c507a9 0x3ee02481e5073e 0xb12099c0ad0a99) (w 0x313471e816f01ee 0x78c68a8d2717f6 0x4cc60b802902fa 0x5a406480f50aa6))) (q (q (w 0x29945fd40c98182 0xd4403783931a2a 0x282455e8557007e 0xa7409280d50b2a) (w 0x8c4186800d016e 0x106c08f84191622 0x16c05685870792 0x154c0be80c102d2)) (q (w 0xa5c3ec400d8192 0x392056c7d70f96 0x18bc238846d09ae 0x9fc51182e915ca) (w 0x3ec1a280fd189a 0x38f421180a901c6 0x262c693809517f6 0xb0c0f18d1517ee)))))) (q (q (q (q (q (w 0x5a402d800d0052 0x3240be80c10aa6 0x2a006c00b0b72 0x154c006809582ea) (w 0xd140f28066816f 0x349c13f816f01ee 0x2dc0f18bfb189a 0xa40be80f5182e)) (q (w 0x154c00681690236 0x154c04a40678182 0x247422e862a812b 0x2a45e3826301e6) (w 0xfbc211865d0516 0x2540f18bfb1a4e 0x46c01480670586 0x5a4006855300b6))) (q (q (w 0x8400585b90182 0x3616288368017 0x5aa010c29f0015 0x74a02dc00b080a) (w 0x324469e80679d26 0x5ac4018201068e 0x26dc73e40958016 0x32c00c81db1ada)) (q (w 0x13440508e1d1b76 0x1f5c3e587d101e2 0x200c02d80950fa6 0x1840cb40198016) (w 0x186005880306b6 0x1d5474181a9100d 0x2c16e87a50166 0x6416e85be816f)))) (q (q (q (w 0x35b470980288033 0xe7405d80cb0542 0x1f4c3a287cb0142 0x18407887c70f2a) (w 0xf1c37540c18016 0x2840f580550572 0x15ac01440c98016 0x76c47c82a105ca)) (q (w 0x32405d88810196 0x1fdc3a487ef0ffa 0x16dc06088030f32 0x2c02d80610032) (w 0x270c1108e4a8193 0x114c020805507ea 0x35600580610142 0x14a41de81ab026d))) (q (q (w 0x164417282bf025a 0x21d44f286770d4e 0x19644b1841d0842 0xe744288aa50cbe) (w 0x162a071c00b062a 0x14743638aaf0572 0x200c12a85210a12 0x39600581db02d6)) (q (w 0x1d4c41b8e9111d9 0xe74072835101c6 0x2c0ed816b0932 0x1d542b58dd681c7) (w 0xa472580e30f4a 0x32c0ed80070542 0x32406a80bb1102 0x16dc060816b1006))))) (q (q (q (q (w 0x16e005805b0032 0x156415681b502b9 0x16c0b584050a1e 0x6600588030032) (w 0x2a02dc2130015 0x65400540c185a2 0x356401800a8193 0x2a065c0cb0015)) (q (w 0xabc00540cd819a 0x39616a800a81c7 0x2a07dc2b10015 0xacc005411b856a) (w 0x49615b800a823f 0x2a096c021031d 0x10f40054133842a 0x5060108600826f))) (q (q (w 0x2a0aec1890015 0x2f14005416984aa 0x5f6251800a82eb 0x2a0c4cb830015) (w 0x3084005418f9016 0x65e263800a832b 0x2a0ccc5ad0015 0xa8400541ab8a32)) (q (w 0x6f629a800a8367 0x2a0e0c54f0015 0x8406341c3854a 0x78e153800a818f) (w 0x2a01bc0370015 0x1b4400541f3896a 0x84664d800a8403 0x2a109c5510015)))) (q (q (q (w 0x114c00541eb83d6 0x8c62f0800a842b 0x2a11fcafd0015 0x8ac00542558bce) (w 0xa2e154800a8457 0x2a14dc5650015 0xb3c005429d9bb2 0x20e0108082853f)) (q (w 0x2a150c2d90015 0x28ec00542a5855a 0xaa617c800a854f 0x171a0d7c1af0015) (w 0x2c3c00542ad8042 0xac62ec800a855f 0x2a159ca490015 0x6c400542b58af6))) (q (q (w 0x5ae0b5800a8363 0x2a15bc3210015 0xa4c00541318262 0x5e60bc800a8527) (w 0x2a084c1090015 0xcc400542bb9502 0xb0e4e8800a857f 0xdd2162c3170015)) (q (w 0x7d400542cb8042 0xb3e1f8800a83eb 0x2a0f8c02103e1 0x255c00542d1865a) (w 0x286050800a85ab 0x2a0a1c1430015 0xc0400540b38166 0x2e0d4800a85b3))))))) (q (q (q (q (q (q (w 0x39a013c021004d 0xd9433b40218042 0x1fea073c75d0846 0x39c41a827b1cc6) (w 0xf240e240e79386 0x20d465487fa8353 0xe44a184230eb2 0x14cc44040398052)) (q (w 0x35400c84050516 0x1e5455c8744838b 0x9ee43a88c705ca 0x1d344a4800b0f95) (w 0x9ec34186c90f3a 0x7fc0d681b30052 0x2ec06582a503b6 0x2e07d81250572))) (q (q (w 0x16c18880670289 0x7d403081c50016 0x1ff2005c0d50032 0x165c006c81b001a) (w 0x2c2d9801880cf 0xa4c44b82568017 0x66407d82db032a 0x554118888103b2)) (q (w 0x2c00c803d01aa 0x6605b87d28017 0x1b204ec09d1655 0x17405040b781aa) (w 0x2e005805d819a 0x55623b83d908c1 0xadc0b583f5059d 0x74c14781b50622)))) (q (q (q (w 0x8540f582bb0022 0x28600580d50142 0x8bc3d54195816e 0x6b63ca80470e42) (w 0x10140e2c73f1101 0x1fc16d41eb81aa 0xefc6c6879483eb 0x51c08b851113be)) (q (w 0x6d416d807f03c6 0x7e40a241e38572 0x2a442c4402b8056 0xd4416481ff9a12) (w 0xa740b4804101e2 0x5a602d81450a3a 0x8560748ab904e5 0x18bc0d681ff1155))) (q (q (w 0x14841a8821510be 0xfd44f6802b02d2 0x78c07d820900b6 0x640b581db01aa) (w 0x972015c1b30052 0x27043a2875b09a2 0xac3a987590472 0x12640d980190052)) (q (w 0x22040ed816b012a 0x65405d800b0196 0x16e403080d503d6 0x16d400540198016) (w 0x7ac05040198032 0x1f5a00cc019019a 0x339c373402b80fa 0x2a02dc7d10f8e))))) (q (q (q (q (w 0x662005c0190012 0xb4200cc1f91c7e 0xb8a03ec00b016e 0x9bc1b5409599a2) (w 0xc440b281d28143 0x2c03e80d50576 0x88c0bb84f480fb 0x2de1498165039e)) (q (w 0x6d40fa80c1051d 0x19dc3648c888183 0x3ee0f8821510be 0x32f42cb8a051a9d) (w 0x120428e850306a2 0x84c09f807f01f6 0x4c05b80290182 0x22040bc81651c3a))) (q (q (w 0x1f405d800b0196 0x88a030c06101aa 0x59470e80130a6e 0x2c06a80611102) (w 0x2c1f781c480c3 0x352a030c0d500c2 0x58c6a38185050e 0x6d40e18c7880fb)) (q (w 0x63c06a81d30236 0x2c030816300fa 0x270c0dc84ca816f 0x97c004801304c6) (w 0x6417f80b7053e 0x63c0e9810903b6 0x8ac0b1806901aa 0x26005806100fa)))) (q (q (q (w 0x76417b81c304a1 0x58c06a81d30552 0x2600580610012 0x81c03f81b50425) (w 0x15400982df0b6e 0x3540b28e1d03a6 0x2c168800b0012 0x8ca00cc0090b66)) (q (w 0xa140bf80130262 0x640b18009054e 0x47a004c05d0016 0x2a2a005c21905de) (w 0xb2a00cc031005a 0x370a018c1a31776 0x1d6c41b87fd0136 0x165c51b87ab1c66))) (q (q (w 0x24202801d13de 0x2edc6e7400b8016 0x1da42f9818b120a 0x15604d814f152a) (w 0x27bc3ec80a11aa1 0x1ff202ec597003a 0x17402080510612 0x16ec2d985970012)) (q (w 0x20dc004814f00bb 0x165c583875b0b2e 0x395c3fe400b8016 0xaec51b809b0316) (w 0x1742cb801d13de 0x2c2cb8837029e 0x165c3ad8009080a 0x1032005c5970f56)))))) (q (q (q (q (q (w 0x10402a405d85d6 0x31dc51489b70726 0x9342a4840d061a 0x2ae42f8890b1252) (w 0x1d6c3d5809b029e 0x165c00e89ef106e 0x2c05d84050012 0x23f4353809c8017)) (q (w 0x8a43b14055920e 0x109c72f40618252 0x82c41d85830b02 0x2ffc4bd88d30a86) (w 0x18bc2f8887f0136 0xde2034ca9510be 0x361444e8dd106c2 0x1714302815280fb))) (q (q (w 0x14540b68279033e 0x1fe4c1897b11f6 0x18340a9812f0259 0xb2401682a30c0e) (w 0xb60f383690b26 0x6204ec59701b1 0x1a7c018884906ce 0x9940cf85fb0676)) (q (w 0x38cc469896f0392 0x1854317882d0ffa 0x5c42cb8d4f12fa 0x2a5409585f310be) (w 0xa200cc2dd0136 0x15d404e8019003a 0x2caa00cc0090966 0xc63fe8c8903da)))) (q (q (q (w 0xe14294818b034d 0x354c0f483a11ba6 0x19dc3ec87fd0062 0x165c6a7897d120a) (w 0x26c54a85f310be 0x64004801d0052 0x9bc03440318016 0x746a88775101a)) (q (w 0x2400c80310b2e 0x2c65e800b0966 0xc621481728033 0x1a600c85bb1c69) (w 0x2bfc213820b1cbd 0x9bc0bd8bff12f6 0x2a5409585f11aa2 0x2400e80290136))) (q (q (w 0x1a42d9851f0966 0x2c65e80190016 0x640288d408033 0x9d411640198012) (w 0x32f2034c2ab0852 0x140a00cc00b0032 0x9940c5819f0226 0x25bc46981c904de)) (q (w 0x2763ba87d91c66 0xc440d81191651 0x2742db8d51029a 0x217c4be86150c5e) (w 0x12cc0048a950be6 0x203404d835b1a9e 0x26da018c01d0b2e 0xc4020809d8652))))) (q (q (q (q (w 0x3542018c00b0032 0x16cc014881b039a 0x2de2cb801d0b72 0xc2056c0ad0e49) (w 0x122a00cc019016e 0xc60a68d2d1a52 0x2e00580191979 0xd4423482110e41)) (q (w 0x197c600891108e6 0x2c58340198d06 0x2d8410d80ce8017 0xb205bc167015e) (w 0x22404b825f04c6 0x33a016c07f02ce 0x2ca2060c1670262 0x1ff41ce8065057a))) (q (q (w 0x2c64480090b2e 0x16fc06080291a9e 0x2da060c00b007a 0xf471a40b78b6a) (w 0xb206ac00b019f 0x1dd441687fd00a2 0x12cc12185971aa2 0x3546a7800903ce)) (q (w 0x3042da80b70052 0x31f2016cac50016 0x203402883a90cbe 0x1ff43ec8e331036) (w 0x20dc3ba882d107a 0x2c01e80090b2e 0x16d405bc01d005a 0x1be408b8b288183)))) (q (q (q (w 0x31dc028807b092a 0x1ff43ec8e3318fe 0x165c6a78d5113de 0x7405b80c10012) (w 0x2b14016800b007a 0x231c14c8cc8805b 0x2de08888f880f7 0x7740f082770d41)) (q (w 0x18bc33b80c1817e 0x3ee2d9802c81b3 0x21fc2bf8e610b05 0x3ac53785f10a82) (w 0xdb2075c051061e 0x98c18383b9111a 0x1314185825f07be 0xe5429d84cf09ce))) (q (q (w 0xd445c583930732 0xdc09183c30e76 0x253c06482af0a2e 0x24459480250562) (w 0x79437c80eb0112 0x33c02884b303b6 0x20b43ba80290a3e 0x742cb8d4d1036)) (q (w 0xee201bcd510012 0x14ec26784c5193e 0x253c15785170406 0xe4c60180250562) (w 0x224048875d1652 0x1ec03f86830d86 0x1dd4416881b006e 0x12cc12185971aa2)))))))) (q (q (q (q (q (q (w 0x7401480cf00a2 0x18141eb40258012 0x78426d84970546 0x3ec01240378682) (w 0xb42dc800b005a 0x24ac11340259a82 0xf3c195407b9342 0x160c2bf86ad04f2)) (q (w 0x19641ca887f1252 0x1fe18a8cef14ca 0x1bc0a2801106f9 0x295401f8e490726) (w 0x141c05d80cb01c6 0xfe00f80a30afa 0x19642a089290d59 0xfc1a88cef00fe))) (q (q (w 0xfe02881db03ba 0x141a88cff11dd 0xfc1d4865f19da 0x644594807b012e) (w 0x27bc6a6800d062a 0x20dc3ba882d003a 0x14420282af0ce6 0x16e440d88430012)) (q (w 0x3ec016800b0ffa 0x12012c0d5004a 0x92002c079062a 0x2082012cac50b2e) (w 0xb625284a70f0a 0x9201fc1110625 0x293a005c00b0102 0x37e46718025884a)))) (q (q (q (w 0x10043e58d6b0e0a 0x2f646c18ccc80df 0x2f2408f40798c6e 0x1e44f3407f8586) (w 0x1b6203cc1e712de 0x15f2040c093001e 0x35616380cf89fa 0x3ca067c0cf178d)) (q (w 0x7403680cf01aa 0x34dc54b40cf8016 0x1ff440d8c770f56 0x353c01485971652) (w 0x33c00580fd0342 0x33c00e806681ab 0x2c066806781aa 0x34dc131801a819f))) (q (q (w 0x1ff440d82bd0cba 0x165c6a7801d0fb2 0x33e067800b0012 0xd4453280fd1a6d) (w 0x15f4006839d062a 0x1ff440d8837101a 0x33c2cb8d4f003a 0x33e00580cd0016)) (q (w 0x1c643898de10df5 0x38aa06accf504da 0x3ee00580eb834a 0x33e00580cd019e) (w 0x33400580eb00cd 0x108c3f640678016 0x1a0c1c2848d0ff6 0x62c0c441098cbe))))) (q (q (q (q (w 0x17544b781c90572 0x4241b8411b90ea 0x15f41a8811b0cbe 0x3cc0208e2b003a) (w 0x66c4e189db0152 0x2a407983491c56 0x33640a4857c8213 0x1fdc4e18041003a)) (q (w 0x3cc0cd8109102a 0x2c00480a91c56 0x2c0668067019e 0x33341cb870880cf) (w 0x4262d98066819f 0x246c0ee86b9036d 0xc3c00782491b26 0x1ff43ba809300d6))) (q (q (w 0x354459487d90f56 0x382035c9df0b2e 0x3544594806b18ee 0x38628f80770b2e) (w 0xa407e8c1700d5 0x1be460183ac80d7 0x165c091c1ed0ffa 0x15f41a8806b0253)) (q (w 0xa460b80e080d7 0x38407e812881c3 0x15f41a8806b0966 0x147c0058009003a) (w 0x1ae644810900ce 0x66c2be83510251 0x16cc004801d0152 0x322403580670016)))) (q (q (q (w 0xc5402e406781f6 0x2c066806680d7 0x165c091881a80cf 0x742db857d06a2) (w 0x2c03380090206 0xafa033c00b019a 0x2c00e806706b6 0x914436852e80cf)) (q (w 0x2ca43fe87ab0df2 0x4140048e350b2e 0x2c036818b00ce 0x2a00ec01d01a2) (w 0x133c265405380a6 0x21fc203858518ee 0x18bc3198541125e 0x10a40f28989115a))) (q (q (w 0x2ca43ec86f904fe 0x14c2cb8d5113de 0x440098e2b020a 0x742da80a901e6) (w 0x404004800b00ce 0x2a009c0670016 0x4e0098067020e 0x1f4437381570fa5)) (q (w 0x7601487950f8e 0x14e5fe805b0f91 0x2e00580cd0025 0x1e543e38db30fa1) (w 0x333434840138e8a 0x4c382405b9b36 0x294c02880ce8027 0x79c317897b1236)))))) (w 0x6791a6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,130869909614858166656557073),(2,826975079292578372223397715982),(3,1277980),(4,46),(5,115),(6,8486511197884494512252),(7,11843503302996367433750),(9,4665464298171224442178465201324079),(11,127001244278823),(12,1069635204679556001657189220366),(13,34155733468823776118898735),(14,4868347821979604449406016765296687),(16,130870426294833415283007510),(17,39881505337842623694847602782835703855),(18,3579060207452397182998),(19,767557282543071790372944527375),(20,1753174),(21,56829527426903962384450532925260693559),(22,1657456611046203439),(23,7637645654190522294303),(24,871584748695378481927592075286),(25,8154402232967904018479),(26,16174948416),(27,411078048925841830433827438031438316978190),(28,56829527426906984994210541569772888146),(29,423331371335533432464977019207046794764335),(30,1581239),(31,8486515663543990755389),(33,1117019715275235442),(34,4868347825001033401583770371022895),(35,123707273224246),(38,123323420671536547930841167),(41,6774894324722861469236165584879663),(42,129672494779749104909738063),(44,3925317732327529427855651474731282295419019290),(45,47524566313605888820134674032568295449),(46,59489890163013391590610494728813535254),(47,7748141471047520346126),(48,1360219041746509859),(49,7261672153094364514945171701817391),(50,29319661219454987001913369),(51,313094008879944630830400511475629087252502),(52,4464634531226933575705),(53,7261949482789720653150694150627350),(55,4868347825001918998442590239121472),(56,86445649023949312855629846),(57,86448526675474818955157523),(58,33853797202363193859080249),(59,12215115830),(60,38219848648653855799907083615467855914),(61,299612622925977310127934660630),(62,555359600188893178920034822694688585334798),(63,53803065731056517876408334),(64,3123770882730933885690639668338713),(65,62480652685583583982843168605641965590),(66,13960339598),(67,16442949781),(69,9150296712868308394014),(74,26296534923594534450675743),(76,10552469908616882085919),(78,15503843470),(80,36573216069575572896079886),(86,106394622720059807428698176),(89,131955824672880),(90,3568508561317665567577431767834423411974782986),(91,8301962654412364587069),(94,8892299010916645781618),(95,123323420671525002857275417),(96,479170744280061570975029482574047655247897),(97,309521583406453126157295878199),(98,12987476164491155873871),(99,153137782305472522),(100,1417387),(101,1286299),(102,1302683),(103,51512250300960637877750685256005312534),(105,103669853607938883508887577),(106,96722920708970823677304879),(107,8301854571868054609943),(108,68457777331740951136429091311237480473),(109,1117024664486486130),(110,118209714733110),(111,15975272216737939382303),(113,12013887643),(114,12953559197),(115,22655951781149819036706499508468009764238188273695),(117,13892837530),(118,127247965455200005283831830),(119,1022603459960624828984276213807),(120,105562713768000),(135,7600927832817521107022),(137,61149295034321960945753504327458455586),(141,130872086546841543041736718),(143,12617924762),(144,1080987616164053008),(146,11946770586),(149,247723820377620494),(150,163830185680906),(153,12282388594),(154,5030631862445970836595770831593519),(155,100616455241842),(158,1013396787844857884),(160,26844561522),(161,12281938034),(162,12081004712),(165,4169428075403597389838),(166,7637497035402818871318),(168,1271282689268531670659254500031380900230119438),(170,123709353574514),(171,34155954825249060334985233),(172,8892371093803142553736),(173,100953570727747032017616910),(174,12349530226),(175,127008761258153),(176,8523364149780802183199),(183,37783396411920547626623001),(184,86743637538542289527496718),(186,131956563329178),(190,136904365744242),(192,115456841883737),(193,118207701319704),(195,97024819964834275916177430),(196,12617859231),(200,31133418915283601272807438),(201,9150625515233726873714),(203,1117016964818460786),(212,136354610208882),(213,134154512949362),(215,100615649935474),(216,100616924930162),(222,103366375350386),(223,7748069404107633582094),(224,124257230577778),(227,11142342363015744405542),(232,127006881923186),(234,1072090229865248066186581917727),(235,869282149457657872),(247,6125881981042496839604277747245084),(249,136354609946738),(251,15503908978),(253,1012665177384107977171185975321),(254,34155733486820580630077454),(256,864790096448290970),(258,14430052505),(262,886437612163876186140134916160),(263,19442231328228242143259605249863049250),(264,14765605021),(267,309521583406471141107037642808),(270,31133418915283602346598425),(271,56829162284100301369451494536578220087),(272,7748326118632310038542),(282,124259243802738),(283,127004197142558),(285,1364621477110136854),(286,86446092236734625036361754),(287,14765605023),(288,8265105228602035347534),(295,93696215596118192817561625),(297,176482018385942),(298,13893173405),(300,1843415),(302,888878731603387024313852297264),(304,1585380876408856663),(308,106394327572149129712468022),(320,1040455223410810994),(324,36573216069578322816000014),(328,1067471319455678578),(330,9150296712869919252510),(331,12987070844371909402653),(333,103366375194738),(336,12281856078),(342,282280554021248159845097685010),(343,16175087789),(345,12617924767),(346,13356163186),(352,224852409729034),(353,11946770591),(354,56823313798890575488008206),(355,15503999127),(357,163834547757066),(361,1805998431794724936),(362,10671538318),(363,4868347825001918953385699486392367),(364,10551929466763845296150),(368,13892698139),(374,968391028141899890),(377,100948589850123809736286222),(381,1824012830304206920),(382,4464503917490280275982),(386,7464540824947335655428507786666014),(388,13892796558),(389,14228750536),(391,436896997912944662),(397,31133418915283601272782865),(398,326709291727396306575629199508018422865942),(402,8855256894083166822423),(403,91280983579209279060885518),(409,120960708722802),(410,1085491219147604110),(415,544754671618522574629923708950),(416,166029410197518),(417,14942425704640249831496),(421,2398346971400487780369),(437,3209985700643714883598),(445,15052993577442018517068),(466,129757875617906),(468,1072086300081508007805330931743),(477,1085494517279801458),(484,14430134386),(485,13097638680886774136866),(492,14295916658),(493,134155586650226),(494,134155586912370),(500,134154512908402),(503,15504007282),(505,16443416783),(510,116560246309013),(511,119311441690777),(527,9150548930945954291766),(539,124259109388402),(540,1117016966630621298),(547,100949106403997718168330257),(551,96722773211589328304087096),(562,123709286916303),(590,23757471843),(596,106691504047167206748184593),(624,297137347494716231541116469282),(625,7302553929377092452842147573727270),(626,15571148914),(632,14497276018),(633,1117020816129196200),(636,36574175471427284128686105),(640,14832836817),(648,963870386419859479),(650,1771099123350428106766),(678,118207835979890),(682,15101255794),(687,114912522731674),(694,136903627317362),(697,136355885252788),(707,118761685434482),(708,9150449851753615007760),(713,4169256925423617753102),(719,118211393175666),(723,132505379938511),(742,15089887040847405711394),(744,34156139337725794375401519),(746,3547439),(749,14430101618),(751,67128042189048957772431842428108062734),(753,3449113),(754,3547417),(756,3416349),(758,1292595222442278960),(763,123709354033359),(765,14647165183078376472610),(766,2398346971400487747601),(775,3350827),(778,3481903),(782,67707852753721205614714937),(788,3547447),(792,4612231005115496538168),(796,132501755330590),(809,131956899176562),(825,16175087821),(862,1585335794821365789),(868,106394622638975222121504855),(895,1704143),(942,1585333595798167632),(948,1734183115005848895502),(1069,3383655),(1071,3383583),(1077,9150621011627119288416),(1082,3547457),(1084,2941215),(1086,1288059732078305294),(1087,3449209),(1093,3383599),(1097,36574175471427284195803161),(1102,34155733468823774910734358),(1112,3579064711049407315990),(1115,14765670607),(1123,3547423),(1129,1441214007528063023),(1133,1585329197751664657),(1143,1771099123350428139534),(1147,1771099121151404851214),(1149,2398346971950243561486),(1150,3514721),(1152,176478126571600),(1154,3481935),(1157,3449143),(1159,108202661326189092844003375),(1163,194068164870192),(1165,3383607),(1168,2629943),(1169,2398324453952576495638),(1171,23878351220449002249248790),(1172,3449175),(1174,3247018808625449877526),(1175,3383639),(1180,8265069173412978876431),(1185,9150593984536427307062),(1188,9150593972441799458873),(1200,2398346971951317434382),(1201,3383631),(1205,3247018808625449869326),(1207,1441214007528095791),(1212,13208413754460270542886),(1213,2398328957551734079502),(1214,3481969),(1217,2914801762269296582678),(1220,1441187618644942865),(1231,13872496542762679066649),(1232,1288072927291629590),(1233,2398346971951317467150),(1242,13208332681418425950255),(1243,13893157006),(1245,7464496241572475404430595062095889),(1249,1080987069696835665),(1250,34154552728568326877552662),(1257,12282306713),(1261,1080969473349263407),(1263,1116998272919207993),(1264,91819892490382),(1266,3449191),(1267,2398346971951317467174),(1268,15101173914),(1278,14094540954),(1281,118211594543254),(1294,8486186851289478258712),(1296,34156139337732942140547119),(1302,123617277192009961460531234),(1304,1585320401323089945),(1307,16107978959),(1315,1441220604597829661),(1319,3579064714900986707990),(1321,7600878300365559554063),(1322,3579064711049407315982),(1335,3247018815222519611406),(1341,136355885252797),(1347,36574175471422335386845231),(1354,1288077325875011598),(1358,3514711),(1360,4612122915974116999197),(1363,14497276114),(1364,13960339658),(1372,1288077325875011610),(1375,7453178213453494149142),(1377,136901480038553),(1381,14765670605),(1388,2398328957001978265617),(1391,34155364430346315352104985),(1396,1116992773347090489),(1427,1585335794821431325),(1429,1585329197751664719),(1439,127008761258150),(1441,4612122915974116933661),(1445,10551929466763308425241),(1450,3579082725447916797974),(1484,34154552733074675485499430),(1485,571996609764109550677930729494),(1503,1585333595798208599),(1507,15503999119),(1508,6973639411135840378894),(1516,8486511180284925698087),(1521,927828394320977935),(1522,12322888959833724805134),(1523,13577312602188029493265),(1527,31133086873890275574669337),(1529,34155954726156673856249878),(1530,8486430102296889712670),(1535,3209985700644520189966),(1538,131956563591322),(1539,7600923336362504347663),(1547,1117015867252736089),(1558,3579082724901046837265),(1561,1080949679992610877),(1566,8486321976872633163830),(1584,255041945181199821217651351566),(1592,108202698242195238399959087),(1597,9150666051479267508390),(1602,131956563345578),(1606,9150512868060786516039),(1608,124806650757288),(1623,1072128615400135867292757213198),(1626,1013396787307986972),(1638,8486430115490425069607),(1642,963870386016215063),(1643,69518842685763405895426071),(1646,4665464298171224442130085615886358),(1647,9150620988537844391975),(1649,8855365002463449587776),(1652,34155733486838173420216342),(1657,26296534905579585715617823),(1658,11806997156850951454767),(1659,36574175471422335386771481),(1661,819723307741077527),(1666,113643491624268673533354039),(1668,9150512907648506642489),(1679,8855473096552094556231),(1686,1116978477548707933),(1688,927827291655610446),(1690,1080949679992873053),(1691,963853891463290969),(1697,569510452266649154075951882262),(1717,8486466157489234174016),(1718,864776896872423488),(1724,571996609764109550677863374870),(1730,279803768724178321057532600345),(1734,2066283055127776673814),(1735,8855364983771751915550),(1737,11807033199947460124720),(1738,8855256894083166642233),(1739,8486322008206566809616),(1741,10551893424772149927961),(1746,8855473083357954695207),(1748,2398324453952576544793),(1750,594269252609454745176567570470),(1751,23878351220449002249248793),(1765,1855545175393804336),(1771,11806997176648268120112),(1776,11806479219254303776797),(1777,106394622720041111435591705),(1782,1117016410699268112),(1788,7084369463005371957271),(1790,66494720499940390758244366),(1807,13893181582),(1810,2398324453952106733582),(1820,34155954870290006558760974),(1827,12618009843414642122777),(1829,15436873824),(1856,9150449851754554531870),(1857,9150666030035837517881),(1858,8855364983772758269967)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574520 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x3a404480bb035d 0x2c15080091342 0x2c150800900a2 0x301c17e87c880db) (w 0x1d143828d6b0fae 0x1c14671806481a3 0x31a032c7cb0f8e 0x1ff411e80731542)) (q (w 0x178c3b387090482 0x12c028893910be 0x234c4bd862f0c66 0x362039c51103ce) (w 0x1e9454a897b10be 0x1c4c410876f107a 0x1cc74288150fee 0xe92039c5110052))) (q (q (w 0x67c112897d0226 0x23ec2f981270316 0x1444d089830a2a 0x240f384b30016) (w 0x1c241368798818f 0x3840638d9481c3 0x8dc004806500e6 0x2c0fb85110052)) (q (w 0x19207dc5750b66 0x17c2032c02900e6 0x1f5c16c807381da 0x2c11b87950f8e) (w 0x51427484e48213 0x10e1f782af0086 0x1fc43b380b50e11 0x14443a88c70bca)))) (q (q (q (w 0x102453786710096 0x1940848043079a 0x2407d89df182e 0x7dc2888029046e) (w 0x3b43d2404b8016 0x25ec2f881e71076 0x2c00480511342 0x1fec0c388d280cb)) (q (w 0x42403287f70f32 0x19600582370012 0x12c2da89df0b72 0x2c0fb80290a22) (w 0x2f6400c87aa8097 0x21d4028859319ae 0x16c3cc40b591a6 0x18bc42f80b50e12))) (q (q (w 0x1d3202dc06711a6 0x23f402d8749018a 0x12c00988d30c6e 0x16e00580b30012) (w 0x11a46b680cb0665 0x1e543e387051b0a 0x2cc00487450f96 0x19dc06240678016)) (q (w 0x26844c1885f17b2 0x187205ac00b0012 0x2241e4858700be 0x1440f3800b016a) (w 0x38400580b30012 0x1bf41368740818b 0x16c03380c501f7 0x173405f405b8096))))) (q (q (q (q (w 0x33743b48677033a 0x99c047814f10be 0x1f44009887d04e2 0x1f1c38287d9180e) (w 0x1d8c3e687cb0f2a 0x30441b40678e8a 0x2f640a78711103a 0x18bc028897b124e)) (q (w 0x3164d0885f0cee 0x1e7438080c10f55 0x19dc1a080c50f3e 0x17cc42f86150c5e) (w 0x306028897b1342 0x106c0658aa10df5 0x1c3438c85870a9a 0x374044800b011e))) (q (q (w 0x31600480c10016 0x1a2c34e899f09c5 0x18bc1718a2d0b46 0x246c0f086950d86) (w 0x23c1258da90042 0x1e6466687f50ffa 0x1fc43b387ef0e12 0x147c004800b018a)) (q (w 0x92c48d80d8818b 0x126411a41099246 0x91c1e4820901de 0x1cf400580d91236) (w 0x240a7875b0e9e 0x2fc02782c081df 0x18dc44588fd0396 0x23407782e70c5e)))) (q (q (q (w 0x1d4c3ad814f0212 0x1bf43a4874d0e82 0x24062873d0e9e 0x2342d98ae8811b) (w 0x24025806700b6 0x1a0c2d48a3080b7 0x1fd43fe8021012a 0x1fbc3848799199a)) (q (w 0x236004800b0182 0x1d4c3ad814f0211 0x1bf43a4874d0e82 0x24046873d0e9e) (w 0x9b40358710811b 0x2794494890b0012 0x1c0410e87a2812b 0x26842f880950f3a))) (q (q (w 0x23407080fb0012 0x19c02d80290a22 0x4b202dc04b0012 0x93430582ad0002) (w 0x1da40ce890b0bf6 0x366c0a78cdd0be2 0x4c13880d704ce 0x1f1c3828c070fa2)) (q (w 0x1d143b187cd0f2a 0x1c82000c0090016 0x4e3d58047148e 0x249c0a7803f1b2d) (w 0x217c31782e30026 0x3352009c9a115b2 0x2400980d701ba 0x2dc17140138016)))))) (q (q (q (q (q (w 0x2b6448d86eb0c5e 0x1e6466680d70496 0x16c00080090026 0x291c65a40138096) (w 0x79448d86df0c5e 0x1d6c00489230496 0xfc2aa8510807f 0x1bf43a08753029e)) (q (w 0x4004800b0026 0x2ba2009c04b00b6 0x12c00080130b6a 0x34c015400180b6) (w 0x572009c7050fa2 0xae00583ef0382 0xf2405782b50831 0xa840c887c90097))) (q (q (w 0x1c1460387d10016 0xac00487450f96 0x1cbc06c405b8002 0xa6c065872d0df6) (w 0x291c17182e70572 0x18541a0885f0c5e 0xa84028806d0be6 0x572033c0090016)) (q (w 0x98c033408d8016 0x19e0058143011a 0x1d52025c00b0095 0x109400d816f0c72) (w 0x6e004800b0542 0x50c00d804b0e95 0x6e3a686fd0016 0x19c00d826302b9)))) (q (q (q (w 0x6e000800b00b6 0xf8410080bb02a1 0x2fbc14281110736 0x14c0488be5081a) (w 0x9643e480d11ad6 0x1c143e682a10266 0x6c2dc87d30fa2 0x24142f889290016)) (q (w 0x1d1403685f3011a 0x40158009180e 0x26240908cf48097 0x18bc046826311a6) (w 0x14e004806d10be 0x16d43ac8295150d 0x1d4c00482590e96 0x16e2dc87550056))) (q (q (w 0x14c02d85b50115 0x400d85b90096 0x334055854c8003 0x2025c00b0037) (w 0x2782029c00b0036 0xc340e880cd01e2 0x10946fc806f149e 0x338c38280530052)) (q (w 0x1f2c000800b0b66 0x92c00b858480b7 0x19c449786290d72 0xfbc6bc830d1c8e) (w 0x1f5c0098067884a 0xa46fc805b13be 0x2400587cb00a6 0x16e2da87950e0a))))) (q (q (q (q (w 0x3c4037c2c705a9 0x12c014801307de 0x1e54000800b0012 0x6ba009c05b0fae) (w 0x2a40d7405b819a 0x22e000800b019a 0x11a411f40138026 0x4940208bc88123)) (q (w 0x2a600480f3023e 0x324185815f0289 0x5d40be843706b2 0x2ae00583ef180a) (w 0x174400785a51a6d 0xa4004807912de 0xb0c0c580cd0026 0x1e600082b30572))) (q (q (w 0x2f64136823b038d 0x62c03c870d0f3a 0x4c00080090586 0x271461e8a4e80f3) (w 0x352057c39d084a 0x2e6407b80950c66 0x1c440ab814f0db6 0xa400480af0e02)) (q (w 0x1c344e2879c812b 0x4c03c8209012a 0x1e604480010012 0x369441e826d0211) (w 0x1c4c410876f015f 0x22403c87a5102a 0x2caa03cc0130012 0xa41ce809505e6)))) (q (q (q (w 0x79c08d86830cbe 0x2b7c3ce40958012 0x2a410480950e1a 0x104014800903ce) (w 0x2ba04ac0cd05aa 0x1c4c410876f064a 0x1e404a87a5102a 0x401480130012)) (q (w 0x90404087f680f3 0x1e43f787090f32 0x4c00480cd0156 0x1e600080530052) (w 0x16fa037cbc700dd 0x2062d9807980f2 0x19cc18584e709c9 0x2c1f780cd086e))) (q (q (w 0x1c640618716812b 0xf3454e821e8153 0x10dc12484390c4e 0x62415984fd0412) (w 0x3c55f82e30572 0x3e06680a90126 0x204c12783150075 0x2438687ef1032)) (q (w 0x2c00780a98016 0x305c01489df0026 0x1e40408053012a 0x5bc3d5400f8002) (w 0x3c380879d0f52 0x14c60b80290026 0x12403f400f8102 0x33c12582091b2e))))))) (q (q (q (q (q (q (w 0x14e06680090492 0x1c2438881570db5 0x3a03cc3250126 0x4416a407f8b6a) (w 0xc2c1f78b3f002a 0x2c066815513d2 0x364c49080528023 0x277c00989db00f2)) (q (w 0xa408280090002 0x1fc008800b0036 0x3c2dc8001001e 0x6045800100ee) (w 0x43a281610f95 0x194c000400f8016 0x1a52008c5b30016 0x1e543e880630042))) (q (q (w 0xdfc15080090e8a 0x94c06a40138016 0x1bfc00482550abe 0x389450e401586b6) (w 0xecc02089db11ee 0x1bfc00480151c3e 0xcc19f40158002 0x14e1c98009084a)) (q (w 0x1e741db80470239 0x1bfc00a870100a6 0x167c28880130052 0x2c1bf82a106b6) (w 0x40088a370932 0x1d545f9875280a7 0x4c02986fd0e82 0x28dc24c859f0a22)))) (q (q (q (w 0x2c1bf82a106b6 0x16cc00880090002 0x2c140800e8023 0x3c4170400f8002) (w 0x3b42f88ab900a7 0x2c1bf82a10f2a 0x1f5c4ef800f0052 0xa843ca808f0022)) (q (w 0x1c14005800106fe 0x3c4184400f8e8a 0x53c0298d8c80c7 0x1e54047800f0fa2) (w 0x277c00487450e0a 0x41bf82a10022 0x2f1c04e400f8016 0x14e000800b07de))) (q (q (w 0x403cc00b0bb5 0x24a4214808280ff 0x5c466f81dd10fe 0x2ffc1b5897b0be2) (w 0x305c4964081952a 0x26dc19a80bb061a 0x20e1ad80290612 0x1041b580811439)) (q (w 0x277c00480150106 0x41bf82a10052 0xcd43d240158016 0x53467b80570f3a) (w 0x1e8c3d4841f0dc6 0xa41ad80150e02 0xdfc15089df15b2 0x14c004800b0002))))) (q (q (q (q (w 0xa84008807f0a22 0x3c005800106fe 0x23f43188de2802b 0x92c3a686270866) (w 0xfe3ad8759007e 0x22428883c91405 0x1d043a9814f007e 0x3c02980150dfa)) (q (w 0xa84004801113be 0x3e005800106fe 0x4600580cd00c5 0x3c00ac0cd01d5) (w 0x14402f40018002 0x1d4c3fa8813001f 0x227440c403f8012 0x1c4a029c7fb1076))) (q (q (w 0x15e384870d113a 0xc34033893912d5 0x8dc0048d7904ea 0x1e7202fc00b07de) (w 0x17c3cc87a5113a 0x144460b805300ae 0x16ec0fb85bd0052 0x2c00485b7046e)) (q (w 0x1c22029c001007a 0x2007c183001e 0x77c0fd40578b6e 0x36bc03e812b0296) (w 0x241ce8051016a 0x134443587fb011e 0x8434a84bd094a 0x240a7800b011e)))) (q (q (q (w 0xfc0d48499001e 0x24029803d0792 0x2c00085bb0166 0x13e43a6400f80ae) (w 0x1bf43a487530eb2 0x16ec0598053001e 0x37402b800b0002 0x3e000803d0016)) (q (w 0x24a4212831d1c8d 0x204a02fcb4b0be2 0x24a44f2805f00d6 0x245a585f11216) (w 0x28c408786ea80bf 0x904010868311b6 0x17c3fb87f50fde 0x4014800b0012))) (q (q (w 0x33a42348dfc80bf 0x1c4c388870d00a2 0xa4004805f0e12 0x1d346c7802480bf) (w 0x1e72012c6fd17ea 0x1e6438087a30322 0x9402f806394a6 0x144401480090b66)) (q (w 0x14c000803d001e 0x2efc2d0899e804b 0x204c41a887f0cee 0x2fbc2f8885f106e) (w 0x1a0c5df405f9696 0x1ff403480210b42 0x33343fa87fb0fde 0x17e004800b00be)))))) (q (q (q (q (q (w 0x1c5c388807b0e19 0xf4004805f0e12 0x34c723405f8002 0x2fd43a987590e9a) (w 0x17e004805f0dfa 0x305c02f80630e81 0x3c0148511004a 0x14c000803d0012)) (q (w 0x3c2de8000801f 0x2c2dd8652801f 0x3a012c00f0002 0x5345ec405380f2) (w 0x19dc018405f99be 0x1c4018c0cb10be 0xdaa031c35b005e 0x206413a80830082))) (q (q (w 0x17c031870d026a 0xa4012800f0012 0x305c000803d0a22 0x42de805300ae) (w 0x224c2dd875480a7 0x16f43a686ff0726 0x1bf43a9875904ea 0x94007800100a6)) (q (w 0x5343ce402580ae 0x3742de80290a22 0x1ea43a0800f0016 0x401e802500ae) (w 0x6e005801b001f 0x9600583ef00dd 0x11cc0818c2d0de1 0x14e3fa8733106e)))) (q (q (q (w 0xc5413a803b049d 0x2c0048d311a5a 0x93c646840a8077 0x1a0c33b8629125e) (w 0xd44029803b1462 0x3e40048093157e 0x305c0008029004a 0x3c06680570036)) (q (w 0x258c22381d68077 0x1c4437d82970cee 0xec38487190e2e 0xa401280f90012) (w 0x3c02b801b0002 0x206413a80a88077 0x3c012803b0e1a 0x15c00d8c170052))) (q (q (w 0x3c083800f002a 0xf403b401b8002 0x6000800f0036 0x23da007c00b03ed) (w 0x2f6449c881503ce 0x33a200dc74d0f96 0x3332012c7c71ada 0xee679897b00a2)) (q (w 0x20c454a88791369 0x14e3aa8e851a3e 0x17b202bcb430ff9 0x15202fc2d9073a) (w 0xf2a02ac69310b6 0x249c24e819d04ca 0x2a540b887691306 0x369441080530136))))) (q (q (q (q (w 0x1f4c742876f0fee 0x14e004800b0eaa 0x294c3cc81d50031 0x1e543ce87ab0f4a) (w 0x200cc75f0f3e 0x172031c00b0ada 0x17c433886951216 0x1f446b58a950042)) (q (w 0x2c0048c070f8e 0x2c278405d8136 0x1f5c03d87d080cf 0x83c2c140698f8e) (w 0x108c1448d050076 0x4ac187883504de 0x26842f8887f00a2 0x1d4205406b8136))) (q (q (w 0x53c18a8c71124e 0xf340df839500d6 0x17c449489e50072 0x26c00480511342) (w 0x18c410b40398052 0x258c00280e880d7 0x1be3418677118e 0x262038c18d1345)) (q (w 0xc604d802f0062 0x1f4a035c42300d5 0x1645934025804a 0x20f46eb8d351866) (w 0x378406387fc80b3 0x9467a802d00b2 0x378440d40258012 0x18401287cb102a)))) (q (q (q (w 0x25f430a862f0cee 0x17bc2f9885f0bd2 0x1c004809b1572 0x2ac05d80cb0032) (w 0x15d4004800b046e 0x1382012c0630052 0x23ec28a8c61033e 0xe74187805f0256)) (q (w 0x9940f3809b00a2 0x246c0138ab880b3 0x26c005800910be 0x28b41bd8488804f) (w 0x372c4b7805f8b52 0x8434180270c5e 0x1fc43b387fd11ee 0x9ac02c8ccd0fea))) (q (q (w 0x17400d81e70076 0x24005809b00a6 0x2400c80290aea 0x279a00cc02500c6) (w 0x183c5168a210596 0x1a24345804f0686 0x127463084d309aa 0x15448781e718e2)) (q (w 0x1d246c7875b029e 0x1d043a687530eaa 0x6439e874f0e8a 0x2c0318029004a) (w 0x50200cc5bf0012 0x11c4239802d05a6 0x1c4be8421083a 0x32c2f988b116aa)))))))) (q (q (q (q (q (q (w 0x2401780990176 0x4c725809b0016 0x24046f040138136 0xcc108401b88e6) (w 0x1e943d5801b0e42 0xa400987950f3a 0x126403c86530012 0x2c5548393146e)) (q (w 0x1b7a009c01906b6 0xecc234804103fa 0x32c12a82110612 0x1d6c0a7801b0e36) (w 0x1d043a687530eaa 0x2aa41c980130e8a 0x641ad80090ca6 0xf3402140138016))) (q (q (w 0x1f5c211801994de 0x8dc00487cb180e 0xeea012c0290016 0x24a4206830b061a) (w 0x6fc2f883cd07b2 0x19cc00480511342 0x1222013c00b07de 0x177c1a182fb083a)) (q (w 0x5c442f867700be 0x1444d0830f072a 0x20a43b987fb1086 0x19c4205402d8136) (w 0x108c5cd80df061a 0x9a017c09b04de 0x2401787fb005a 0x26c00583ef0b66)))) (q (q (q (w 0x24e40398a94804f 0x9401389491032 0x2c11b80090136 0x4c2d9800f0052) (w 0x2c00c8236804b 0x9e401b40198052 0x1a0c03585d50752 0xc2a013c75d14aa)) (q (w 0x10c00f83d902b2 0x9c1c9839f0dc6 0x250c3d58019012e 0x1e743d4879914a6) (w 0x943af879f0f2a 0x3c0c986730052 0x24259823707de 0x4c2d980010016))) (q (q (w 0x24e402880568033 0x14ec0ed88ef180e 0x14042b9813b09e6 0x38c565800707d2) (w 0xffc05d80cb0316 0xbb414880bd0836 0x29455382050a9a 0x16cc000800b0792)) (q (w 0x1ac3fd401f8012 0x1a401c87fd1a12 0xa4004809b1c96 0x17340ee8070804b) (w 0x9f413c8a2d0582 0x25c037806b009a 0x1e8c52987ab00f6 0x1e543ce87a90f32))))) (q (q (q (q (w 0xa4012875f0f3e 0x64004851f003e 0x1c6a00cc0130b66 0x6042a68aa10196) (w 0x1ac01483c9014a 0x3a043a687590eb6 0x400580190e8a 0xfa200cc0130b66)) (q (w 0xf641f9850301c6 0xec42d385310abe 0x4c00c835b1552 0x2b0c00040138016) (w 0x16fc00cc00b0266 0x217c0368758803f 0x113c3178e4b00d6 0xc0c279853b006a))) (q (q (w 0xa422e81ab14f6 0x6f405e8503036a 0x32440d880c90a2e 0x7cc1318283035e) (w 0xac0ae80a313a6 0x4c00f85b30286 0x16d4009c0010016 0xc9c00b8be6803f)) (q (w 0x2c00486e713b6 0x1f1c00081170fa6 0x26842f9897d0c2a 0x1e5404d87c7180e) (w 0x194c00780290012 0x5e00580130b72 0x9bc68480c71d05 0x9600f809b00ca)))) (q (q (q (w 0x62c63d81391909 0xb344b089a3028e 0x1e94529872103ce 0x5c01287ab008e) (w 0x3c01485b90ca6 0x4c005800907de 0x45c6d64017803e 0x53c00087d309a2)) (q (w 0x16e400487950fa2 0x7c3eb80130f8e 0xf642fb4025802e 0x940428465004f) (w 0x96009800b01e2 0x28447b81e51bd9 0x45c5f18d43029e 0x4058809b021a))) (q (q (w 0x197c002402d8012 0x1b8c00185fd0696 0x1e6439082cd022e 0x1eac02387a314a6) (w 0x24016875f0f3e 0x119437f40038002 0xa40018005804e 0x2c00b802504b2)) (q (w 0x4f2001c01f0026 0x45f18961059a 0x2436f81e5029e 0x160058004802f) (w 0x143ad8117002d 0x1d4c3a280130002 0xc3a0800b046e 0x10fc05385868007)))))) (q (q (q (q (q (w 0x113c3eb820d1ad6 0x6c406481bd0376 0xa0c0cb8c910932 0x18bc0468263051a) (w 0x1b42f8885f13ca 0xa841bf85b90002 0x1600c802b0016 0x51c131825d12f1)) (q (w 0x1d2c09b825b17ea 0x4cc00082590146 0x79c0a182a106fe 0x1d543ac84d10012) (w 0xac3a9800b0b72 0xc00c80050e8a 0x33405540038026 0x242002c0030b66))) (q (q (w 0x1a0c0ad848b06a2 0x1240f3811b0cbe 0x2542df4013874e 0x2002c0050006) (w 0xa00bc00301fa 0x12c00e40198096 0x5c00180090022 0x4c36e4011800a)) (q (w 0x6c00080f50e52 0xa400682d70012 0x4400480030032 0x4600280171386) (w 0x4405980230051 0x5c4ed800b1386 0xc00a8009000a 0x1f1c25480ac8023)))) (q (q (q (w 0x4e3e587d10dce 0x1bbc37b858900d5 0xb3448b86c88037 0x6c0f280071c96) (w 0xa42d980090026 0x5c0028019001a 0xc00080f50022 0x40808003002a)) (q (w 0x27c02d40058006 0x40058003000a 0xc08a80008007 0xf741ec83fc800b) (w 0xbc405c808707b6 0xc000800b0216 0x16dc0c980db058e 0xc2dd83ef001e))) (q (q (w 0x15425f40078016 0x1d545fa814f09a2 0x1d343a487530eb2 0xf400380090e82) (w 0x1af40f7400f8006 0x17cc42f86150cee 0x1d4c0ab87548023 0x4454a86df0e92)) (q (w 0x1bc134401197c6 0x1e8c390831b08e6 0x1d043af87990dc6 0x270c01480450022) (w 0x42c2d98063001a 0x1c001803d0002 0x4e004800517c6 0xc3465786951369))))) (q (q (q (q (w 0x2944fe84190176 0x6a40a783ff0932 0xf24059803f00ce 0x2f8c000800b01ba) (w 0x1c0098009000a 0x1fd200ac003007a 0x32c1e682c50442 0x4404d80e701ca)) (q (w 0x1416b89c317c6 0x1c001803d0012 0x1e8c4a18e388023 0x3c00887990f4a) (w 0xb5c0098be3001a 0x2400280150052 0x16ec0038003007a 0xc00080ff0006))) (q (q (w 0x1c8404d8020801b 0x2c004871b0e66 0xa005c003007a 0x33ec182400f8b6e) (w 0x24bc4be84730812 0x1a0c33b867d0016 0x22dc2118261079a 0x11400784691a5a)) (q (w 0x1e40148009000e 0x14001803d001a 0x1e944dd87a88017 0x25f418280310dc6) (w 0xe4c005848b0cfa 0x1c022800f0dfe 0x3403c80290012 0x42c0028003007a)))) (w 0xc2dd80010006 0x464001800101fe 0x10006 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  intro h55 h59 h61 h67 h80 h95 h109 h117 h123 h125 h126 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574520 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4116,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1218,Z2170,Z3495⟩,⟨(R u1 Z424 1),Z1421,(R Z2381 u126 126),Z3763⟩,⟨(R u80 Z810 80),(R u98 Z1735 98),(R (R (R u117 Z2748 117) u119 119) u125 125),Z3923⟩,⟨(R u82 Z1008 82),Z1965,(R (R Z3093 u59 59) u64 64),Z4023⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4145,(R u67 Z175 67),(R u67 Z175 67)⟩,(R u18 Z1293 18),Z2228,Z3572⟩,⟨Z545,(R u61 Z1454 61),(R (R Z2538 u81 81) u97 97),Z3816⟩,⟨(R u80 Z826 80),(R u67 Z1781 67),Z2872,Z3944⟩,⟨(R u18 Z1082 18),Z2021,(R u61 Z3183 61),Z4043⟩⟩,⟨⟨⟨Z300,(R Z4166 u126 126),Z300,Z300⟩,(R u82 Z1334 82),Z2257,Z3635⟩,⟨Z621,Z1504,(R (R Z2620 u55 55) u59 59),Z3863⟩,⟨(R u82 Z912 82),(R u98 Z1826 98),(R u61 Z2918 61),Z3964⟩,⟨Z1129,Z2055,Z3317,Z4063⟩⟩,⟨⟨(R u67 Z345 67),(R (R Z1393 u95 95) u123 123),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3697⟩,⟨Z724,(R (R Z1628 u31 31) u64 64),Z2671,Z3900⟩,⟨(R u67 Z960 67),(R u34 Z1910 34),Z2968,Z3985⟩,⟨Z1187,(R u34 Z2119 34),Z3412,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4121,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,Z1235,(R (R Z2193 u47 47) u59 59),Z3517⟩,⟨Z512,Z1426,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3773⟩,⟨(R u80 Z814 80),(R u98 Z1740 98),Z2753,Z3928⟩,⟨Z1021,(R (R Z1984 u47 47) u55 55),(R u128 Z3109 128),Z4028⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4149,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1303 18),Z2233,Z3579⟩,⟨(R u67 Z555 67),(R u61 Z1466 61),(R u34 (R u18 Z2561 18) 34),Z3828⟩,⟨(R u18 (R u1 Z836 1) 18),(R u67 Z1791 67),(R (R Z2883 u55 55) u64 64),Z3949⟩,⟨(R u18 Z1089 18),Z2039,(R u61 Z3187 61),Z4048⟩⟩,⟨⟨Z310,(R (R Z1364 u31 31) u59 59),Z2265,Z3644⟩,⟨(R u109 Z648 109),Z1514,(R (R Z2642 u119 119) u123 123),Z3868⟩,⟨Z922,(R u98 Z1837 98),(R u61 Z2931 61),Z3969⟩,⟨(R (R Z1153 u31 31) u55 55),Z2062,Z3325,Z4068⟩⟩,⟨⟨(R Z377 u16 16),Z1398,Z2329,Z3716⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R (R Z1632 u16 16) u64 64),Z2680,Z3904⟩,⟨Z970,(R u34 Z1918 34),Z2981,Z3995⟩,⟨Z1192,(R u34 Z2131 34),Z3452,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4134,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,Z1265,(R Z2218 u111 111),Z3536⟩,⟨Z519,Z1430,(R u128 Z2475 128),Z3789⟩,⟨(R u80 Z818 80),Z1752,(R Z2776 u53 53),Z3934⟩,⟨Z1051,(R (R Z2010 u111 111) u119 119),(R u128 Z3116 128),(R Z4033 u126 126)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4154,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1316 82),Z2241,Z3615⟩,⟨Z565,(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3832⟩,⟨(R u18 Z891 18),(R u34 Z1800 34),(R u128 Z2899 128),Z3954⟩,⟨(R u82 Z1108 82),Z2043,(R Z3203 u64 64),Z4053⟩⟩,⟨⟨Z320,Z1370,Z2270,Z3668⟩,⟨Z671,Z1527,Z2652,Z3873⟩,⟨(R Z938 u3 3),Z1852,Z2948,Z3974⟩,⟨Z1161,Z2068,Z3335,Z4073⟩⟩,⟨⟨(R u1 Z408 1),Z1402,Z2344,Z3724⟩,⟨(R u80 Z752 80),(R u128 (R u80 Z1651 80) 128),Z2696,Z3912⟩,⟨(R u18 Z981 18),(R u98 Z1936 98),Z3001,Z4011⟩,⟨Z1210,(R u98 Z2148 98),Z3463,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4139,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,(R (R Z1285 u73 73) u81 81),(R (R Z2222 u111 111) u123 123),Z3543⟩,⟨Z528,Z1441,Z2488,Z3794⟩,⟨(R u80 Z822 80),(R Z1770 u3 3),(R u117 Z2789 117),(R Z3939 u126 126)⟩,⟨(R (R Z1070 u69 69) u81 81),Z2016,(R u63 (R u61 Z3128 61) 63),Z4038⟩⟩,⟨⟨⟨Z289,Z4162,Z289,Z289⟩,(R u82 Z1325 82),Z2253,Z3619⟩,⟨Z615,Z1500,Z2604,Z3858⟩,⟨(R u82 Z906 82),(R u34 Z1810 34),(R u128 Z2905 128),Z3959⟩,⟨(R u82 Z1119 82),Z2047,(R u128 (R u127 Z3298 127) 128),Z4058⟩⟩,⟨⟨Z334,(R (R Z1389 u95 95) u123 123),(R u109 Z2309 109),Z3683⟩,⟨(R Z694 u16 16),Z1534,Z2656,Z3881⟩,⟨Z950,(R u117 (R u109 Z1886 109) 117),(R (R Z2961 u123 123) u125 125),Z3979⟩,⟨(R (R Z1181 u95 95) u119 119),(R u109 Z2096 109),Z3359,(R Z4078 u126 126)⟩⟩,⟨⟨(R u1 Z417 1),Z1407,(R u109 Z2357 109),Z3759⟩,⟨(R u80 Z806 80),(R u34 (R u1 Z1668 1) 34),(R u117 Z2733 117),(R Z3917 u126 126)⟩,⟨(R u82 Z997 82),(R u98 Z1948 98),Z3086,Z4018⟩,⟨Z1214,(R u98 Z2157 98),Z3488,Z4111⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4117,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1224,Z2174,Z3496⟩,⟨(R u1 Z426 1),Z1423,Z2435,Z3764⟩,⟨(R u80 Z811 80),(R u98 Z1736 98),(R (R (R u117 Z2750 117) u119 119) u125 125),Z3924⟩,⟨(R u82 Z1009 82),(R (R Z1979 u47 47) u55 55),(R (R Z3094 u59 59) u64 64),Z4025⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4146,(R u67 Z176 67),(R u67 Z176 67)⟩,(R u18 Z1297 18),Z2229,Z3575⟩,⟨(R u67 Z546 67),(R u61 Z1456 61),(R u34 (R u18 Z2551 18) 34),Z3817⟩,⟨(R u80 Z827 80),(R u67 Z1782 67),Z2875,Z3945⟩,⟨(R u18 Z1083 18),Z2025,(R u61 Z3184 61),Z4044⟩⟩,⟨⟨⟨Z302,(R Z4167 u126 126),Z302,Z302⟩,Z1341,Z2258,Z3637⟩,⟨Z630,Z1510,Z2623,Z3864⟩,⟨(R u82 Z914 82),(R u98 Z1827 98),(R u61 Z2919 61),Z3965⟩,⟨Z1135,Z2056,Z3318,(R Z4064 u126 126)⟩⟩,⟨⟨Z346,Z1394,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3703⟩,⟨Z735,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2673,Z3901⟩,⟨Z961,(R u34 Z1911 34),Z2969,Z3987⟩,⟨Z1189,(R u34 Z2125 34),Z3434,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4122,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,Z1239,(R (R Z2195 u47 47) u59 59),Z3521⟩,⟨Z513,Z1427,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3774⟩,⟨(R u80 Z815 80),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2767,Z3929⟩,⟨Z1023,(R (R Z2005 u111 111) u119 119),(R u128 Z3110 128),Z4030⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4150,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1305 18),Z2235,Z3602⟩,⟨(R u67 Z556 67),(R u61 Z1467 61),(R u98 (R u82 Z2577 82) 98),Z3829⟩,⟨(R u18 (R u1 Z838 1) 18),(R u67 Z1792 67),(R (R Z2884 u55 55) u64 64),Z3950⟩,⟨(R u18 Z1094 18),Z2040,Z3195,(R Z4049 u126 126)⟩⟩,⟨⟨Z314,(R (R Z1366 u31 31) u59 59),Z2266,Z3645⟩,⟨(R u109 Z654 109),Z1515,(R (R Z2645 u119 119) u123 123),Z3870⟩,⟨Z924,(R u98 Z1839 98),Z2932,Z3970⟩,⟨(R (R Z1154 u31 31) u55 55),Z2063,Z3327,Z4070⟩⟩,⟨⟨(R Z378 u16 16),Z1399,Z2341,Z3719⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u128 Z1645 128),Z2681,Z3906⟩,⟨(R u18 Z971 18),(R u34 Z1922 34),Z2990,Z3999⟩,⟨Z1197,(R u34 Z2132 34),Z3458,(R Z4101 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4135,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,Z1268,(R (R Z2219 u111 111) u123 123),Z3539⟩,⟨Z522,Z1436,(R u128 (R u80 Z2477 80) 128),Z3791⟩,⟨(R u80 Z819 80),Z1754,(R Z2778 u53 53),Z3936⟩,⟨(R u117 Z1053 117),Z2011,Z3117,Z4034⟩⟩,⟨⟨⟨Z262,Z4155,Z262,Z262⟩,(R u82 Z1319 82),Z2242,Z3616⟩,⟨(R Z588 u16 16),(R (R Z1496 u95 95) u125 125),Z2594,Z3842⟩,⟨(R u18 Z894 18),(R u34 Z1801 34),(R u128 Z2900 128),Z3955⟩,⟨(R u82 Z1109 82),Z2044,(R u128 (R u127 Z3295 127) 128),Z4054⟩⟩,⟨⟨(R u67 Z331 67),Z1375,Z2271,Z3670⟩,⟨Z677,Z1528,Z2653,Z3874⟩,⟨(R Z941 u3 3),(R (R Z1877 u45 45) u53 53),Z2958,Z3975⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2089 u45 45),Z3337,Z4075⟩⟩,⟨⟨(R u1 Z411 1),Z1403,Z2345,Z3745⟩,⟨(R (R Z776 u95 95) u111 111),(R u128 (R u80 Z1652 80) 128),Z2697,Z3914⟩,⟨(R u18 Z982 18),(R u98 Z1937 98),(R Z3017 u126 126),Z4013⟩,⟨Z1211,(R u98 Z2151 98),Z3464,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),(R Z4140 u126 126),(R u67 Z139 67),(R u67 Z139 67)⟩,(R (R Z1286 u73 73) u81 81),Z2223,Z3559⟩,⟨Z531,Z1442,(R Z2511 u53 53),Z3799⟩,⟨(R u80 Z823 80),Z1777,Z2795,Z3940⟩,⟨Z1076,Z2017,(R u63 (R u61 Z3137 61) 63),Z4039⟩⟩,⟨⟨⟨Z293,Z4163,Z293,Z293⟩,(R u82 Z1329 82),Z2254,Z3620⟩,⟨Z618,Z1501,(R (R Z2615 u55 55) u59 59),Z3860⟩,⟨(R u82 Z907 82),(R u34 Z1811 34),(R Z2908 u119 119),(R Z3960 u126 126)⟩,⟨(R u82 Z1120 82),Z2052,(R u128 (R u127 Z3299 127) 128),Z4059⟩⟩,⟨⟨Z336,(R (R Z1390 u95 95) u123 123),(R u109 Z2311 109),Z3684⟩,⟨(R Z695 u16 16),(R Z1552 u126 126),Z2664,Z3895⟩,⟨(R u67 Z951 67),(R u117 (R u109 Z1892 109) 117),(R (R Z2964 u123 123) u125 125),(R Z3980 u126 126)⟩,⟨Z1182,(R u109 Z2102 109),Z3395,Z4079⟩⟩,⟨⟨(R u1 Z420 1),Z1411,(R u109 Z2359 109),Z3760⟩,⟨(R u80 Z807 80),(R u34 (R u1 Z1669 1) 34),(R u117 Z2736 117),Z3918⟩,⟨(R u82 Z998 82),(R u98 Z1950 98),Z3087,Z4019⟩,⟨Z1215,(R u98 Z2160 98),Z3489,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4118,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,Z1227,Z2179,Z3498⟩,⟨(R Z484 u2 2),Z1424,Z2446,Z3765⟩,⟨(R u80 Z812 80),(R u98 Z1737 98),(R (R u117 Z2751 117) u125 125),Z3925⟩,⟨(R u82 Z1011 82),(R (R Z1982 u47 47) u55 55),(R (R Z3096 u59 59) u64 64),Z4026⟩⟩,⟨⟨⟨Z184,Z4147,Z184,Z184⟩,(R u18 Z1299 18),Z2230,Z3577⟩,⟨(R u67 Z547 67),(R u61 Z1457 61),(R u34 (R u18 Z2557 18) 34),Z3823⟩,⟨(R u80 Z829 80),Z1789,(R (R Z2880 u55 55) u64 64),Z3946⟩,⟨(R u18 Z1087 18),Z2028,(R u61 Z3185 61),Z4046⟩⟩,⟨⟨Z308,Z1349,Z2259,Z3639⟩,⟨Z632,Z1512,Z2624,Z3865⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1828 98),Z2922,Z3966⟩,⟨(R Z1150 u31 31),Z2059,Z3321,Z4065⟩⟩,⟨⟨(R Z350 u69 69),Z1395,(R (R u109 Z2327 109) u125 125),Z3704⟩,⟨(R (R Z745 u16 16) u31 31),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2678,Z3902⟩,⟨(R u67 Z962 67),(R u34 Z1912 34),Z2977,Z3989⟩,⟨Z1190,(R u34 Z2126 34),Z3439,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R Z4123 u126 126),(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,Z1260,(R (R Z2196 u47 47) u59 59),Z3524⟩,⟨Z515,Z1428,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3784⟩,⟨(R u80 Z816 80),Z1746,Z2768,Z3931⟩,⟨Z1026,(R (R Z2008 u111 111) u119 119),(R u128 Z3114 128),Z4031⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4151 u126 126),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1306 18),Z2236,Z3613⟩,⟨Z557,Z1481,(R u98 (R u82 Z2583 82) 98),Z3830⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1793 u97 97),(R Z2885 u64 64),Z3952⟩,⟨(R u82 Z1103 82),Z2041,Z3196,Z4050⟩⟩,⟨⟨Z315,(R (R Z1367 u31 31) u59 59),Z2268,Z3661⟩,⟨(R u109 Z660 109),Z1516,(R (R Z2646 u119 119) u123 123),Z3871⟩,⟨Z926,(R u98 Z1841 98),Z2946,Z3972⟩,⟨(R (R Z1155 u31 31) u55 55),Z2064,Z3328,Z4071⟩⟩,⟨⟨(R u80 Z387 80),Z1400,Z2342,Z3721⟩,⟨(R (R Z750 u31 31) u47 47),(R u128 Z1647 128),Z2682,Z3907⟩,⟨(R u18 Z972 18),Z1929,Z2994,Z4005⟩,⟨Z1200,(R u34 Z2134 34),Z3460,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4137,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,Z1274,(R Z2220 u123 123),Z3540⟩,⟨Z524,Z1439,(R u128 (R u80 Z2480 80) 128),Z3792⟩,⟨(R u80 Z820 80),Z1763,(R u117 Z2782 117),Z3937⟩,⟨(R u117 Z1058 117),Z2013,(R Z3121 u123 123),Z4035⟩⟩,⟨⟨⟨Z263,Z4156,Z263,Z263⟩,(R u82 Z1322 82),Z2250,Z3617⟩,⟨(R Z590 u16 16),(R (R Z1497 u95 95) u125 125),Z2597,Z3848⟩,⟨(R u18 Z896 18),(R u34 Z1802 34),(R u128 Z2902 128),Z3957⟩,⟨(R u82 Z1113 82),Z2045,(R u128 (R u127 Z3296 127) 128),Z4056⟩⟩,⟨⟨(R u67 Z332 67),Z1381,Z2275,Z3675⟩,⟨Z680,Z1529,Z2654,Z3875⟩,⟨Z948,(R u109 Z1880 109),(R (R Z2959 u123 123) u125 125),Z3977⟩,⟨(R (R Z1179 u95 95) u119 119),(R u109 Z2091 109),Z3339,Z4076⟩⟩,⟨⟨(R u1 Z414 1),Z1404,(R Z2354 u45 45),Z3756⟩,⟨(R u80 Z804 80),(R u34 (R u1 Z1663 1) 34),Z2699,Z3915⟩,⟨(R u18 Z983 18),(R u98 Z1942 98),Z3071,(R Z4015 u126 126)⟩,⟨Z1212,(R u98 Z2152 98),Z3465,Z4108⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4141,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,Z1288,Z2224,Z3560⟩,⟨(R u67 Z543 67),Z1446,(R Z2513 u53 53),Z3800⟩,⟨(R u80 Z824 80),(R u67 Z1779 67),(R Z2805 u126 126),Z3941⟩,⟨(R u18 Z1077 18),Z2019,(R u61 (R (R Z3149 u45 45) u53 53) 61),Z4041⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z4164 u126 126),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u82 Z1331 82),Z2255,Z3632⟩,⟨Z619,Z1502,(R (R Z2616 u55 55) u59 59),Z3861⟩,⟨(R u82 Z909 82),(R u34 Z1813 34),Z2912,Z3961⟩,⟨(R u82 Z1121 82),Z2053,(R u128 (R u127 Z3300 127) 128),Z4061⟩⟩,⟨⟨(R u67 Z343 67),(R Z1391 u123 123),(R u109 Z2320 109),Z3686⟩,⟨(R u80 Z698 80),Z1606,Z2665,Z3896⟩,⟨Z952,Z1905,Z2965,Z3981⟩,⟨Z1184,(R (R Z2114 u73 73) u97 97),Z3397,Z4081⟩⟩,⟨⟨(R u1 Z421 1),Z1412,(R u109 Z2362 109),Z3761⟩,⟨(R u80 Z808 80),(R u34 Z1723 34),(R u117 Z2745 117),Z3919⟩,⟨(R u82 Z1000 82),Z1955,Z3091,Z4020⟩,⟨Z1216,(R u98 Z2161 98),Z3491,(R Z4113 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4120,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,Z1234,(R (R Z2191 u47 47) u59 59),Z3505⟩,⟨(R (R Z510 u66 66) u73 73),Z1425,(R (R Z2456 u47 47) u64 64),Z3771⟩,⟨(R u80 Z813 80),(R u98 Z1739 98),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3926⟩,⟨(R u82 Z1012 82),(R (R Z1983 u47 47) u55 55),(R u128 Z3108 128),Z4027⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4148,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1302 18),Z2231,Z3578⟩,⟨Z548,(R u61 Z1465 61),(R u34 (R u18 Z2560 18) 34),Z3826⟩,⟨(R u18 (R u1 Z833 1) 18),(R u67 Z1790 67),(R (R Z2881 u55 55) u64 64),Z3947⟩,⟨(R u18 Z1088 18),Z2031,(R u61 Z3186 61),Z4047⟩⟩,⟨⟨Z309,(R (R Z1363 u31 31) u59 59),Z2261,Z3641⟩,⟨(R Z643 u45 45),Z1513,(R (R Z2641 u119 119) u123 123),Z3866⟩,⟨Z917,(R u98 Z1836 98),(R u61 Z2930 61),Z3967⟩,⟨(R (R Z1151 u31 31) u55 55),Z2061,Z3324,Z4067⟩⟩,⟨⟨Z353,Z1397,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3706⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2679,Z3903⟩,⟨(R u67 Z963 67),(R u34 Z1917 34),Z2978,Z3993⟩,⟨Z1191,(R u34 Z2128 34),Z3445,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4133,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,Z1262,(R (R Z2217 u111 111) u123 123),Z3525⟩,⟨Z518,Z1429,(R u128 Z2473 128),Z3787⟩,⟨(R u80 Z817 80),Z1751,Z2773,Z3933⟩,⟨(R Z1048 u53 53),(R (R Z2009 u111 111) u119 119),(R u128 Z3115 128),Z4032⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4152 u126 126),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1308 18),Z2240,Z3614⟩,⟨(R u67 Z558 67),Z1490,(R u98 (R u82 Z2586 82) 98),Z3831⟩,⟨(R u18 Z890 18),Z1799,(R u128 Z2896 128),Z3953⟩,⟨(R u82 Z1107 82),Z2042,Z3197,Z4051⟩⟩,⟨⟨Z316,Z1369,Z2269,Z3665⟩,⟨(R (R Z665 u69 69) u73 73),Z1525,Z2647,Z3872⟩,⟨Z935,Z1850,Z2947,Z3973⟩,⟨Z1156,Z2067,Z3333,Z4072⟩⟩,⟨⟨Z402,Z1401,Z2343,Z3722⟩,⟨(R u80 Z751 80),(R u128 (R u80 Z1648 80) 128),Z2695,Z3909⟩,⟨(R u18 Z973 18),(R u98 Z1932 98),Z2995,Z4009⟩,⟨Z1202,(R u98 Z2145 98),Z3462,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4138,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,(R (R Z1282 u73 73) u81 81),(R (R Z2221 u111 111) u123 123),Z3542⟩,⟨Z525,Z1440,(R u128 (R u80 Z2481 80) 128),Z3793⟩,⟨(R u80 Z821 80),(R Z1768 u3 3),(R u117 Z2783 117),Z3938⟩,⟨(R u117 Z1064 117),Z2014,(R u63 (R u61 Z3125 61) 63),Z4036⟩⟩,⟨⟨⟨Z287,(R Z4157 u126 126),Z287,Z287⟩,(R u82 Z1323 82),Z2252,Z3618⟩,⟨(R u80 Z610 80),(R (R Z1499 u95 95) u125 125),Z2598,Z3854⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1803 34),(R u128 Z2903 128),Z3958⟩,⟨(R u82 Z1115 82),Z2046,(R u128 (R u127 Z3297 127) 128),Z4057⟩⟩,⟨⟨(R u67 Z333 67),(R Z1388 u95 95),(R u109 Z2307 109),Z3680⟩,⟨Z690,Z1532,Z2655,Z3878⟩,⟨(R u67 Z949 67),(R u117 Z1881 117),(R (R Z2960 u123 123) u125 125),Z3978⟩,⟨(R (R Z1180 u95 95) u119 119),Z2093,Z3341,Z4077⟩⟩,⟨⟨(R u1 Z415 1),Z1406,(R u109 Z2356 109),Z3758⟩,⟨(R u80 Z805 80),(R u34 (R u1 Z1666 1) 34),(R u117 Z2732 117),Z3916⟩,⟨(R u18 Z985 18),(R u98 Z1943 98),Z3085,Z4017⟩,⟨Z1213,(R u98 Z2154 98),Z3467,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z4142,(R u67 Z172 67),(R u67 Z172 67)⟩,(R u18 Z1290 18),Z2226,Z3561⟩,⟨Z544,Z1447,(R u117 Z2525 117),Z3813⟩,⟨(R u80 Z825 80),Z1780,Z2859,Z3943⟩,⟨(R u18 Z1081 18),Z2020,(R u61 Z3182 61),Z4042⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4165,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u82 Z1332 82),Z2256,Z3633⟩,⟨Z620,Z1503,(R (R Z2619 u55 55) u59 59),Z3862⟩,⟨(R u82 Z910 82),(R u34 Z1814 34),(R u61 Z2917 61),Z3963⟩,⟨Z1126,Z2054,(R u128 (R Z3316 u126 126) 128),Z4062⟩⟩,⟨⟨(R u67 Z344 67),(R (R Z1392 u95 95) u123 123),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3688⟩,⟨Z704,Z1617,Z2670,Z3897⟩,⟨(R u67 Z953 67),(R u34 Z1906 34),Z2966,Z3983⟩,⟨Z1186,Z2117,Z3399,Z4085⟩⟩,⟨⟨(R u1 Z423 1),Z1413,(R u109 Z2364 109),Z3762⟩,⟨(R u80 Z809 80),(R u34 (R Z1729 u2 2) 34),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3922⟩,⟨(R u82 Z1007 82),Z1958,(R (R Z3092 u59 59) u64 64),Z4022⟩,⟨Z1217,(R u98 Z2163 98),Z3493,Z4115⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
