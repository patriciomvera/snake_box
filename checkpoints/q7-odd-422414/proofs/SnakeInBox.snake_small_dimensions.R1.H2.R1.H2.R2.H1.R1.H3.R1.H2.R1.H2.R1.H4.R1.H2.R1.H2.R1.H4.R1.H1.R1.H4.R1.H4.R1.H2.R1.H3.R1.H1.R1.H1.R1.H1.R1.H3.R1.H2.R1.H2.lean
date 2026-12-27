import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2575820 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 128654538260526) (lf 155655) (lf 155655)) (lf 1417385) (lf 1646729) (lf 1684412238985478198)) (node (node (lf 43432789794827) (lf 16644595832) (lf 43432789794827) (lf 43432789794827)) (lf 12685025453) (lf 123709085524113) (lf 3457327)) (node (lf 31337759285257) (lf 4094107701) (lf 139103322218701) (lf 3506545)) (node (lf 1288047087694594062) (lf 68723839311901) (lf 62129722712141) (lf 113260167282716))) (node (node (node (lf 4764852231) (lf 131953610063926) (lf 4764852231) (lf 4764852231)) (lf 100617059360903) (lf 120410416439435) (lf 139104664395965)) (node (node (lf 7600842271574581174410) (lf 14630568026) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 1450033) (lf 16443482325) (lf 3440961)) (node (lf 32437539397643) (lf 1515577) (lf 193520556703776) (lf 83572547584016)) (node (lf 35736342749209) (lf 139100905971869) (lf 9298226494919463764140) (lf 13087522846))) (node (node (node (lf 2885804043) (lf 136351925076026) (lf 2885804043) (lf 2885804043)) (lf 12416524425) (lf 14027432077) (lf 3293449)) (node (node (lf 3422773267) (lf 15705350250) (lf 3422773267) (lf 3422773267)) (lf 106114751783081) (lf 1117015867118911640) (lf 3490127)) (node (lf 102814874558603) (lf 136902151184565) (lf 2007269) (lf 133050571571216)) (node (lf 106113677910173) (lf 106115288670369) (lf 132507057856721) (lf 12483584058))) (node (node (node (lf 9887797121271134789642) (lf 13826023502) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 129205167055019) (lf 53331750412305) (lf 3522847)) (node (node (lf 10671562899) (lf 136355146301546) (lf 10671562899) (lf 10671562899)) (lf 63225878437907) (lf 68725987057755) (lf 3211625)) (node (lf 51131384569877) (lf 846779546229620890) (lf 136905372803241) (lf 10201374744)) (node (lf 8264866511433774596240) (lf 1745091) (lf 136905641320629) (lf 16241279011)))) (node (node (node (node (lf 1204359) (lf 138550143057966) (lf 1204359) (lf 1204359)) (lf 1876141) (lf 58829979623499) (lf 8121032761)) (node (node (lf 87420906365067) (lf 123159127523406) (lf 87420906365067) (lf 87420906365067)) (lf 15906349229) (lf 8265082710607389065360) (lf 3309875)) (node (lf 10268876937) (lf 12685058227) (lf 139103053652125) (lf 3342711)) (node (lf 157232243359758) (lf 106115557187741) (lf 110016382146554406048989228) (lf 10469818396))) (node (node (node (lf 1368199) (lf 105565599039546) (lf 1368199) (lf 1368199)) (lf 3288670247) (lf 8634004080183119200394) (lf 139104060407996)) (node (node (lf 82209907429036952849072136) (lf 136354072559706) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 26941189333009) (lf 1745049) (lf 3547567)) (node (lf 32437673615371) (lf 66524816023605) (lf 1859683) (lf 95667175669776)) (node (lf 53330676293663) (lf 9298010295745849426076) (lf 1925327) (lf 10604027934))) (node (node (node (lf 10403029131) (lf 113262583201856) (lf 10403029131) (lf 10403029131)) (lf 58827026571307) (lf 8707854109071898132620) (lf 3522833)) (node (node (lf 1269907) (lf 16242221170) (lf 1269907) (lf 1269907)) (lf 132504104607919) (lf 1558296054712647706) (lf 3473755)) (node (lf 120407194820755) (lf 9150418326558640242840) (lf 6913024071) (lf 86871619387416)) (node (lf 123705863954577) (lf 106115489988768) (lf 7718330451) (lf 1597603))) (node (node (node (lf 95118293049483) (lf 15033983072) (lf 95118293049483) (lf 95118293049483)) (lf 8633913990596238000266) (lf 62128917192777) (lf 3260709)) (node (node (lf 1302681) (lf 138554572243056) (lf 1302681) (lf 1302681)) (lf 133602945179827) (lf 53332555767837) (lf 3457387)) (node (lf 121506840682651) (lf 102816283967642) (lf 1925227) (lf 131951596797976)) (node (lf 352291) (lf 1876173) (lf 139104933028021) (lf 16912449571)))) (node (node (node (node (lf 1335435) (lf 13087719478) (lf 1335435) (lf 1335435)) (lf 56628003282983) (lf 99740291179273090748661770) (lf 16712114361)) (node (node (lf 96216999387271) (lf 128656685744206) (lf 96216999387271) (lf 96216999387271)) (lf 1360113478899417126) (lf 63228026183699) (lf 3359035)) (node (lf 1515673) (lf 16443220149) (lf 9298167940976811278492) (lf 3219847)) (node (lf 10671579279) (lf 103916399599773) (lf 139104127639757) (lf 138548935098396))) (node (node (node (lf 9740205152083120300038) (lf 119859250413626) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 3288670217) (lf 6241787981) (lf 3293443)) (node (node (lf 114910844690577) (lf 15033221216) (lf 114910844690577) (lf 114910844690577)) (lf 62125695688721) (lf 2040009) (lf 3342661)) (node (lf 50031738707979) (lf 94300641405253634983526424) (lf 1089996469384528034) (lf 9664225296)) (node (lf 35736342732817) (lf 35738221944865) (lf 1974385) (lf 131951999451166))) (node (node (node (lf 13624270987) (lf 15369502784) (lf 13624270987) (lf 13624270987)) (lf 90068884478223274941366282) (lf 1504246261309030414) (lf 3375389)) (node (node (lf 15944596496403) (lf 16913309820) (lf 15944596496403) (lf 15944596496403)) (lf 132503030833297) (lf 14765744330) (lf 3375457)) (node (lf 120409073868947) (lf 1414163272303001642) (lf 1908841) (lf 100065759117336)) (node (lf 123705863938201) (lf 614467) (lf 16376553650) (lf 15033172003))) (node (node (node (lf 112710479126669) (lf 1597542) (lf 112710479126669) (lf 112710479126669)) (lf 4094009387) (lf 123709085573321) (lf 3211559)) (node (lf 1302675) (lf 133602945163411) (lf 139103322218715) (lf 3244397)) (node (lf 103914386137229) (lf 35738222026781) (lf 1630362445917274154) (lf 86871887822876)) (node (lf 1400995) (lf 56630151012359) (lf 9298262528114529304756) (lf 105564793733166)))) (node (node (node (node (lf 873787397950750854) (lf 12214640694) (lf 873787397950750854) (lf 873787397950750854)) (lf 88859811120682653817520134) (lf 129207314784459) (lf 1711436585663037500)) (node (node (lf 113810124955787) (lf 138552290541646) (lf 113810124955787) (lf 113810124955787)) (lf 11879702699) (lf 6241820693) (lf 3277117)) (node (lf 17044376608787) (lf 1396146674501828646) (lf 193520556802128) (lf 3473789)) (node (lf 18144022470673) (lf 139101174472885) (lf 132507057627309) (lf 100066161770526))) (node (node (node (lf 900803498022609030) (lf 12483084346) (lf 900803498022609030) (lf 900803498022609030)) (lf 15637749927) (lf 14832738507) (lf 3482023)) (node (node (lf 7674638256168252850316) (lf 136354475212896) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62125695639569) (lf 15101239449) (lf 3293515)) (node (lf 102815008792731) (lf 106115288719513) (lf 958565) (lf 123154966773776)) (node (lf 53328528744465) (lf 1441187618644951072) (lf 1657386792259289136) (lf 11678277678))) (node (node (node (lf 7453250302387237781643) (lf 133053792796736) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 102815948431499) (lf 53331750412365) (lf 3408159)) (node (node (lf 86321931657363) (lf 16643981414) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607889) (lf 14698496154) (lf 3514795)) (node (lf 8043618172539944263826) (lf 103916399648939) (lf 66528037642313) (lf 13087473688)) (node (lf 106113677861009) (lf 1859779) (lf 68727597867061) (lf 1335398))) (node (node (node (lf 25840603766799) (lf 16107724912) (lf 25840603766799) (lf 25840603766799)) (lf 7315365933) (lf 132506252353741) (lf 3244331)) (node (lf 1499295) (lf 8929061900174174208146) (lf 121510733389981) (lf 3408241)) (node (lf 8117414155484147122316) (lf 68723570860077) (lf 15772442795) (lf 102265050841116)) (node (lf 10773348927599370633250) (lf 12101532530700077023240) (lf 991287) (lf 119858445107246))))) (node (node (node (node (node (lf 155659) (lf 131953073193006) (lf 155659) (lf 155659)) (lf 1482921) (lf 15638012041) (lf 2039929)) (node (node (lf 25840603750407) (lf 16912449603) (lf 25840603750407) (lf 25840603750407)) (lf 11879686285) (lf 132505178546321) (lf 3506479)) (node (lf 1261025489527668744) (lf 7852204085) (lf 123709890863261) (lf 3539313)) (node (lf 157232310509594) (lf 95509714816837451367415836) (lf 62129722712109) (lf 119857237147676))) (node (node (node (lf 9597689991) (lf 133053121708086) (lf 9597689991) (lf 9597689991)) (lf 783718705347707014) (lf 129207314768011) (lf 139104597410012)) (node (node (lf 7600842271574581174406) (lf 128657491050586) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 35737416622125) (lf 14832803989) (lf 3473729)) (node (lf 50031738724379) (lf 35737953558553) (lf 15101304993) (lf 85771570872336)) (node (lf 53328528793625) (lf 139100905906333) (lf 1974507) (lf 113260301500446))) (node (node (node (lf 5033287691) (lf 138550948364346) (lf 5033287691) (lf 5033287691)) (lf 15637749897) (lf 15906611405) (lf 3195149)) (node (node (lf 5570256915) (lf 16107044965) (lf 5570256915) (lf 5570256915)) (lf 97318524493969) (lf 1794139) (lf 3342675)) (node (lf 120407060603019) (lf 106115288604825) (lf 7047274595) (lf 136349106503696)) (node (lf 123705863954589) (lf 869298094524989600) (lf 1085497268139327664) (lf 12885426211))) (node (node (node (lf 86321394720907) (lf 14630469699) (lf 86321394720907) (lf 86321394720907)) (lf 129205167022219) (lf 62127843434513) (lf 3178789)) (node (node (lf 1253523) (lf 138554169589866) (lf 1253523) (lf 1253523)) (lf 92487031301390908245950482) (lf 53332555816989) (lf 3309929)) (node (lf 85837127663781805736280084) (lf 103366643826858) (lf 136904835670185) (lf 15369175064)) (node (lf 8265006124671624773784) (lf 1679561) (lf 139104664576213) (lf 16241680498)))) (node (node (node (node (lf 1335431) (lf 102266795671606) (lf 1335431) (lf 1335431)) (lf 1876149) (lf 58829979639883) (lf 1693419988130267192)) (node (node (lf 96216999387275) (lf 13825253454) (lf 96216999387275) (lf 96216999387275)) (lf 8707709976289488486540) (lf 8855446076609906966672) (lf 3326259)) (node (lf 1319065) (lf 16443154611) (lf 9298167940976811344076) (lf 3424633)) (node (lf 10805829787) (lf 139101174472891) (lf 110016824868412175078228012) (lf 131951865233436))) (node (node (node (lf 1122313) (lf 12482797626) (lf 1122313) (lf 1122313)) (lf 3825541159) (lf 8634058123378647646346) (lf 3162371)) (node (node (lf 97317584773263) (lf 138553095848026) (lf 97317584773263) (lf 97317584773263)) (lf 62125695688745) (lf 1843401) (lf 3178821)) (node (lf 50029859659787) (lf 35737953443865) (lf 63229100089443) (lf 100065222246416)) (node (lf 18143888220177) (lf 9298023808193998979228) (lf 1925295) (lf 15369224222))) (node (node (node (lf 11476770955) (lf 119859653066816) (lf 11476770955) (lf 11476770955)) (lf 58827831877675) (lf 1695823) (lf 3424537)) (node (node (lf 1466515) (lf 16643981413) (lf 1466515) (lf 1466515)) (lf 132503030849681) (lf 1558296054712582170) (lf 3490139)) (node (lf 102815008776331) (lf 9150449853405299277976) (lf 6913024039) (lf 10200834072)) (node (lf 123708011454623) (lf 106115221553312) (lf 134706483716275) (lf 13825761358))) (node (node (node (lf 112710479093899) (lf 1597541) (lf 112710479093899) (lf 112710479093899)) (lf 8633913991695749628042) (lf 62128917192721) (lf 3309861)) (node (node (lf 1253511) (lf 136355683172466) (lf 1253511) (lf 1253511)) (lf 133603213615283) (lf 68725987057741) (lf 3506539)) (node (lf 121508719730843) (lf 1548349) (lf 58830516477995) (lf 133051108442136)) (node (lf 417827) (lf 1876181) (lf 139104664330421) (lf 16912769148)))) (node (node (node (node (lf 1597579) (lf 113261912113206) (lf 1597579) (lf 1597579)) (lf 56628540203047) (lf 99740291233316286277107722) (lf 136905574121656)) (node (node (lf 96217938927759) (lf 131955220676686) (lf 96217938927759) (lf 96217938927759)) (lf 1360113478899417102) (lf 12470512450370236071954) (lf 3391803)) (node (lf 101715094446217) (lf 1499191) (lf 9298154428528259072156) (lf 3375485)) (node (lf 87971601793166) (lf 139100906021037) (lf 139104127639725) (lf 10603487262))) (node (node (node (lf 84122371432583) (lf 123157785346106) (lf 84122371432583) (lf 84122371432583)) (lf 11879653543) (lf 7315529805) (lf 3326211)) (node (node (lf 6493974569610265067656) (lf 128657893703776) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446957) (lf 1646745) (lf 3342663)) (node (lf 85231410240267290920763402) (lf 106115288719541) (lf 827491) (lf 13087408144)) (node (lf 53328528777233) (lf 1441187618913452080) (lf 1657386792527921232) (lf 133051511095326))) (node (node (node (lf 11476885643) (lf 12885737536) (lf 11476885643) (lf 11476885643)) (lf 90068884532266470469812234) (lf 1504245711217672206) (lf 3391773)) (node (node (lf 46730922074131) (lf 15704342630) (lf 46730922074131) (lf 46730922074131)) (lf 106114751733905) (lf 14765744282) (lf 3408225)) (node (lf 120409073868939) (lf 1414163272303001626) (lf 66528037642343) (lf 102264782405656)) (node (lf 106113677893777) (lf 680003) (lf 134156727894194) (lf 15033720928))) (node (node (node (lf 774704907479523466) (lf 15704342595) (lf 774704907479523466) (lf 774704907479523466)) (lf 7315234859) (lf 114912858284177) (lf 3309863)) (node (lf 1499283) (lf 133603213598867) (lf 139103053766869) (lf 3342701)) (node (lf 6936696433977169445004) (lf 68723839311931) (lf 1630361895557480490) (lf 10940022812)) (node (lf 1466531) (lf 12027736542807803314182) (lf 9298276040562678857908) (lf 11677491246)))) (node (node (node (node (lf 1105927) (lf 15369420854) (lf 1105927) (lf 1105927)) (lf 100617059377319) (lf 120410282221707) (lf 1711436585662906428)) (node (node (lf 113811198697611) (lf 123159932829786) (lf 113811198697611) (lf 113811198697611)) (lf 11879702695) (lf 1810645) (lf 3350935)) (node (lf 32437673631771) (lf 12416639155) (lf 1585320401323032608) (lf 3506557)) (node (lf 35736342749213) (lf 106115557073053) (lf 139104127393965) (lf 102265185058846))) (node (node (node (lf 900812294652502150) (lf 128655343566906) (lf 900812294652502150) (lf 900812294652502150)) (lf 12416589993) (lf 15906480331) (lf 3514795)) (node (node (lf 7674638256168252833928) (lf 138553498501216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446929) (lf 16711950537) (lf 3359055)) (node (lf 120407194837147) (lf 136902151184567) (lf 1876195) (lf 9664512016)) (node (lf 53330676293657) (lf 106115557171377) (lf 16175177905) (lf 12214255651))) (node (node (node (lf 1155085) (lf 136352327729216) (lf 1155085) (lf 1155085)) (lf 129205167038635) (lf 53331750412361) (lf 3440927)) (node (node (lf 99516339658901) (lf 16912449638) (lf 99516339658901) (lf 99516339658901)) (lf 8855301943827497320616) (lf 1810525) (lf 3539297)) (node (lf 8043618172539944263818) (lf 103916399648923) (lf 66528037642281) (lf 113259898847256)) (node (lf 123705863905425) (lf 11953940565911115726914) (lf 112434528969722038816768052) (lf 15704809578))) (node (node (node (lf 43432789811215) (lf 16241279043) (lf 43432789811215) (lf 43432789811215)) (lf 11879686315) (lf 123709085556881) (lf 3309867)) (node (lf 1499271) (lf 3825639475) (lf 139103053766813) (lf 3441009)) (node (lf 8117414157133615890572) (lf 68723570860061) (lf 1062978719843958954) (lf 105563585773596)) (node (lf 1384611) (lf 1712329) (lf 942183) (lf 123156980039726))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133052584837166) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1876137) (lf 1663051) (lf 8121131113)) (node (node (lf 43432789794823) (lf 16913031292) (lf 43432789794823) (lf 43432789794823)) (lf 15906250925) (lf 132506252353681) (lf 3522863)) (node (lf 1261038684137005076) (lf 4094074901) (lf 139103322218653) (lf 3342709)) (node (lf 1288047087694594062) (lf 106115557187765) (lf 68726792478765) (lf 123155772080156))) (node (node (node (lf 11208302727) (lf 136351656640566) (lf 11208302727) (lf 11208302727)) (lf 819747502366670982) (lf 8634058124478226456770) (lf 139104597409980)) (node (node (lf 1187857) (lf 131956025983066) (lf 1187857) (lf 1187857)) (lf 26941189365777) (lf 1843413) (lf 3506497)) (node (lf 32437673615379) (lf 66524816023607) (lf 15101206689) (lf 86871082516496)) (node (lf 35736342749201) (lf 7084401006900703232156) (lf 1974479) (lf 119857371365406))) (node (node (node (lf 2885902347) (lf 12885450816) (lf 2885902347) (lf 2885902347)) (lf 8560118009301034123400) (lf 14832738445) (lf 3375377)) (node (node (lf 5570453523) (lf 16108003440) (lf 5570453523) (lf 5570453523)) (lf 132503030849705) (lf 51133398212635) (lf 3359067)) (node (lf 120409073885339) (lf 136902151184553) (lf 7047274567) (lf 138548129792016)) (node (lf 106113677910169) (lf 106115490054320) (lf 1990771) (lf 12886237248))) (node (node (node (lf 95117487743115) (lf 14631329882) (lf 95117487743115) (lf 95117487743115)) (lf 8633913991695816810658) (lf 62128917192781) (lf 3195173)) (node (node (lf 10671562887) (lf 133057014022256) (lf 10671562887) (lf 10671562887)) (lf 92487031319405306755432466) (lf 68725718605853) (lf 3359083)) (node (lf 85837127663781805736280076) (lf 103366643826842) (lf 1080992018976014504) (lf 10201382936)) (node (lf 8265006124671490523280) (lf 1745097) (lf 139104664576181) (lf 16643981347)))) (node (node (node (node (lf 1597575) (lf 105565330604086) (lf 1597575) (lf 1597575)) (lf 1026919682631073954) (lf 50033081278475) (lf 16712114409)) (node (node (lf 113809185431691) (lf 15369617486) (lf 113809185431691) (lf 113809185431691)) (lf 1433647) (lf 8855446076609906933904) (lf 3359031)) (node (lf 12416393353) (lf 12685090997) (lf 8265136760400524181660) (lf 3449251)) (node (lf 88521357615247) (lf 103916399665309) (lf 110016824881924623227781164) (lf 133051376877596))) (node (node (node (lf 13745036271623) (lf 13087752250) (lf 13745036271623) (lf 13745036271623)) (lf 7046766631) (lf 8634058124478159274122) (lf 3187075)) (node (node (lf 114910844559503) (lf 15033213024) (lf 114910844559503) (lf 114910844559503)) (lf 35737416622097) (lf 2040033) (lf 3227973)) (node (lf 50031738740763) (lf 66524816023593) (lf 106994141352965631956762658) (lf 102264245534736)) (node (lf 35736342732825) (lf 1581121) (lf 1695919) (lf 10604036126))) (node (node (node (lf 10403045515) (lf 123158187999296) (lf 10403045515) (lf 10403045515)) (lf 58827831894059) (lf 1504246261309063238) (lf 3522841)) (node (node (lf 12013756563) (lf 16644874360) (lf 12013756563) (lf 12013756563)) (lf 106114751766673) (lf 1558295504352788506) (lf 3539291)) (node (lf 120407194820747) (lf 1531963) (lf 6912794663) (lf 10939990040)) (node (lf 88521223381137) (lf 1597507) (lf 16376553698) (lf 14630469667))) (node (node (node (lf 112711552835723) (lf 1876163) (lf 112711552835723) (lf 112711552835723)) (lf 1417261) (lf 123709085573325) (lf 3326245)) (node (node (lf 1499289) (lf 138554706460786) (lf 1499289) (lf 1499289)) (lf 102816619585683) (lf 68725987057693) (lf 3539307)) (node (lf 103914654638221) (lf 35738222026805) (lf 1630362445917470794) (lf 136349643374616)) (node (lf 811043) (lf 1026937276964864194) (lf 9298276040563618513076) (lf 100067235512366)))) (node (node (node (node (lf 1335443) (lf 119858981978166) (lf 1335443) (lf 1335443)) (lf 56628003266567) (lf 120410416455883) (lf 2072701)) (node (node (lf 113810124972175) (lf 133054732320846) (lf 113810124972175) (lf 113810124972175)) (lf 1360113478899384334) (lf 7852433491) (lf 3506491)) (node (lf 12416393365) (lf 3825655859) (lf 9298167940976408625308) (lf 3391869)) (node (lf 1318945) (lf 139100906021021) (lf 139104396091597) (lf 10940039198))) (node (node (node (lf 92919001391241) (lf 12483076154) (lf 92919001391241) (lf 92919001391241)) (lf 12416524455) (lf 7315628109) (lf 3350935)) (node (node (lf 7674566190327676371080) (lf 131956428636256) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62125695672337) (lf 2039961) (lf 3375433)) (node (lf 87421711769747) (lf 136901614297269) (lf 860261) (lf 113259361976336)) (node (lf 53330676293661) (lf 1441187618913452064) (lf 1657386792527921200) (lf 136350046027806))) (node (node (node (lf 13624369291) (lf 128655746220096) (lf 13624369291) (lf 13624369291)) (lf 102816082665643) (lf 114363102478478) (lf 3522845)) (node (node (lf 29139004497941) (lf 16107044966) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607913) (lf 120960977551514) (lf 3473761)) (node (lf 6862900449933387776138) (lf 1414163272302936090) (lf 62129454243913) (lf 105563317338136)) (node (lf 123705863938193) (lf 811075) (lf 16309305522) (lf 1335397))) (node (node (node (lf 1171471) (lf 15705071722) (lf 1171471) (lf 1171471)) (lf 4094042157) (lf 132506252353743) (lf 3326247)) (node (lf 12282224775) (lf 6863008549520194945170) (lf 121510733455517) (lf 3285391)) (node (lf 8117288054694580748428) (lf 33539064504349) (lf 15906726115) (lf 95667980976156)) (node (lf 1859747) (lf 7047028807) (lf 991347) (lf 13087653934)))) (node (node (node (node (lf 1006706695) (lf 12214648886) (lf 1006706695) (lf 1006706695)) (lf 96218610196615) (lf 129206375243915) (lf 1711436585126035516)) (node (node (lf 6420178585566483398790) (lf 14630559834) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 11745452199) (lf 2007253) (lf 3375425)) (node (lf 50029859676187) (lf 12282388647) (lf 193520556802080) (lf 3539325)) (node (lf 53328528793629) (lf 139101174472877) (lf 9298240007368016167084) (lf 105563719991326))) (node (node (node (lf 1138699) (lf 131953878499386) (lf 1138699) (lf 1138699)) (lf 11879653513) (lf 14832771277) (lf 3547567)) (node (node (lf 1812111379) (lf 835685) (lf 1812111379) (lf 1812111379)) (lf 106114751783085) (lf 15101141145) (lf 3408207)) (node (lf 102814874558611) (lf 136901614297257) (lf 1908965) (lf 128652524994576)) (node (lf 53330676293649) (lf 106115557171361) (lf 16175145169) (lf 12215148598))) (node (node (node (lf 15944059559947) (lf 138551351017536) (lf 15944059559947) (lf 15944059559947)) (lf 129204227498123) (lf 62127843434569) (lf 3473695)) (node (node (lf 117108525703317) (lf 131957099724906) (lf 117108525703317) (lf 117108525703317)) (lf 8855234388183685070992) (lf 53332555817045) (lf 3342691)) (node (lf 1286173) (lf 103916399583387) (lf 108807751456828358694338600) (lf 119856968712216)) (node (lf 123708011454617) (lf 1646787) (lf 139104933028083) (lf 16107044899))) (node (node (node (lf 43433863553039) (lf 16241942642) (lf 43433863553039) (lf 43433863553039)) (lf 12684992683) (lf 132505178579089) (lf 3359023)) (node (lf 819742003801768070) (lf 4094074931) (lf 139103322218709) (lf 3457393)) (node (lf 1302559) (lf 68723839311925) (lf 1941613) (lf 10469531676)) (node (lf 1417379) (lf 15638077641) (lf 942135) (lf 15369355310))))) (node (node (node (node (node (lf 1138823) (lf 136351119769646) (lf 1138823) (lf 1138823)) (lf 1482925) (lf 50033081294923) (lf 8121131065)) (node (node (lf 43433863667727) (lf 119860592590926) (lf 43433863667727) (lf 43433863667727)) (lf 12684992653) (lf 8855446076609906966728) (lf 3162419)) (node (lf 1261038684137005064) (lf 12416622771) (lf 139103053717661) (lf 3252619)) (node (lf 157232310509582) (lf 106115557187757) (lf 68727060930605) (lf 15369207836))) (node (node (node (lf 1171591) (lf 138550679928886) (lf 1171591) (lf 1171591)) (lf 1384489) (lf 8043708269824413548682) (lf 139104597278908)) (node (node (lf 82209907429036952849072140) (lf 133055537627226) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 35737416622121) (lf 2040021) (lf 3522881)) (node (lf 50029859659795) (lf 35737953542169) (lf 123709823778976) (lf 10939924496)) (node (lf 53328528793617) (lf 9298023808194401697964) (lf 1974447) (lf 123155906297886))) (node (node (node (lf 9597722763) (lf 13087801408) (lf 9597722763) (lf 9597722763)) (lf 1400875) (lf 15906480269) (lf 3457297)) (node (node (lf 10403094675) (lf 16241279077) (lf 10403094675) (lf 10403094675)) (lf 106114751783057) (lf 1558296054712647754) (lf 3391835)) (node (lf 102815008776339) (lf 136902151184537) (lf 7047274535) (lf 85772107743256)) (node (lf 106113677910161) (lf 106115490054304) (lf 64329148424243) (lf 1335363))) (node (node (node (lf 112709673787531) (lf 15033172035) (lf 112709673787531) (lf 112709673787531)) (lf 8633859947400709554314) (lf 62127843418129) (lf 3227941)) (node (node (lf 12282224793) (lf 136355548954736) (lf 12282224793) (lf 12282224793)) (lf 102816619602099) (lf 68725987057749) (lf 3391851)) (node (lf 103914654638235) (lf 103366643761306) (lf 1117020815994978472) (lf 128653061865496)) (node (lf 319523) (lf 1745101) (lf 139104933028053) (lf 16644333688)))) (node (node (node (node (lf 1204363) (lf 12214362166) (lf 1204363) (lf 1204363)) (lf 1368103) (lf 99739700883462732043010058) (lf 136905641238713)) (node (node (lf 87420906365063) (lf 13825261646) (lf 87420906365063) (lf 87420906365063)) (lf 26941189349391) (lf 50033483997203) (lf 3211577)) (node (lf 1253513) (lf 16443187381) (lf 9298167940976811344028) (lf 3187075)) (node (lf 10805829775) (lf 139100906021045) (lf 139104396091627) (lf 136349911810076))) (node (node (node (lf 40133852274697) (lf 113262180548666) (lf 40133852274697) (lf 40133852274697)) (lf 3825606697) (lf 1679437) (lf 3227907)) (node (node (lf 114910844559501) (lf 15369764960) (lf 114910844559501) (lf 114910844559501)) (lf 62126769446959) (lf 1843353) (lf 3293509)) (node (lf 50031738707987) (lf 66524816023577) (lf 1053967672365564066) (lf 105562780467216)) (node (lf 53328528777241) (lf 35738222010417) (lf 131957100495022) (lf 128653464518686))) (node (node (node (lf 11476787339) (lf 12885729344) (lf 11476787339) (lf 11476787339)) (lf 90067113590792198824411146) (lf 1504246261309063182) (lf 3244315)) (node (node (lf 1220629) (lf 16912449637) (lf 1220629) (lf 1220629)) (lf 132504104607917) (lf 121510733373595) (lf 3318163)) (node (lf 120409073901723) (lf 33539064422427) (lf 13208337187768711561254) (lf 95667712540696)) (node (lf 106113677893785) (lf 581699) (lf 134156727894194) (lf 14631067738))) (node (node (node (lf 95118293082253) (lf 835651) (lf 95118293082253) (lf 95118293082253)) (lf 3288703019) (lf 114912858316945) (lf 3162407)) (node (node (lf 12282224787) (lf 138555109113976) (lf 12282224787) (lf 12282224787)) (lf 133603213631667) (lf 123709890977997) (lf 3178861)) (node (lf 121508719763613) (lf 35738222026797) (lf 1630362445917470762) (lf 138548666662936)) (node (lf 1368227) (lf 56630151028807) (lf 9150688575524852891828) (lf 102266258800686)))) (node (node (node (node (lf 1597587) (lf 123157516910646) (lf 1597587) (lf 1597587)) (lf 88858040197222780681601030) (lf 113813212455051) (lf 1711436585663037532)) (node (node (lf 96217938911371) (lf 136353267253326) (lf 96217938911371) (lf 96217938911371)) (lf 1360112928808026126) (lf 5704933397) (lf 3522875)) (node (lf 1269787) (lf 3825655847) (lf 1843297) (lf 3416479)) (node (lf 18144022470681) (lf 106115557138589) (lf 139104396091565) (lf 95668115193886))) (node (node (node (lf 110511187435657) (lf 15369453626) (lf 110511187435657) (lf 110511187435657)) (lf 11342766217) (lf 14027432139) (lf 3416479)) (node (node (lf 7674638247921714299016) (lf 133055940280416) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62126769446953) (lf 16711950549) (lf 3162443)) (node (lf 87421711769739) (lf 106115288719529) (lf 893029) (lf 119856431841296)) (node (lf 35736342700049) (lf 1441187618913386528) (lf 1657386792527724592) (lf 138549069316126))) (node (node (node (lf 13624500363) (lf 131954281152576) (lf 13624500363) (lf 13624500363)) (lf 96218878664843) (lf 1712209) (lf 3359007)) (node (node (lf 46731190542357) (lf 16241279078) (lf 46731190542357) (lf 46731190542357)) (lf 132503030800529) (lf 120960977551514) (lf 3490145)) (node (lf 8043492070650799079562) (lf 1414162721943142426) (lf 62129454243881) (lf 10201096216)) (node (lf 123708011454621) (lf 1663171) (lf 2007157) (lf 835619))) (node (node (node (lf 43431850270727) (lf 16107044931) (lf 43431850270727) (lf 43431850270727)) (lf 7315267629) (lf 123709085573265) (lf 3162411)) (node (lf 1302663) (lf 8929043885775664726162) (lf 139103053766861) (lf 3375473)) (node (lf 8117414157133615939724) (lf 68723570860085) (lf 15772442827) (lf 100066027552796)) (node (lf 434217) (lf 7047094345) (lf 991335) (lf 113261375242286)))) (node (node (node (node (lf 2617368583) (lf 128655075131446) (lf 2617368583) (lf 2617368583)) (lf 100616656707719) (lf 129207314800843) (lf 139104664527037)) (node (node (lf 7600770206283894702214) (lf 15369715802) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 792729753094504590) (lf 1745045) (lf 3408193)) (node (lf 32437539397651) (lf 101167352135846) (lf 1585320401323032608) (lf 3383707)) (node (lf 18144022437905) (lf 139101174472861) (lf 8855504637150434525356) (lf 10603749406))) (node (node (node (lf 1812062219) (lf 133053390143546) (lf 1812062219) (lf 1812062219)) (lf 15637815465) (lf 15906513101) (lf 3383707)) (node (node (lf 3422724115) (lf 1876070) (lf 3422724115) (lf 3422724115)) (lf 97318524526737) (lf 16711950489) (lf 3457359)) (node (lf 120407060603027) (lf 106115288703129) (lf 1941733) (lf 131951059927056)) (node (lf 88521357631633) (lf 106115557105825) (lf 16175145137) (lf 12482723875))) (node (node (node (lf 24740957921293) (lf 13825065027) (lf 24740957921293) (lf 24740957921293)) (lf 102816082649227) (lf 62128917192783) (lf 3490079)) (node (node (lf 954862087250813074) (lf 133056611369066) (lf 954862087250813074) (lf 954862087250813074)) (lf 1466419) (lf 53332555817037) (lf 3359079)) (node (lf 33537050976269) (lf 102816351084699) (lf 136905372803273) (lf 123155503644696)) (node (lf 123708011454609) (lf 1679555) (lf 136905641320661) (lf 16107462768))) (node (node (node (lf 25840603750411) (lf 16643981379) (lf 25840603750411) (lf 25840603750411)) (lf 15906218155) (lf 132506252353737) (lf 3408175)) (node (lf 1253401) (lf 7852171315) (lf 123709890928797) (lf 3482023)) (node (lf 1288047087694594062) (lf 68723839311917) (lf 68727060930667) (lf 13087506460)) (node (lf 1482915) (lf 1908937) (lf 843831) (lf 11677777966))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23c639c82b10ff5 0x1fc2479c5370b15 0x1cba3f8c2b10576 0x1fc63f88729055e) (w 0xfb247ac45f0899 0x1c7c36f48f787f6 0x23e638f86568dbf 0x23f60c188fb8d3a)) (q (w 0x23fe45885531171 0xeda480c71f0d39 0x4b40c1490391f6 0x1ed442081a9120b) (w 0x18f435349079152 0xee431d86a48d4f 0x1c3438549098cbe 0x242e09688328e17))) (q (q (w 0x19f2486c4b307d9 0x6a4290490f8e3e 0x228409688389223 0x245647c86d09227) (w 0x1c7c3484917830e 0x2354235873a8d23 0x1abc367866a9233 0x19f248dc3db03f2)) (q (w 0x107c268467d9202 0x247621b88f69203 0x175248fc71f0ded 0x18f43304921819a) (w 0x199c38386f08cc3 0x243c37b458b8b16 0x249615783b89247 0x249e45284e30f15)))) (q (q (q (w 0x24a634086ff0cb9 0x6a4495c12d0309 0x17dc2fc881c925b 0x20942ff88d8925f) (w 0x13426a492f925e 0x24ce12682929263 0x24d60d481a50e71 0x24de0f982f30031)) (q (w 0x1a1a49cc5f71141 0x7e417186630e1e 0x24ee18785f28d0f 0x17662ec83770c31) (w 0x24f6155855b0b69 0x61249fc0250075 0x68c0c349419252 0x2516348869c9287))) (q (q (w 0x251e1db88fb030d 0x252642e83891085 0x25241cf83951051 0x1c5438b86d29293) (w 0x253607487969297 0x221440480970031 0x1b6436b494f8fd6 0x147c4a9c6a512a3)) (q (w 0x1afa4abc3b712ab 0xb541e546bf8dfe 0x1a0c36c86c092b3 0x256e14a84510d83) (w 0x1a7a4aec9150a3d 0x1b124afc7150e2e 0x258e36889618e3e 0x1a4a4b2c63b0d29))))) (q (q (q (q (w 0x25a632c89678e2e 0x62365c9650d95 0x1c4a3e7c8650f9e 0x221400c496592c2) (w 0x1f1400c496b8fd6 0x21a400c47c5908e 0x1f0400c47d38fa6 0xa041d447c1905a)) (q (w 0xfb24b6c3c70796 0xf224b7c50109fa 0x25c61ce8629050a 0xeda486c4a91219) (w 0x18e4340497392a6 0x25d635182950d03 0x14fc2a083a50c49 0x5621d2c2090416))) (q (q (w 0xfb20acc15b001e 0x5c0aa415b88da 0x53400c49778026 0xf5c26841498292) (w 0x1a3638f868c92f3 0x195a4bdc2df06a5 0x17e44094657923e 0x1ef400c497d912e)) (q (w 0x18f434247bd9022 0x25fe15e83c88d0b 0x13dc1f64981873a 0x261638b87149307) (w 0x22e231dc63b0cbd 0x197e40b884d064a 0x7e434787110cc9 0x261e15e820c8d1f)))) (q (q (q (w 0x18924c4c6ab07b5 0x8324c5c53f0a82 0x19b23f5c8d10fd6 0x64a31ac1f90c6a) (w 0xb044c3466d812e 0xf1413d8362930f 0xe2c1b2498d870e 0xa5448786d0931f)) (q (w 0x52c0a387ce9323 0x17e442d4993829e 0x17e445c4995901a 0xb241e24997902e) (w 0x162e2c581f89333 0xeda4cdc5dd0b9d 0x1c7c35d497592ea 0x11444cfc6d1133b))) (q (q (w 0x268e38b86c69343 0x11444d2c6bf0cb9 0x26a616783c8934f 0x7cc18f49ab873a) (w 0xc2418f49ad83de 0x261e4d689870536 0x13424d6c15900b1 0xdc43c849af8842)) (q (w 0xdc43c449b186e6 0x24240c349b39072 0x232c3478330936b 0x1ee43fa80188663) (w 0x21843e580188d1f 0x14ec2a085cc8f97 0x26e64948186936f 0x7bc11149bb852a)))))) (q (q (q (q (q (w 0x1eb408d8788937b 0xb9c1b149bf9072 0x150430949c1870a 0x18e437e49c38a7a) (w 0x22ec272889a938b 0x1c7c37249c78f0a 0xdec12683548e3f 0x16d448f86e49393)) (q (w 0x257c1da49cb8ade 0xc341d449cd8c36 0x3dc0788018939f 0x168629f85a093a3) (w 0x198c4e9c70f0c55 0xa5a4eac1f9000a 0x19f41db49d7849a 0x18ac00249d98526))) (q (q (w 0x1b942b8462b8c5a 0x1b964c286f88c5b 0x19fa316c63f0c59 0x1db237cc6930e2e) (w 0xd52192c323064a 0xea41e24945928a 0x93440349db85aa 0x53c26949dd9082)) (q (w 0x27860e083c693bf 0x14c231ec63d0d2d 0x1c4a298c1f50a76 0x3dc3e946978d22) (w 0x1aee48f86ba93c7 0x18e637e86390d45 0x260a37ec58f0c45 0x247e26884f389e6)))) (q (q (q (w 0x1b9a4c1c24d0ae1 0xcdc1e246e78e2e 0xdac349835493cb 0x18f41a846378c6e) (w 0x248e49182928d27 0x13624f3c4a10c51 0x1c3c35b49e987ae 0xf6c20786ab0d6f)) (q (w 0x27b620080ba93d7 0xabc40182ad0e7d 0x15fc30e49ef851a 0x27ce2bf85b693e3) (w 0xfb24fac37b0ef5 0x10f41fd89f78936 0x27ee20a83ec93f3 0xfb24fec49d07d9))) (q (q (w 0xfb24ffc49d0802 0xfb2500c4a50956 0x93441444bb8976 0x28162a882449407) (w 0x620adc47102b5 0xf22238c7590e9a 0x81c16e83cb061a 0x1c4c30e474d8406)) (q (w 0x274c355463f8c7e 0xb4355c3db000a 0x41c06b80d1005e 0x14ba4e9c1ab020a) (w 0xc442f94a078b56 0x7ec00c4a098c42 0xf1c11d834883f7 0x11fc1f643498792))))) (q (q (q (q (w 0x282e044819288ff 0xc7a506c2ef06d1 0x88e10183330446 0x283e1e58281078d) (w 0x14ba508c3fb0a4d 0x25cc28e452f8a76 0x143c1f3851092e7 0x144623585208a1f)) (q (w 0x135236cc6d90e01 0x1732509c4f70832 0x285e2698a158942 0x286621e8445016d) (w 0x60c50dc9150a39 0x134408b84db143b 0x10e42694a1f89b2 0xbbc2ea4a2189b2))) (q (q (w 0x289638b86589447 0x289e0ef847b0a4d 0x134c26880550851 0x131c31f86c49453) (w 0x113c4cf85188c7f 0x15fc2b646c588be 0x28b60e783c69457 0x2414363ca250d8d)) (q (w 0xfb2512c12d0996 0x12ea517c4bd0972 0x11e423f44b7896e 0x102c08e84ca88f3) (w 0x1ba437f86c888ff 0x1ba648a85208977 0x46c0c14a31830a 0x1c840cc87469467)))) (q (q (q (w 0x2e4011803a946b 0x138426540238176 0x28e64b1851c946f 0x173a36bc6d90dad) (w 0x11a42d946d985de 0x267c2264a3b8aaa 0x17e43f64a3d8a42 0x29063748182947f)) (q (w 0x1dd2521c45f0b65 0x68c0d78797026e 0x291e1318a0c948b 0x201c524c5f70ffd) (w 0x293611989bc9497 0x201a527c39f078d 0x68c3a74a518bee 0x2956369851c94a7))) (q (q (w 0xf6a52bc3891459 0x257c30e46b18d62 0x296e4a5861694b3 0x184a52ec5750b99) (w 0x24540c14a5f8ac2 0x29861bd8352922b 0x298e2d986d70a31 0x1fb2532c2d50789)) (q (w 0x4b45204a678bfe 0x3e43a787970346 0x16da534c7ef096a 0xa44de4a6b88be) (w 0x29b2537c31f14db 0x1462536c31f0406 0x1c5638a87170da6 0xc7a538c9630a3d))))))) (q (q (q (q (q (q (w 0xba42e74a73866e 0x1ab41ed4a758bc2 0x299c1778a688d5b 0x1fdc22f85d50ffe) (w 0x1e5a533c8030b52 0x3e408b8a451482 0x1ee400c8a69148e 0x1fb43fa84b50e9e)) (q (w 0x1fb407d87ff0bfe 0x1fdc22f87ff0bfe 0x1fba534c5a91006 0xda40d18a41025a) (w 0x32c07880c90f2e 0x117c25a874f14d2 0x200c2d485790fee 0x17743114a6794ce))) (q (q (w 0x294e529879694d3 0x1ee400c89d101c6 0x287c3cb49d18fea 0x3ec3fa87b90292) (w 0x6bc3ff85ff0fda 0x13e43ba84b50e9e 0x1fe4510841909a2 0x1ff43fa83ed14ce)) (q (w 0x52425687fa8293 0x1ee609683568293 0x1342533c5790ba9 0x159253bc41909de) (w 0x4b42654a798472 0x29f607684c094f7 0x292a1edc6af07b5 0xc2c2f941498292)))) (q (q (q (w 0x522357c5cd0baa 0x267c28f41498b46 0x69c03d8a7f889e 0x26842904a8188c2) (w 0x52625381489343 0x188a541c15309b1 0x5245284a8589fa 0x1a5c30d41498ffe)) (q (w 0x2924256880694a3 0x2a2603d8184950f 0x612545c3230771 0x14c24d3c07b134e) (w 0x8dc49f453187b2 0x14be0fa852e927f 0x17ba17cc1f305f1 0x15042f845ef8a82))) (q (q (w 0xbde0f982f68be3 0x9a2132c1f104c9 0x7c4133426983e2 0x109e1eb842684cf) (w 0x17b2112c1ef0449 0x7cc17a45ed8a82 0x24ee2a0893a85eb 0x9aa2f9c5410be5)) (q (w 0xf5c215426b83e2 0x167e29f859e8857 0x1092214c3d70851 0xf5c216442587ae) (w 0x24761eb891c885b 0x16722b2c53d0ac9 0x14f42b3459d8a7e 0x27fe2a089fe8acf))))) (q (q (q (q (w 0x2822503c1f5140d 0x7a41284a098942 0xfce1e783f284a3 0x1042209c3d10825) (w 0xf44207441187a2 0x94e0f48252881f 0x176a29ac5350ab9 0x7ac172455d8a72)) (q (w 0xb8e0f582e285cb 0x163210bc1e7042d 0x14dc2c4458d8a6e 0x124e1e984928b13) (w 0x862127c1e9049d 0x7b4296421983ce 0x14b60f5868683db 0x88a198c7e50661))) (q (q (w 0x18c4002422383fe 0x18c631980048bb7 0x7e2002c62f0009 0x19940fc462f8cc6) (w 0x198e33381f88c67 0x7e2332c66903f1 0x1ad41fc41f98cd6 0x1806384860087f3)) (q (w 0x192a329c7170ca5 0x1bfc323464b8e1a 0x192635486488c8f 0x1952326c6a90c99) (w 0x1c3c33746558d52 0x19a638786768ccf 0x18ca321c7110c85 0x1c1c00246338e22)))) (q (q (q (w 0x198e3838662800b 0x1992335c7070d59 0x1b3c32046658dea 0x19be36786b88c83) (w 0xf6a2edc6cf0bb5 0x1a6c33a43db8d9e 0x19de34d868a8ceb 0x62318c69b0c61)) (q (w 0x7fc00c41ef83de 0x7d60fa801883ff 0x620f8c1f10031 0x7f400c41f383e6) (w 0x1a1e3e3801883fb 0x62345c7d50031 0x1f6400c469b8f2a 0x1ab63f180188d53))) (q (q (w 0x6235ac7df0031 0x1f9c00c46b98ee6 0x1bd63ed80188d9f 0x83200cc7270031) (w 0x44106400b8016 0x5600a820c8023 0x7b2106c7c90419 0x14ba0f6c53307aa)) (q (w 0x14ec50343d587b2 0x1c1e2a08a088dff 0x1a1a0fac3d903e9 0x21ac3454687879a) (w 0x836436820c8d17 0x1aa234dc7a10d35 0x21f435646a990e2 0x1ad643c86b48d5b)))))) (q (q (q (q (q (w 0x1b3a35cc77f0d71 0x21d437a46cf9102 0x6639980188deb 0x1af21ddc3bb130d) (w 0x48c53046bd9346 0x1c3634b86188e13 0x7ca012c0251379 0x99a387c0110016)) (q (w 0x9f4133471180a6 0xeda38bc36906ca 0xd3c2b847278d4e 0x1dce31c85b68e67) (w 0x114c3bfc9a50309 0x1f1e08b81928f2b 0x167a3e4c6c70999 0x1f5654286270512))) (q (q (w 0x132a3ecc37f0c69 0x1394091861d12ca 0xe6c1e447db86f6 0x11fe272847e8fbf) (w 0x149a3f1c5290ba9 0x1f9e281847b03aa 0xeda435c04f04cd 0x2c34747738ee6)) (q (w 0x1742436c011002a 0x19840c3498785be 0x1dfe3bf844e940f 0x118c3bf4a0980f6) (w 0xb7c3f14a6180f6 0x2a162bf87da8fc7 0x1a3a546c38b0c51 0xc7a547c0f301f6)))) (q (q (q (w 0xdac1e44a918466 0x102c31f4a938542 0xd14436463f8afe 0x132254ac7fd0682) (w 0x2a5e30d87090b8e 0x2a660c188fb0769 0x1aee2d986bb0899 0x2a6e40285fb0ffd)) (q (w 0xb7254ec11b1511 0x2a7e1e583c70502 0x60a550c57f0b65 0x48c54b4aa3822e) (w 0x18e42dc4a9789ca 0x13942644aa58772 0xc443144aa7823a 0x2aae19c8a2c9553))) (q (q (w 0x37a556c2a10791 0x1632063c177018e 0x21b2139c56d04e6 0x14241f6456d8ffa) (w 0x18d437945078a0e 0x21b60dd83b48de7 0x1622557c57f0c2d 0xb641e445898de2)) (q (w 0x2ace24e85cc9563 0x173a55ac5e30b99 0xb641e54ab78bca 0x10c2094ab983a6) (w 0x294a021c451089a 0x104e4e880f701d6 0x186c4e8c94b0a39 0x2aee4a9851c94a7))))) (q (q (q (q (w 0x50c26c4abd876a 0x54c21184d4957f 0xda41c982669583 0x2b161c583669587) (w 0x29b62f9893b14d9 0xda41b3830905ed 0x2b1e1ad862885ef 0xda2564c95d0305)) (q (w 0x5041b34acb926e 0xd9a567c263159b 0xc7a568c38704b6 0x26942274ad385de) (w 0x2b5e31a870495ab 0x2b6627c84f507d9 0x94256dc5d70c25 0x1ca2128c6630cf2))) (q (q (w 0x104c3a780890372 0x6543cb894d0326 0x253619d83c48cf3 0xdec28f894b0c39) (w 0x16543114add89da 0x12c425383ec8c47 0x2b861a383ca95bf 0xed2571c11b06a9)) (q (w 0x4fc2694ae586e6 0x2ba61b983b695cf 0x2bae2f483350c25 0x2bb62c983930c51) (w 0x1644314835d0af5 0x17c21aec4191426 0xe8c3144a138622 0x28aa578c59315df)))) (q (q (q (w 0xdcc4b94af38e3e 0x2bde4b184ca95eb 0x292c54d84b10291 0x2be62798a688293) (w 0x298e22f857f14c5 0x1fd457dc52f0b99 0x183457fca9b15fb 0x2bcc3684b019496)) (q (w 0x117c53185190a86 0x15241a7857295e7 0x261422684cb0c36 0x1b4c4ce89610e3e) (w 0x138420585190da2 0x2c162e68a9a9607 0x1664583c2d10b85 0x45c09686789613))) (q (q (w 0x25844a884cb0a3a 0x15f430b87130e36 0x2c242b682d70b86 0x2c0c22b84610e52) (w 0x102c2708af31006 0x2bcc51187ee95e7 0x2a6c58285d70bc2 0x1fb43fa87fd15be)) (q (w 0x14bc52587ff0bfe 0x202458088010fea 0x2bf2579c1490ff6 0x2a6c5258b018bba) (w 0x147a579c14915e6 0x183457d4b038dae 0x175c57d4b058fea 0x146436989850c2e)))))))) (q (q (q (q (q (q (q (w 0x2a3a585c45f0afe 0xd4c1bd87750286 0x45c28c86db0c7a 0x110c21d84d0951f) (w 0xb5c584856c961b 0x115c23085c30e52 0xbbc3f78a8f0e53 0x17fc2ea87ed05be)) (q (w 0x2bec2f087ff0a5e 0x20045828b0b1006 0x292c56f8b0d1442 0x14be54d87f50ffa) (w 0x20243f6c4f714d1 0x1fd456f8b0d0a5e 0x1fec54d8a4b0ffa 0x14be57987f90292))) (q (q (w 0x134c3f7c1171481 0x2bec2f08728951f 0x2c14547845f1006 0x1d3c09d87970346) (w 0x2b7c25a84d3161a 0x1baa09dc7fd0fea 0x4ec3ba472992a2 0x292c54d880909da)) (q (w 0x2bcc3fc81490ff6 0x2b7a09dc52f09b6 0x4ec5348797961a 0x1ff43fa852f09b6) (w 0x2a6c57987f91496 0x14be17783648277 0x1fb2547c45f1541 0x18923cbcadf0f2e)))) (q (q (q (w 0xe1c1e247ed8b2e 0x2bce1778a6e9543 0x4ea57dc00701f9 0xdec54b413b950e) (w 0x2540df8192952f 0x2c2e11f8564960b 0x68c33c8a450825 0x25604a81928827)) (q (w 0x10464c486b70821 0x189233cc5611379 0x1b5c2db4a458b26 0x2c460f083ca961f) (w 0x18d2589c3e50a19 0x14b258ac2b3056e 0x175c57e4b1785f6 0x15fc36989850c2e))) (q (q (w 0x74c1e348019002 0x2006400880895fb 0x1d3a58cc33b078d 0x14744038413096a) (w 0x2a6c3fd81491002 0x52458044139006 0x52654d88070826 0x522209c43913ed)) (q (w 0x2b5c2ae41499492 0x20062ef85cc8e9f 0x52409d85a50fed 0x200e17983688293) (w 0x14824fbc2df0b9d 0x28fa524c5b30dae 0x2b7c347880701f6 0x26bc2698415027e))))) (q (q (q (q (w 0x136c3fe87f509a2 0x4ec3fb84ed0eea 0x52440484e10ff2 0x1774525413f8ff6) (w 0x167a09fca9b027e 0x4fc57f414987ce 0x4ee09d87f70b52 0x144409fc6d70b71)) (q (w 0x24dc1b2468f88d6 0x4ee543813a8eeb 0xc7a365c6cb06a9 0x17a430947f585be) (w 0xb3c16a8a950ada 0x1fde255896e8adb 0x17c2023c04700e5 0x17c63098073893a))) (q (q (w 0x1ff62358b0f0a21 0x148251fc3110c25 0x138457a4a4b827e 0x2a5612f8366950f) (w 0x1dda54dc1350f79 0x14c0f84ad78702 0x13844aa8ae895eb 0x2a6e09b8a9a92ab)) (q (w 0x27ca52cca5915d1 0xcbc55e4aff8c72 0x2c3e33e82929603 0x2c6e09281290c61) (w 0xdf41da83030c35 0xa8c153862e8607 0xdcc4a28ae8963b 0x49c09585da963f)))) (q (q (q (w 0x140c27f83ec9643 0xa8c15381f89647 0xd9c1848368964b 0x5400887bc964f) (w 0x5141b34b299036 0x2ca60058b289657 0x2552596c3950c51 0x1462597c1bd055a)) (q (w 0x14b257bc12d15ee 0x51c3de4b31818a 0x267c2274b338296 0x2ca640d8b28933f) (w 0x1f7a23bc4770a4d 0xbcc1b24b35859a 0x2ce61cb83c6966f 0x2cee1cd83971651))) (q (q (w 0x2ec12184030045 0xbac2f085ce967b 0x2d060e383ca967f 0x2d0e1b380cd06c5) (w 0x2ca25a2c6d10a39 0x6121a1c33f0686 0x12d43af4b47823a 0x27c232fc3230cbe)) (q (w 0x2d261bd89c90d2e 0x2d2e065802703e5 0x248e4f9824d1245 0xeda5a6c4370911) (w 0xc241d54945928a 0xda25a8c281169f 0x32c0f94b53863a 0x173418582f496ab)))))) (q (q (q (q (q (w 0xc2c2ea42f58baa 0x9c44ea4b578b9a 0xbde12f82f696b3 0x2bfe15d8aff15d1) (w 0x22ca5adc6f906a9 0x197c40b4b5d8b52 0x1be637c83508cbf 0x64a5afc0f108e1)) (q (w 0x8444ea4b61829a 0x2c0c4f94b63842a 0x1894221850c9607 0x270c4664b658c4e) (w 0x19a6334862e96cf 0x2a2a5b4c6850521 0x19f41484a8b855e 0x2dae1678aa08cfb))) (q (q (w 0x284a5b6c5a307a9 0x110c2bd4b6f8c42 0x1be637c829696e3 0x1fd2561cac306c9) (w 0xa441a887f5841e 0x27525b9c6850c7a 0x1b6202ec05d00be 0x17742e6405f8bba)) (q (w 0x1f4043872496eb 0x1e8c03c873496ef 0x17fc4064b7796ee 0x223a5bdc85316f3) (w 0x22c25bec8130bfe 0x16e25bfc8170bfe 0x17fc46a4b8188c6 0x117c5244b839042)))) (q (q (q (w 0x117c4cf85209493 0x1e740d3872e933f 0x46c3c04b85909a 0x14725c3c82f0f46) (w 0x17fc3d64b8989da 0x17fc4134b8b8f32 0x113a5c7c8db171b 0x21c3ce4b9188be)) (q (w 0x176c33d4b939092 0x2c356424f849e 0x2a33dc8c90022 0x1c3a5cac2c1057a) (w 0x9a25cbc2c1057a 0x2c3e04b9984fa 0xda25cdc8370022 0x89414f4b9d829e))) (q (q (w 0x2a162058a84844b 0xd9a5cdc0151735 0x4434d4b9f8296 0x1eac00a87ab0016) (w 0x189425085ee9743 0x4400a87c49747 0x2bb25d2c8510016 0x2e8e1c985931746)) (q (w 0xa7a4f3c9e70bdd 0x17b211ac23b046a 0x11ac44945ed93ce 0x138c3c849e788c2) (w 0x26742274ba789c2 0x18d436e81ec9753 0x2eb6205844c9757 0x5ea5d7c40b089d))))) (q (q (q (q (w 0x2ec628185270882 0x10a25d9c2350449 0x7c2214c4d91442 0x27a45dac0f701e2) (w 0x2a5dbc25f029e 0xd9a5dcc341068a 0x13b44554bbb829e 0xd9a5d3cba70f06)) (q (w 0x2ef60a58193009e 0x2d2e0c98b4b06c9 0x2d2a5dfc5dd0c49 0xe141e34b4b977a) (w 0x2f06221859e977b 0x17425e1c2c10419 0x2e9c4e34bc58bae 0x2f1e1a283ca938f))) (q (q (w 0x189a5e4c57f0f5d 0x1ff25e0c6251782 0x24414f4bcb8372 0xfb210ec2c3043a) (w 0x121a240c47b0902 0xff621f83fd0b82 0x10f44b784f30a19 0x29e22e0c4a10a0e)) (q (w 0x1cc5e6c61307fe 0x108c0a184d4979f 0x122c1f1848c97a3 0x123622f851e8917) (w 0x14c25e9c5530b69 0xe2c1e24bd58b96 0x163c55486fc97af 0x18942e086288b1f)))) (q (q (q (w 0x1bf62fd87ac8b83 0x170a554c05502a9 0x17ec3d945678ace 0x2f6e16a8bd697b3) (w 0x132a5eec6fd0f65 0x5142694bdf8816 0xa4c01f835497c3 0x2f8e126890f0d22)) (q (w 0x1e925f2c24d0add 0xcec5504be789c2 0x2fae19d831e97d3 0xf2a1ddc3bb0795) (w 0x2fbe1608bed866e 0xf125f8c40b11c5 0xbe25f9c2bd073a 0x2e825fac31f0196))) (q (q (w 0x2e825fbc39b072e 0x2e825fcc2d5059e 0x1eb25fdc3450682 0x65c0c14bfd8bee) (w 0x4400a86f497ff 0xd141a088c11772 0xd9c12f8b549803 0x134c4e34c0386ca)) (q (w 0xe241e34c0589b6 0x6f43d34347868e 0x204a49ac9350e4a 0x2ca2603c82108be) (w 0x2802604c2cd05a6 0x12bc3a84c0b89de 0x303e0438812981b 0xfb2608c45f0a41))))))) (q (q (q (q (q (q (w 0x6d44ab45eb8bd6 0x3943de495786e2 0xf6437f4c1381c2 0x2dbe2508b6e8dff) (w 0xd0a53cc53d14f1 0x24d45c243438672 0x104e1eb8412926b 0x304a1a3c1cf068d)) (q (w 0x11f45844b8581ce 0x1c3e00a870e9613 0x2e8a32fc3ad0cbd 0x25e45144ba3840e) (w 0x1abe4db86ae9453 0x93a208c3d10821 0x270c5e6424f83d2 0x2d8e0f38b62979b))) (q (q (w 0x28605080070145 0xd72051c20d0e1d 0x3c17b435d89ee 0x13de0dd8b0085ef) (w 0x167a2b6c2c90ad9 0x133c215470f84fe 0x20dc5cd442b80aa 0x2e6e31d81849603)) (q (w 0x304e003800902a9 0x14725cccb99053d 0x305e2768c1592a2 0x306619983990789) (w 0x306e44c84610e89 0x307639184610f01 0x1f1260fc3330789 0x26f2610c013002e)))) (q (q (q (w 0x27c2004c2f90012 0x7f2611c6d3130a 0xba41788ba504ae 0x8340f74ba59842) (w 0x6bc3bd4c218022 0x1e9c0ef8724984b 0x293e0e08a4e984f 0x2ce2614c03d13a5)) (q (w 0x118c4444c2b8382 0x2fdc1e34c2d8e72 0x154c30987b4985f 0x543544c318aa2) (w 0xb0415e8b950022 0x4400a86ce9867 0xcec61ac8cd0016 0x30de11d82bd0666))) (q (q (w 0x133261cc57f0ff9 0x102c2b944cd8816 0x6042058ad49877 0x100e201803a8303) (w 0x288a56ac2cf17d1 0x3241b24c3d96da 0x27043888364987f 0x2792620c385040e)) (q (w 0x12ec2b949e585aa 0x149629285c28977 0xbbc621c3d50ba9 0x165c2f687ec988b) (w 0x31262818a00988f 0x312e579823315a5 0x2c008801503e9 0xb9c0514c4d8a76))))) (q (q (q (q (w 0x314600a81ee989f 0x2a82629c20d0022 0x13944544c55857a 0x199434c4c578f1e) (w 0xd1416083c48ccb 0xd9c02a81568d33 0x35402e41579686 0x1760b2816301a2)) (q (w 0x2a0a068cc230919 0x1b944f941658846 0xe4462746e593e2 0xd8262cc36906ce) (w 0x15ea1c6c38d05ce 0xb4c6274c5b8a62 0x87c18f4c5d859a 0x3186177836298bf))) (q (q (w 0x1892631c02915a5 0x31845d145ed8bda 0x17ba632c38704b6 0x5265e085ed0292) (w 0x55a2cfcb0d0b3d 0x5041c64157899e 0x52414285ec871b 0x319e15887248bdf)) (q (w 0x3112634ca6704cd 0x184c0398c6904c6 0xcdc11c821b0716 0x31a61c383851742) (w 0x31a4635c5f70f69 0x2f1430d4c698f5a 0x175c52987a6978b 0x2f1c3098195095a)))) (q (q (q (w 0x1e942728bfd0f6a 0xda4064869b02a6 0xe243b8836b18d2 0x87c19b838b0f6e) (w 0xe145d082390466 0x2e8419b831f070e 0x17c2634c387070a 0xbbc5ee4c6d8ac2)) (q (w 0x31a65c58c6918df 0xd92638c5a90f5d 0x15c26c4c73871e 0x2d6c1494c7580a6) (w 0x2d7e07b8b5e96b7 0x3d607780f508e1 0x1d8c008801508e1 0x1bd263bc7630016))) (q (q (w 0x230400a80110016 0x27142a28b8098f3 0x24ac096865d134e 0x2d0a63dc07b08c6) (w 0x2c0f84b4384aa 0x31342ea4c7d802a 0x2c3e54c7f866e 0x320644680150022)) (q (w 0x118403e840b14fd 0x32162fd86a89907 0x17ec40e4c878d5a 0x17ec4504c899046) (w 0x323608d87829917 0x24ca647c1851256 0x146c3e086db0d0a 0x1f4c03e846106c6)))))) (q (q (q (q (q (w 0x31e464081f10032 0x83400a80110016 0x148c0ca85e90146 0xf1c309856d09b6) (w 0x16942dd862916ce 0xb6416785a30b7e 0x180c53283c50542 0x266c2fe867a8adb)) (q (w 0x2d9c00a8c4d0146 0x15b41cc839d0c06 0x16ec18f8b288b77 0x28c00a800b03de) (w 0x8343018b670022 0x16ee2b68399073a 0x11f425a80f103c1 0x170c23c83fb07da))) (q (q (w 0x5c309861f0bce 0x15845e38205073e 0x11e62dd82d50ada 0x782532c5dd0c25) (w 0x16ec16a8bc7096a 0x2282648c56d073e 0x15cc09188a70a56 0x1b4431e871f06aa)) (q (w 0x138c28d452b8db6 0x102c44d451b8a56 0x63c02c452b9112 0x324c07b81fa9927) (w 0x32562a684509927 0x234a64bc5fb1071 0x326e46f8c998bf6 0xf7c220818b1925)))) (q (q (q (w 0xfec5a682650912 0x184c30f85c30b4e 0xe741c58c910b4a 0xb542b68bc70b46) (w 0x9962dd856108f2 0x170c1fd847d07d9 0x8142b6861f0bce 0x12262dd856105aa)) (q (w 0x9942d188750c26 0x32325a6c5bb0ac2 0x297c2dd4c8d825a 0x102c126851a94bf) (w 0x1f0435c87d30276 0x115c51487cb0f9e 0x4c1ef85a70b4a 0x187c24485c3001a))) (q (q (w 0x9945a68a5f0c42 0x168c1cf838b06d6 0xb542b68bc7032a 0x16ec2b08a6508f2) (w 0x184c30f852484cb 0xb542b08bc704ca 0x2ca2132c56d0b76 0x2c356833b0bfa)) (q (w 0x28c4cd8011002a 0xd042cb8c4d0a7e 0x289223cc265068a 0xe2c1b144898816) (w 0x14962ff86a88a37 0xd041a2833b1652 0x17fc594456d84ca 0xd1430fc33b0b77))))) (q (q (q (q (w 0x18924cdc2650682 0x266c45f4a5f8716 0xd141a0856d0016 0x17fc45f456d84ca) (w 0xcec594856d0022 0x15b61328341068a 0x15b400a861f117d 0x15b61328341068a)) (q (w 0x235a30fc5a70275 0x32244cdc5fd0bfe 0xe745df82650676 0x207223cc4790ada) (w 0x207a2b6c5fb0bfa 0x1f4a5a6c80b049a 0x322600880150016 0x32460d981af0e41))) (q (q (w 0x1dc2649c5f50ed5 0x1ce264ec123025a 0x24aa64fc19f0346 0x3222650c2931252) (w 0x2c3544c89915e 0x328e45f8011002a 0x19ea652c399078d 0x1b04227467b802a)) (q (w 0x11e449746c18526 0x32a603c8ca0994f 0x1234655c087122d 0xa440208b58995b) (w 0x71c1e44b59852a 0x32c612d8c60995f 0xeda659c49d1275 0x6841da4cb5855e)))) (q (q (q (w 0x3ec40b4cb78646 0x8b429a4cb98bfe 0x21c444422d8a8e 0x32f604389ba9977) (w 0x32fe15680791369 0xb8c2ae86770e09 0x1fc442b42e385fe 0x15fc5f242ff93de)) (q (w 0x2d411e82da8abb 0x6843d642db8172 0xf8435746778eca 0xbbc2e8470587b2) (w 0x1bfc2bc82668fe3 0x330616683c893df 0x612365c6cb0995 0x32a2661c12d00f2))) (q (q (w 0x139c1ed4cc5849a 0x3326197886c998f 0x94a3ecc37d0fb1 0x139c35840418082) (w 0x175c4fb425389d6 0xa44020829493ef 0x331e2758cc68083 0xa44149801f0431)) (q (w 0x332e2348520803f 0x2c12666ccc70c2d 0x117c4f54b058272 0x332c27084eb09ce) (w 0x27144a889f113e6 0x1a7c35186a5130a 0x18c0b949eb876e 0x18bc333801e9997))))))))) (q (q (q (q (q (q (q (q (w 0x199e17885d48c5f 0xfca667c4e10a3d 0x282a1f9c6310d66 0x181c55e46b3826e) (w 0x4a4315460794a6 0x16263318588957b 0x2f12668c7e7145d 0xcfc5164bc5930a)) (q (w 0x25a40c44a2d872e 0x333a669c3550313 0x305434a4ccf88d6 0x46c2768cd586a6) (w 0x13845644cd786f6 0x23e40c24cd9825a 0x337602d828a99b7 0x16da24fc49f02f5))) (q (q (w 0x12e42404cdf88d6 0x177431344b98a4e 0x2af60928abc99c3 0x186a671c341078d) (w 0x1fc2ed4ce589c2 0x77c23b407f8106 0x334e0438cd288ef 0x2f12673c9290525)) (q (w 0x33a6096897b09c2 0x15c2675c40b14f5 0x9342bf8be313d6 0xabc1db869d0e3e) (w 0x9341a849eb86e6 0x33b61748a6e97c7 0xd541a880c1162d 0x2f341858bce8183)))) (q (q (q (w 0x1a7447c8904962f 0x2c2a678c3b719df 0x141a585ca6507fe 0x33ce5328ce107fe) (w 0x2bac67ac3ff0ac9 0x33de1748ab695d7 0x16d22c6c6f30b19 0xc3418f46f38c12)) (q (w 0x18142da4cf98612 0x33f6043892a99f7 0x260a598c2fb1661 0x86c5fa49838816) (w 0x34062a185b499ff 0x12e2681c5470529 0x9345ad41db83b6 0x2d6e037817a8973))) (q (q (w 0x341636d86611465 0xb2619d82c914dd 0xd9c36d836b0e4d 0x245c29047278a42) (w 0x2b3612f8acc9a0f 0x24a60c38929052d 0xe0a684c0791375 0x11ac47443838cca)) (q (w 0x342e03c89468ccb 0x342a686c3810f01 0x117c39f4d0b855a 0x28724f3c9e70e6a) (w 0x20c5904d0f823a 0x138423088869a23 0x99a689c51d0a42 0x303c3cc4d158026))))) (q (q (q (q (w 0x345e19581f8981f 0x31f268cc087030d 0x18a263ec20d0022 0x346e28383ed0b2a) (w 0x347616882d70145 0x347e3a087fd11c9 0x2322687c4e31a1d 0x232433d4d21936e)) (q (w 0xab403e89d88cf7 0x29ae1578a6a9a47 0x1232692c1ef063d 0x290a693ca6b0dae) (w 0x1232694c48d0dae 0x1cda09fc45f027e 0x4fa695c74509c2 0x2f9c3db4d2d855e))) (q (q (w 0x34be26d817897cf 0x34c624689531249 0x34ce39585ff0e75 0x34d645485f91029) (w 0x147a69bc5f90f1d 0x19845a34d3989b6 0x1a7408b8cda9a77 0x209c2308b2e99b7)) (q (w 0x2a2439c4b2f8e56 0x34fe1b98ce89a7b 0xd526a0c5ff1071 0x1a9434a83b7051e) (w 0x34de69b8776851f 0x5da6a1cc4f14dd 0x313c6394d4580de 0x30543414c738022)))) (q (q (q (w 0xf7c28a84d69a8f 0x351226bc3e107ae 0x3740ba4d458746 0x35261568cc481bb) (w 0x2382692c1f31a49 0xc5c65e4d4b93ba 0x353e2fd88d89a9b 0xa5a6a8c4e10c0d)) (q (w 0xa520f3c1e903ce 0x22c23fac3530fea 0x355645c8d538bee 0x30c002864f0265) (w 0x4ce1758364800b 0x193e00980170d51 0x355e448857f1125 0x4400580150d71))) (q (q (w 0x356e5fe87b49ab3 0x1ad26aec4fb0c51 0x357e008800b002a 0x926b0c1b50f01) (w 0x13844514025846e 0x1784309423791c6 0x35962fb88529ac7 0x6743bd4d6790b6)) (q (w 0x1ee612687b89ad3 0x12ee12684bb14f5 0x31f26b5c9650c2d 0xe746234d6d84f6) (w 0x35c608d81849adf 0x29826b9cd3b0d99 0x323a6bac40b023a 0x1e943c18087033a)))))) (q (q (q (q (q (w 0x31326bbc831110e 0x2d1a6bcc39d0732 0x1cf26bdc4e312ba 0x30d26bec72d049a) (w 0x2f026bfc39d0732 0x1ec26c0c2070732 0xa540c28c6798ce 0x173a6c1c6850cc2)) (q (w 0x46c4e44d858622 0x2104477878f0f6a 0x36265a38d769b0f 0x362e41789331121) (w 0x363641e824d11b9 0x363e421892b0f6d 0x1ce4616807d1245 0x35cc23f4d919112))) (q (q (w 0x1b6c126869288ff 0x80c10382dc8d27 0x20bc043879a9ae7 0x1be612686f89b27) (w 0x365644982b10e69 0x1de26cbc19d1465 0x83c5024d899b12 0x23c463d4a058056)) (q (w 0xf5c21181fa9b33 0x33061c38cc09b37 0xb8a6cec2cf0789 0x2a5c30d80bf092e) (w 0x26140b18709154e 0x196432989671346 0xdec03c8199168e 0x1da40dd8856817f)))) (q (q (q (w 0x6a40d1875485c7 0x205467e880a8ca7 0x6ec3a44a979026 0x17fc3b24aa78352) (w 0xccc61a4b478ea2 0xf241e382cd05a6 0x4400587ce9b3f 0x343c3c74da1802a)) (q (w 0x6743a34da39152 0x6bc3b84da58346 0x7826d3cda50e92 0x36a61e383c505b2) (w 0x22526afc8c51abd 0x36826d5c88f0bf6 0x17ec429489f913e 0x36b61668cae9b43))) (q (q (w 0x36be6278c7d0a35 0x6e43914db19316 0x3562648cc910e8e 0x36b26d9cc77035e) (w 0x364c6c44db5873a 0x13b43c74d898f36 0x1e0427688989b6f 0x14742708c1a9b73)) (q (w 0x13b43c54dbb8a42 0xb646af4dbd91d2 0x36dc4774dbf859a 0x135e4bb84d69b6f) (w 0x2f1a6e0c5f50cf5 0x363a6e1c2d303a6 0x1b4c330898519ca 0x74c1e54d8f8db6))))) (q (q (q (q (w 0x17c26e3c2d31b8b 0x80c119823f15a6 0xc40814dc9866e 0x69c0dc87489b97) (w 0x1c940d187209b9b 0xcdc4ac4dcf9b9a 0x31dc0d7878692b3 0x33e45fa4db39b66)) (q (w 0x225c2fb888e9ba3 0x22646ab861c9ba7 0x6143638bde9bab 0x37a6ecc1171baf) (w 0x5ce0b981770946 0x1384251ca1b1209 0x29bc53a80a29bb7 0xb3c4f34ddd96da))) (q (q (w 0x2d9c0514ddf859a 0x74c16683c29bc3 0x1f7e0e987de9bc7 0x376e4178ddb110d) (w 0x341a6f2c1d31561 0x30e26f3cb7713ce 0x34ac11b88a50562 0x2bf26f4c61509c2)) (q (w 0x35740f04afd873e 0xf1c1e282cd050a 0x35be1038d6e9abb 0x36a2658c3871961) (w 0x31042c783c702d2 0xd8c1b28c7d0666 0x262c23c8d6f189e 0x32426c458f8716)))) (q (q (q (w 0x13ec2cf86289adf 0xf1c1e282d303c2 0x1834584459f8402 0x1504258880107da) (w 0x1c1c1f38a289613 0x135c0f08b090be6 0xb3c50783c50736 0xba42e685410146)) (q (w 0x168c1ea851714de 0xcec65985cc9b53 0x37ae2d183d51b52 0xf5c21180fb03f9) (w 0xbc44db80a3143e 0xa340d18a6f05d2 0x37be14685ae9bdb 0x61c0c18087170d))) (q (q (w 0x37ce55986ae9be3 0x3fc6f58ded1bdd 0x12842684deb851a 0x17542e885771276) (w 0x37d62bb84d09bdb 0x28a26f6c31b1bd9 0x24ee49d83e70942 0x17326f6c33b1bd9)) (q (w 0x37b449d8df787aa 0x134a6f5cdeb0676 0xf141d4816702de 0x80410182d50796) (w 0x366c50f4ded866e 0x37bc6fcc0fb01e6 0x37ae0d18deb1bda 0x1e423582b11245))))))) (q (q (q (q (q (q (w 0xec16680b69bf7 0x7844fc8049009a 0x5a426b81551826 0x27ea0aac4d909a2) (w 0x20040aa83d787ae 0x28c50782f10962 0xcec5ab89b70baa 0x16a41ea8ab30d5e)) (q (w 0xb4c0f041558a2e 0x80c1d483c7078a 0x5ac58c44d78402 0xf5c26c84d102d2) (w 0x2acc35784b109ae 0xcdc4db85a907aa 0x27ee4d78b5487af 0x145c6f583d702a9))) (q (q (w 0x12c42b2415581fe 0x304e19d83d78c26 0x19846c489051aed 0x36264e3851d0db6) (w 0x28c5078de703a6 0xcec4e18a6f05d2 0x37ae2d18517051a 0x15ec14482850789)) (q (w 0x1384512425d84ba 0x289644f87eb1602 0x22fa6c4c5171b11 0x74c6f34dfd8bee) (w 0xba40518a0f1b12 0x17426ffc28d14de 0x26dc6ff8cb30636 0x68c0aa85a31bd6)))) (q (q (q (w 0x20b468286b89bd7 0x78428e8b090026 0x3ec1e2839b138e 0x17341678a0f05e2) (w 0x145c5b68ddd14de 0xcec4e181a301fe 0x102c5124b098b5e 0x289644f8c8118f2)) (q (w 0x36ec60d8d130e6d 0x271c50d4d058a42 0x28c63f4dbb8a2e 0xf546f94ddd8666) (w 0x5541468deb1612 0x2ddc48b8d049613 0x34166ed8898922f 0x36ea6edc39b1bc5))) (q (q (w 0xb3404381870fbe 0x68c48b8d05144a 0x135c6e389168fbf 0x371e5b685d4944b) (w 0x378e1698dc509ad 0x2c2419b85171449 0x28960aa81a301fe 0x1384584c1a30945)) (q (w 0x34ac6f486649bd7 0x1cf2332c5210a3a 0x1e439b872d0f72 0x1b6c330863d030e) (w 0x4b44554d2b8cca 0x60c30d8de99086 0x1b6c3698661130a 0x25344e3836b0a3a))))) (q (q (q (q (w 0x175c69582cd1bb6 0x304c16f82e90146 0x145c14685a514de 0x34aa6ffc9c30b52) (w 0x37ac5804d2b8346 0x368a6f5c89f0fd6 0x36ec0c189bf0bee 0x34ac6f58ddb1b77)) (q (w 0x169453782df05d2 0x16a40aa81a3051a 0xa345374d2b944a 0x28946ff8d2a9bd7) (w 0x239a695c1a302aa 0x148428889190bee 0x36ee0d18dba9bff 0x1a61cd806902f1))) (q (q (w 0x310a59ac1d31669 0x28942d48d2b0636 0x20e42fb88409a57 0x380e200803a9c03) (w 0x1e439b812d0e59 0x1984702c1870306 0x68c2d286650db6 0x378c51285a902aa)) (q (w 0x145c07f8d2b066e 0x19961998c7e82ab 0x15e43308aa31419 0x271c28e8a230db6) (w 0x312c6fc83c50712 0x32c4332851715e6 0x3ec0fa4a2585de 0x28946224c7f81e6)))) (q (q (q (w 0x68c1468155144b 0x7841cb8c1e82ab 0x34ae1038a9f05ba 0x1ae4276811b1691) (w 0x1f044b586b50dea 0x381e19d8dea9693 0x286a704c5a31825 0x11846be4e0b89b6)) (q (w 0x1b446c582930a42 0x61c32e88f90d02 0x16fc6094d7d96ee 0xc24185894d0c26) (w 0xcec70380cb05f2 0x286c0c34d8b82aa 0x341455c8087138e 0x245e0d18517122e))) (q (q (w 0x379a55cc5fb11d5 0x370461a4d058346 0x108c49880b69b83 0x115c4bc81fd00ca) (w 0x1474290802b09b6 0x23e432586d1020e 0xb3459a8df10cb6 0x3622015c1a31b82)) (q (w 0x34146e0802b166a 0x3702015c1a30b52 0x17dc46b4931966a 0x2cd46d18d058bea) (w 0x168c0154d899b82 0x3ec6f583210666 0xae6c5815501e6 0x2392703cd8711c1)))))) (q (q (q (q (q (w 0x14842fa8db908be 0x259c3688e070a3a 0x38366f8865911f2 0x25e40fe814300d1) (w 0x33c60d84ed183a 0x136c0828dc10a42 0x23e432586d10a3a 0x3cc07d81870cb6)) (q (w 0x362c0d187df16ee 0xccc19081550056 0x17d43a140699bd6 0x17d60c380790e82) (w 0x381a034c5a500d1 0x37c432c89671a0a 0x16940d18dc1166a 0x5540158d8b00d2))) (q (q (w 0x1d0a034cdeb0666 0x14846ff89190bee 0x17d43efc8f90da2 0x24c470645f58346) (w 0x17dc55c49318346 0x115255cca41137e 0x23455c8c1b88ae 0x362459a8b490842)) (q (w 0x3cc07d89311b82 0x37ac19980690bea 0x362c0aa81a30056 0x148422f8dbc8057) (w 0x23e4368851d1b72 0x74c2d481a31be2 0x145c14685a31a56 0xc7467c83c701fe)))) (q (q (q (w 0xc6c0aa80cb05f2 0x68c6be40698056 0x307c15082d90b4a 0x32c17c831d19f2) (w 0x68c70645f582aa 0x36ec21084549263 0x74c07d8b491262 0x17d469580b10156)) (q (w 0x33e460f83c700d2 0x32c18d831d05f2 0x145c1468d8b0056 0x1d02015c15501fe) (w 0x36e2034c89508c2 0x2ae28e852108be 0x17d6421824d11c5 0x13846db8bd11151))) (q (q (w 0x23aa498c8ef09b6 0x135255ccd051a9e 0x170c2d185a10876 0x23e4368852108ae) (w 0x2ddc0d18187122e 0x5bc0b38de30402 0x135c16a83c50796 0x2fd411c851701fe)) (q (w 0x5540158203066e 0x2f3c55c443b8b4a 0x80c5fa843b040a 0xae015833702aa) (w 0xcec4e18ad51a85 0x5541468ab90877 0xb9c62044d78056 0x313c62e8aa08b43))))) (q (q (q (q (w 0xc7c4c68c20922f 0x33d42f84917922e 0xcec53782e7131b 0x135c1468ab91693) (w 0x31b226bc02b02aa 0x2ae45e8c3370406 0x30862fd88d4983b 0x34646d54c4191ca)) (q (w 0x310405586db0cc2 0x13b4611851c8157 0x23b446f878d1847 0x234c611878898db) (w 0x310463685fb11b6 0xdac1c480ab0b52 0x2ae460e8dc9129a 0x68c0aa802b09ae))) (q (q (w 0x1b442308ba88057 0x5562fd88da8157 0x165c0c38e0b0c51 0x35fc44b8c35010e) (w 0xe746ce44d788f2 0x2ea46fe80a29753 0x17525d4c28d14de 0x135c5d48c1d8636)) (q (w 0x135e2d28b6d19ee 0x21046a58ae30f1d 0x26fc1268cd295c7 0x17dc41c88d3111e) (w 0x37c432c896715c6 0x21c37c4ba9851a 0xdac1cf8ba89847 0x135c19b82d5078a)))) (q (q (q (w 0x288c2d285a308f2 0x2c62844d796da 0x2ae25d4c011041a 0x68c01584d708f2) (w 0x163c19b8bda89af 0x134c02a8b548b1f 0x343c3c04bdb943e 0x3146493845f110e)) (q (w 0x21c6c9812d110d 0x29ba636c1870306 0x16bc6fc897917b6 0x148426d8c5101f6) (w 0x37c447c86d10a3a 0x2f6e1468de715fa 0x27ea669c39d1ab9 0x28c2cf870712f2))) (q (q (w 0x17344db85dd19a6 0x38122cfc5a90baa 0x343c45049fb8fbe 0x368c2fb8cd38f12) (w 0x167c5ba89fb15fa 0x16a41ea8cf701f6 0x287a2cfc51717b6 0x18a24fdc5d50aee)) (q (w 0x175450fcd790aea 0x23e4368851d09b6 0xa342d789fb18da 0x17dc35449fb8346) (w 0x27ec2d48c4297b7 0x3fc2cf83370636 0x27ee01584d70346 0x2f32522c39d1489)))))))) (q (q (q (q (q (q (q (w 0x17dc41c4d058bba 0x29bc11983c49a57 0x31442904d4f863e 0x2bf447c86d10a3a) (w 0xbe2628cde718da 0x35765378e090616 0x136c6ae8d9b09a1 0x37c447c86d10a3a)) (q (w 0x3cc6f38c5115fa 0xa342d7828d01f6 0xcec55c4c519572 0xac0d18c511abb) (w 0xbe2628c9fb09ae 0x35f65378c130bd2 0x36264d7897903dd 0x17ec4538d0f0f19))) (q (q (w 0xe7c5b78d8919a6 0x2fd45e68233129a 0x3ec0798d7d0406 0x357455c828d0346) (w 0x135c01589fb18a2 0x16bc2bc8a2293f7 0xa34628c38b18c2 0x35f62d48c449abb)) (q (w 0xac4fd84d71aba 0x9fc18d83629abb 0x17bc0a485ed17ae 0x31640b48a8c9b13) (w 0x313c0f0827b050a 0x31741118916989f 0x379c07d80f305a6 0xa3419d894d1b17)))) (q (q (q (w 0x2f5a6cdc38b1316 0xe2c4c5828d1b16 0xccc19b8dae9b17 0xa342d78ba31b16) (w 0x68c6cd838b1316 0x357401589fb09ae 0x29bc48b8c4e9747 0x2c644a6833b1316)) (q (w 0x17ec39d49178716 0x313e6208d1f0ffa 0x5a42838d151589 0x313a68ac38b1316) (w 0x12c468a8a8d0afa 0x245c10082d303c2 0x168428b80fb01e6 0x25341508b190b52))) (q (q (w 0x16a42d08d890716 0x35745d1828d0716 0x68c01584d713f6 0x305c34a402b81fe) (w 0xdac5fb8be30ee2 0xb7c1748bf9129a 0x1ebc19d828d14de 0x363c68944d78b46)) (q (w 0x2ddc3d2836b0bae 0x37b44a686130e4a 0x135c16a85611bc6 0x1edc3cd80ff0a2e) (w 0xac5ee802b0676 0x1dc226bc02b1ab6 0x2b741508c671b8a 0x245e3d8857f13e6))))) (q (q (q (q (w 0x27ee2dc854508a1 0x1ec43d18c6716ee 0xfb420e825c9747 0x2e8425880fb16aa) (w 0x29bc2f085df17aa 0x1eb45d18de31826 0xcec3d087ab051a 0xcec48b87af17ba)) (q (w 0x1edc3cd80ff0a2e 0xac3d187b108be 0x1b544ce89c51ab6 0x1ec422f85210da2) (w 0x97601587a309ae 0x107658c8dc317ed 0x145c1e38de317ed 0x2e8226bc02b01fe))) (q (q (w 0x135c1998337166a 0x369c6e687250056 0xac07f825d032a 0x10760e9841c84bb) (w 0x135e6d38dcd0e4a 0x1c9248bc5a504b9 0x2e8e3d88c670ffa 0x13b41bd86930a39)) (q (w 0x1074537877105be 0xa342bf8ba31bc6 0x1e6c3db80ff0a2e 0xac48b87b10676) (w 0x135c12e802b18e2 0xac6ad802b01fe 0x29bc1748ba084bb 0x1a4e64e8352883b)))) (q (q (q (w 0x1b6c57c863d0f4a 0x117c52485210afa 0x245e3cd87a10f56 0x16a45d1c3d516e9) (w 0xb7c48b87a317ef 0x25345f5836b073e 0x2c2c6828c3107fe 0x1ec426b85dd14ca)) (q (w 0x2f643d6833b04ca 0x97401580ff0f5a 0x2bd212ec02b1ab6 0x31a41b283630192) (w 0x2f743d082ef18c6 0x356a12ec02b04ba 0xae015825d0676 0x2faa12ec0790971))) (q (q (w 0x2c132c01503de 0xe6c008820d0146 0xe5c6d344b9945a 0x145c3908de318ee) (w 0x6541e383cb0502 0x1444158899089af 0xa1416e491780f2 0x2bd659c8c76945b)) (q (w 0xa8432c86370789 0x9340d38cc51986 0x46c05f4637825a 0x21043a1878f1152) (w 0x259c4e440bf91de 0xc444a64bd98cb2 0x37ec3904bf99ae6 0x1d4c3b787690ece)))))) (q (q (q (q (q (w 0x305e2fd876a9827 0x69c48b85470d1d 0x325414a4c318562 0x1c0c37b8685133a) (w 0x31a61588b81189f 0x1d942d18c310ed1 0x2532618c02b0e42 0x12d46184c958752)) (q (w 0x270c5e78bf49863 0x31dc1cb8b189a27 0x335c3a38ddb03a6 0x135c6f18a6f05be) (w 0x29428b87530ede 0xea41848a6e89af 0x2c6416982cd0972 0x30c426b81d915c2))) (q (q (w 0x12e6015828d1386 0x1db426bc5f70ec9 0x12e4076802b1863 0x2afe2118abe8973) (w 0x2bd266bcd970e8d 0x2bd60e98ddb1bc6 0x283c1698ced0751 0x2fd2676c3c70796)) (q (w 0x36a2004ca6f0012 0x18dc3ae85a5051a 0x304c3a987670e42 0x1d746f6802b0972) (w 0x1d4c60987210c6e 0x2bd401584b90ece 0x2f6231bc02b0a2e 0x2bd63a38cd70236)))) (q (q (q (w 0x1d9457a8637182d 0xac3a9876f0ece 0x31aa25cc0ed0972 0x1eb40158749096a) (w 0x30c225cc4b90c6f 0x12e419c8af58676 0x11e461844b98056 0x30c25ecc4b90056)) (q (w 0xac3ac876319e6 0x304e25c839f1556 0x304c5fa820f122d 0x2bf40ca87211ae6) (w 0x1d2414683c7078a 0xe7c5558bd90ed2 0x2aac57a802b0972 0x245e25c802b073e))) (q (q (w 0x1d246d2859f0971 0x12e65ec89170056 0x167e3b585fb0ec9 0xac57a802b0972) (w 0x21c22f8a308973 0x67447385a9112e 0x3b425c49178f1e 0x1a3e158868e8973)) (q (w 0x28c651989050f05 0xa343b28a25182d 0x3b4512c4b90056 0x1db41c48b189557) (w 0x356257ac1951b4a 0x2b841c283871b92 0xce41a389c31632 0x2bf452b878e95fb))))) (q (q (q (q (w 0x6540ce8af50672 0x295e25c802b1556 0x3b452b802b09ad 0x25064a0829289af) (w 0x2f5a3c3c7871ab1 0x5a45624a579896 0xb74516827b151a 0x7845eb8a570b1e)) (q (w 0x167a2c7c38b078e 0xa342c7823315a6 0x135c5eb802b0a2e 0x2dac6a1458f8972) (w 0x163a2cfc38b1316 0x337c473458f81da 0x16a43ad4a578e86 0x91c08b8941010e))) (q (q (w 0x31dc28d83650b42 0x76416682d318ba 0xf1c15081950b1e 0x262c015828d17ae) (w 0x163e26b84b90716 0x1db46328c451925 0xce419d833718ee 0xac26b858f0666)) (q (w 0x3e4015c6370972 0x135e10089da8973 0x234a2c7c9f11149 0x17dc46d46378bee) (w 0x2d82555c8ef13b7 0x17dc4544af58112 0xe6c4d44afd9142 0x10ae21c842a9353)))) (q (q (q (w 0xbfa201c2430805 0x3a45af42ff851a 0x3d607380f496c3 0x30ca5ecc2d31b7d) (w 0x6fc3594c13917e 0x305e0658c3e8d67 0x2f42164c5610591 0x13f43ea4bd188f2)) (q (w 0x1f561038c4689fb 0x342a2c4c5370b11 0x69465f4c33834a 0x311e0cc8d74987f) (w 0x17c22c6c5370b19 0x55c1b34c658676 0x2f3e4e18bce82af 0x17258bc9c3162d))) (q (q (w 0x178c27e405d8356 0x31ae0ce8d0e89fb 0x113a649c19d1af5 0x291c6214cbf88c2) (w 0x1c14692814b19af 0x337e0778c6305de 0xf5213fc27f18f9 0x9ec1334cf38aea)) (q (w 0x2fb61698bec84cf 0x22ca652c3331949 0xbc45544d0b8afe 0x343e2ea84d309a2) (w 0x16d43d1857f18e1 0x1edc3928c671702 0x31c635987d298cf 0x127a68ac3871b59))))))) (q (q (q (q (q (q (w 0x67c391449f89fe 0x1c8e51a874889ff 0x28d63d881970f15 0x28ca595c3891655) (w 0xe5c61a4d1f832e 0x1c8c0cb84fe9a87 0x2c008826489ff 0xe146e4820d1bc2)) (q (w 0xa0419d89c30c06 0x80c11f8c6484cb 0xc4416486129ab3 0x2f4a164c33b0612) (w 0x14cc5d543098afe 0x15fc2ae893d0bb2 0x248e23189229757 0x22824f6c9ed0045))) (q (q (w 0x304a6aec7890246 0xaf41cb8c790612 0xf2c1e382a10582 0xb0415e8d428613) (w 0x357a6a1c3cb078e 0xf1c16082bd072e 0xe6c4bf4d738796 0x28d651a876892ff)) (q (w 0x71c0e588f11169 0x1eb42a98c669aeb 0x1cea633c7b10f6a 0x2f126bdc8d50562) (w 0x35ec2fb88ef18ae 0x319c4dd817f0cb2 0x77c5bb8d830e06 0x4ec0ca84b91aaa)))) (q (q (q (w 0x5041b5811702a6 0x83c1e583c5148e 0x312c66f80f303de 0x32c43328c6315a6) (w 0xbbc3828c450b52 0xf8453e417f9572 0x199608e818083df 0x2ae2633c08b053d)) (q (w 0x16ac658c3d51446 0x2ae20bfc17f19bf 0x155448d4d8385de 0x84448d4d898aae) (w 0x331c0eb88b09237 0xdec1e381f90f12 0x186430b836b06f2 0x1f5c302855b0ab2))) (q (q (w 0x17642fb88bd10de 0x362e2eb85cc998f 0x366e1bd8d8f8c32 0x1d9439d8bcb1161) (w 0x73e0e781d303ae 0x4ec5b9c24d16e5 0xdac1cb8c131797 0x366c3c481cf078e)) (q (w 0x20e466385b50e06 0x331e150857f0bee 0x1d942338c290d51 0x3b439d80fb01e6) (w 0xdec5b9813b058e 0xa8445e886f0fae 0xdac5e544678c9a 0x1e240e783c70612))))) (q (q (q (q (w 0x16d44f9860908ce 0x331c38e8719138a 0x15fc41c83d50542 0x363a184c5f711a6) (w 0x347c3d644678afe 0x20e40ee81cb0eca 0x2e244584bcb8f12 0x2f2e0ca87891796)) (q (w 0x75c39d85111161 0x19844a88bcb03a6 0xdac233871d0e36 0xc241e583c5032a) (w 0xf542fb88db11a6 0x2352184cab902fe 0xc261848bcb8bee 0x2f8c614c2df0ba9))) (q (q (w 0xdec6cd871d0c7a 0x1c2c6c5860a998f 0x18bc49e855b0df6 0x93445e87d70d0a) (w 0x156e1bc857f0bb2 0x156c37687031755 0x363c3eb85c506f2 0x1b722adc57f0bee)) (q (w 0x24f40f6801f0cea 0x1a1438f89c517ca 0x156c38e87130e32 0x304c2bf813b049a) (w 0x17dc46d883911a6 0x5fc1ea83130542 0xccc1908ab90b8a 0x252c5c4401f8612)))) (q (q (q (w 0x33340fc41ed9b36 0x16cc2ec86050ab2 0x1b5436989c5130a 0x24646ff82b50572) (w 0x1e240e781d30e76 0x21bc3eb88b103da 0x73e0ca85f7117a 0x2a240f6c5ad111d)) (q (w 0x331c38e87ff0cc2 0x1eb44df873b1b36 0x75c0e581df0f12 0x17dc41c8195039e) (w 0x16b449d41cf8afe 0x32cc2e942b58b9a 0x22842acc70905be 0x1c743ff863d056a))) (q (q (w 0xe6c3c48d9b198e 0x15fc0e783c91946 0x17dc46d883911a6 0x2ae40bf83d5003e) (w 0x2f2c18483370666 0x73e6cd878e803f 0x333c40382b51151 0x70445c87b5144a)) (q (w 0xce4477819503ae 0xcdc61a8b350e86 0x36dc28e43098666 0x347c3da455b832a) (w 0x1db42ad88b90396 0x156e07688410f1e 0xf2c1408b570751 0x1c74330855b078e)))))) (q (q (q (q (q (w 0x15fc0e7871b12a2 0x23bc42088e711c2 0x174e2d688968ab7 0x16d409d85430ab9) (w 0x17662bf82a1186e 0x22a2305c0f91b0d 0x182c40382b50ab2 0x73c38e863d0ab6)) (q (w 0x23842bf88410f1e 0x1ff20e7c8ef11ce 0x1d0c477857f0542 0x2544288455991ce) (w 0xf141b584670e36 0x74c45c87430ab2 0x239c477819503ae 0x1c0c680855c8ab3))) (q (q (w 0xa8409d8b730dda 0xf1c1e58d4306d6 0x239c2bf88410ab2 0x12541ed455991de) (w 0x4b420486170992 0x22a451581f909c2 0xad415c854306ee 0x295c51d85b308ce)) (q (w 0x1c7c4e28985100e 0x1b4c25c846b12c2 0x22e43da86d10daa 0x1f940eb81c10612) (w 0x23842bf88cb10fe 0x1d0c13688ef11ce 0xccc19b8c35166a 0x1e407c87b484db)))) (q (q (q (w 0x1b9c37b85d8856b 0xad4499867f121e 0xf241508c370276 0xe6c59a874304da) (w 0x15641998337186a 0x236442088e1039e 0x2ae400f88ef11ce 0xea200fc17f07aa)) (q (w 0xf1c6768a0f0e9a 0x1a043fa41cf8b56 0x35ec32c865d12ce 0xdec04381df030a) (w 0x1e244df888f1162 0x34ac0ca85f717fa 0x4ec07c84b9039e 0x5fc55c85ab0b52))) (q (q (w 0x31a2136c9db003e 0x15f466e42b988c6 0x271432385b7014e 0x61423182470cba) (w 0x2ddc39d8d7b1282 0x72c0ef8bfd137e 0x17dc651888f1162 0xc260ca83c1077a)) (q (w 0x1026348898706a5 0x280416684450045 0x115c23185270e76 0x11ec5004467917e) (w 0x35ec1e4828713da 0x22fc23385b90542 0x32cc2044287911e 0x2284272861b0e26))))) (q (q (q (q (w 0x119e3c4837b1aba 0xa1a2acca771401 0x175c30284090dee 0x12ac2ac8d5d08ce) (w 0x22fc3c48ca306f6 0xc246958d530bee 0x16a419b83390666 0x4ec25c870504da)) (q (w 0x5fc00f8ab90b56 0xa1e16f870884db 0x9b64ed826d1795 0xf12184c20319fd) (w 0x354a233c39b057a 0x157625c855b83ae 0x2e040cf8a070e05 0x364c2a982d30e5a))) (q (q (w 0x1d4c580882f0f36 0x30b22d9c2a11072 0x1622eccc8905a6 0x91c08b805b080a) (w 0xd441a980a7089e 0x19744b386470d7e 0x118c0cf81870cb2 0x28416f80fb16aa)) (q (w 0x8cc169831f0e76 0x223c65187ad010e 0x4ec2d985f70eca 0xf1c1cb836b01f2) (w 0x3b45e583cb0542 0x157609d855d141e 0x3bc06f8bb11401 0x31c5d8460b83ae)))) (q (q (q (w 0xa0c24f8a010a06 0x22fc651839b0792 0xce419987050bee 0x15746a981d7066e) (w 0x12e438285a904da 0x7c55c85ab0276 0x2a743a140c782fe 0x6540e581df0f6a)) (q (w 0x269c2a6829484db 0x46c15884630d02 0x1ed45bb87430cba 0x6540e581df04da) (w 0xa1c5e2426d912e 0x65c67e865912ce 0x315c45480f90f6a 0x73c19c85590eda))) (q (q (w 0x23343c7837b04da 0x210446c88e71102 0x22e42d4889711de 0x2ae42d5813b0972) (w 0x73e063817f003e 0x67c4dd854718d1 0xb4c3b6874308c6 0xa840438c3501da)) (q (w 0xf2c50787b5072e 0x75c46c80f9078e 0x22a2143c4b91172 0x1ed40cf8c7b0ab2) (w 0xa84141849f0c16 0xe6c59a83c90e86 0xce419b8ddd0eda 0x73c0eb82870666)))))))))) (q (q (q (q (q (w 0x4ec44b84b91172 0x210455c85ab0b52 0x233444088e711b2 0x7e0bf801f018e) (w 0x2f12063c2b11245 0x46c1a9417f89ca 0x22ca143c37b039f 0x22ea1cdc8331b22)) (q (w 0x2ce224fc8090972 0x198448245038666 0x4ec25c8d528abb 0x80c19b84d68c17) (w 0x27244b48cc289af 0x1e244df873b1142 0x17dc46d88d31072 0x72c0ca8bfd0ceb))) (q (q (w 0x285435746dd83be 0x72c36e86fb9a1e 0x4ec2d183d50c16 0x156c55c801f187a) (w 0x2e6a2adc13b0972 0x1d0c08d8695056a 0x77c3c78e070f6a 0x210445c81d70396)) (q (w 0x12e42d181950ab6 0x2ae400f8c3d0276 0x2ff427f86748ab7 0x159c14489ce8ceb) (w 0x2ac416c84850796 0x12ac25786750513 0x3e437d813b0c16 0x168c1ea855b12b2)))) (q (q (q (w 0x121655c801f187a 0x315c2558289017d 0x121447788b90f6a 0xf5418980f90df6) (w 0x30f409d84b90b46 0x7c2ad89591572 0xa262fb8ca2817f 0x26a42818485986a)) (q (w 0x7c2ad8959017e 0x19c40008218817f 0x60f586330a5a 0x4299853717c9) (w 0xa5c13a82fd0452 0x93449987b906aa 0x259c37386810003 0x7ae09686590cba))) (q (q (w 0x2fa10cc3370611 0x314200fc01f0b4e 0x2fe00f8ab91afa 0x1f546d883330b3d) (w 0x2fc61e838b13ca 0xa644e040bf803e 0x146a114c38b0bde 0xcdc2f6827f0636)) (q (w 0x262c1148bd7183e 0x7c05f85ab0716 0x9545398db08453 0x31841ea8ab7053a) (w 0x169c11485ab05de 0x2fe00f838b017e 0x29ba114c4f11a1d 0xad44a0427f9522))))) (w 0x352c3c787430236 0x2998276 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,33069976172687890742095584226902422332824149508110),(2,1683603422718953213516427619811334),(4,73146875104243433854058664),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(15,138555109679287),(17,515043509127709532471063355532),(18,11678310537),(21,869295344000442415),(32,747805852612901954708832616486),(33,827043686533867342118183862342),(35,774704907479539853),(46,3166841946425577600608726120151796729356886022),(47,9335174031210079281335),(52,8929151952371149709393),(57,138554908754100),(63,122406174417886809864421391),(74,932333094467485841),(80,927837191354318991),(81,1026919683100868776),(85,13023838208638473871374),(95,136352395387063),(96,52174511276858908223245567086349860904),(99,309519165923708230582120095758),(104,309519165923789313519502458912),(110,66498779112442267255906444),(122,100615985381400),(153,1094478076094881946),(157,1425454),(159,34155991763780352463994912),(164,626472622208523650349258932396),(170,16912449651),(171,66800641758581733673123996),(172,981886983952629915),(173,8412728724089973891266),(178,129207314636939),(185,465519862336850895076083253388),(191,126039482614154373561286685),(192,264946674421302465400494309390),(196,173175161962510),(231,11584825526706189361181),(237,8412728728487013326993),(243,166029410197518),(245,47688366808428672603897123629693132814),(246,11744886862),(247,1117015866313564343),(248,873792345753075846),(249,873796743799586950),(250,124804368777350),(252,14905419600110310195234),(253,873791246241448070),(254,873793445264703622),(255,873797843311214726),(262,107214464712872),(267,10846928735012546469894),(268,8929093428670369226921),(270,788223404620783751),(273,7121267470701444841606),(274,55012618834602977764950150),(276,5132051336895576141522558476599452),(278,1621361843598065703),(282,833262149740863630),(283,9298212975316300472413),(295,163425616307353245215308726278),(296,2150183021712667094620374800023562),(297,123315045737123898500644930),(302,264937304471297597586477891601),(306,76171513983568989845381297),(307,1053939631262097546),(308,1053944578930204810),(309,1053944579064422538),(310,337597496701606678385693261295030553141277),(313,7383693401798483610300883088785451),(319,828762948696940718),(323,11585118260681968443421),(324,98967590600825),(327,1059696320886729280101571313679),(332,2765610939821498281759280176622113285449449503),(348,34155991790794801254899726),(356,75264524470952838343073969),(365,4868293345967603203088656224075916),(369,8855301930079440609313),(370,11289920815357093109778),(378,1094498966748709010),(379,8929066404873044705419),(380,1089973376486105234),(383,1080969473349263407),(385,114859759342597481028821024),(388,8929061902373466005673),(402,1116976274834137143),(408,614054529363309102598229131288),(417,869296444452053046),(419,1121502422637977753),(420,74960522106096258303393944),(430,9335110971468977643707),(449,2515266397298923014271456770277404),(454,6899906541816393212043),(461,38884462646547523806025379523173154863),(466,1139536612692541596),(477,68915893012527811770310816),(490,1917155),(491,1121530463741477032),(493,14942313105852063088706),(505,252561531298705554139634548742),(508,15200585535083281694728),(510,1067481219825541326),(513,128103306305670),(516,15238109616787857825818),(519,12175256455500821782538),(520,262473514573395310948597170186),(521,125359158288584),(526,601694476432689138425144786974),(530,1053962173398221003),(531,981897982156300426),(532,1053962723153625226),(533,128657693171867),(534,1053962173398212746),(541,75264524470951738831388840),(563,869295894897729693),(568,684627416971264024),(571,1013430876330533009),(572,139104932995265),(575,309517351944682983435171766286),(576,8412728724089973784721),(578,136351522848936),(580,32342160285471893740584991),(581,1080987069898670224),(582,12987016787981905813536),(585,1522279351851835410),(591,9298167925581299433596),(593,3579082731497109848095),(603,1121521666641985730),(604,106115153797167),(605,264948790484262715057731133471),(614,12765628834200420999194),(619,76171218835662160956563612),(633,9335079443522806939842),(635,4464548965583463874585),(638,76473524289237686672859340),(639,5829873772406635765791),(641,869295345544462493),(643,9335079443521531822237),(647,1135030266232520860),(648,1585329197751205905),(653,1139516821147631786),(658,80273610948663),(661,8265123242997524987979),(662,282280554095039643588122443794),(663,1094478076094898330),(664,1982691),(666,13282196222757367775272),(684,1058471271858921666),(686,1950108670390173727),(690,131957033337000),(694,1491059),(708,277331515939561726010775109666),(709,2515288693821595256373964144181282),(710,307042983687456028022492430370),(711,940906973449409311594649436220),(718,1135039063399415980),(720,8633945524040772264110),(729,2297239484344119322082687600093330549342945327),(733,819754099772031079),(736,76473265980763713637466300),(745,136351186878542),(748,4543769840851472173141535474057297),(749,14942159955973048975366),(757,76473598022154291630325941),(760,9298280542513306992820),(761,1135043461982617780),(762,9298212957725321977899),(768,1837534626316075062),(771,37783396411922745173442592),(783,1974318),(785,1139544862318362829),(789,14351864145614343323654),(790,1860046026913169450),(791,411078048925814595148352666896638757109794),(792,15089733908562725388294),(794,15089887040847405711394),(795,15704465514),(796,3023169),(797,3514655),(798,3547451),(799,309519165923766794971811274812),(800,3318025),(801,3219725),(803,3481873),(804,3547409),(805,3449113),(806,3547417),(807,13087326310),(809,864774697848676383),(810,3547421),(811,3023135),(815,1008906378532102201),(816,3547423),(817,14647165183078376472610),(818,264946674421302465400494333966),(819,133605830877331),(820,11031603344631304355874),(821,14647165200672710262850),(822,788217906391629963),(823,3318091),(827,711652310853885985),(828,9187564044322335940742),(829,1089970077414260850),(830,1445681871819456550),(832,3481903),(834,3547439),(835,80273610948675),(837,80273610948709),(838,3383607),(839,4169432588349073522705),(840,3383611),(841,94906506713487256108621874),(843,3121467),(844,1121502422705234089),(845,711649014735487006),(851,3547457),(852,80273610948710),(853,2028448957264014187361744988487686),(854,1089951383434608754),(855,1135043461848514772),(856,15052993570294320398402),(857,87421711687819),(858,1080944184179867760),(859,3187019),(860,702641815480746012),(861,34156139369251542462447686),(862,2842959),(863,3481935),(864,24181431311148993462222862),(866,4169401060405050687502),(867,2842911),(869,27808651491857247890653210),(871,1116972981198831736),(875,3023201),(876,1099011914909311159),(879,3383655),(882,37783101309053563100954672),(883,3416427),(884,157786428801056),(889,13577348635934797013040),(890,1053922586415644778),(892,32340979549720044529565710),(894,10604142622),(895,1859759),(898,138555110088899),(899,136355885326525),(900,11585118278274758623261),(902,1418702609883955260),(903,1080994218401956011),(904,1053937981860438171),(906,209463475404880),(907,8633918497494601515146),(911,3383659),(913,5829873772406635765784),(915,463040959722099912403421888544),(916,2974049),(921,109411771653769707727052827),(935,2434178864865468816020628893401122),(953,34156139261156903793066016),(954,73449401725068866288173190),(959,24181431311140196295327758),(963,810742502202245148),(970,23879015370781403396653070),(971,9335174031210213761218),(988,94904624852840169098043423),(990,819735405792378934),(992,837749804301860922),(994,864771402066083904),(995,87971601694747),(996,1292583126337929242),(997,927821796849270862),(999,981864992377716826),(1001,1008886590141939808),(1004,123617277192009961460531234),(1005,4612172457219889520669),(1007,10589548122967930314784),(1009,16308265011),(1011,123708816728209),(1013,1135006073687965820),(1014,1139544862318100653),(1015,698111273925345311),(1016,134156727574711),(1019,1139536065151606978),(1022,4169450602747650113553),(1024,136905506963669),(1025,1094477525197996179),(1077,1053937981860438159),(1078,11806353092076122865689),(1103,981883686357368922),(1144,8264925050529462878257),(1145,13429788191944845393964),(1146,12322934001327489499206),(1147,1026937277300441282),(1148,3383583),(1149,2629919),(1150,176473763995674),(1151,1117015860474355808),(1152,129207382008015),(1153,1292568831210160160),(1154,1288079525166710815),(1155,708176663915671796788658708545),(1156,1292568830941724704),(1157,8264979067335235330075),(1158,125358017364121),(1159,3383599),(1160,1585320400517603359),(1161,981886980193509403),(1162,194065950040090),(1163,5030631863954619074666616045428762),(1165,140212952225284553751133286757572687487010),(1166,125358554357963),(1167,9335079442422154461378),(1168,133605830647955),(1170,11806425149669892284448),(1171,8855419025868775497821),(1172,1734183115005916078094),(1173,10551947470165694996494),(1174,86441775180659589822799886),(1175,2031798),(1176,76171477279204534488146013),(1178,1008911880251637793),(1179,8965991420966902775942),(1180,14630723674),(1183,109962371203209),(1184,14508844018487257410519054),(1185,1288082821822488590),(1186,19647258443765338347929626),(1187,2398346971950310744078),(1188,851266649557827642),(1189,3121505),(1190,1121502422705299632),(1191,76168193357941247314985006),(1192,3514721),(1193,2892097),(1194,309514329630138468605683433504),(1195,29319845686888028321480733),(1196,1085473625350676640),(1197,24181431293134594952708110),(1198,1292586425543950368),(1199,3121473),(1200,3383643),(1201,2892123),(1202,3121499),(1203,3416379),(1204,2580767),(1205,1134987379708313724),(1206,76169447916704787734986908),(1207,9335079445721964413122),(1208,1139531664957218976),(1209,3579082717203525926944),(1210,19647258394225192422604814),(1211,878304192523108507),(1212,14765744323),(1213,1414228693312036890),(1214,136353267761230),(1215,869290946961080477),(1216,1139516820342284448),(1217,109411771653779054783848495),(1218,3416445),(1219,16376553523),(1220,14315123807345938333762),(1221,16980418748),(1222,76171514204273408931692712),(1223,1139516821147631770),(1224,1589797059895279630),(1225,842260551895662682),(1226,136352328237120),(1227,136354475720800),(1228,1085473625686343855),(1229,1982519),(1230,3383631),(1231,4169401053257889218574),(1232,3579028681705249832974),(1233,3416411),(1234,2744607),(1236,1085473624679514269),(1237,1139543209829310624),(1238,4422065477593258662771390460035211),(1239,120960977592459),(1240,1134992872366907451),(1241,837755299443515453),(1242,2398328957551801262094),(1243,1990885),(1244,166578159345678),(1245,1771099121151472033806),(1246,95668787273862),(1247,837756402579324955),(1249,16711983288),(1250,3481969),(1251,1135030266030686301),(1252,94905289007684416478355482),(1253,34156139382775536758947882),(1254,37783211921949166198521888),(1256,209463475404832),(1257,46525008281619256032265559588387037194),(1258,2028404384168011861222355525255174),(1259,11142315338119445266446),(1260,19647258394225192691040270),(1261,16912449657),(1262,9150422825756194070571),(1263,120960977428639),(1264,869298094524850333),(1265,1008893737504424032),(1266,1085473625686335657),(1267,1080977169931051089),(1268,14698438810),(1269,20771479611373918284407259527203119136),(1271,124806113878154),(1272,14020088508102268911676),(1273,13577366650333239574576),(1274,7084252354570109820987),(1275,133605830336563),(1276,125359158337730),(1277,911224818389405779267588325390),(1278,1103507266723184834),(1279,134703866200201),(1280,125359426732226),(1281,7084387452663326171179),(1282,6789194545575311499273),(1283,238046415151118),(1284,24181431311140196295327761),(1285,720663361889640587),(1286,1094477526070542490),(1287,106115221528736),(1288,123709823721632),(1289,1135041812513849533),(1290,133605831188693),(1291,1094498968963555482),(1292,8154384215269987958920),(1293,157786428899360),(1294,436899743537553434),(1295,9335110972018800468136),(1296,14698520730),(1297,133605830910135),(1299,1013430876196315281),(1300,1053963273782280396),(1301,13356005721448725102666),(1302,8855504605810728960144),(1303,1026944423790395545),(1304,10552519480646496944159),(1305,1288061931168718877),(1306,8855148809893817745441),(1307,12765709902292852490266),(1308,190771777732640),(1309,13577312604388663763017),(1310,3579028681705518579744),(1311,1121523863249158325),(1312,436893146467786778),(1313,13577312604388730871887),(1314,1139544861915488429),(1315,8966176068551893532811),(1316,4169450606599229530144),(1317,4169432588351288246304),(1318,97318457368710),(1319,1139516820946149533),(1320,1418702609883824188),(1321,4612208489316651335712),(1322,228704928890912),(1324,309517654212968340240143351840),(1325,1589839395724034140),(1326,134156727984363),(1327,1139544861982597307),(1328,34155069322960886986653713),(1329,37783101309060161311834191),(1330,1139547611231748280),(1331,133606434816171),(1332,1139547611231781084),(1333,111225344855148633803726895),(1334,76171477324280667164786862),(1335,828762948696916136),(1336,1562802403186180128),(1338,1121529913046130869),(1340,131957033336999),(1341,12765561280205473407007),(1342,1117015867118911671),(1343,29319845686895725909377038),(1344,3579082724901046706193),(1345,120410080764043),(1346,37783101309053013278023709),(1347,37782510941170765541015584),(1348,10551893412126692425745),(1349,96718234826095207838384153),(1350,1139540462862344379),(1351,111225787599529900205940815),(1353,106113609998385),(1354,846779546028163211),(1355,5801308950768048885682414486290463),(1356,2398346976348357255194),(1357,6715331001493094449206),(1359,72542670448848202592682128),(1360,869297544769175725),(1361,157240564908063),(1362,34155991687204313848217632),(1363,711652310518341665),(1364,7490215850328657715346),(1365,16913465468),(1366,106115489857585),(1367,14020088509751939129436),(1369,16309305557),(1370,139104530219221),(1372,2031858),(1373,176478126571552),(1374,117570471193471488694116358),(1375,129207314391179),(1376,1058466873409495179),(1377,76473192009122789901680778),(1378,1139516821147566234),(1379,9335115471767922434203),(1380,3579082725447983947802),(1381,73449401720555920811966598),(1382,846779546028187787),(1383,1058449279075721355),(1384,1058452027854921882),(1385,1094477526137757862),(1386,9187564022332975931565),(1387,6715317473095985897526),(1388,8412710713539151020189),(1389,136904768422005),(1390,37782916796570231252451357),(1391,136904500150466),(1392,1121502421899804825),(1393,6369290704535133481699118665924639),(1394,11806479192865622130720),(1395,120960977182867),(1396,11806479192865622065184),(1397,9335174029557926109352),(1398,1139539913106481325),(1399,1139540462862180509),(1400,1139539913106366621),(1401,8965959894120512471208),(1402,986376289995858059),(1403,29319845736435871566487583),(1404,626472924476854024459007885506),(1405,819742003801768075),(1406,16644784218),(1407,309519165923712737481087778833),(1408,837768498281513018),(1409,309519165923789313519569469472),(1410,932347937874485393),(1411,8892393620597372199057),(1412,3579082731497109839897),(1413,9335174031211018780849),(1414,15906595021),(1415,1445681871819456526),(1416,554655475059841308543908249744),(1417,8265136760399987286172),(1418,123616834470152191827386402),(1419,76171514204273408931684519),(1420,1121502422705299616),(1421,123615100291544634567647238),(1422,117269494144196338226946082),(1423,37781330205425513064038426),(1424,122407096840658888262115334),(1425,8412728729037172129949),(1426,122105197422654854925770786),(1427,102816485294234),(1428,819754099772031030),(1429,986394433816969373),(1430,1139540462862295197),(1431,41874373622328765723465496250787741743),(1432,282280555164973319511150526504),(1433,6899902026121131114550),(1434,106114483200145),(1435,1094478076094660755),(1437,7121294492848293650486),(1438,70427603630808318149271692),(1439,1121529913046163637),(1440,869295894964723857),(1441,846779546028318867),(1442,226505905635360),(1443,12215058456),(1444,5111783787408652459349597444489384),(1445,7158183480144327598234),(1446,8633913996085943459883),(1447,9298023808193931870364),(1448,9298023808193931911324),(1449,842273747042099354),(1450,106664641511558),(1451,16309305525),(1452,3367548648892260790728930442054176270729756678),(1453,66497856833787026402869393),(1454,123159194714208),(1455,87421376086040),(1456,10671439896),(1457,2089335797133173826439968242941962),(1458,76473561110659443088392348),(1459,15369437304),(1460,1950085030084952102),(1461,1085473625619234989),(1462,1974499),(1463,134706416558269),(1464,8670987649669068832938),(1466,139104933011682),(1467,927828394320977935),(1468,105565330923584),(1469,12886392896),(1470,13825917006),(1471,15033876576),(1472,13577312602188029493265),(1473,16107618416),(1474,87421443194934),(1475,7600896314770914394139),(1476,1585335794820972573),(1477,12215107614),(1478,138550679928935),(1479,16912924796),(1480,12322934001327489499150),(1481,7600923336362504347663),(1482,8412584591307564245127),(1483,564559297937638673671957897362),(1484,579413066993516285054074077322),(1486,986391134678106271),(1487,846779545692659851),(1488,810742502202261534),(1489,139104933011690),(1490,4929100957977402469016370397888576),(1491,1135026963334570077),(1492,1026919682631073959),(1494,12322906976431257542726),(1495,12322906976431257542670),(1496,8301958174457740894356),(1497,55919534564749182701256838),(1498,106664104812682),(1499,986391134476787871),(1500,9187505475537685807239),(1501,986391685037899935),(1502,869297544769216672),(1503,1139547611231781052),(1504,9335151511563211866284),(1505,7195099482442733838508),(1506,15385679030048141312060),(1507,1121502421899878560),(1508,8633787863964255625246),(1509,16107118704),(1510,1121530463741477031),(1511,76171514204273408931692711),(1512,9187568552321285021865),(1513,13577348635934797389872),(1514,16443531443),(1515,1139516821147680944),(1516,869293696008462448),(1517,80273610948729),(1518,16241639454),(1519,12765628834750780792858),(1520,120960977428637),(1521,11585037196439035723823),(1523,9298140884736309698590),(1524,9187347846252058771629),(1525,1121502422369714342),(1526,869295344739156113),(1527,869295345141883040),(1528,9298212923638247186507),(1529,1139516820946280621),(1530,8929061902373466046630),(1531,139104933011663),(1532,616568195125877223662843969680),(1533,9187347845151808798750),(1534,10604191774),(1535,1288046537804562457),(1536,9187532497135450030186),(1537,7158183480145334190214),(1538,1135030261869920349),(1539,8855364996965891448886),(1540,7121262966551994310710),(1541,1026944424931451074),(1542,123707272380440),(1543,7600878300365559554063),(1544,1585329197751590944),(1546,235851754471456),(1547,12617998483),(1548,1139516820879220912),(1549,113813010628689),(1550,133605830893751),(1551,869298094457921712),(1552,16107069552),(1553,264943046905883796468719206431),(1554,7084252339176946802713),(1555,7121168378859754864656),(1556,16309305395),(1557,869295895300268189),(1558,8265069165717538734161),(1559,58337459954917691727519774),(1560,16644243480),(1561,292766964282286097),(1562,1116991675178483832),(1564,37783101309056309732311057),(1565,13355924648408021327914),(1566,133606837543095),(1567,292764765259030545),(1568,16242311280),(1569,16309371058),(1570,133606367781047),(1571,34156102417216046910119953),(1572,1026944424931246237),(1573,8965959894120512495790),(1574,124806650757288),(1575,111527207249060129654824974),(1577,8412526040113757872262),(1578,869297544769167533),(1580,68915671624569631903293594),(1581,1090000867967975594),(1582,68915893003520062491336849),(1583,828762948696875143),(1584,1094478076094898346),(1585,1094477526137757831),(1586,76171514204269011489185972),(1587,6494042137350181625995),(1588,279805884750195533073965260814),(1589,53332421107741),(1590,708167596529302829295919693855),(1591,842273747646005278),(1592,67705712670180088998838368),(1593,626466575550026989830371754123),(1594,14698242187),(1595,810742502202212376),(1596,1053941280395296874),(1597,2292167328366708793777896890294289),(1598,1026919682631098536),(1599,15235211402),(1600,927840490828922958),(1601,264948488252807814148411097105),(1602,80273610948723),(1603,133050705985670),(1604,1008905284121591904),(1605,14630674522),(1606,981870484633411611),(1607,86446239585456102966550542),(1608,702645114417979425),(1609,3579078221848289452046),(1610,5111783772597318875670584388583580),(1611,12483190842),(1612,15704416362),(1613,16242262122),(1614,711654509138894875),(1615,1008885483583037465),(1616,225322920576877649162462814222),(1617,98967590600806),(1618,1139516820879220896),(1619,139104395731126),(1620,225322920576877649162462814225),(1621,1589814102325461023),(1622,34155733486838173420224543),(1623,869298093987979409),(1624,136355146850487),(1626,11806425149670160719904),(1627,11806208974138932191257),(1628,123154362851424),(1629,8265069139324829949967),(1630,2914801762269296590879),(1631,12322861933837510909966),(1632,869297544030847121),(1634,264946673646399610962649014289),(1636,11806461196059701379097),(1637,56825417187140972093513867),(1639,106390084321065885076029457),(1640,8412728714190879137937),(1641,8043483033760837140511),(1642,29319845596812736635076634),(1643,8965959893570420949131),(1644,37782510941179011878092831),(1645,1445740694684819470),(1646,8707709976289488486413),(1647,136351992701103),(1648,1139547611231649980),(1649,1121502422705283232),(1650,14020088509750865256508),(1651,1292559484488859662),(1652,8458542304514273450104985848602655),(1653,104576031414278396255363103),(1655,1445705512124678175),(1656,27505460743210812423012383),(1657,1941731),(1658,16108036264),(1659,1139544311555612853),(1660,103916131229862),(1661,13577348638134156230704),(1662,86441553765684210439553055),(1664,13577312604388663779376),(1665,11142306355109513519118),(1666,9335174031211018780839),(1667,436893146467786766),(1668,1771099121151472033809),(1669,8634085101539662078048),(1670,7600761188634916823101),(1671,601707171519056823166805721244),(1672,1002758937318736161087940681743),(1673,623997044361407767068206882996),(1674,869297544030838929),(1675,1000285777286411091199117246489),(1676,1288072927291637791),(1677,626470506071704371203474423965),(1678,8892357563211104788625),(1679,1288061931101593625),(1680,1876082),(1681,23878683284360327426474001),(1682,7158165463545855164550),(1683,279807093454708262015361998880),(1684,34156139369260889183739936),(1686,279805884528888647386187292704),(1687,6936682921528617173085),(1688,279803768724178326555694850080),(1689,12214992912),(1690,136354073067610),(1691,136351656935452),(1692,1585388571379499040),(1693,15975290212992829071374),(1694,708169407630230618701518069786),(1695,8458542304514273450104986184146975),(1696,12482723895),(1698,76472675437228434505547921),(1699,166582521921568),(1700,264946673867810079443064709137),(1701,9150639005139001606187),(1702,23878388113937700028153887),(1703,7121289990349184712878),(1704,37783396411922195417628704),(1705,15033376864),(1706,16644833376),(1707,8855491110951476633678),(1708,76171514204247570341306537),(1709,16644292638),(1711,1080962878159519856),(1712,7600761173241754034209),(1713,1121529913448792245),(1714,12885893184),(1715,16644571200),(1716,7084252339176946802719),(1717,1562817797959811164),(1718,1026919682966642856),(1719,14698496147),(1720,10551803340134145040398),(1721,72542670448848751811600496),(1722,72542670403805058888892465),(1723,5801308950768048777652101878333487),(1724,1139535513248047272),(1725,1080943082251624495),(1727,9335169500120178032760),(1728,9335151511563211907253),(1729,136351992701107),(1730,1094498966950027442),(1732,18777475348516194467834805788690710562),(1733,16309305461),(1734,8855491099955487432747),(1735,14020619994981913690172),(1737,7600896314764337471503),(1738,8855364976073895190575),(1739,1288082823701585949),(1740,2497920322691202856480934976412148076640460817),(1743,74960522106096806716907640),(1744,12885844032),(1747,711654513232846881),(1749,16242032718),(1753,54408008319310178454085665),(1754,1139516820207952017),(1761,1121502421430018193),(1763,16309428402),(1765,5679728343125351036208532320026630),(1767,711652313672720417),(1768,8929075414271926919334),(1769,16644685902),(1770,940910601039015841510602686524),(1771,264946977058585738679398121486),(1772,383793754338753357110657146894),(1775,7600927850414807457873),(1776,6789212565475876470904),(1778,1085473625686122641),(1780,9298140900131283918875),(1783,131957100494895),(1785,138555110088930),(1786,129207851778267),(1787,16376553706),(1790,1876089),(1792,16644522042),(1793,92369178402950),(1797,157794750439456)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575820,get4 s2575820 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575820 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6215ac2df0f71 0x4ec47387430562 0x35ec66288a085fb 0xbf42fb88d30e76) (w 0x77c1148d5b1c02 0xf5407c8d5503ae 0x2ae405f813b0972 0x3552255c195003e)) (q (w 0x297431245338972 0x239c136878e8a6f 0x412136c1d70bee 0x2e04053860902be) (w 0x223c3c4873b08c6 0x9b446c88d50eca 0x192c4e2864706a6 0x196432d865d12ce))) (q (q (w 0x356c7008c6d191a 0x2ddc29b85cb0452 0x14cc0eb81dd03be 0xa8413f82df01f2) (w 0x16a40ca801f078a 0x2ae405f813b0956 0x7760e58d5482bf 0x313429f80a30b9d)) (q (w 0x8a229bca450c4a 0x337229fc4f1143e 0x164c32380a7048e 0x328c32e84631952) (w 0x223c39d8d7b1142 0x38041368c8f11aa 0x77c5bb853f1ab6 0xf040ee8d5503ae)))) (q (q (q (w 0x16a40af8333066e 0x2fc09d84b90956 0x57e0ca801f1572 0x9720eec4b903b9) (w 0x17dc469873b1af6 0x356c70082fd191a 0x7746aa81df0452 0x4ec0ca84b907aa)) (q (w 0x23fc03e8c6883bb 0x22c44448739185a 0x12e40e581c7116a 0x13c46fa822884bb) (w 0x2e04502829485fb 0x271432386810152 0x35ec651865d08c6 0x323c46a888f0e76))) (q (q (w 0xbf46ad8e0104da 0x9746aa81df16ee 0xefc1de81dd0b52 0xdac1cf8399073a) (w 0x4ec25c819502be 0x57e00f8ab9017e 0x13fc23b86210b99 0xd4c34a863b1462)) (q (w 0x8a46ad8e01191a 0x9fc0768d5505be 0xf1c1e5836b073e 0x2fc09d84b901f2) (w 0x35fa0eec3d5003e 0x77212ec39d0512 0x2ae41ea85af183a 0x195c54441dd82be))))) (q (q (q (q (w 0x46c64f85b90e72 0x1d7c2ec88ff05a6 0x22243d38c890f0a 0x9b61508833116a) (w 0xe7642085b31079 0x1c8c3b881ab0e49 0x65c3c343c189fe 0xf04169841d18ee)) (q (w 0x1a5431d8a30883b 0x10746ad8c8d06a6 0xb7c13682fd073a 0xdac1cf827f01da) (w 0x3e41e383cb141e 0x7c0af8ca50972 0x2fc09d81dd0b52 0x834240426d9572))) (q (q (w 0x18a42938af1145a 0x65c5d0420d8a0a 0xf041668c770f0e 0x1d0c5c08896873b) (w 0xf062fb854711ce 0x10142bd805918fd 0x2354447873b14c2 0x271434082950782)) (q (w 0x614141827b0cba 0x2845bb8a2d05ba 0xa0e6ad8c8d0542 0xa0c6cf82cd0511) (w 0xbf40ac839d1c02 0x15042f18d55041a 0x329425c83c90a6e 0x3e419c81dd0b52)))) (q (q (q (w 0x2ae40af826d066e 0x97400f80bf0276 0x57c652826d066e 0x1ec0c34159803e) (w 0x1e240e9873b02bf 0x198407c8d5b1466 0x223c22f85210db6 0x38040ac81950b5a)) (q (w 0x65451941dd817e 0x74c0af8742841b 0x3e43da820d0f1e 0x117c29086db0cc2) (w 0x16b40ee85f7112e 0x2fc7008159032a 0x2f2c47341dd9aaa 0x12120eec1dd041b))) (q (q (w 0x976652898117de 0x77600f815903ba 0x138c246896317bd 0x311c447426d8246) (w 0x1eb43c4873b1142 0x311c44b428391a6 0x1ed43c787431152 0x16b414185f711c2)) (q (w 0xf5405f8ab90452 0x72c00f81590b56 0x7760ee81df03ae 0x972141c12317bd) (w 0x83400f815903ba 0x776299813a82b3 0x9763d68a330f11 0x646980011141)))))) (q (q (q (q (q (w 0xaa41ba84350b19 0x2b8c4c18bdf054a 0x1d0c45488970532 0x17dc3f288e10f1e) (w 0x268c37386810002 0x323432c865d12ce 0x2ddc7008d5b191e 0x2ae42e282290b4a)) (q (w 0x6540e581d703be 0xf542d886150626 0x4ec0ac801f0b46 0x1212000c1dd017e) (w 0x44ac8ca51356 0x5642d38159003e 0x21c0f58cfc8003 0x56659a8c88817f))) (q (q (w 0x1e720eec3dd03dd 0x1cba0f5c653154e 0x6ec3a941ef8372 0x1bfc2ea42299052) (w 0xbbc66b428985de 0x1f12152c14b0533 0x3bc15280f50376 0x60c6ad40f583d6)) (q (w 0xa9628e86db0cc2 0x45c0a98141174e 0x3cc07c8bdb0532 0x3d60008ab901ea) (w 0x1a9444789511821 0xdcc4698cc90b52 0x214c46a876513d6 0x17dc43788bd11b6)))) (q (q (q (w 0x3d409d80011c02 0xaa407c81ea8553 0x26146c742a98002 0x15fc1b98cc90d3e) (w 0x214c46a876511a6 0xf5470085f711b6 0x2ae400082a90b56 0x7d451140f581ea)) (q (w 0x3d607680f48553 0xb7627089d119c9 0x1f1217ec0e70f59 0xe4c639433781e6) (w 0x108426c433986ce 0xe760e68cca86eb 0xce619c825918e5 0x30fa1e0c0011ac9))) (q (q (w 0x1d9439d87ad065e 0x21c683441d8bee 0x33c697447788be 0x14741ca8063019f) (w 0x192c4a88cd3020a 0x223c35086a506ea 0x1eb41978477124a 0x3e420e85f70eca)) (q (w 0x10761e080f50276 0x1074242c0f317b5 0x17dc66987ac883b 0x12140a5814102a6) (w 0x4e45a5441d883a 0x1d1c3ac83950957 0x6540da81bb03d6 0xf0407a8001083a))))) (q (q (q (q (w 0x13c4f387268783 0x3b41e040998132 0xd9417681f08783 0x4e435c441d86ce) (w 0x19f41db44f1828e 0xf061e08bca89ff 0xcbc48288fb1249 0x17dc6ad87651142)) (q (w 0x11dc44745339c02 0x14cc2fb87ad06ea 0x4ec00080f91aca 0x24921e0c0ed0782) (w 0x141c6a245338d4e 0xde05a82db006e 0x292c36d86090a65 0xfb216dc2af0a42))) (q (q (w 0x11cc237850701ba 0x18c009808d006e 0x39c5058720806f 0x6f40d481bb17fa) (w 0x1d5206ec1951aca 0x3741e041ef83de 0x1e7206ec4850002 0x115444743c19ad2)) (q (w 0x15416d845708be 0x3746b285f7009a 0x1aa2299c13b0002 0x14cc06e85f70192) (w 0x4dc07387468a67 0x14dc07681ea8a6f 0x359429981bb036a 0x1e2229bc0dd0002)))) (q (q (q (w 0x6d42fb86a9026a 0x132424a8410826b 0x4d46ad44118996 0x359429981a90a6e) (w 0xda06ec00101ba 0x3745e54037839a 0x97c6c1836881bb 0x14741b580ce826b)) (q (w 0x1b4403183b5020a 0x1f7c197864b0d3a 0x60c3b2865b11f2 0x228409680ed19a6) (w 0x26cc27b40cf8bee 0x3b426d84fb0eca 0x356c067853389a6 0x46b28e010bee))) (q (q (w 0x37407a80f9026a 0x13dc17e8764819f 0x1e244d988a109c6 0x5340008d650bee) (w 0x3d60be814b026e 0x16e20f6c45f03d9 0x1fba17ec3b90c12 0x3d42fb87ad03da)) (q (w 0x11c2067c0cf01ba 0x33c24240dd81da 0x3d60f88368819f 0x7ec0ff80ff0695) (w 0x3760ee80dd1a4a 0xf040da81a90ee1 0x21240d487a281ff 0x7ee27d84d283db))))))) (q (q (q (q (q (q (w 0xd2e42981a90f59 0x6a434d43c18bee 0x3e41e044858f8a 0x33e5e580cf0002) (w 0x1b3a27bc2991571 0x14fe27b853781e6 0x24c424685a9112d 0x27ac35288e112a2)) (q (w 0x232c43f88ef15d2 0x352c1aa455b855e 0x1a7444b86910b52 0x48c4ab83b708be) (w 0x201c157837109c6 0x151c4ad45679082 0x2da4366459f8a8a 0x101425d84cb0a96))) (q (q (w 0x136c283847308aa 0x18c01b80df02f2 0x3314650874300ea 0x23846a58ab519ee) (w 0x236444088cd07aa 0x216c4738807055e 0x21040968ab9001e 0x1e3c07c87b50b52)) (q (w 0x216c420855b0ace 0xde47388070002 0x19744e286bf13f5 0x11ce22f8cfd010e) (w 0xedc34e88f9120d 0x11cc44b803706d6 0x210415780f90f6a 0x14fc45488d9100e)))) (q (q (q (w 0x33c473800110b6 0x117c04386c0806f 0x3e444b8d4b0f6a 0x136420284210846) (w 0x239c40382af006e 0x33c000885b0a7e 0x4d401bc0cf0a6e 0x241a09ac0cf0a6e)) (q (w 0x11ce28e86db0cc2 0x16e41b7836d1b11 0x1a9c265c9c5076e 0x14fe29086db0daa) (w 0x2b2201bc5ad006d 0x132c32e455b88be 0x2902265c8f90d3a 0x225c2d9c12d08be))) (q (q (w 0x210407c87b5006e 0x33c45488e7026a 0x46c27d878e806f 0x173450b8ac90be6) (w 0x225c1ea845f16ae 0x134c210842309b6 0x3e43da803709b2 0x4d442088e71572)) (q (w 0xde0678537019e 0xf542d4855b112d 0x22a42718ab91446 0x5040a987b50f1e) (w 0x45c06788e70296 0x9b42e94135806e 0x216c09b878f0ace 0x238423988410002))))) (q (q (q (q (w 0x4d447380371152 0x9b6067800110b6 0x4dc3c785ab0acd 0x11cc000885b11ce) (w 0x216c01b813504da 0x9b606788a90002 0xa441b7836d1235 0x132c340828f08d2)) (q (w 0x241c157865d0c76 0x201c6a582af1942 0x2364465887f0fca 0x137c26e8841022e) (w 0x138c3c781370f6a 0xdc09a88a904da 0x33c473800110b6 0x14de35e8bac88e7))) (q (q (w 0x232c43f87e50a7d 0x380a29fc45f1082 0xfec05c80b7039a 0xe8c145859b07da) (w 0xa8414f821b186a 0x102c53087430a7e 0x2ad423985ad112e 0x23341ea88e119ee)) (q (w 0x12408b88d91102 0x216c09a8053009a 0x137c26e88e70002 0x138c3c781370f6a) (w 0x13844778ab9006e 0x73606788a904da 0x225c22f84cb19f9 0x21fc3f282af0b52)))) (q (q (q (w 0x1ed445488411196 0x11ce2d588068747 0x1e3c09b81cd0746 0x9b426e84e309be) (w 0xdc09a88d91152 0x33c473800110b6 0xb7c26d8cd4839b 0xf5455c85d51a1e)) (q (w 0x216c420878f06e2 0x245c239426d8002 0x5340a187b504da 0x45c0678135039a) (w 0x3243674135806e 0xde01b80cf026a 0x1ed407786b30d9d 0x6f40d4878f0e86))) (q (q (w 0x33c42d8037036a 0x3cc06e40378002 0x33e27b85170002 0x356c05f85a5111d) (w 0x3762e2831301f2 0x138409ac3730c0d 0x234c06e8036839b 0x37609d8e010bee)) (q (w 0xdc2d38ab9019e 0x33e49c80370b46 0xaa2136ca950839 0x134c06742998532) (w 0xd9438387f08747 0x4d446d441d85de 0x4d670085f710a6 0xe8c26d8ab9083a)))))) (q (q (q (q (q (w 0x31d456143a38002 0x10761778a0d0b46 0x10742fb853310a5 0x33c55c83a3006e) (w 0x33e01b85a70002 0x32c455c80dd1271 0xa9206ec0370b4e 0x7cc02a84d109b6)) (q (w 0x145c0ee85d501f2 0xf5406e8921022e 0xda067c0cf1572 0x1c82067c0cf0b46) (w 0x1e8a06ec1bd0376 0x33a0eec7af17be 0x33e07c80010782 0x2f8a152c9671a7d))) (q (q (w 0x97c1b443a385be 0x12b425286ae883b 0x132e20d84d088e7 0x135620d815309a9) (w 0x28a226fc63d06a9 0xabc2da44cb8996 0x1e04143882e89ef 0x91c31645338f46)) (q (w 0x11b427e815a8a7f 0x26dc500415b88ea 0x31e03e80c688db 0x18aa23acbb706d1) (w 0x1b9208fc11f0242 0xe044f841218576 0x1de441d883d1086 0x51c0a586b489fb)))) (q (q (q (w 0x166e54989f28acf 0x172e462887907d9 0x174e1ec801705e9 0x2f7a2eccbb9078d) (w 0x2f7c45545378a6e 0x10922f1c8e31132 0x350440545ed8872 0x163e2c788a28bdf)) (q (w 0x1ebc3b88a850f61 0x1d722f9c7a50f46 0x28d43b3875b150a 0x2382303c5f3032e) (w 0x4b4264460b8bf2 0x189648286c70993 0x18b640a85ff1141 0x1e9a305c60b103d))) (q (q (w 0x18ce6e7875f193e 0x191e40f85ff11a5 0x21520f6c1ed1111 0x212a32bc8b30352) (w 0x4b429b46718352 0xdcc61681208a6f 0x213445a88b30e72 0x29ec4b289f08243)) (q (w 0x22cc29587a706e6 0x19d642688b51136 0x1eba338c6710f49 0xe5c67146578cae) (w 0x1af654989f08cfb 0x1dec3aa81970f39 0x1b760d087468d8f 0x2dea2f9c6070be6))))) (q (q (q (q (w 0x1dba303cb470376 0xcb419588ef096a 0x178c1a785710b1a 0x1a9c4b0871f0772) (w 0x1b6c368836f06da 0x1fa4471851d12e6 0x215c22f8b028b1b 0x16143a746fb950e)) (q (w 0x8bc3ee88c3092a 0x2b944f88ce50c3a 0x1cca24ac3730606 0x125442b89f10afe) (w 0x2f7c20584c70df6 0x1c7c4b086db0d4e 0x147436989850da2 0x212c1b9858e892b))) (q (q (w 0x161422f87148b0b 0x33ac3ce46fb914a 0x2584574884b10aa 0x147436d86d10d4e) (w 0x29ec0e6879c8e0f 0x1b444b0840b092a 0x24143d741cd8a3a 0x147436d8661039a)) (q (w 0x117c38a89f0839b 0x1c2e1b981a90f62 0x215c3ce845f15ed 0x73432b840b0e16) (w 0x1b020e6c5170df6 0xd0444b465780fa 0x16d46ef86051902 0xf2411d82a11606)))) (q (q (q (w 0x375430b836b078e 0x1b5436989c5130a 0x224c44c8d570a3a 0xd0461546059122) (w 0xdac5568b028d83 0x166e2cd858e8e17 0x2584205873317bd 0x1ec4a147158e3e)) (q (w 0x1b6c33081d30e6e 0x1af635e89f28e47 0x211a393c0f716a9 0x17e43de47338342) (w 0x18de31b88e08bf3 0x273434e85d70811 0x32da3a6c37b15ca 0x25ec5e2474f91fa))) (q (q (w 0xf8c1f2850a8edb 0x2f8c3f185728f0f 0x1c7c348840b049a 0x1f5454388b28fab) (w 0x1f7e1b98ae90d3a 0x118403e80ab0a3d 0x1d7c0db87388157 0xb545e340dd81ba)) (q (w 0x1a7c348876c8fc7 0x12e430f476d8d3a 0x1ffe000892e8feb 0x1f8c4d4867d1911) (w 0x201e2ff88148cfb 0x74c2e18ae11679 0x1114221843d05b2 0x21241b98dd485b3)))))))) (q (q (q (q (q (q (q (w 0xd4c4fb861a9013 0x234e1978ae4918b 0x1c4a47ec6d30919 0x2f7a47fc9f10faa) (w 0x2f7a483c57f1ad6 0x1c7248bc9f112ca 0x259c67444df89be 0x173a48dc6591233)) (q (w 0x1b34294863d056a 0x4b42058bdf0976 0x12ee0d18cac856b 0x4ea490cbc90f61) (w 0x29c453d49238b56 0x12b46e949318352 0x168c1ea84729267 0x6b4091874c88e7))) (q (q (w 0x239c3b4878b065e 0x3e4497474d90ae 0x1d9a49ec4ad1277 0x17ce2f988e111a6) (w 0x248a36ec19b0db9 0x1b7457488d3855e 0x245c3b68d5b0be6 0x359c1b9893d193a)) (q (w 0x12b425784730e9a 0x12b426d893315fa 0x31246fe88cc88e7 0x12b43ff84ad08e6) (w 0x7360e6867488e7 0x1ed415281a914a9 0x27422f9c85b1172 0x21243ad88090376)))) (q (q (q (w 0x342c45a46759112 0x22d447f88b28e9b 0x1bee37d889a9013 0x245c0df80930f8d) (w 0x24e45a81211166 0x1e8c0f682a514a9 0x126c07484c08243 0xf041a6813483db)) (q (w 0x136c0f685f31aa6 0x4d6239878715fa 0x4ec2e7863d0745 0x14742d385d70db6) (w 0xdcc0dd81ed94a6 0x1d6c4488675054b 0x186a1d1c8891092 0xdcc3ea87131b16))) (q (q (w 0x181a1e0c84d1166 0x1b4428e85f381f2 0x6fc59e46758faa 0xa8415685c30e7a) (w 0x19d43b381bb0fbe 0x19d61ea83c106e6 0x214c2ff80f91019 0x169c09d86750e7b)) (q (w 0x4ea33ac3d50746 0x21341e083730126 0x125407c86468127 0x171426d85f30c06) (w 0x143c33a8093096a 0x142c2228443087a 0x12d41ea83a30936 0x24e26d8473026a))))) (q (q (q (q (w 0x226c45182a50df5 0xe8c049875d1096 0x4d425a847309b6 0x484424409387aa) (w 0x187a090c889110e 0x18342e642a58782 0x1c1c1d1c2a10b86 0x136c09082a503d6)) (q (w 0x19c41b981ec854b 0xa94425889b1146 0xf540498121039a 0x110c21e85c509b6) (w 0x12d4239849b0a16 0x3e440b4093826a 0x7b645881cd8bfe 0xa961a883150181))) (q (q (w 0xa940f488d30b11 0xc0c30e822f04ee 0x1a9c31e898515ca 0x294c36d86d30a72) (w 0xdcc2b4851d12e6 0x12d426d85f3054b 0x10bc2e281ed0e7a 0x11cc28581350126)) (q (w 0x234c45a41ed8936 0x6843b68ae90b46 0x1e9c3af8373025a 0x12d426d889b109a) (w 0x136c21782a4862b 0xf0667e8922854b 0x1984152884b0f3a 0xc540f5851d0db6)))) (q (q (q (w 0x12d404981ed0242 0x142c2e284db026a 0x265a049c49b08e6 0x5641cd41218002) (w 0xf241e382a1068a 0x22241a6880906d6 0x2f1a09ac67d116a 0x4ec4bf8c890582)) (q (w 0x70409086c1026a 0x6540e98d3c826b 0x17fc1b588171632 0x4841ea88b1118a) (w 0x2584330863d0e26 0x1e9c0968a7b0d9a 0x22cc20584db026a 0x486287889b1112))) (q (q (w 0x320209ac7ff0125 0x1b040e087e31352 0x370c59a8c8082b3 0x56430281b90e6a) (w 0x56636081c10eb6 0x26a43fa85bb1945 0x370c01141ed8fc6 0x18432186e08047)) (q (w 0x10340178587045a 0x2a42db8295014e 0xac4055868f00fa 0x271436d86490d0a) (w 0x6e422f85190daa 0x15fc38a89f0805f 0x1b4436989850c8e 0x1865c1845f0a32)))))) (q (q (q (q (q (w 0x1b040ac81ed01f2 0x1e8a0acc4db0382 0xa5626d875b1612 0x102c4958cbf0e49) (w 0x1b443238661133a 0x147425c8b770db6 0xb642d386330276 0x5bc34c42a589b6)) (q (w 0xc562338d731abe 0x253463c82a113e5 0x5bc1dd439b8d32 0x146436a89c50736) (w 0x119c53a831508be 0x4ec19d84db0dfe 0xa5415280610056 0xfa428784db02b2))) (q (q (w 0x12d4090849b0a16 0x27144c2859a80c3 0x117c28c86d50da6 0x70436081ed114a) (w 0x2a5a0acc8a309b6 0x228409d85ff0972 0x1c8c38542958b4e 0xa54452858f08be)) (q (w 0x1b6c3698661130a 0x5643d281a30a3a 0x184443875d1146 0x136c0908135096a) (w 0x24c239850f069a 0x221c22f88a480c3 0x74c6cc87388243 0x31ea0acc195026b)))) (q (q (q (w 0x32246e187390c66 0x140c1e58a0f0542 0x2dfc19d85ab02b2 0x1e9c45885a3116a) (w 0x226c44488b1039a 0x143c03087ff096a 0x328a0acc09308e6 0x7363608dc3166a)) (q (w 0x302401142958e76 0xbc14a85ff0e56 0x5745be8b83168e 0x1b040e084b50c06) (w 0x4ec25c862d0972 0x248a011c5ab0b46 0x68c2ad402f8056 0x2e2c5c18b47025a))) (q (q (w 0x136c25a8b7d0b46 0x1114011802f0c5a 0x10f43ff8159085e 0x11cc28787870a16) (w 0x24c03084db0936 0x1862058a2a8047 0x24e44d8cfd0f4d 0x56601184ad1555)) (q (w 0xa960d48a3914f5 0xe8a18ac0231555 0x102c2d8858d07aa 0x6ec455889911c6) (w 0xe6e26d84b50ede 0xc8c08284970925 0x3e431888270d86 0x23a436288f50042))))) (q (q (q (q (w 0x4bc26387b70736 0x178c2058131025a 0x220c3f485c511c6 0x1b6c32688ab1132) (w 0x14743688961133a 0x136c25a876f0376 0x3e41e087b6825f 0x147436d86611156)) (q (w 0x22642ff88270376 0x236c26d84b50ede 0x110c42e8315025e 0x22ec24d850b085e) (w 0x8c0ac88d113f2 0x258408b85e2825f 0x146403a86d10326 0x7b4474845f0d8a))) (q (q (w 0x102c26d81c10d82 0x4c644c88ab11c6 0x1edc53d81a31471 0x238c20584db0262) (w 0x12d43b788991156 0x16ac24f8b8c8263 0x4bc18a813111b6 0x8c0ac850f1176)) (q (w 0xdc42fb878e8047 0xa0c305412f9366 0x4c64b08d351a6e 0x265c4ca81b51a6d) (w 0x48c1b886ca82b3 0x1e14295824d03db 0x66c3d342839166 0x3fe07f884d0f0a)))) (q (q (q (w 0x356c6b381a91aa9 0x4be1a6812e862b 0x2c4a1cdc5051aa9 0x30b455243a387c6) (w 0x21321ddc84d116a 0x21320f7c0dd03de 0x358442442838506 0x147409886d08783)) (q (w 0x4c6076815912fa 0xe8c26084db0506 0x1fdc2d3813b0936 0x2bf41a68023074a) (w 0x8c1cd81598b46 0x11ce25187a28507 0x19842398cfd1ab5 0x24340f5851d0db6))) (q (q (w 0x3e409d850909b6 0x1eaa239c5a7125e 0x150444688c1056a 0x4ec49780f908e6) (w 0x8c26d82830b4e 0x5662d18afd02b2 0x3554141c3a50fed 0x136c098834d0046)) (q (w 0xa0c24d83a30982 0x1e3a098c34d0046 0x255c1d985b90c12 0x27142d5813b055e) (w 0x146436d86d50d4e 0x8346e9812f08be 0x136c0988d551ace 0xd34011828302b2))))))) (q (q (q (q (q (q (w 0xda098c0230736 0x4c449782b581f6 0x8a098c7ff02b2 0xb8a0acc1311746) (w 0x147428c83c108be 0xe9609184088737 0x169c09d80f91aed 0xc8c40a8661069a)) (q (w 0x147436d86a710da 0x226c26d8783035e 0x177424d8b6506d6 0x12d43ae84ad0046) (w 0xfe21e0c84b0262 0x1ac422e83ef0aaa 0xedc1da8b150202 0x35406b85a3116a))) (q (q (w 0x102434e865102c6 0x22c44268123035a 0x1f44444875f0f0a 0x177425688ad10ce) (w 0x25ca06bc36b096a 0x1e2c080c2af0376 0x4ec1d287470ef6 0x168c1cd86d10b56)) (q (w 0xdac25a85dd01ae 0x2a4016805c81af 0x35d439c8c2d00fa 0x22b41e58195038e) (w 0x22d444487d110ce 0x259c4c38692805b 0x1e9c0cb80930cb2 0x48c444813b005a)))) (q (q (q (w 0x1e141d286510c8a 0x89c1a28b0b0b56 0x291423c875f1912 0x17fc3bb402d8bba) (w 0x1761d287890972 0x36cc049c2d3178d 0x1b4428e81951922 0xe64016892300ba)) (q (w 0x177425680d7148a 0x2292016c36b096a 0x212c1e0897311a6 0x1d743c181af06d6) (w 0x10bc016889b096a 0x177424d8b650a1a 0x12b426d802302b2 0x47c0b1405d8262))) (q (q (w 0x198c02180d507e2 0x23cc37786f10d6e 0x1544521813f04ee 0x299432a899d138a) (w 0xd1436d86d10daa 0x227c22f848d044e 0x11e45228399114a 0x1e0c45081af00ba)) (q (w 0x1f34443889b0eba 0xdac0168863113a 0x136c2868b65085e 0x1774256849b0c2a) (w 0x15a409884b50046 0x404428402d82b2 0x16ac1b5839f0276 0x22bc3b1898b0b96))))) (q (q (q (q (w 0xb428485070b46 0x12b425a84b102b2 0x136c011849b0262 0x259c1b883528047) (w 0x347c1e38659108e 0x12bc291831b0eb2 0x144c28686b90c42 0x3400983df07c2)) (q (w 0x1e8409682df002e 0x142a016c86501f2 0xf7c1f08705095a 0x17742828a7c8087) (w 0x17542e6802d0086 0xf641ee83e10ba6 0x29b2011c34d0046 0x24bc016c6d905de))) (q (q (w 0x126c70083d50b4e 0x14a4030405d8046 0x13f4389871f0d5e 0x20ec4218829107a) (w 0x6b43b840a9905e 0x35636386dd0e92 0xf5449782890059 0x136c011805d0152)) (q (w 0x35e68688988153 0x2a628784a50151 0x1742080c0231c01 0x16ac49782ef14da) (w 0x143c05484a50202 0x311449740a995fa 0x2a400f892e823f 0x2a620185c2803f)))) (q (q (q (w 0x7a091c95f1969 0x16200fc50f095a 0x9540514131812e 0x2b343ba415985d6) (w 0x9de1818b1c82c7 0x2f7c01f80770009 0x26744b0844f098e 0x102c230851f0da2)) (q (w 0x1ebc3cf87930e4a 0xd9c0ac8364800b 0x2154641872e80ef 0x24dc38b41599092) (w 0x14c09e81f08607 0x202a1e0cc610a5e 0xf7e41c85ff01f2 0x1e6c0d48a1b1a31))) (q (q (w 0x4ec256883307be 0x8c26d882f1052 0x1caa1efc5a700ba 0x102c1dc80ab0646) (w 0x1b6c3238b470d4e 0xa8468e8b7f0a3a 0x17542e6860d0b86 0x1f121fcc3d5167e)) (q (w 0x1acc0c980f1011e 0xfe44268159037e 0x169c26d813b16fa 0x142c221843d07d2) (w 0x3a41ea8a15095a 0x1741ef801f0272 0x2d5435981ee82b3 0xe4407b886b06d2)))))) (q (q (q (q (q (w 0x5640ca81931696 0x169c09c80e901f2 0x7c02e83df095a 0x2ddc4a1800482b3) (w 0x170c36d8d1d0cc2 0x12d4306851d168e 0x2dfc1ea85d50b9a 0x136c09d83f996fa)) (q (w 0xfa459f815d0046 0x12b42858443087a 0x285400f805d07be 0x100e2d3815907aa) (w 0xd2c5c581a916f1 0x174256840316fe 0xf541ef8a2302b2 0x17fc511881480bb))) (q (q (w 0xf5402e88311142 0x704255405d8046 0x47c08041598712 0x20cc25c85ee823f) (w 0xfe21a5c13b095a 0x136c0ac813b0c66 0xfa459f834702ba 0x142c16c8443087a)) (q (w 0xf5450a834b095a 0x7c08f80230b4e 0x279421d42d980ba 0x47c1a5838905b2) (w 0x17400f80230b4e 0x1fe425c880685b3 0x228425685a71136 0x17602e82d9023e)))) (q (q (q (w 0x1bdc24683b113e5 0x117c375871f12a2 0x4c609c813085b3 0xd2e426865f0775) (w 0x24dc09e81f106c5 0x58e5668163027b 0x1d6c0dd8abb1515 0x222442488931026)) (q (w 0x237425d87668763 0xf7e3a688ba8777 0x7765ef83bb03b9 0xeee42e8cb511d1) (w 0x195a091c12313e1 0x22d439c840b185a 0x50409e43f99166 0x26d2201c303027b))) (q (q (w 0x197c3d382af010e 0x1d7c0d0884d116a 0x1ff2204c84d0f4e 0x355c44987351b2a) (w 0xfe2217c8891132 0x147a1fcc8b511e2 0x113e4f380051956 0x6540e9842f07f2)) (q (w 0x91c02582eb02e6 0x100c1b38b3706ca 0xd1c1c4815d027a 0x33042ec413d8276) (w 0x1d6c0d1842f03a6 0xe24444888d0f46 0x91c1fc4173868e 0xe240b481d306ce))))) (q (q (q (q (w 0xd9c3198dd887f3 0xf1c5dc827b166a 0x1e9c04383f90792 0xe2426d88af1166) (w 0x74c22743f9868e 0x100e0ae84db032a 0x2ddc31981850009 0x30044f987ea800b)) (q (w 0x145ec8cc108be 0x1b343648661138a 0xd0411d82a103ba 0x45c1338366800b) (w 0x100c1e483c7000a 0x4f4003817307f2 0xd1c1c4815d09b6 0x202a002c1590276))) (q (q (w 0x1524030413d8bfe 0x1b444ce871f11ea 0x3e43cd81a9091a 0x102c26d8829027a) (w 0x210c41e882f1076 0x5bc5f7415d9066 0x4ec2338b010d32 0x4f419d8a750972)) (q (w 0x20e4256883302ba 0x97c0f8413d87aa 0x5ce256811e82bb 0x3d2098c25f0261) (w 0x3dc098893701e2 0x14fc1b340f58272 0x241c30b81170e26 0x2132098c57f0816)))) (q (q (q (w 0x24d4137848d076e 0x3f400d821d049e 0x1142ea88030146 0x15c41e980c3048e) (w 0x1a9c38f89510c7e 0x1c4c38d836b0722 0x185c09881170e3a 0x15fc6fb85d7120e)) (q (w 0xa341ea840b1706 0x2cfc25a8647171e 0xfa42f680f507aa 0x28542858b7d088a) (w 0x8c09e817307aa 0x136c00f805d023e 0xda200dc05d0b5e 0x3ec1e0816b02ba))) (q (q (w 0x199c2d7804585de 0x47c09e801b07aa 0x6e011801f00ba 0x2e5403b81690791) (w 0x141c481630d32 0x5cc28583e90036 0x7c011813d167e 0x47c1ea8a1500ba)) (q (w 0x201c3338044800b 0x1441888a1003e 0x1742d783d50046 0x1200dc5ab000b) (w 0x299c1b440458b46 0x15e40b58c6080bb 0x7c24d802d00ba 0x1fc2016c2ef000a))))))))) (q (q (q (q (q (q (q (q (w 0xb4497405d8942 0x17ba00dc1010036 0x12b400d402d8046 0x37404c8b7e80ef) (w 0x64c07b81f50d66 0xd9c401857b02de 0x98c5da40998272 0x2dec09d82af0132)) (q (w 0x32b45c540999706 0x26420481eb1706 0x4ec26d84b50762 0x6ec1918d308133) (w 0x7c2d180988187 0x16ac21c84430036 0x1dc24d850b005a 0x12ec5a34099800a))) (q (q (w 0x2df45c18b7f1716 0x5641a385a30276 0x136c04c85ab005a 0x1dc002801b003e) (w 0x151c33480408133 0x1a142c3832b064e 0x1b6c6938d31027e 0x12d428c87530452)) (q (w 0x136c2d5813b055e 0x20e441a87bf0ad2 0x20bc41e845f1052 0x8c4218833008a) (w 0x6e03b80050036 0x15e4630816b1419 0x1404c801f1446 0x248a00dc01b003f)))) (q (q (q (w 0x6c00f88330972 0x1401180770132 0x6e32586a0800b 0x7e40b81a90f31) (w 0x2c2a020c40b1501 0x311c3d340458476 0x1e1445988b50e72 0x2e8c49740779136)) (q (w 0x12b44974099800a 0x213406e834a81eb 0x25cc09f885681fb 0xec417f80fd1922) (w 0x6340478aca81fb 0x47e05d8a190112 0x136c2a8824301fa 0x25d2098c445087a))) (q (q (w 0x2134458821301ba 0x2dea09ec2ff102e 0x1d409e8c9112e6 0x7942e8835b0326) (w 0x47c1b5813b05fe 0x15e40988a650482 0x4ec26d85a3008a 0x111421e836b0b56)) (q (w 0xe4c62684b50a1a 0x3d424d8b65071e 0x177404c8b75005a 0x3f208fc92f000a) (w 0x1e7207ec551167a 0x1b6c425877b1a76 0x2ddc09e839b12e6 0x299412080bb05fe))))) (q (q (q (q (w 0x78c2d1804501fa 0x313425a811f01fe 0xe3c1c9843d088a 0x126c5b2850d06d6) (w 0x136c2d5813b01ea 0x2645ba85dd005a 0x2b7a04cc005125e 0xe2c52f898b0886)) (q (w 0x24bc2ee802d0132 0x262c56f4099800a 0x24bc04c8509072a 0x1fda016c005005a) (w 0x318204cc6d90a82 0xf0207ec52f00a6 0x32d208fc39501f6 0x4f60c1813191f6))) (q (q (w 0x4fe42487a31126 0x1404c853b0fed 0x251a04cc02d0202 0xe8c53e416386d6) (w 0xb4080805d0132 0x140168101023e 0x2660028ba300bb 0x25ca080c50915bd)) (q (w 0x168c41e811f855e 0x6d424d8b6506d6 0x136c3bc82831066 0x4ec01188290bba) (w 0x1402e80990b56 0x26441b81008133 0x266002805d0046 0x2dd2080c5dd0fe1)))) (q (q (q (w 0x20cc25c813b0dfe 0x40441b80990fee 0x8c002802d00ba 0x5c51185f8800b) (w 0x22041ec800d0026 0x20b402185cd0bba 0x16011800507b2 0x1dea011c3d90b99)) (q (w 0xba46f0402d8386 0x1e241bd88388087 0x2664bb89e880bb 0x26ea080c079030d) (w 0xaec4a34169841e 0x19840af416b80f6 0x2ae20b9cb810e06 0xabc42c418d895a))) (q (q (w 0x22dc4cd88230972 0x3cc35641dd831a 0x208c045809103cb 0x97c18440919336) (w 0x24fc01d829f067a 0x3cc3568067016e 0x24407d899b1046 0x232425a8adf0962)) (q (w 0x2464cd882310fa 0x1bdc28f84350b6d 0x2ca109c4650da2 0x21c228421d83c6) (w 0x90619587d88453 0x2faa133cbf30cf5 0xc44185894d0536 0x208c42c84b90276)))))) (q (q (q (q (q (w 0xa0e0c688b71336 0x184c141826700e5 0x12e409d84b10aca 0xcec2d8818d116e) (w 0x99e4cd882310b2 0x2d541ac8c6703c1 0x42c1c480f901f6 0x2f1c1848699063e)) (q (w 0xcec133821b0582 0x216425c813b10fa 0x63445b899b1046 0x208c000885884cf) (w 0x2392133c2671336 0x12e409d82670b4e 0x22dc4cd882310b2 0x341c45b4267831a))) (q (q (w 0x1ba2141c7b3031a 0x22c04d818700d2 0xc260c688b700ea 0xfec26c8437090d) (w 0x45c09688a70122 0x19840af87411482 0x239422f89110db6 0x1ecc2d688950b4e)) (q (w 0x99c1d680ed03d6 0x22dc4cd882301f2 0x2d4c14f4091831a 0x24441f825f068f) (w 0x1ab41848a41022e 0xeb40f580fb01e6 0x3e43d980ed04ce 0x225422f899b1046)))) (q (q (q (w 0x23940c688b70b5a 0x54c1a340918b4e 0x3e4411430984be 0x3ec0f243479336) (w 0xd2e4cd882303cb 0x19041cdc0bd1b95 0x9e42aa81f90bb6 0x16e4180832b010a)) (q (w 0xee40c3815f0b6e 0x198432689c5076e 0x244436d86d50d4e 0x231c22f81a91482) (w 0x24415087e110f6 0x63445b82670f66 0x3b43b5803d112a 0x208c1a385ad0696))) (q (q (w 0xa0a0afc8d71336 0xb2c3a0806900f6 0x16b444a815f11ca 0xd1c3d981a90122) (w 0x2460c688b704ce 0x26d20afc14518b1 0x3e407687b303d6 0x63445b899b1046)) (q (w 0x2ae2141c267075a 0x339c0c340918122 0x1daa1a3c0790597 0x6a40dd87b301ce) (w 0x63445b899b1046 0x3b441140e784ce 0x2a405b434b9336 0x8a42b784570afa))))) (q (q (q (q (w 0x235c46f854d0a96 0x7743a088e50b46 0x1afc14982a1055a 0x196432e86e70d02) (w 0x99c0438d191252 0x3ec1238091100a 0xd2c0f2804b009e 0x12e4cd882301ce)) (q (w 0x7e43378b21081d 0x2a62b7857304f2 0x8a65908375114d 0x150c2da827903f2) (w 0xedc180832b0152 0x1bdc10981830772 0x243c373863b0d3a 0x21ec463867f0d06))) (q (q (w 0x99c0c688b70fc2 0x1dac0f28053007a 0x235c4cd88230696 0xb2c04185a911be) (w 0x22542d288e503ba 0x201407382470096 0x141c59640a98122 0x474096878d107e)) (q (w 0x23b41ba88a70962 0x21f4464857d0afe 0x169447285a911be 0x271460d85b88427) (w 0x272c10981830cba 0x2a4148854b0a8e 0x2ae446f88e503ba 0x22542d485a511ae)))) (q (q (q (w 0x13c02980570096 0x20144cd882303ca 0x12e07382470122 0x12c029c0f90f65) (w 0x208a025c99b1046 0x1ba2029c99b00a6 0x8ac14840a988be 0xd3c08c83828427)) (q (w 0x27cc1808b5904e2 0x27141dc83b70522 0x151c2ab86a70d0a 0x290452586db0daa) (w 0xe6c03f41198a42 0x20fa115c0830c82 0x8ac0fc836f06ce 0xc04195836b022e))) (q (q (w 0x19341dc83b70306 0x21ec46386a70cc2 0x24440282670fc2 0x1dac052804b01ce) (w 0x14c4cd882301da 0x160c680856e8097 0x21ec114422b8492 0x1aaa114c1170fc2)) (q (w 0x412180c499017a 0x345a00dc9250036 0x8a4180801b064e 0x99c3f0887b118e) (w 0x225404181e5007a 0x12c36d851d010e 0x1dac048880503ba 0x14c4cd882301da))))))) (q (q (q (q (q (q (w 0x6e073818d116e 0xf6c01880d30205 0xcac0fc864100fe 0x192c34e83b9064e) (w 0x6c0c1865b11f2 0x12c37687030456 0x77408c846908ca 0x22dc3f0887b118e)) (q (w 0x2940738267031a 0x237c04180ed0ed6 0x22544cd88230b52 0x14c0488805010e) (w 0xc62d288e48037 0x21c44a88d70036 0x6e0298091100a 0x12e08283051649))) (q (q (w 0x1e34476814303f5 0x137427484e7114e 0x14744cd882303ca 0x6c0c388f90da2) (w 0x39c0c688b700a6 0x251c13882ca81a7 0xc9c1958b2503f2 0xa0c02583b48207)) (q (w 0x99c3f088c70206 0x3b43b58091100a 0x196c325899b1046 0x6c0c388f90d3a) (w 0x2252025c05301ce 0xf6c22d84690062 0x147421880d30096 0x22dc43d88c70a42)))) (q (q (q (w 0x61c47c86d1031a 0x6e02980e70036 0x22dc29085a500d1 0x61c47c86d1031a) (w 0x201400d874100f2 0xc602980e70122 0x1b440c68511116d 0x1d0403c818711f2)) (q (w 0x39c04888050036 0xc4472401b80a6 0x23e468c401b8036 0x12e109862e8063) (w 0x14e08280bd0305 0x5ea034c9f902e9 0x10fc62d4091815e 0x18c09b8174815f))) (q (q (w 0x34e19183b4817b 0x32d2073c45f1341 0x138c08f41038702 0x47e0ab8c5a8233) (w 0xda209bc4e1098d 0x10a20abc2ed0192 0x1394016417b82a2 0x10aa016c4e1109a)) (q (w 0x8920c6c4550b52 0x7765a78b510402 0x147436a89c5151d 0x84e394806083cb) (w 0xd5a112c439084d 0xf52114c24d05be 0x1204293422b8b52 0x165c57741c98392))))) (q (q (q (q (w 0xa0e279862684cf 0x22da180c96906a9 0x121a5c8b10bf6 0x1d3a1a7ca6915f2) (w 0xaec2db43838342 0xe8e1c483668737 0x28fa1d8c4e10a39 0xd046b1430d861a)) (q (w 0x24940438b0e8783 0x138424643db855e 0x100e235851e87f3 0x10260ed84bd12dd) (w 0xc2c0a4869918f9 0x2f020a4c2551782 0xd8a207c2070bd2 0x2db46c283650e22))) (q (q (w 0x109e17582070b46 0xf241e3823b1ad9 0x9d418289d48477 0x14c0828231003a) (w 0x760c381070772 0x14e2688aa909a5 0x224c4f3840b1411 0xa7a083c73f11ba)) (q (w 0xe4c6af4231809a 0x741da4275871e 0xa261448c40803b 0xc1607980fb0d69) (w 0x10ae452812d1079 0xa42217c6531099 0x9941e54431855e 0xa1a132c33b1632)))) (q (q (q (w 0x46c0c4443592d2 0x17ec00d4189850e 0x10f631c8a6a850f 0x5ea222c69d1969) (w 0x10f465a417b801e 0x113e19189b4887b 0x74628281d10a4d 0xc1e1e383070475)) (q (w 0x242228c263173d 0x21c22940918162 0x4060d281008163 0x2a22229c1d90175) (w 0x2b7a22ec2bb1206 0x167424580510892 0x16ac2d68027013e 0x7040eb816f053e))) (q (q (w 0x370c5f78b9702da 0x32c2d383a9074e 0x22144e180a30436 0x11ce0d2816a874f) (w 0x65433284d91155 0x21744a48bef0f22 0x1443a2846308e6 0x253c5aa87b70116)) (q (w 0xdac1468075004e 0xd3447488850196 0x22642d588e306b6 0x17c411f829f0b5a) (w 0x86c2d383a705de 0x1cea1d3c9c30146 0x36ac429816b82d6 0x29243d34473850e)))))) (q (q (q (q (q (w 0x11cc49087a30903 0x22c6434473926a 0x3e401384ad08e6 0x1bd453187d288e7) (w 0x7840458c050f96 0xe240c7810b095a 0xdac2a8847317de 0x9c2b082890b56)) (q (w 0x12e41a544738be2 0x2d2224ac13b0927 0x317404e804d158a 0x2a8462a8b6b04f6) (w 0x9c17382ef0146 0x125204ec31b1386 0x11ca13dc2ef095a 0xd641ad83a70b5a))) (q (q (w 0x9ec160869917ae 0xbb4177809d0402 0xe9a04ec31b05ce 0x1342d6826d08e6) (w 0x9c176801304be 0xbbc173831b0402 0xb9c177898c84f7 0x9ec2d3831b074f)) (q (w 0xbbc143864e84f7 0x10ea239c2ed03e6 0x68c3b2443b97a2 0xf2a24bc7ad1162) (w 0x684217449998ba 0x7ae0f5875f0f4e 0x10be0ca86330932 0x12661db895f19c9)))) (q (q (q (w 0x1e8c3d88a8f0f6d 0xd641e2449b8f5e 0x12da24fcb97053e 0x10dc05744a18fce) (w 0x10de07d8472815f 0x1e46eb85a51b55 0x214c39d88a10336 0xb441438c9b0f12)) (q (w 0x50426d813b0516 0x169c08b81530092 0xe4c12c83390c52 0x11e44e182010b2e) (w 0x170c16b873a8337 0x1b44488845708c2 0x16946d58d1911f2 0x2b7c33b88b10b2a))) (q (q (w 0xa1c42980ed095a 0x170a168c56108f2 0x27fc01c859508fa 0xe61228401021e) (w 0xe416282d10275 0x66c05185610c26 0x1c18e82e705de 0xc6c4e184370026)) (q (w 0x22c201cc5a318de 0x36ac202873b0156 0x30140508059050e 0x3fc09d81e3167a) (w 0x9641ad839101da 0x28c03684ad0876 0x16fc2de85a50ac2 0x270c2d3801315be))))) (q (q (q (q (w 0xbbc01c85f1086e 0xa2a050c2e70636 0x1b42df80a10b32 0x28c12c801315be) (w 0xbbc01c85f10ac2 0x10dc173831b1386 0x1cec1c08c328073 0xa1c42988db0f12)) (q (w 0xe607c803880db 0x28621b80511505 0x184c56f8b6f09a9 0xc2414080a3047e) (w 0xbbc0a9826d0142 0x10dc009800705ce 0x1eb2050c31b1386 0x36ac143885302d6))) (q (q (w 0xa0405182c3021f 0xe4177828906d6 0xc6c00989c3093e 0xa7c07c82ed05ce) (w 0x5ae18e843704be 0x117c1438a410f59 0x66e1618dab00ee 0x1dc22f8ac917b9)) (q (w 0xafc31484db1b56 0x66c05183a7050a 0x5ac6018acd022e 0x1c18e82e7053e) (w 0xc6c4e180f90026 0x28421b825f0512 0x43a03bc03905de 0x274045826d06d6)))) (q (q (q (w 0x4c0038077009a 0xe414480f9086e 0xc6c4e1842f05de 0x4ec25680f90b56) (w 0x8fc1d3407781da 0xbbc2f8827b053e 0xe418e831b05ce 0x352050c43704be)) (q (w 0x111c387410f897e 0x504314817706ce 0x10dc0878acf0a0a 0x6541e380f90072) (w 0x1ac56f416b8636 0x4c0a08b2302ee 0x6544e18563021e 0xbbc0b585f1074e))) (q (q (w 0xe407c843705ce 0x1ae18d8195078e 0x3e403580ed085d 0x316a035c31b1386) (w 0x10e422185af04c6 0x18a42c885ae82d7 0xa340098adf02d6 0x10dc01c89c300ee)) (q (w 0x47a0b5c31b05de 0x37bc03b411f84c6 0x35c4a341778072 0x1ec206bc7a31092) (w 0x2ddc06b806d0902 0x90c1e280b705fe 0x15f41fe83a7047e 0x13402a804918b6)))))))) (q (q (q (q (q (w 0x5dc1318acf06ce 0xbbc0b585f10aa2 0x3e418d843705ce 0x12b4035803900ee) (w 0x110c62d85ae80db 0x270c0098adf0872 0x5ae56085ae81af 0x1e8c3d38d2d0f39)) (q (w 0x31ac45241778f62 0xe9a0cdc8b50f16 0xe40368b4f0402 0x1dc14684950636) (w 0x1114426424585de 0x96668c847711f2 0x1e044448c6b110d 0x1e920cdc19b04b2))) (q (q (w 0x1e9c3ce87710232 0xe2c07f819b0f62 0x35c0b5836b048a 0x1dc146806d06b2) (w 0xc6c21b803901f2 0x2f9c0bb411985de 0x32b46d541778f4e 0x1a7465a88528337)) (q (w 0x91668c88f9050e 0x221c44484e10335 0x5dc62082451132 0x16bc057848682ef) (w 0x65449a80630176 0x1544121823f02ee 0xe5462c85f10ac6 0xb9c0b581190712)))) (q (q (q (w 0xd6c06b836b1386 0x1dc146806d06b2 0xc6c21b803901f2 0x1e9a036c4ad05de) (w 0x2694058407797ce 0x8fc05940af9a32 0x50462c80630486 0x14f40ca80ff126a)) (q (w 0x279c61688b48163 0x54c0a089c681af 0x43e08780fe8233 0x12b449a808d0161) (w 0xc6c17382ef0be2 0xd6403680f9086e 0xe5408740b180d6 0x2c603580f90162))) (q (q (w 0xd6c0588ac504c9 0x1ae0ca806b06b2 0x12b409d802b0695 0x270c07c809d093e) (w 0xbb418e84370026 0xae173831b05de 0x170204ec10b03c1 0xf8c20b8455087e)) (q (w 0x1b44e1801315be 0x1152058c31b086e 0x2b7c20b80590882 0x30cc39d416b8026) (w 0x5de14388530f5a 0xd641ad89c302d5 0xc6c21b806d0162 0x5ae1b581768163))))) (q (q (q (q (w 0x23404d83670276 0xbbc058804d009e 0x3e4015806d086e 0x234177816a8137) (w 0x10dc026804f06ce 0x1b407c802b0276 0x2282058c09b0142 0x91c59080590842)) (q (w 0x1cec31781f900c6 0x1e241be837f022e 0xedc0c181010106 0x1a143308a070206) (w 0x15fc2da87030d4e 0x21bc3eb88bd055e 0x326c42988db0f5a 0xe9c11382871882))) (q (q (w 0x154403584370626 0x4ec173831b0be2 0x16a417780f90056 0xe404d80a100da) (w 0x1384020402b8162 0x8cc0228bf48073 0x1ae68284928083 0x1ce447886331a11)) (q (w 0x1f437c406d82fa 0x20e41987391166 0x26e58c838b04c9 0x1d40c781890f45) (w 0x175416f831d053e 0x1e0413e85ab07aa 0xf2c1e28d131132 0x81c15e8bf308ce)))) (q (q (q (w 0x2c641780010676 0x223c64085e1050d 0x419d821b179a 0xc2c1eb41018162) (w 0x270c1608b970207 0x2fac06588610676 0x134c443416b8002 0x1e8c44489e719b2)) (q (w 0x7040b381d702de 0x20bc44c83a903a6 0x16ac1ea8b75032a 0xf2c1e28cf91ba2) (w 0xcec058810102d6 0x9fa058c5ad0002 0xd2a080c0010676 0x370c0ef83a91a0a))) (q (w 0x1e9a0b3c3cb0402 0x22d4036816b81f2 0x42c0b384ad0276 0x353c5268a6f0796) (w 0x12e4000833b0446 0xc74014820f0276 0xdb 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16644579511),(2,133605495619790),(4,73146875104243433854058664),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,1982578),(14,3568508561317665513108070039277691866571808778),(15,8264961087019841667105),(17,16376553667),(18,11678310537),(21,136901748514995),(22,58034379909235001332031552),(23,1058452027586363489),(24,1860030079967690783),(27,1117024661265236065),(28,37782879903088132489469969),(32,5132066196405848931071673605955753),(33,73449032767664997121982584),(34,9335174031211018723497),(35,774704907479539853),(37,411078048925822023393198867443441444667426),(41,8117553783015782711442),(46,837755300987322429),(47,9335174031210079281335),(48,109412398870107956041179215),(52,564563831446265632590063108236),(53,5132066196407250924154222135271471),(54,8855306452375531012263),(57,138554908754100),(59,9298167939323516395550),(63,122406174417886809864421391),(65,38884462597017226742409589121752621094),(72,66498631664601462463430801),(73,1121502421430042769),(74,932333094467485841),(76,986395533261389980),(77,1121502422638190752),(78,1008894837821505680),(80,9298280512273448853679),(81,1026919683100868776),(84,1292595221972508704),(85,29319845682389375690997777),(87,2914918868504595922975),(88,8855306452375531020366),(94,66496823753066854013345931),(95,18943669410329915909079727572120764447),(96,52174511276858908223245567086349860904),(97,279803768724178326555627741209),(99,37783101309046414865981457),(103,1116993321895403617),(104,309519165923789313519502458912),(105,11806208974138932199449),(106,864778000343957537),(107,1080987069696835665),(110,1008889889078911009),(115,4169401053257620783118),(122,1843382),(126,1094478076094898315),(127,1008911880251736097),(128,869295345343275182),(129,9187559513785143550120),(131,39881586467469552325583787078661169178),(135,1121501870935998497),(140,9298167922280885215325),(143,4908927502814793152104575720980619),(144,8855419053355559501905),(145,309519165923766780676683456544),(151,1116978473857425467),(152,10588940040805330313248),(153,1094478076094881946),(154,20463175181407580334991201212864981043367096090655),(155,12765709902292852555850),(157,1425454),(158,34154552751084674740379674),(159,4868288394206855342363850790141978),(164,344405969339219948460769910626377151144107),(170,16912449651),(171,102816619511955),(172,873804443132616861),(173,626471110756047178741516460226),(174,7158178969948368552070),(175,68916852234211894783967389),(177,6973162020228416397326),(178,129207314636939),(180,6161428719241775013902),(181,123157584019486),(185,34155991682691366761259025),(189,1053962723153895571),(191,126039482614154373561286685),(192,264946674421302465400494309390),(198,995409880750973070),(228,68917073743775511530954897),(230,9187347830857150898278),(231,11584825526706189361181),(232,1139534414742790297),(237,8412728728487013326993),(238,41874576557865098696580131602163679366),(242,309519165923820841466545692704),(243,166029410197518),(245,1008911880251703329),(246,27808651491859996669722653),(247,1008911879848984609),(248,873792345753075846),(249,873796743799586950),(250,124804368777350),(252,14905419600110310195234),(253,139102919041178),(254,873793445264703622),(255,873797843311214726),(262,16644964464),(265,106692315775975040398090319),(267,10846928735012546469894),(268,8929093428670369226921),(270,37222278540424197716425408041853223048),(274,995415378242396298),(276,11585361481450729627674),(277,1859791),(278,1621361843598065703),(280,6494042137350181707915),(282,833262149740863630),(283,9298212975316300472413),(285,8412584595705812050080),(288,1012672734756945604285812719641),(290,599221011622785533268986167327),(295,163425616307353245215308726278),(296,2150183021712667094620374800023562),(297,123315045737123898500644930),(302,10552249264671740616736),(307,1139543211641249949),(308,1053944578930204810),(309,1053944579064422538),(313,7383693401798483610300883088785451),(314,9335133469124001595504),(315,528181378281776867204016186337521666637856),(319,828762948696940718),(321,76473561128674390548431036),(323,1982567),(324,1080966727188471920),(327,1059696320886729280101571313679),(330,9187347830857150545936),(332,8965959893568810270854),(338,29319845736432572427624479),(340,8965959893568273334406),(346,136355549470817),(348,34155991790794801254899726),(356,75264524470952838343073969),(357,1771099123350495289358),(364,7362824205291480153206371719323709),(365,36574175444396339576037408),(366,4612208489316584226848),(369,8855301930079440609313),(370,11289920815357093109778),(378,1094498966748709010),(379,8929066404873044705419),(380,1089973376486105234),(382,911220587444230069240163860512),(384,1292566082363932698),(385,601709588411321238805166506118),(386,131953677385840),(387,8412584595705744941216),(390,136904768463029),(394,1117015865776390177),(402,1116976274834137143),(408,614054529363309102598229131288),(411,864791743031197760),(412,76472970648196653763477643),(417,869296444452053046),(419,1771099123350495289361),(420,74960522106096258303393944),(421,16242180192),(423,626472924476854024458135470274),(430,9335110971468977643707),(442,120410416038027),(449,2398346975798534291481),(454,6899906541816393212043),(461,13577312604387119996945),(462,56825306493165181198278795),(465,869297543829495962),(466,124830593980743173806710813),(467,623997044287382098893539270824),(472,1585335794821455904),(477,792357796324581012256233742368),(480,1121529913448865973),(490,1917155),(493,279798327561762288056119066655),(495,9298240005718076661856),(505,252561531298705554139634548742),(508,106390084321065885076414496),(513,12987016787981905428497),(516,9335079445720152088721),(519,9335174029561348718773),(520,470970237928200221631537325737655631298570),(521,125359158288584),(526,842270998598467723),(530,1053962173398221003),(531,1094507213153018030),(532,1053962723153625226),(533,8855419042361449373723),(534,1053962173398212746),(536,11142342363015744405542),(538,10588994080701652656157),(542,279807093454649707523289243680),(551,19647073926776208520060942),(552,1058449279075737739),(553,62871263855890825760309384),(558,279798327561780294207553093649),(563,869295894897729693),(566,133605763940546),(568,684627416971264024),(570,8080516175283382116506),(571,4169401053256077279263),(572,139104932995265),(575,309517351944682983435171766286),(578,58034269170230913495998497),(580,32342160285471893740584991),(581,1080987069898670224),(582,12987016787981905813536),(587,1008893188150968353),(588,309520072249192106574746091552),(589,7464550728467797728603775821422622),(592,9187505493130475708561),(604,106115153797167),(605,34155733486838173420216345),(612,12765561280206010277919),(613,1053963273782280331),(614,12765628834200420999194),(619,76171218835662160956563612),(623,1715904447336759322),(632,6899798441129537486876),(633,9335079443522806939842),(635,13577312604388730609711),(639,19647258394225192691089440),(643,9335079443521531822237),(647,1135030266232520860),(653,1139516821147631786),(658,80273610948663),(661,8265123242997524987979),(662,282280554095039643588122443794),(664,1982691),(665,777488611213829415970521333810),(666,13282196222757367775272),(667,264946977058590268120166260767),(684,1058471271858921666),(686,1950108670390173727),(691,8855279415932480438384),(694,1491059),(706,7707909931336695836263705259753531),(709,2515288693821595256373964144181282),(718,1135039063399415980),(719,31738103154494604124217358),(720,8633945524040772264110),(729,34155733482334574598160415),(736,76473265980763713637466300),(745,133603750527158),(749,14942159955973048975366),(757,76473598022154291630325941),(759,12483739706),(762,9298212957725321977899),(768,1837534626316075062),(771,864791194214604833),(783,1974318),(785,1139544862318362829),(786,3394610782212584636447),(789,14351864145614343323654),(790,14631223386),(793,1008893188151312417),(794,15089887040847405711394),(795,16644915306),(797,3514655),(798,3547451),(803,15704965226),(804,3547409),(805,3449113),(806,3547417),(816,3547423),(819,133605830877331),(821,14647165200672710262850),(822,788217906391629963),(828,9187564044322335940742),(832,3481903),(834,3547439),(835,80273610948675),(837,80273610948709),(838,3383607),(840,3383611),(843,3121467),(844,1121502422705234089),(845,711649014735487006),(851,3547457),(852,80273610948710),(855,1135043461848514772),(856,15052993570294320398402),(857,87421711687819),(858,1080944184179867760),(860,702641815480746012),(861,34156139369251542462447686),(862,7708226831593123118503808989888592),(864,1121502422235340957),(871,1116972981198831736),(875,3023201),(879,3383655),(882,37783101309053563100954672),(883,3416427),(889,13577348635934797013040),(890,1053922586415644778),(894,10604142622),(895,1859759),(898,138555110088899),(900,11585118278274758623261),(902,1418702609883955260),(907,8633918497494601515146),(911,3383659),(915,106664641683594),(921,878307482668359705),(953,34156139261156903793066016),(959,24181431311140196295327758),(970,23879015370781403396653070),(971,9335174031210213761218),(988,94904624852840169098043423),(990,819735405792378934),(992,837749804301860922),(994,864771402066083904),(996,1292583126337929242),(997,927821796849270862),(999,981864992377716826),(1001,1008886590141939808),(1004,123617277192009961460531234),(1005,4612172457219889520669),(1009,1121528811319795872),(1011,123708816728209),(1014,1139544862318100653),(1015,698111273925345311),(1019,1139536065151606978),(1023,2031809),(1024,136905506963669),(1144,8264925050529462878257),(1147,1026937277300441282),(1148,3383583),(1150,15348200029416728420384),(1152,129207382008015),(1154,1288079525166710815),(1155,309520072839559989372977274906),(1156,1292568830941724704),(1157,8264979067335235330075),(1158,125358017364121),(1159,3383599),(1161,981886980193509403),(1162,194065950040090),(1164,1032515439619671655611281924127),(1165,710651029405472784137509625887),(1166,125358554357963),(1167,9335079442422154461378),(1168,8855491084563197567006),(1169,1925166),(1170,11806425149669892284448),(1171,8855419025868775497821),(1173,10551947470165694996494),(1174,86441775180659589822799886),(1175,2031798),(1176,240188176272882659873069162527),(1179,8965991420966902775942),(1180,14630723674),(1181,2031775),(1184,14508844018487257410519054),(1185,1288082821822488590),(1186,19647258443765338347929626),(1187,2398346971950310744078),(1189,3121505),(1190,1121502422705299632),(1192,3514721),(1193,2892097),(1194,309514329630138468605683433504),(1196,1085473625350676640),(1198,1292586425543950368),(1200,3383643),(1203,3416379),(1204,2580767),(1205,1134987379708313724),(1206,76169447916704787734986908),(1208,1139531664957218976),(1209,3579082717203525926944),(1212,14765744323),(1218,3416445),(1220,14315123807345938333762),(1221,16980418748),(1223,1139516821147631770),(1224,1589797059895279630),(1225,842260551895662682),(1228,1085473625686343855),(1230,3383631),(1231,4169401053257889218574),(1233,3416411),(1238,4422065477593258662771390460035211),(1239,120960977592459),(1240,1134992872366907451),(1241,837755299443515453),(1242,2398328957551801262094),(1244,166578159345678),(1245,1771099121151472033806),(1246,95668787273862),(1247,837756402579324955),(1249,16711983288),(1250,3481969),(1251,1135030266030686301),(1252,94905289007684416478355482),(1253,34156139382775536758947882),(1254,37783211921949166198521888),(1257,46525008281619256032265559588387037194),(1259,11142315338119445266446),(1260,19647258394225192691040270),(1261,16912449657),(1262,9150422825756194070571),(1263,120960977428639),(1264,869298094524850333),(1265,1008893737504424032),(1267,1080977169931051089),(1268,14698438810),(1269,20771479611373918284407259527203119136),(1271,124806113878154),(1272,14020088508102268911676),(1273,13577366650333239574576),(1274,7084252354570109820987),(1276,125359158337730),(1278,1103507266723184834),(1280,125359426732226),(1281,7084387452663326171179),(1283,238046415151118),(1284,24181431311140196295327761),(1286,1094477526070542490),(1288,123709823721632),(1289,1135041812513849533),(1291,1094498968963555482),(1293,157786428899360),(1294,436899743537553434),(1296,14698520730),(1297,133605830910135),(1299,1013430876196315281),(1300,1053963273782280396),(1301,13356005721448725102666),(1303,1026944423790395545),(1305,1288061931168718877),(1307,12765709902292852490266),(1309,13577312604388663763017),(1310,3579028681705518579744),(1312,436893146467786778),(1315,8966176068551893532811),(1317,4169432588351288246304),(1318,97318457368710),(1319,1139516820946149533),(1320,1418702609883824188),(1321,4612208489316651335712),(1324,309517654212968340240143351840),(1325,1589839395724034140),(1328,34155069322960886986653713),(1330,1139547611231748280),(1332,1139547611231781084),(1335,828762948696916136),(1338,1121529913046130869),(1340,131957033336999),(1343,29319845686895725909377038),(1345,120410080764043),(1349,96718234826095207838384153),(1350,1139540462862344379),(1351,111225787599529900205940815),(1356,2398346976348357255194),(1357,6715331001493094449206),(1359,72542670448848202592682128),(1361,157240564908063),(1363,711652310518341665),(1365,16913465468),(1367,14020088509751939129436),(1369,16309305557),(1372,2031858),(1374,117570471193471488694116358),(1375,129207314391179),(1378,1139516821147566234),(1379,9335115471767922434203),(1380,3579082725447983947802),(1383,1058449279075721355),(1384,1058452027854921882),(1385,1094477526137757862),(1386,9187564022332975931565),(1387,6715317473095985897526),(1388,8412710713539151020189),(1389,136904768422005),(1390,37782916796570231252451357),(1391,136904500150466),(1394,11806479192865622130720),(1395,120960977182867),(1396,11806479192865622065184),(1397,9335174029557926109352),(1398,1139539913106481325),(1401,8965959894120512471208),(1402,986376289995858059),(1405,819742003801768075),(1406,16644784218),(1407,309519165923712737481087778833),(1408,837768498281513018),(1410,932347937874485393),(1411,8892393620597372199057),(1413,9335174031211018780849),(1414,15906595021),(1416,554655475059841308543908249744),(1419,76171514204273408931684519),(1420,1121502422705299616),(1421,123615100291544634567647238),(1423,37781330205425513064038426),(1427,102816485294234),(1428,819754099772031030),(1429,986394433816969373),(1431,41874373622328765723465496250787741743),(1432,282280555164973319511150526504),(1433,6899902026121131114550),(1434,106114483200145),(1435,1094478076094660755),(1437,7121294492848293650486),(1439,1121529913046163637),(1440,869295894964723857),(1441,846779546028318867),(1442,226505905635360),(1443,12215058456),(1446,8633913996085943459883),(1450,106664641511558),(1451,16309305525),(1453,66497856833787026402869393),(1454,123159194714208),(1455,87421376086040),(1456,10671439896),(1457,2089335797133173826439968242941962),(1459,15369437304),(1461,1085473625619234989),(1462,1974499),(1464,8670987649669068832938),(1466,139104933011682),(1467,927828394320977935),(1469,12886392896),(1470,13825917006),(1471,15033876576),(1473,16107618416),(1474,87421443194934),(1475,7600896314770914394139),(1476,1585335794820972573),(1477,12215107614),(1479,16912924796),(1480,12322934001327489499150),(1481,7600923336362504347663),(1482,8412584591307564245127),(1483,564559297937638673671957897362),(1484,579413066993516285054074077322),(1486,986391134678106271),(1489,139104933011690),(1490,4929100957977402469016370397888576),(1492,1026919682631073959),(1494,12322906976431257542726),(1495,12322906976431257542670),(1496,8301958174457740894356),(1497,55919534564749182701256838),(1501,986391685037899935),(1502,869297544769216672),(1503,1139547611231781052),(1504,9335151511563211866284),(1505,7195099482442733838508),(1507,1121502421899878560),(1510,1121530463741477031),(1511,76171514204273408931692711),(1512,9187568552321285021865),(1513,13577348635934797389872),(1514,16443531443),(1515,1139516821147680944),(1519,12765628834750780792858),(1520,120960977428637),(1521,11585037196439035723823),(1523,9298140884736309698590),(1524,9187347846252058771629),(1525,1121502422369714342),(1526,869295344739156113),(1528,9298212923638247186507),(1529,1139516820946280621),(1530,8929061902373466046630),(1531,139104933011663),(1532,616568195125877223662843969680),(1533,9187347845151808798750),(1535,1288046537804562457),(1539,8855364996965891448886),(1540,7121262966551994310710),(1541,1026944424931451074),(1542,123707272380440),(1543,7600878300365559554063),(1544,1585329197751590944),(1546,235851754471456),(1547,12617998483),(1548,1139516820879220912),(1551,869298094457921712),(1552,16107069552),(1553,264943046905883796468719206431),(1554,7084252339176946802713),(1555,7121168378859754864656),(1556,16309305395),(1558,8265069165717538734161),(1559,58337459954917691727519774),(1560,16644243480),(1564,37783101309056309732311057),(1565,13355924648408021327914),(1566,133606837543095),(1569,16309371058),(1572,1026944424931246237),(1573,8965959894120512495790),(1575,111527207249060129654824974),(1577,8412526040113757872262),(1578,869297544769167533),(1581,1090000867967975594),(1583,828762948696875143),(1584,1094478076094898346),(1585,1094477526137757831),(1586,76171514204269011489185972),(1590,708167596529302829295919693855),(1592,67705712670180088998838368),(1594,14698242187),(1597,2292167328366708793777896890294289),(1598,1026919682631098536),(1599,15235211402),(1600,927840490828922958),(1601,264948488252807814148411097105),(1602,80273610948723),(1605,14630674522),(1609,3579078221848289452046),(1610,5111783772597318875670584388583580),(1611,12483190842),(1612,15704416362),(1616,225322920576877649162462814222),(1617,98967590600806),(1619,139104395731126),(1622,34155733486838173420224543),(1623,869298093987979409),(1626,11806425149670160719904),(1628,123154362851424),(1629,8265069139324829949967),(1630,2914801762269296590879),(1632,869297544030847121),(1639,106390084321065885076029457),(1640,8412728714190879137937),(1644,37782510941179011878092831),(1645,1445740694684819470),(1647,136351992701103),(1648,1139547611231649980),(1650,14020088509750865256508),(1655,1445705512124678175),(1656,27505460743210812423012383),(1657,1941731),(1658,16108036264),(1660,103916131229862),(1661,13577348638134156230704),(1662,86441553765684210439553055),(1665,11142306355109513519118),(1672,1002758937318736161087940681743),(1673,623997044361407767068206882996),(1674,869297544030838929),(1676,1288072927291637791),(1677,626470506071704371203474423965),(1680,1876082),(1681,23878683284360327426474001),(1682,7158165463545855164550),(1683,279807093454708262015361998880),(1684,34156139369260889183739936),(1689,12214992912),(1692,1585388571379499040),(1699,166582521921568),(1700,264946673867810079443064709137),(1701,9150639005139001606187),(1702,23878388113937700028153887),(1703,7121289990349184712878),(1704,37783396411922195417628704),(1705,15033376864),(1706,16644833376),(1707,8855491110951476633678),(1708,76171514204247570341306537),(1709,16644292638),(1715,16644571200),(1718,1026919682966642856),(1719,14698496147),(1720,10551803340134145040398),(1724,1139535513248047272),(1725,1080943082251624495),(1728,9335151511563211907253),(1734,8855491099955487432747),(1737,7600896314764337471503),(1739,1288082823701585949),(1744,12885844032),(1747,711654513232846881),(1749,16242032718),(1753,54408008319310178454085665),(1754,1139516820207952017),(1761,1121502421430018193),(1763,16309428402),(1768,8929075414271926919334),(1769,16644685902),(1770,940910601039015841510602686524),(1771,264946977058585738679398121486),(1776,6789212565475876470904),(1778,1085473625686122641),(1780,9298140900131283918875),(1783,131957100494895),(1785,138555110088930),(1787,16376553706),(1792,16644522042),(1793,92369178402950),(1797,157794750439456)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575820 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22d447889bb0f4d 0x2c640218dd08217 0x2d040e382d3059a 0x59e5f5833b0c06) (w 0xf2c6e882810085 0xcec3018bed1632 0x2f8c5ae417797d6 0xd2a0c4c83306d6)) (q (w 0xb4c166819b8086 0x19644b38189129a 0x309c41987851466 0x5dc0ca81df03a6) (w 0xcec30180a502ce 0x45f582df0972 0x81e21a8a3283c3 0x5aa111c4ad0001))) (q (q (w 0x23c4459824d068e 0x88c4198739116a 0x78425c81950b52 0x1c32113c13b00da) (w 0x12e40c488bb07be 0x16a41b58beb05be 0x29942eb84ad0002 0x2a7c6e8823f0c26)) (q (w 0x7841138b190796 0x4ec000833b00da 0x1b4256888880db 0x4058813b0972) (w 0x2fcc5758c8080db 0xffc53c40b18676 0x62617483c117d6 0x20f0c5a500d9)))) (q (q (q (w 0x3202113c06d08f2 0x2c641e582c9059e 0x29ba121c33b12b2 0x19644b3853305be) (w 0x135c3d18b771ae2 0x77c0eb81cb0f02 0x419d8243032a 0x4ec03682271132)) (q (w 0x22220ebc1e1105e 0x4ec0f081d70972 0x13242e38ce483af 0x259c4d1898506a6) (w 0x1384495812d0cb2 0x1b42d381d683bf 0xb9c199827e80db 0x1a6405841d79832))) (q (q (w 0x1b41c585ad0002 0x2534625834a8163 0xe2c00084b90676 0x2c6058813b00da) (w 0x353c6258d59074d 0x2f3a0f0c33b129a 0xf54015831f1446 0x16a4000833b0b42)) (q (w 0x2c409d84b91112 0xa6c60f40b180da 0x86c1108c53070a 0x2c462a802b063e) (w 0x1b4000833b1386 0xac5f540b18446 0x1b461e80b0844f 0x307c4cc827e8487))))) (q (q (q (q (w 0x90c5e88c53070a 0x89c56a802b0052 0x2c4036833b1386 0x9f460b406d8002) (w 0x305c15440b182ae 0x2c44f78a228487 0x4fa058c00f02ae 0x1bfc1ea813b0b52)) (q (w 0x1b40a080d51446 0x45c07c8c3d06d6 0x4f409d413f81da 0x1f2c23885ad0342) (w 0x4fc3e286b50d36 0x30f4036811701da 0xa6407c836b0162 0x90a09ec0fb0162))) (q (q (w 0x4f609e80fd01f6 0xa0a09fc14f08e9 0xc7a0abc3e50bce 0x87c19e82598056) (w 0x9b603d874284cb 0x109a13dc14b09e1 0x6fc05e427d8b4e 0x3f607e8242817b)) (q (w 0x132a0abc3eb02ad 0x68422741bf935e 0x9fe2d380368487 0x17020bbc09b02ed) (w 0x5f463642839316 0x7a60f482508517 0x104208fcacf023d 0x9840a442518a72)))) (q (q (q (w 0x55e1f081568293 0xae2067c603019d 0x114408f426180fa 0xa660a9841c823f) (w 0x10215cc169063d 0x10610180010676 0x2d9c6f08ba9063d 0xafe000833b0c06)) (q (w 0xafc1ea8b750431 0x419d8bf30b56 0x2dd42ba834e8583 0x2fd453283ff0b5e) (w 0x180c5b3806d0896 0x177401180010676 0x4113833b17ea 0x25341c282be8587))) (q (q (w 0x22162c00117d2 0x10457582bf17e6 0x26000833b1616 0x88c09d806b0585) (w 0xb04000833b1832 0x419d8c1917ae 0x892004c0090083 0x16bc62d811f099e)) (q (w 0x2b146308285151a 0xa6c0eb8d6d057e 0x2412c838b0466 0x2d9c036844b0082) (w 0x26000833b0c06 0x804020c31d14dd 0x2c5a035c0010676 0xcec3018a6f0086)))))) (q (q (q (q (q (w 0xea208fc0090002 0x2c40ca8833026a 0xf2c3e980ef0f4e 0x8cc10f8bcf129a) (w 0x1b4035811f0406 0x22c445a80010676 0x88c004813b0972 0xf542bb8d6e80d7)) (q (w 0x87c5e787d30cce 0x419d80090406 0x1ac44d80410446 0x4ec25c80010676) (w 0x32e45aa40418446 0x4458804117d6 0x88c09d84b910d2 0x40a035c5ab0083))) (q (q (w 0x2419d8d130432 0x41138beb0082 0x3be5cc894c8163 0x2d9c013806b172a) (w 0x624113833b0c06 0x1ae00080410162 0x3be000822701dd 0x1ae2081c2bd1785)) (q (w 0x63c56e809f03a6 0x40c1e580ef032a 0x1ad437a845f0afe 0x34943e9896b0f82) (w 0x2c40c4806b0b56 0x112c5f582270196 0x24000833b00da 0x2b72035c0410446)))) (q (q (q (w 0x2c622f809f8afe 0x1ad437a87c10d72 0x65433387d312d6 0xafc2338c5512da) (w 0x419d806d0312 0x1ac110821b0012 0x3be020822307aa 0x1ad437a8c390031)) (q (w 0xb1c07987d312d6 0x2c641e281950542 0x240778bcf0622 0x4111833b179a) (w 0x16ac020806b0442 0x2f545b840198082 0x134415c8c7515be 0x154444d86130846))) (q (q (w 0x4ec478817318f6 0xcec3018b670b56 0x22c400c80130002 0x88c39c807b116a) (w 0x4b4504404180da 0x1ae225889b0a56 0x288418e8b970461 0x2b7c0358c750baa)) (q (w 0xf5445980c70ff6 0x1e9c14381890082 0x1ce441988b1185a 0x180c5b388b51176) (w 0x2411180010676 0x112c00c800f0026 0x2c42020c0f900da 0x2e5c07683ed09f2))))) (q (q (q (q (w 0x175440084b1037e 0xcec3018b670312 0x3c00982230002 0xa1c035c3d50032) (w 0x3be3688c10818f 0x61a08fc06d133a 0x1b403d80410152 0x10ac01781068153)) (q (w 0x10407c844b114a 0x1aa083c0a900da 0x41c09ac287005e 0x4ec07c80a911aa) (w 0x31a054c0410972 0x10425c813b01f2 0x12e409d85ab0e76 0x336439b40c78082))) (q (q (w 0x279c0548745018e 0x24020806d0896 0x1ebc2a28bac8153 0x26744e2802f0936) (w 0x1e9428f86d10daa 0x24036844b17ce 0x12e409a813a818f 0x2a43d680c70f5a)) (q (w 0x112c02089e701f2 0x102c41840a980da 0xbc0358b911076 0x12e409d8287023e) (w 0x1ec41c883d0082 0x2a43cd806d0e5a 0x2ddc085402f81f2 0x1b4225813b0972)))) (q (q (q (w 0xbc12c820f0446 0x272020c0010676 0x315410d82bf071a 0x26c00c804104be) (w 0xcec01782590446 0xefc16240418002 0x97c050821b06c2 0x26c19d82590012)) (q (w 0x1ae00c814b0002 0x2fe45e78a470b5d 0x2f34020814b00d6 0x1b4225802f04b2) (w 0x6400480010676 0x19640bf889a805f 0x16bc5238d1902a6 0x309c3c28bcf0056))) (q (q (w 0x12e4101836b1176 0x112c09d89bd03c2 0x64003800900da 0x88c19d8259014a) (w 0x404d81c703a6 0xb1c1624041805e 0xcec12c80410436 0x26b2020c02f0002)) (q (w 0x2dc4fc891d09a2 0x177c14e80651c06 0x86c1888d13057e 0x243018b67179a) (w 0x22c0208013000e 0x74c5a0894d0032 0xcec16383cb03b2 0xea2032c02f0002))))))) (q (q (q (q (q (q (w 0x19467c829f04ae 0x22c4a683cb03a6 0x24000833b058e 0x196020802f0032) (w 0x74c61382070f09 0x2fac0bb816705be 0x1ae41980a50002 0x80c1008dc31929)) (q (w 0x22ec03589bd149a 0x104032813b0972 0x241118001005e 0x2932004c019000e) (w 0x18ca017c0070536 0xbc0bb80f9096a 0xcec00481950796 0x2600c82230002))) (q (q (w 0xa844a68dc71425 0x127407c87a7197a 0x1b414686790c26 0x65412c820f0052) (w 0x2423c802b0136 0x2200cc0010676 0x12e400c402f8b4e 0x2200cc02f0276)) (q (w 0x310c632402f8b46 0x11e40148679061a 0x106000894d0012 0x71c3d38c231065) (w 0x10416f80831166 0xcec1e5828d00da 0x12e4000894d06d6 0xbe0178019041e)))) (q (q (q (w 0xcec301819b0201 0x2416782d5051a 0xbe25c8001005e 0x180c16782d50085) (w 0x10600480010676 0x1a5431d8d1902d5 0xf2c1b5819517c6 0x2fac16f8041129a)) (q (w 0x400c88330676 0xd2c03684b9005e 0x168c45940198972 0x2425c8019005f) (w 0x425680090c3e 0xdcc48d892c8003 0x6609684cc8013 0x10b2020c2f30ba9))) (q (q (w 0x2fc4455404380a2 0x1ae2ff87bc80cb 0x1b9c61d406d8d52 0x90c3af407b8cb2) (w 0x32ec3d34083902e 0x27627088988137 0x210a050c0011715 0x2964d887790702)) (q (w 0x296204ec09d110d 0x117c42440a986e6 0x117c41e40b790ae 0x148422d8252818f) (w 0x31fc49741018a3a 0xf5420c810795be 0x45c1a982df0baa 0x22fc26884d300aa))))) (q (q (q (q (w 0x2b7c497405590e2 0x288421181068217 0xb7c1a9811709b2 0x175c2e685d107aa) (w 0x22fc02a84db0c36 0x1564c2896710e2 0xe296800303d1 0x41e3a4832f0f69)) (q (w 0x1a9c4e286f30765 0x187208fc71d0e32 0x28444fe413589be 0x1f9c50041678a0a) (w 0x5ce1788c4282d7 0xd220bbc4ad1ab5 0x11720c4c001073e 0x694395418f834a))) (q (q (w 0x118c1cd419b901a 0x76626c800483af 0xd941b382eb0475 0x7a60008d3283c3) (w 0x1d52103c3411779 0x8663a3875f036a 0xd5210fc1ad0f09 0x12b46b3422394a2)) (q (w 0x4ce1c28132844f 0x8401f849107e5 0x2ebc2268bdf098e 0x86205899d12c2) (w 0x1e220cdc19b0f31 0x236a118c8db0702 0x22f4458883913d6 0x33bc572423390de)))) (q (q (q (w 0x3fc25780d48477 0x90e4a98c1081ff 0x12d44974253924a 0xa16189892e84af) (w 0x2d1a143c95315c9 0x24bc14dc1af096a 0x154369429d8626 0x175215cc05d00ab)) (q (w 0x2db415ec2f50196 0xc4c1a685fd0036 0x181c14a8788857f 0x95a160c1b9092e) (w 0xdcc06942578626 0x13e415c851881a7 0x106446d84d109b6 0x21c445f8adf0f2e))) (q (q (w 0x2e0c2ff888f08be 0x24bc15e83d5057e 0xc4c2fe801b069a 0x2e2215cc5ff1162) (w 0x1e2402e829d00aa 0x105446d84d115b2 0xae42588adf0f2e 0x21c445f892f069a)) (q (w 0x22c42fe801b0626 0xc4c49784ad0bfe 0x1b4414d848c80ab 0x17fc3c4805d074a) (w 0x2e0c1a685fd0036 0x18b4270892f057e 0x29a14dc31300aa 0x35ec03e844900b6)))))) (q (q (q (q (q (w 0x173409d8cf30aee 0x122c35e86470b56 0xa6c0e682950382 0x2b7c2fe801b000a) (w 0x27143248871117e 0x1eb436989850daa 0x1a9c069885319b2 0x18b427085190db6)) (q (w 0xafc5c1845f00aa 0x2d1c25688b1111e 0x17fc189892f096a 0xdac4f0805c80b7) (w 0x16c2eb86110c36 0x34c4298cd90f5a 0x1a9c25a8b47069a 0x146436989850db6))) (q (q (w 0x117c02a862d09c2 0x22c444782bf1706 0x17fc189892f095a 0x22c40d782c080b7) (w 0x12d45a385ff095a 0x2e8a02ec313125e 0x16c5c78a690b22 0x6c0028adf00ba)) (q (w 0x22fc189892f0bfa 0x16e02a85ff10e2 0x24bc2fe801b17ee 0x16a46fb40a78626) (w 0x34e02d85fd0036 0x261455785a90c8d 0x22c4270851d0da6 0x34c2eb84ad00ba)))) (q (q (q (w 0x18b402d80a711b6 0x17fc5c1892f00aa 0x112202ac2bf0626 0x1f12021c043008e) (w 0x1a2c34386f513d6 0xd4a023c96b0d6a 0x23ac32c89671852 0x1ed42e2818307aa)) (q (w 0x5ac136405b9572 0x9fc2d688b9112e 0x233444083710f1e 0x1aba02ec00110b6) (w 0x1e3c4548a1703f6 0x29e08b811b025a 0x18a43a1857d03ad 0x239c4e2850502d6))) (q (q (w 0x169c32e88b9112e 0x1740c2827f0b5a 0xdac3da88cd1102 0xdcc47783710f1e) (w 0x16c07d800110b6 0x16e3da83d5014e 0x17615889910805 0x1fb2053c3891bc9)) (q (w 0x34e2cb85c30c1e 0x134c20284db14fd 0x34e426841cd89b2 0x1dfc47c84050da2) (w 0x7360e68117030a 0xa7a0ebc4330b15 0x3ec19b426d848e 0x12b4618427f8002))))) (q (q (q (q (w 0x18644e28cfa852b 0x47e1db811f0d46 0x2d1a14dc6ff0b99 0x1acc5af429d8002) (w 0x1d7c55383ad0432 0x175400d40dd81ba 0x37414e87548433 0xae648c801a853b)) (q (w 0x35c215ec2950ebd 0x17946c042bf8602 0xb0e5138a008583 0x24ba162c5cf0035) (w 0x3743aa42c799be 0x1c940d087208593 0x6dc0d28748859b 0xdcc1a942cd859a))) (q (q (w 0x21c43042cf825a 0x171417c42d18f42 0xb5e2e6801a85a7 0x6a173c5d10035) (w 0x177400d42e9926e 0xbb6177801a85d7 0x6a177c5c50a61 0x1abc00d42f19446)) (q (w 0xbe6523801a85e7 0x6a17fca690035 0x1e5c00d43099002 0xc36579801a8617) (w 0x6a188cab30035 0x2d5c00d42f585ea 0x17e02f801a863f 0xbda199cb3f0035)))) (q (q (q (w 0x17145e742f78b8a 0xcee59b801a866f 0x6a1a0cba50035 0x318400d434798c6) (w 0xd3e569801a8693 0x6a1accbbf0035 0x171403943618e0a 0xd962e28c5a80e7)) (q (w 0x6a1c2cce10035 0x171455c438d94ea 0xe962e28daa8737 0x6a1d3cb750035) (w 0x11b400d43a98cce 0xaa6154801a875b 0x6a002c0050035 0xc0c00d43b38ba6))) (q (q (w 0x116022801a8607 0x6a1e0ca0d0035 0x9f400d40238046 0x5262e2814884fb) (w 0x6a1a5c5c50695 0x5fc00d413d827a 0x3f607e801a82ff 0x6a122c5c50489)) (q (w 0x78400d41d983b2 0x5ce0b9801a83c3 0x6a020c0410035 0x4cc00d40098012) (w 0x16e02d801a8267 0x6a1ebcdf30035 0xa6c00d415b82b6 0x6e160801a8537)))))))) (q (q (q (q (q (q (q (w 0x1e7441487b910a9 0xf7426042c19096 0x714174831105d6 0x5241ea8bc10396) (w 0x263c12a825f060e 0x3dc562838b1316 0xd9a0a4c5a70b56 0x10a20e2c33b02ba)) (q (w 0x72e2d5800105ee 0x19b4078800100d9 0xfd45d6406d81ee 0x1b44694899d0042) (w 0x207c413851f0afe 0x205c40988151042 0x17ec2fe880f0f76 0x16ac00081cb138e))) (q (q (w 0x71c06b81c1032a 0x5243ff84ad00da 0x14544ef40218b4e 0x27a426c81f30836) (w 0x2b7a09fc0f7027e 0x294c5bf41cb9386 0x57414f8bcd0bae 0xefc2ce81cb0086)) (q (w 0x7141b58387077a 0x2e3c002848b01ee 0xf54020813f138e 0x71c01081c1094e) (w 0x1ffc256806d032a 0x40a485ab0b4e 0x20442ff88708043 0x862d680010042)))) (q (q (q (w 0x3dc00085fd1665 0xd840ff40438042 0x6e0fa801b0666 0xd6c1af8bb30785) (w 0x40c10c81910316 0x169c00d81f50002 0x840a3814b0086 0x241a00dc0f70b56)) (q (w 0xb144b585d709ca 0x6c0ae81f30a36 0x1f2c02185a70ace 0x264c0fa86f50b5a) (w 0x45c0a3814b04f6 0x6e07b85ab0042 0x51c07c85251665 0x1aa2010c14b01ee))) (q (q (w 0x10e07b85ff01e2 0x10c07880f90f79 0x188414d404381ee 0x3dc4ef816f03ba) (w 0xbdc33680970036 0x97c1b3836901f2 0xb2036c0210086 0x2e0c372857f0ee6)) (q (w 0xa843238b8f0c5a 0xb745bf402d832a 0x2e3c3168bcd0bae 0x8d4016829f125e) (w 0x109406b83e90022 0xe4402c85ad0b4e 0x77435981c302da 0x19b40ca80970036))))) (q (q (q (q (w 0xdac1b4806d164e 0x3e42d5825f06ce 0x6e07b80210086 0xbdc37f83a7125d) (w 0x84021801b01f2 0x189c2ca85ea8037 0x2baa010c20b0c52 0x6ec06e402d8406)) (q (w 0x1b6000856c80b3 0x28f204bc0f718e1 0x3dc3de40d788be 0x1cac06ec0f10d66) (w 0x40e0d181b90f32 0xd0a09fc6b31709 0x20320a4c39f16b6 0x6ac0d6872b144e))) (q (q (w 0x38457a87bc82db 0x1e643a8872b01ca 0x62e204872a81c3 0xa5423d819f0e55) (w 0x204440d8a01095e 0x18a421f88f68323 0xe7c408881b0952 0x68c40687770ea2)) (q (w 0x64440b801f033a 0x3743bb41918f32 0x6e40d787990e56 0x1fdc40b41c38346) (w 0x206c3a881c3038b 0xe6460441c39022 0x36d41a18b41078e 0x62e0c588168397)))) (q (q (q (w 0x204440d81b50362 0x6740cc818a8363 0x7120c5c8111036 0x1e640e5872b0366) (w 0x206c0d8880d0316 0x7160e181951022 0x20940eec5f71039 0x2044259850683ff)) (q (w 0x70c0e287771036 0x1bc0c884528387 0x5241a18c090226 0x20341cf83c7067e) (w 0x10240e18195003e 0x1be09f88111036 0x62c40681cb0f31 0x65403787770362))) (q (q (w 0x2034161881680df 0x206c3bb81ad035e 0x1bc3a881c31022 0x302418786268227) (w 0x4fe1cf8a4f195e 0x6ec40b84a103fd 0x204440d813f101a 0x44c03787510386)) (q (w 0xe7c0b38626827f 0x205c40687e70293 0x4fc3cc81a30342 0x206c03787510226) (w 0x1be0e181951022 0xf1c51781151761 0x69c1cf8751102e 0x206c3cc819b033e)))))) (q (q (q (q (q (w 0x1bc39581951022 0xc3c08a81888227 0xe7c3138bb10c22 0x1d444b88342822b) (w 0x6e408a8816827f 0x1cac0e18195027e 0x4560898a4f00de 0x52440b81b9027d)) (q (w 0x204440d8a4f022a 0x1bc39581c3032a 0x303440b41138226 0x20340de81b7022b) (w 0x44e037872b0226 0x45209fc4af102d 0x44c3bb81ab0366 0x3032037c06f0e56))) (q (q (w 0x1e62089c77702da 0x6bc3a8819d01d2 0x44e3bb8113102e 0x456408881b1219) (w 0x12940e441498226 0x5243a881af102e 0x5263bb88111036 0x6cc3a88a2f102d)) (q (w 0x206c0a4872b0356 0x44e08987771022 0x1d4440b81db0e55 0x1e640cb819d0332) (w 0x1ddc408881b0226 0x6cc0ce80e08227 0x65440b850f035e 0x1be3bb811300de)))) (q (q (q (w 0x1bc070c4ad0ffd 0x205c0d68c0c80df 0x1ddc037880d036a 0x2d4038811480df) (w 0x7a089c06f032a 0xf0c3de880d01ca 0x18c0ca817101b2 0x110408a40e580de)) (q (w 0x5261cb8c08822b 0x203400f80bd1709 0x206c4fc80910292 0x7a048c06f1022) (w 0x302405ec80d01d2 0x2cc668809101b6 0x204440d8113022a 0x1ef2048c06f032a))) (q (q (w 0x2032044c089011e 0x364044801f0796 0x1bc6688091015a 0x2b640d8811032a) (w 0x13406480270f79 0x206c08a80ad00d2 0x24403781951022 0x9c07187bc80d3)) (q (w 0x15b40ec40ad8122 0x234028804d02ea 0x1bc0ca80ad00c6 0x12bc00f40638122) (w 0x392046cc09101a 0x206c05d8071145e 0x1a403781951022 0x364044808d00c6))))) (q (q (q (q (w 0x1bc048806301b6 0x33417340638222 0x1bc59d80bc80d3 0x1bc4088cd080e3) (w 0xd403840899036 0x2e1201ac08900c6 0x1bc54d8109073a 0xce01a80630066)) (q (w 0x7c406810d078d 0xd40ca80890066 0x69c09f401f80c6 0x7c39580e90f32) (w 0xce16f82e6803f 0x1bc07a8103102d 0x78200fc01f0ea2 0x2c1a01ac1d30712))) (q (q (w 0x99a031c55f0906 0x165c10480630a0e 0x4c242886880df 0x3dc3e24071801a) (w 0x2d2044c0f10d66 0x3c44f1408d8802 0x2b60dd821e8123 0xb240568c251099)) (q (w 0x2ce0658218815b 0x2b1c51040bb85ea 0x280417984ef161a 0x2f61888219095a) (w 0x2e22064c3a703fd 0x1e640648827122a 0x134c4ef8777022e 0x2f440b801f17c2)))) (q (q (q (w 0x326408881b0176 0x206c4088a2115bd 0x2f450e88168197 0x204400f814f0f32) (w 0x33626d881b0176 0x332065c0cb03fd 0x32606480cb022e 0x206c40884190215)) (q (w 0x32e06483d509a2 0x294c1a985d70065 0x209c00f880b06f6 0x53c56487988067) (w 0x1ddc0ec81170066 0x136c56c84f30826 0x304436d863d08be 0x206c0658c0b102e))) (q (q (w 0xce00f88131022 0x208401984b103fd 0x32411580c916da 0x154456d86188067) (w 0x1b544e28a8f0afe 0x2172064c6d3130a 0x3482065c0a513ea 0x82c1028ca30bf6)) (q (w 0x136c24640cd8412 0x16a41268c9881b3 0x1f2206dc5fb1072 0x20a2071c905025a) (w 0x17ba052c0cb014a 0x27c42e40cb80aa 0x213442a88571052 0x1b5c66740e58ef6))))))) (q (q (q (q (q (q (w 0x2e3c081c46b13e6 0x2e0c323862d1a66 0x3340b5410996fe 0x4360668ade8217) (w 0x2802088c0cd09e5 0x33400a4113819a 0x460668010802b 0xc2a005c0cd0015)) (q (w 0x3344fc4115819a 0x5260668ad8827f 0x28a0b3c0cd0a0d 0x33448f40a3819a) (w 0x5b60668b9682d7 0x15620b8c0cd18f9 0x33419c4175819a 0x62e0668c488313))) (q (q (w 0x346a0afc0cd02bd 0x3340f04191819a 0x66606684a0832f 0xd20adc0cd02b5) (w 0x33405e4035819a 0x3360008b7e817b 0x9620cdc7d90769 0x4da014c3350052)) (q (w 0x21ba09bc3d307a2 0x664433419d8bfe 0x43c0d281a90e62 0x43e42283cd0f3e) (w 0x2512065c3130195 0x20ac3be824d06e2 0x5340a9814301fe 0x203c0008845022e)))) (q (q (q (w 0x21fa0ccc873033a 0x68643785f7095a 0x35a0d2c5f710dd 0xf3c25a87570376) (w 0x203c000884507a2 0x21dc0d08867033a 0x69e0d2887e81af 0x286c0c240d781ae)) (q (w 0x35c2d4885e8357 0x1fcc1578198835b 0x1a1c21084d90b5a 0x217c0d6817301f6) (w 0x4422887701ae 0x169406bc19d101e 0x2bc2d387f28333 0xf441e7879f0352))) (q (q (w 0x6744078001108a 0x217c06b81a110ce 0x17dc43f40d78332 0x203c07c80d68333) (w 0x188c08640d7833a 0x169400241a185d6 0xf342fb887f0342 0xec20d6c86f01ae)) (q (w 0x69443f84b500b2 0x220c09b89610da2 0x203c0008845035a 0x219c06b8863033a) (w 0x4de4378199095a 0x219c22f80591479 0xf441e780ed095a 0x4dc43b8001108a))))) (q (q (q (q (w 0x69c0ce880f027a 0x67407c880e80b3 0x1e7c08780e2826f 0x41e983d1026e) (w 0x35c43180591056 0x1660d3819d101e 0x73a06bc5fb10dd 0x35c02c410f86e2)) (q (w 0xa4132817080b3 0x4de28a8a2881af 0x206040812b0309 0x2a0ccc0050341) (w 0x31fc178400b84ca 0x24240c2419d8282 0x3dc078896a8343 0x69e20f84d8834b))) (q (q (w 0x1e720d6c3010305 0xb343aa872f033e 0x1e843998758833f 0x6ce00b80708363) (w 0xec20dac12d0359 0x60a0dbc4e114b6 0x6f602c81871a22 0x20520e1c4b50ed1)) (q (w 0xa400541c58066 0x7261c983668017 0xcc10c83a903e5 0x2e0a0e5c5fb0bfe) (w 0x54c35a41cf81f6 0x3cc5c141d982a2 0xed411780c083b7 0x786353863d076e)))) (q (q (q (w 0x7fe6cb8969021d 0x832102c9510761 0x14042934209895a 0x45c1420b8226) (w 0x102c1398c3a843f 0x8d602c89d28457 0x19aa133c0590bb5 0x1644c4427380b2)) (q (w 0xa5602c86b084f7 0x2c6a14dc0590c55 0x16412742c380b2 0xb1602c8b62849f) (w 0x1fa166c05913d5 0x16455e407f80b2 0x7602c801c85cf 0x70a02cc0590201))) (q (q (w 0x8e41a788210646 0x1a9c1da83210c26 0x249c42b851d0db6 0xdac1ca82750716) (w 0x4f45c1410185d6 0xe1426180050896 0x40626188e90202 0x3e417c8aa30f61)) (q (w 0xf5407981cf03ea 0xbc45c141c39706 0xec436d86610386 0x6741e041018202) (w 0x250c01f8182833b 0x1a9c330864d003a 0x1da428e83250db6 0x3ac26d810d1042)))))) (q (q (q (q (q (w 0x230c2698a2101f6 0x760d488790fba 0x1b4408281610a39 0x2ffc32d88f90c96) (w 0xfe0d483230706 0x1e2c01f80eb0ed1 0x215c00e8117028a 0x3ec41088b5043e)) (q (w 0x7407b87b0803b 0x31d41e08b82803b 0x740ec81db0d6a 0xfe0ba83d4803b) (w 0x7643c801d017a 0xb8c0d480e90f61 0x83205ec8b510ae 0x22d400e88a50202))) (q (q (w 0x7610f8209017a 0xd0205ec5ad0275 0x53426c40eb8002 0x4c1d641018842) (w 0xdc6aa410587c6 0xf540828515074e 0xf8c1f285a90b4a 0x3c0a18053000e)) (q (w 0x404225813d06ea 0x210c091883a800f 0xeea01bc829107a 0x1a4434e87130c36) (w 0x175c16f803706a6 0x169409d82d70432 0x45c2d485ad07aa 0x3c02984db01fe)))) (q (q (q (w 0x1c0b580a50202 0x4f400080130842 0x1e1ba81430896 0x147c36d866104b9) (w 0x236c1578b1e801f 0x17ec61080db1072 0x4ec2d28007022e 0x40038da10b5a)) (q (w 0xdd4000814d01fe 0x1c0a18374800f 0x1c2108a82800f 0x4441fd818c800f) (w 0x1c210801309a2 0x1caa003c375009a 0x2034405882715fe 0x2ea052c821103e))) (q (q (w 0x54c00380db8ada 0x1e2d483d506ea 0x2ea07fc3d501b5 0x37a43ca40418082) (w 0x167c2dc406580ca 0xd1c07e4101989e 0x16ac1ea8218820b 0x5362eb82d68223)) (q (w 0x7320a9ca0310a9 0xaa4035416188be 0x1ae35485fb0d52 0x30444b583730191) (w 0x1c418d83a70fa6 0x17dc07c8881095a 0xecc10c800101d6 0x1bd435a8201190a))))) (q (q (q (q (w 0x16ac2d387cb04d2 0x1aa40f881f50b5a 0xb2a075c06b0f82 0x12b434d82d100e2) (w 0x1aa42fb80f91102 0x43e282af0002 0x16a42fd86b50766 0x3ac09d826b0b46)) (q (w 0x1aa40f8824700d6 0x13844ae892a80d7 0x25e427d809880e3 0xe840b380208133) (w 0x212c09688288043 0x4142801e81d7 0x18cc59a8bfa831b 0x6a46e18c2e8353))) (q (q (w 0x36ca0d4c6331b4e 0x24c3bc8d15040e 0x4e41d141c3832a 0x1b0459a81711602) (w 0x63404981af0386 0x15400f4139832a 0x6e40f481390002 0x6540d1818d0352)) (q (w 0x145c14e41398a2e 0x3c404b41398272 0x33609c80cc812f 0x7c09cc4ad0509) (w 0x336066800102e3 0x7a0c6c9e90e4d 0x336066800104ae 0xbca0cac4ad0735)))) (q (q (q (w 0x1f9c0cf41a387aa 0xc5206ac0d50226 0x2b2089c1eb096a 0xea056c0cd01d2) (w 0xee05a80b9047a 0x4ea05ac0cd0225 0x6c406a40b9853e 0x44c25780b48227)) (q (w 0x5c205ac0b5019a 0x2d2089c0b501f2 0x222056c113015a 0xb240f780970376) (w 0x2d408980ad01d2 0x6345ce4089819a 0x10e3598042812f 0xea056c59105fd))) (q (q (w 0x4323403b811a 0x17418b8234811b 0x2d612a813a80bb 0x3042066c2870761) (w 0x242c44d40c98192 0x3a458f88ba81d3 0x5c60ed86b48227 0x20820bfc2df02fd)) (q (w 0x202c3bb881f0162 0x33f442440b19026 0x18d402c418d9096 0x6a6198819f864e) (w 0x225c470808713ad 0x6c60a184d2835f 0x35c20dcc19f15c9 0x76c3c580531c16))))))))) (q (q (q (q (q (q (q (q (w 0x5f404381cd08be 0x7cc0fa821880a7 0x6ee27d8ae7037e 0x21020e1c09906c1) (w 0x138c0f641af835e 0x16e413c81d6839b 0xca419683af17a6 0x1d843a587650aa6)) (q (w 0x2bf20e7c32f0ed2 0x76670081d7825a 0x45c47781fb0f1d 0x7ec4df41db8236) (w 0x76c08b85f711b6 0x7660be81d91c02 0x205a067c0fb019d 0x152c61d41db81ea))) (q (q (w 0x168c31b8d4b035e 0x196432e86e70d02 0x22a446c889719fa 0x6be2d385a50276) (w 0x7a615780870201 0x16a0f6c89711ce 0x7b40f7c13b0b56 0x239c46c817d08be)) (q (w 0x4bc65a41ed912e 0x23e43a1869d0216 0x22041578cfd18f6 0x7bc44b88e711b2) (w 0x7be0be81ed1172 0x7c60d788a90b52 0x1d0c1b881d50f1d 0x56c6a489450416)))) (q (q (q (w 0xabc0f888e11a96 0xad445c85ad0276 0x239c454888103de 0xe6c477892f035e) (w 0x22820d7ce0103b2 0x17dc6e98637017e 0x169c09d83130b46 0x7be1cd892f0b4a)) (q (w 0x115c22f81d11161 0x249417e812f039e 0x8342fb82af196a 0x271434e8dd31246) (w 0x73e2b4865d11f2 0x6146e980871245 0x304445841cf839e 0xb7c08787890216))) (q (q (w 0x23e44b386d10432 0x1cec0c188710cb2 0x18dc450840b14c2 0xf542fb820d1ba6) (w 0x38040d781ef039e 0x4ba0e8c39b03b2 0x82c39d894503aa 0x18dc0ad8d49049a)) (q (w 0x16b409d82af0b52 0x21c445080cf1162 0x7bc1cd85f7041a 0x7440ec8e01035e) (w 0x4be0d789db125e 0xf5431b82290431 0x61432c89670b46 0x169c09d8dd3010e))))) (q (q (q (q (w 0x3ec0f9821882b7 0x56a0d7c3a9000e 0x7b445c415b8b4a 0x25020bac175039e) (w 0x4ec6a582af010e 0x6ea0e7c17d00b6 0xb7c087878901f6 0x60a087c3d50432)) (q (w 0x43c34a81bb8c76 0x374c0ba81cf0bee 0x56c106817d0386 0x1c63f81ae821f) (w 0x43e0be81c3021e 0x56e10c81bf03e5 0xe6c700810f1555 0x43e497812f03b2))) (q (q (w 0xa097c0870c3d 0x32d417d82b3056e 0x259c34e82cf15d2 0x24140d6865911f2) (w 0xe09683730476 0x5d61cd81f11081 0x73e15c86d30761 0x24e20bac175125d)) (q (w 0x354a0e8ce01025a 0x6120eac3731aa2 0x248c043820d0262 0x74470083730b46) (w 0x374a098c10f02ea 0x6b2098c1310b52 0xdcc0be805b13ba 0x42c3c4405b8c6e)))) (q (q (q (w 0x15fc0c787db0e76 0x2fc09d85a7041a 0x21c41b983130816 0x2f205fc5f71142) (w 0x8342bf811f055e 0x75405f8dd30b4a 0x18dc02d85f71142 0x43c70081d706e6)) (q (w 0x16e497839b0262 0x1b3c27a84230345 0x62c45840bf8f1e 0x2fc06785f7137e) (w 0x3cc26c84d301f6 0x185408d81170386 0x38040be805b0736 0x9bc0d440bf821e))) (q (q (w 0xd4c57482fb045e 0x23e44b3869d0da2 0x60c54c81ad0cb2 0xc4c3f288cb06e6) (w 0x136c2eb8a528217 0x1b3c0d3890100d2 0x1c0d780fb07aa 0x5f40e1810b112e)) (q (w 0xfc10c406986e6 0xfe4b3835305be 0xfc085c6590305 0x5f40e180691172) (w 0x12bc15e406986e6 0xfc34f8ae5065e 0x70c2fb80cf1162 0x2fc034837302fa)))))) (q (q (q (q (q (w 0x16c087839b1c02 0x1b441d8403f925e 0xae434f405b91f2 0x22401f8d6680d3) (w 0x22640438064807f 0x2fe063882e80cb 0x31e28f894b0b09 0x8aa067c40b0549)) (q (w 0x268c37380190b92 0x137413986f10216 0x17ec64c88bd019e 0x116422d812d0b62) (w 0x102c097877e8033 0xe9400c812d1932 0x6630a85a3192e 0xdcc0ef812f0749))) (q (q (w 0x6600c8c9702aa 0x33e17580230331 0x1a744dd829b04ed 0x23e42a683f1130a) (w 0x49c14580af0cb2 0x4ec6c98dd70256 0x168c41d840b0b4e 0x20bc41c87bf106a)) (q (w 0x5f4067884309c2 0x33f42a4807a8217 0x169c09d85f500ca 0x19646d889911c6) (w 0x73a03dc0cf0b46 0x81434a40cf86e6 0x1ea08dc355021f 0xfc00c810b019e)))) (q (q (q (w 0x66203dcc8b0033 0x12d43ae40cf90ca 0x42e44e87cd033e 0x275c10a82c300b1) (w 0x1a7447c890f030a 0x78436d810b15ca 0x9344ec82a70546 0xc4c2d3813b010e)) (q (w 0x221c44e87cd1142 0x20c406788ab06e6 0xfc03d85a31146 0x117c66c40198032) (w 0x33e2d98c2080f7 0x42e20584e11261 0x641d280cf192d 0xabc08040cf9916))) (q (q (w 0x20f4417817d1b26 0x47e41c80bf1246 0x23a4056c0ad0219 0x23e400480ef10f2) (w 0x2ba2004ccfd010e 0x2b444c837300d2 0x244498861055e 0x47c00285ab0276)) (q (w 0x260678019007e 0x79428f85430425 0x20ec1d3884309c2 0x20e4417883d017e) (w 0x16cc474406987aa 0x1ec24488dc81df 0xf541d380ef09c2 0x157438e407b80d2))))) (q (q (q (q (w 0x226404e837313e2 0x1ec1d388911126 0xfc004806907aa 0x248a004c0cf0032) (w 0x48444388a503d2 0x15ac2a740699142 0x1c0c37b81e10dbe 0xfbc51d82170d76)) (q (w 0x99c13d86730aaa 0xacc15b81e905ce 0x1ee09281290ee6 0x27604283f101cd) (w 0x1b44076819f0eb9 0x1f340c18a9911f2 0x27403d8373113a 0x139c3b982b70566))) (q (q (w 0xdcc063857f09d6 0x20c418983a71156 0x22740908887114a 0xf5445188a10f9a) (w 0x33c004803f00d2 0xc45d40098032 0x22d42fd8005015a 0xc4c01f85690b46)) (q (w 0x22b445888691066 0x6d2001c0091136 0xdcc2d3813b049a 0x21a441981991176) (w 0x6601f88b31136 0x33c416782b71661 0x38c32c824b12ce 0xc4c482823b035a)))) (q (q (q (w 0x22b41d388bb06e6 0x6445a852b1136 0xc1ea88b30696 0xfc004883301d2) (w 0x23f2004c56d0007 0x2e3c1b984e10572 0x140568b7d1706 0x168c31685ef0766)) (q (w 0x66001803f0012 0x19420584e10549 0xe9c2f7864716fa 0x42a032c62d07aa) (w 0x191c5be8b8f180e 0x17bc1ea83a700aa 0x64004862d00ca 0xc5bf8003007e))) (q (q (w 0x5f44df81aa8007 0x136c27d85fb0013 0x26cc0ab81908033 0xcf462f405586d6) (w 0x6c41698ca30d52 0xafa010c02100de 0x1cec0108789137e 0x21c0be80551a46)) (q (w 0x168c64c824d0bf6 0x6425885a70276 0x4ec0438c9701e6 0x1e2200cc03f0b4e) (w 0x1aa2004c00909da 0x5240d8802181f6 0x3cc2fd88db0012 0x169c09d80870962))))))) (q (q (q (q (q (q (w 0x260018019007e 0x3a00cc4b10291 0x6fc22f84db09f6 0x3ec35485ab1842) (w 0x136c0d8400f8bf6 0xdcc04f80d10f12 0x16ac64c800f11b6 0x325c0be80fb0d52)) (q (w 0x117c2fd800301e6 0x4ea007c0091842 0x24610800f08ee 0x17ec4384009874a) (w 0x1bfc1d340098012 0x156510810c801f 0xfc2d380bf0fde 0x2141618a4080cb))) (q (q (w 0x2354300845f02c2 0x169c18986030fae 0x288400c851480d3 0x3e00784a709a6) (w 0x7fc520845f0f15 0xb7c08b81cb0286 0x16ac07d83d50432 0xfc2d38069001e)) (q (w 0x66001800900ca 0x175c08b870d06a5 0x86416b84d305be 0xdcc068887480cb) (w 0x21e44b585ab09b6 0x5c41689790132 0x169c00c800d0026 0x56a00cc00302fa)))) (q (q (q (w 0x1b4428e84db01f6 0x15408b818511f2 0x58441e85a307aa 0x17d2034c08701e6) (w 0xb7c1a9835706e6 0x4542d183d50432 0x14c0a1830480df 0x61432c896700de)) (q (w 0x21c0b08055022e 0xdcc111405380d2 0x175c08b84db049a 0x5c42d186f512d6) (w 0x27a44bc809902c2 0x4c00b882d0046 0x4ec0438053001a 0x2401f817d0032))) (q (q (w 0x218402a400d8006 0x9342d188908027 0x20bc32c896706aa 0xdcc00981170306) (w 0x169c08a813b1132 0x3752009c82f10c2 0x1f2c32c8abf130a 0x134c07d84db030e)) (q (w 0x660be8117170e 0x32d416f81110275 0x23e44b3869d06a6 0x224c00c81850cb2) (w 0x66417889906e6 0x1f2c1668abf1121 0x2e1c00780fb0276 0x3cc417888b022e))))) (q (q (q (q (w 0x8e43081151132 0x136c30d869706a5 0x86403285d705be 0x22641ea8d5705ae) (w 0xa3a029c861022a 0x14c2d5813b0376 0x22641b980190046 0x3cc0098893022a)) (q (w 0x20bc430803f02fa 0x260018009001a 0x21a408a400d8696 0xd54126802e8027) (w 0x45c0c2865912ce 0x5f404d886900aa 0x4ec00988bb06e6 0xfc001800d0b4e))) (q (q (w 0x9b2009c0091066 0x3ec5aa831d0116 0xaec159873903c2 0x1864054871d0542) (w 0x86403285d709b6 0x16ac1ea83df05ae 0xdcc45a88ad0626 0x20cc43481151176)) (q (w 0x15466d8cb48033 0xdcc00c813b0136 0x20cc0be81151176 0x3400988b510d2) (w 0x36001803f0012 0x4e00682ef01b5 0x1b41ea80010175 0x8e02d81828033)))) (q (q (q (w 0xca017c5ab0031 0x2b45c740538002 0x301c607800500e2 0x24bc40a881102fa) (w 0x1b409d80530b52 0x32c00c802f102e 0x62017c0890002 0x17ba017c02f0b46)) (q (w 0xbe070802f0002 0x40a034c5a90031 0x1145e3406f8562 0xe9c67983591af2) (w 0x340a022c001125e 0x1ee13082b100fa 0x1ddc1bd817f0e11 0x18f403d872b01ba))) (q (q (w 0x1b6c369813b0d0a 0x2054270848d0b56 0x2074022882700a6 0x205c405882100da) (w 0xbc3cc80691026 0x3fc2d180010196 0x86c09d40458002 0x1a6110813a80a7)) (q (w 0x26f2036c25f0275 0x1bfc09d408b851a 0x276146830c8137 0x4ea04fc16d0275) (w 0xa3401240a99686 0x2ee1468716804b 0x4ea05fc28d0605 0xa6409d40c78512)))))) (q (q (q (q (q (w 0x36e163813a819f 0x4ea06ec15d0275 0x3c09d401b8036 0x406581dc801f) (w 0x2084158810081c3 0x3844128479103a 0x16a4409846100fa 0x71c39588171246)) (q (w 0xbc3cc801f008a 0x3860658001103e 0x168c410807b1039 0x147c36d86851246) (w 0x204c000801f08c2 0x38441384ed0b52 0x1cac0e08777102e 0x1e6400f8045038e))) (q (q (w 0x32c000881f005e 0xbc2b48018805f 0xbe2b683a68033 0x663ff84ad0031) (w 0x12022c0430e75 0x5aa002c0ad022a 0x2b608683e3082a 0x15f44a880d905fd)) (q (w 0x36665a843d0d4a 0xd6426d857d1a4d 0x36606c836b070a 0x1e743d387b10f46) (w 0x38e08a819881c3 0x64395846b0149 0x356a052c0cb1042 0x12b4073c019007e)))) (q (q (q (w 0x3be00c815281d3 0x3fe49780f901cd 0x3fc017c3d5005d 0x207c16680cb104e) (w 0x2064405880d0b52 0x32c4108019003e 0x169406581db017a 0x42e00c8da0803f)) (q (w 0x3fa088c4ad01fd 0xb3446d40ad815a 0x32642fd8232823f 0x16a405e810b015a) (w 0x1c00f80fb02e2 0x21a404c8046815b 0x1c0568017105a 0x7c07d80bd0032))) (q (q (w 0xb843dc40178b52 0x7e433f807f12ce 0x33bc492832b0096 0x1d944a2836d06de) (w 0x22f445089131942 0xabc12684b50fae 0x32c6108c990bf6 0x325c05e85a901fe)) (q (w 0x5e37e80170216 0x1aa402380990395 0x1c1d487d30f82 0x7c07d80bd0032) (w 0x12e00b85a907aa 0x5c04cc3d5074d 0x7e2056c0ff0b52 0x275c148807f0556))))) (q (q (q (q (w 0x259c160407f858a 0x60c3128659018a 0x6442580eb1052 0x3146a3807e818b) (w 0x138409a837906ee 0xf4056885d0afe 0x3ac42581730f8a 0x214c42a80ef109a)) (q (w 0x20a43e1884f10ae 0x12c05e80fb0032 0x31600f85a9002e 0x272a077c09901fd) (w 0xabc21885470a96 0x16d460a87008243 0x2d1447c81bc824b 0x4942ab81f90253))) (q (q (w 0x138401b837f06fa 0xabc07788430afe 0x20f441c88331062 0x643df88351076) (w 0x25841284037817a 0x1a7424c846908ca 0xdcc4aa803d025a 0x1bd411b88a315d2)) (q (w 0x1322077c8b311c6 0xa544d184dd091e 0x292c0c184690cb2 0x16042a382110c6a) (w 0xf4090843100fe 0xabc12688cf0fd2 0x1a0c31d8904807b 0x25141b6836f007a)))) (q (q (q (w 0x9341578de91156 0x126444e403d817a 0xf416683730a72 0xabc07d8019008e) (w 0x47a01ec173017a 0x934089803d117a 0xabc056817301de 0xdc07d80bd0896)) (q (w 0x16a400b804b018a 0xdcc08d401f803e 0x229421583a711d2 0xdc00f88b51b1a) (w 0x3fc05e804b018a 0x7e00b85a907aa 0x1ebc16683a70f6d 0x1ea43ce87b10f4e))) (q (q (w 0xf5400b801f0f36 0x2f42d480ff0032 0x3e42d280890222 0x209a00fc56d002f) (w 0x208440f82cd074e 0x20344058819102e 0x3fc05e80cb0032 0x5c2d483d5003e)) (q (w 0x5e04481110b4a 0x20343cc80330005 0x20340098798803f 0xde00b80cb0032) (w 0x5c00c800d0df9 0x7a01bc10b006e 0x7e00b80cb0032 0x6442380170009)))))))) (q (q (q (q (q (q (w 0x1c40b0884a807b 0x2e4c01f803d10ba 0x1e74424884d016e 0x248c00c882910ae) (w 0x2ba201ec037002e 0x39c07087b70486 0x1e8c3d887a7055e 0x7c01e800d0f36)) (q (w 0x5c00c8923006e 0x3ac0c0884a807b 0x11e00c80171092 0x3c025c14304fd) (w 0x640068847007e 0x151429b400f802e 0x3c42584e103ca 0xf541d3885d01ca))) (q (q (w 0x213442a80b710a6 0x3441488571092 0x5c01e8019007e 0x356c007c037003e) (w 0x1fe04d83a680e3 0x1dc1b983d500c9 0x24841b980d109b6 0x1ebc038807f0f6e)) (q (w 0x1e743d187b10f4e 0xf400c800f0f36 0x11a007c037002e 0x215405b8b9302c2) (w 0x3442b8849109a 0x7c00b803d0032 0x1ed200fc00f006e 0xb3416d87b701c2)))) (q (q (q (w 0x1ec43d387af08be 0x1e6c3d4879d0f46 0xf401b800f003e 0x2c2007c0170032) (w 0x32c41380a50086 0x3a00fc00f002e 0xf62b6803781f2 0x32c40880050131)) (q (w 0x24bc491801f002e 0x7e00780f9007a 0x24bc4aa80d9104d 0x301c01982af102a) (w 0x64406880b1026 0x3c07c80170196 0x208200fc01f007a 0x3c065801f01f2))) (q (q (w 0x3c01b8816801f 0x7e256800f8196 0xfa007c0e9001d 0x24ec0074037895a) (w 0x6343ce400f803e 0x7e00b80191052 0xca007c089001d 0x6400680030026)) (q (w 0x3a001c0170196 0x168c42a400d8c3e 0x259c025877b1392 0x15408b81850cb2) (w 0x32c4068b931052 0x214c2fd80e310ba 0x340018019001e 0x212a009c0e7002e))))) (q (q (q (q (w 0x2174009801f00b6 0x213400785fb01c6 0x5c006800310a6 0xe074801901ce) (w 0x3a009c4b50e91 0xa9c0dc401f8b46 0x2c7c4a8869d0546 0xd4408b86950d22)) (q (w 0x86412682df00aa 0x1e4c00f83d50f5e 0x3400987a30f52 0x17ec07187b706e6) (w 0x3c00b87ad0f4e 0xc3ce879b01ce 0xa8c4b9403d8032 0x33419580c106e6))) (q (q (w 0x43c2d187af049a 0xdcc01e87a517ce 0x1e9c2fd80e30f6e 0x643ce87a90f36) (w 0x3400987ad002e 0x3c07380030196 0xe04480e7095a 0xc009c0f90ad9)) (q (w 0xfe49d8002807b 0x11e065803d0065 0x3c0718043165d 0x203401f803d0006) (w 0x5c409880b0032 0x32c0238815102e 0x2d3430f400d801a 0x7c40f840b039a)))) (q (q (q (w 0x343bb8047102a 0x64406800f102e 0x32c00b88131016 0xe00180f901ea) (w 0x5c0d980090f41 0x6442380cb1022 0x204407c800310d2 0xda004c0030196)) (q (w 0x1e82004c0090032 0x32c408800901f2 0x261a680038006 0xa006c01d0005) (w 0xe3c001400f9656 0x6612d8002802f 0xa00ec2630005 0x544001401f85d2))) (q (q (w 0xf60a28002806f 0xa01fc14f0005 0xd7c00140478296 0x16e1ad80028097) (w 0xa032c1410005 0xe240014071828e 0x1fe1b1800280ef 0xa04dc3670005)) (q (w 0xda400140a5872a 0x2c600482e4815b 0xa05bc2ed0005 0x1b400140b5816a) (w 0x3061c3800280db 0xa062c3930005 0x27400140cb85e2 0x3361ae8002813b)))))) (q (q (q (q (q (w 0xa070cad10005 0x17c00140e595da 0x39e199800280bf 0xa004c009049d) (w 0x59400140e99776 0x3be1a4800281d7 0xa07fc34f0005 0x2dac00140a98152)) (q (w 0x43e66080028217 0xa088c1890005 0x2ec001411382b2 0x2fe05f80028177) (w 0xa08dc3c10005 0x57c001411f82f6 0x31e0638002824b 0xa095c27d0005))) (q (q (w 0x4f4001412d88a2 0x33e0678002825f 0xa098c2650005 0xac001413584b2) (w 0x3f607e80028057 0xa08cc1190005 0x29c001413b832e 0x4ce0998002814f)) (q (w 0xa09ec2070005 0x37400140db81b6 0xd601a800281bb 0xa0a0cb050005) (w 0xa4001401b8036 0x35e06b80028053 0xa005c00b0005 0x7240014143833a)))) (q (q (q (w 0x4160828002828b 0x10a2001c0970005 0x1b405e82190096 0x12e2b6892307aa) (w 0x1b62b68115125d 0x288402d86110789 0x3e007809f026e 0x191c42982310191)) (q (w 0x2dfc2ff8b7d171e 0x3c02a803d0c22 0xb5c18f83d70612 0x3401980410432) (w 0x12c2b6892307aa 0x3e044806d017a 0xf61ea839b0195 0x4d2020c923001e))) (q (q (w 0x372025c33d00a6 0x10405a80d701e6 0x17ec0104053801e 0x14c05680cf006e) (w 0x3c020802b001e 0x1a401380b88043 0x33c1d581fd0502 0x17c1d480ef071a)) (q (w 0x14c0928021016e 0x248c1ea80410096 0x3e30f800f0002 0x864978923005d) (w 0x21409382710011 0x2045d78a370ae2 0x19844ce89610e3e 0x147c06886db0da2))))) (q (q (q (w 0x117c2bf840b09c2 0x2df43238b8f0c5a 0x2f45c589231706 0x2dfc044800f0042) (w 0x860b381788013 0xf2004c61f0011 0x372017c0091246 0x2a201bc0b501ae)) (q (w 0x1fa00ac015018a 0x17ec65180c50056 0x12c0168015006e 0x25842e484c6802b) (w 0x123416c86d100c2 0x214c20584e101a2 0xe9464c88a111b6 0x406380150bf6))) (w 0xbc49180bd001e 0x2241a5861f0012 0x1f 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581239),(1,986381787554070666),(2,9335174026810690650226),(3,14698537099),(4,1008912981373993006),(5,136901479989383),(6,16107061360),(7,1008912979763028014),(8,98967590600843),(9,1302643),(11,16980091061),(12,15772000427),(13,1302574),(14,15771984011),(15,873796743262683250),(16,626458113327566614208942604428),(17,4612122917621169643546),(18,11208302639),(20,136901480063111),(21,16711606451),(24,1860030079967690783),(25,120408737988662),(26,869281050081239154),(28,37782879903088132489469969),(29,62870046262691171625173126),(31,14698143899),(33,10671595665),(34,87421711335440),(35,10671579275),(44,123323420671525002857275424),(45,12685041819),(46,1716479571543991882777396045307638702635695076963789160458),(49,9187564045973415370897),(50,10537361547),(53,94018043199622),(55,309519165923789312967598931985),(56,10671579283),(57,138554908246131),(59,12953559197),(61,11142342383908612857873),(63,12617924778),(65,554652149332885408491537424398),(68,33),(69,92370185011247),(70,15705055338),(72,123155973750880),(73,1121502421430042769),(74,932333094467485841),(76,139104932937842),(77,12617859226),(78,828762948025335855),(80,12953305118),(81,98968060395688),(82,16980091037),(83,132504104444049),(85,29319845682389375690997777),(86,11946770586),(87,2914918868504595922975),(88,1378164161628233746),(89,15167807602),(93,1053940179675463727),(95,70729318477786623937232943),(96,12953559213),(97,279803768724178326555627741209),(98,16980091053),(101,15168102514),(102,1139539913509396685),(105,626472924402940925382088851629),(106,8301908637060728815649),(108,5132066158321991996705743103713312),(109,2031662),(112,129205569691802),(113,9335174030109225533554),(114,139103993299117),(115,136904365744242),(116,120409141100703),(117,15772377227),(122,1843382),(126,103366375030898),(127,101167352037490),(128,34155954793723862473629710),(129,309519165923789312967666040849),(130,103366442541170),(131,9150296712868308394014),(132,5111761502069503500052271492104224),(133,132504104665261),(134,16711778498),(135,106114483224721),(136,1139511322314227851),(137,106665581207709),(140,1135030261802688605),(141,100616723710066),(143,128657558978707),(144,747749939867752461023859564586),(145,309519165923766780676683456544),(148,1002760751666894440395230674975),(149,16174719090),(150,129205234032779),(151,12281856078),(152,136901479964807),(153,106115020046450),(154,136901547188390),(155,623992510225406864258210824348),(156,1843255),(157,869298092914196594),(158,136902151151776),(159,14832771266),(160,113810125070481),(161,100616723734642),(162,139099832139930),(166,15167561842),(176,66192858024954202385801230),(177,6973162020228416397326),(180,6161428719241775013902),(187,15100788766),(202,1843315),(205,8296297847301297351307029624668192),(207,3925101312742167678799194081404364583195639833),(208,19647110820264355939172366),(210,138549136539772),(219,4612208495364301086752),(222,122414291183444772698456095),(226,100063209275446),(243,166029410197518),(245,1008911880251703329),(252,14905419600110310195234),(268,15168061554),(270,37222278540424197716425408041853223048),(274,995415378242396298),(275,15101067328),(278,1621361843598065703),(280,1134992874849968189),(288,1012672734756945604285812719641),(290,475403735872219924167460651039),(297,34155733428283682287116320),(321,9335115465721481019580),(322,2031671),(357,1771099123350495289358),(363,16376414322),(366,4612208489316584226848),(375,1859699),(388,136904366006386),(411,76171514195235423082831987),(421,15033327712),(434,1062978718233084019),(461,2031731),(466,13825368142),(467,139104932872306),(472,1585335794821455904),(490,1917155),(493,279798327561762288056119066655),(508,106390084321065885076414496),(519,9335174029561348718773),(532,1053962723153625226),(575,309517351944682983435171766286),(582,12987016787981905813536),(605,34155733486838173420216345),(635,13577312604388730609711),(639,19647258394225192691089440),(666,13282196222757367775272),(694,1491059),(790,14631223386),(803,15704965226),(806,3547417),(832,3481903),(834,3547439),(838,3383607),(852,80273610948710),(894,10604142622),(911,3383659),(990,819735405792378934),(999,981864992377716826),(1009,1121528811319795872),(1023,2031809),(1148,3383583),(1159,3383599),(1169,1925166),(1170,11806425149669892284448),(1175,2031798),(1187,2398346971950310744078),(1192,3514721),(1218,3416445),(1231,4169401053257889218574),(1242,2398328957551801262094),(1244,166578159345678),(1250,3481969),(1251,1135030266030686301),(1254,37783211921949166198521888),(1273,13577366650333239574576),(1283,238046415151118),(1296,14698520730),(1301,13356005721448725102666),(1349,96718234826095207838384153),(1387,6715317473095985897526),(1389,136904768422005),(1405,819742003801768075),(1428,819754099772031030),(1443,12215058456),(1450,106664641511558),(1456,10671439896),(1462,1974499),(1469,12886392896),(1470,13825917006),(1471,15033876576),(1473,16107618416),(1477,12215107614),(1479,16912924796),(1507,1121502421899878560),(1539,8855364996965891448886),(1543,7600878300365559554063),(1544,1585329197751590944),(1552,16107069552),(1601,264948488252807814148411097105),(1602,80273610948723),(1609,3579078221848289452046),(1617,98967590600806),(1619,139104395731126),(1622,34155733486838173420224543),(1626,11806425149670160719904),(1630,2914801762269296590879),(1658,16108036264),(1676,1288072927291637791),(1689,12214992912),(1702,23878388113937700028153887),(1709,16644292638),(1715,16644571200),(1725,1080943082251624495),(1744,12885844032),(1783,131957100494895)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575820 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x248c00ac3d50195 0x2600d8009001e 0x2600484ad01b5 0x3e17780cd0219) (w 0x3942c9822506c9 0x3cc642800b0032 0xe941b582448017 0x2c00e802b00fe)) (q (w 0x30840048001001e 0x94c458400b8ada 0x184c19083a50bf6 0x4c4014807319ea) (w 0xe94656834a801f 0xac00e80ad0232 0x3684079800f190a 0x242b680010016))) (q (q (w 0x3682005c39b1842 0x654005400f8002 0x37bc004400b8dfa 0x103a005c00b0033) (w 0x83c09a4017802e 0x444123833d052e 0x3ec01586a9015a 0x18c141401b81e6)) (q (w 0x328c062859701a6 0x2200ec33d066a 0x17ec04389b90036 0x87200dc0090ada) (w 0x1aa4032804d0092 0x6c00080fb01da 0x1cec00e8135004a 0x3cc2fd82a1055a)))) (q (q (q (w 0x242b6800b001e 0xdac123807e8017 0x6e01589470596 0x51448782470525) (w 0xee465181170d3a 0xc8419e83350342 0x21c005801a803b 0xe94004856d001e)) (q (w 0x67c0cd400b895a 0x6e02c82a3054e 0x961dc8241076d 0xa634e86d10035) (w 0x1a74012402b8062 0x281c36d80590062 0x22c425a87650056 0x17ec3eb88bd11b6))) (q (q (w 0x12b400783a5010e 0xe6c2b680090016 0x962d4800b8dfa 0x78c05280650041) (w 0x80c19b40218076 0xae19081350116 0xabc00e81690269 0xec4458401d91aa)) (q (w 0x7446d802d895a 0x1c4508a070db6 0x7607d80f30d52 0x19c23780df0041) (w 0x5c25684b507ce 0x3cc07d8001021a 0x5e00584b10ada 0x236c35289510059))))) (q (q (q (q (w 0x8401589248043 0x1e439d801711aa 0x94007801d00ea 0x3cc35480071142) (w 0x15b407d85fb0012 0xe6c00585a50016 0x2e00980890dfa 0x240038b550175)) (q (w 0x26c0608010801f 0x64c3f1804f027a 0x71c04781928023 0x3e07b800e8027) (w 0x1200bc1c70129 0x86497801d8016 0x46a012c2530f4d 0xf6c0d08247022e))) (q (q (w 0x2c0978025010e 0x58a012c009055e 0xc840838105010e 0x2415780250057) (w 0x359c006800b025e 0x22012c00b03d6 0xb6005812f1a32 0x356a017c01d1acd)) (q (w 0x249434e88f9005a 0xabc01580d50012 0x24097800d005e 0x2c2d1802501aa) (w 0x204a00ec01d0042 0x2df2010c75b0646 0x2e2c492869d0062 0x340f5800916f6)))) (q (q (q (w 0x301c08040258016 0x21c6a68b7f103a 0x24005800d055e 0xc8c3cc40218042) (w 0x945bd80210e92 0x6c413402183d6 0x6e40c88170ea2 0x2dfc5a388bd0051)) (q (w 0x79c00d85ff171e 0x23e4340869d0da2 0x21c4da8d190cba 0x3d42d180208037) (w 0x168c608800c8043 0x213401688f90da2 0x84005812f0f3a 0x91c0a1402583d6))) (q (q (w 0x80410783ab052e 0x27407f81050406 0x3f2015c0090016 0xc841da836b01f6) (w 0x23e4340869d0056 0x4bc043802d0cba 0x32017c0090016 0x4bc00485a304a6)) (q (w 0x13fa018c7a70016 0xeac1578143048e 0x804107836b0f62 0x3fc08285a30406) (w 0xbc0188321013a 0x2400581eb004a 0x89c012c01d0042 0xc84492800c805f)))))) (q (q (q (q (q (w 0x23e4340869d0056 0x24043802d0cba 0xbc0bb800b025e 0x8401285a3003a) (w 0x364041401d8112 0x2c071800d055e 0x2bea010c009010e 0x2df2012c429023e)) (q (w 0x2dec0f5892f0042 0x6e191801a8043 0x23e42a680291979 0x18b42058d19015e) (w 0x1eec40c8033103a 0x2e3c5bf8b470036 0x2df400580090c8e 0x2dec0f5801d0042))) (q (q (w 0x5200dc0f51716 0x5600d800b003a 0x765bd801b81f2 0x3ac07b806b0005) (w 0x30a001c03f01e2 0x2d840d287bd09c2 0x3c407b80910f9e 0x2e3c1fc862c8043)) (q (w 0x32d4352895116fe 0x224010812d06d6 0x14006801d0012 0x2df400580150006) (w 0x5bc0c94021925e 0x15c028813701d2 0x136426984291442 0x8400c4029807e)))) (q (q (q (w 0x8602282308033 0x2ac010814d1399 0x17fc191840b09c2 0x191c5a38b8f0c5a) (w 0xae044800b0012 0x1ddc1c0814d05b9 0x1384055872b0086 0x207c41388150816)) (q (w 0x2245b680090056 0x168c07184a70052 0x545bf8b7d0016 0x12b44978019003a) (w 0x16a400ac01b125e 0x112c0978b7a8033 0x26200dc00b002a 0x4bc497800b0032))) (q (q (w 0x7600580150896 0x105422a813f09a1 0x86400f810d004e 0xf5400fc0070016) (w 0x205a013c0150032 0x7dc058402b895a 0xfdc11685350632 0x13dc09386890dc6)) (q (w 0x27140c181bd13e6 0x1a7435188f90d1a 0x17fc1918a8b0fae 0x15fc00482af0016) (w 0xdf42628122805b 0x150c2ab81f91456 0x6f409084f70492 0x243c38f89c50306))))) (q (q (q (q (w 0x15fc34e86a311f2 0x7e42708128805f 0xcac193837f102e 0xbc1dc83b701ea) (w 0x20643dd8009055e 0x2d1c316802d103a 0x112c0978647171e 0x645c5800b002a)) (q (w 0x112c097801b001a 0x180c00e800b002a 0x24bc00a85a5004e 0x2c00a844b025e) (w 0x2c04c401d8112 0x1c07b80be804f 0x640058009007e 0x48a003c015003a))) (q (q (w 0x2dfc08184e10042 0x643238027171e 0x2e0c15780070c5a 0x742d2844b025e) (w 0x2400d800b002a 0x48a010c5ff095a 0x424270814115ae 0x191c0138b8f16fe)) (q (w 0xabc003862d0032 0x1694225812f1706 0x6c0058015003a 0x4bc07a80210012) (w 0x1e00580150896 0x54225812f125d 0x1e04480070016 0x223c458808702c1)))) (q (q (q (w 0x24ba00ac0090f5a 0x1c0058001000a 0x246538dee8033 0x6600c80070002) (w 0x168c00685ff0029 0x138425d40158016 0x2df45c7862d16fe 0x3400c80010012)) (q (w 0x5400580070b46 0x2d1c00380011716 0x34ca00ac0070002 0xac403b83c903a6) (w 0x324c08087770542 0xcc40b8815180e 0x1e646078813103a 0x340048001002a))) (q (q (w 0x12b400580070b46 0x560038001125e 0x42c1e282d50145 0x86416b805b0c22) (w 0x6e0958001004a 0x11fc69980a70f11 0x18b45bf85ff0072 0x6400d8001171e)) (q (w 0x21c1ea800b1bde 0x1c00a808d0012 0x1c0008b7d095a 0x34cc05387768037) (w 0x714000803908fe 0x209c40f802b0002 0x400d8c0f1026 0x2c0038def0032))))))) (q (q (q (q (q (w 0x1a00ac0150012 0x449780150142 0x16a404c4015800e 0x5400387ff0016) (w 0xb5c2eb81b68033 0x17fc00f857f1142 0x2345c78b8316fe 0xf542d280190002)) (q (w 0x1c00a800b0b52 0x6e003800101ea 0x45c08e80350eed 0x1bc69980230002) (w 0xac000800b0012 0x207c410801f102a 0xf5400d8799104e 0x1c00085a50b52))) (q (q (w 0x44978019002a 0x71c39d4015800e 0x267c03a807d0326 0x1cea00cc88f11aa) (w 0x1aa427680130156 0x4e447878911b6 0xdac11f8adb0c35 0x6e1a2813b178e)) (q (w 0x71c699807d00b9 0x64203840d0036 0x2407081331946 0x1e243eb88bd0b46) (w 0x1b6c32681130bfe 0x2df424686d3130a 0x6600585a90002 0x1c400dc0f70d51)))) (q (q (q (w 0x2dfc3168019008e 0x271c5c78b470bfe 0x40028003001a 0x168c2d480150226) (w 0xe142800b000e 0x1601f800f0051 0x4c69981c70021 0x17fc316840b0156)) (q (w 0x2cc046800116fa 0xe9c1848005138e 0x37bc00a811307aa 0xc004800b000e) (w 0x11c2ff801a801f 0xf54059800f0023 0x2dfc00580150006 0x422007c0070002))) (q (q (w 0x400b85ff1af6 0xf5405980110012 0x1400785a50016 0x2c00a8309074e) (w 0xa1400183d5000e 0x4f459440038272 0x34cc0e3810f0126 0x1a1440e800900f6)) (q (w 0x16a4409848d0db6 0x205427185a31042 0x2c08987770066 0x54001892f0002) (w 0x2ca2002c0070002 0x40e3810f0126 0x16946418812801f 0x3c395806f001a))))) (q (q (w 0x2407383a7104e 0x205c019881509c6 0x400581130eee 0x1404683d5125e) (w 0x1c0008817002a 0x1c00080f50006 0x24bc25a80018112 0xc07680008007)) (q (w 0x2042001c3d90003 0xc2fd85ff0196 0x88710002 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h55 h59 h61 h75 h95 h107 h108 h111 h115 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u105 := (R u108 (R u107 (R u75 Z2200 75) 107) 108)
  have u99 := (R u108 (R u107 (R u75 Z2205 75) 107) 108)
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2575820 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4029,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z906 82),(R u108 (R u98 Z1840 98) 108),(R u59 (R Z3042 u43 43) 59)⟩,⟨⟨Z315,Z4100,Z315,Z315⟩,(R u82 Z1113 82),Z2055,Z3540⟩,⟨Z579,(R u18 Z1299 18),Z2369,Z3831⟩,⟨(R (R Z746 u11 11) u47 47),Z1516,Z2756,Z3949⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4046,(R u1 Z101 1),(R u1 Z101 1)⟩,Z960,Z1893,Z3222⟩,⟨⟨Z350,(R Z4127 u115 115),Z350,Z350⟩,Z1182,(R u98 Z2160 98),Z3616⟩,⟨Z626,Z1394,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3895⟩,⟨Z783,Z1545,Z2804,Z3968⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4063,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1010 82),(R u98 Z1944 98),Z3357⟩,⟨⟨(R u1 Z423 1),Z4144,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1213,(R u108 Z2275 108),Z3686⟩,⟨Z652,Z1433,(R u98 (R u82 Z2587 82) 98),Z3915⟩,⟨Z806,Z1649,Z2897,Z3986⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4080,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1064,Z2020,Z3467⟩,⟨⟨(R u75 Z539 75),Z4160,(R u75 Z539 75),(R u75 Z539 75)⟩,Z1254,Z2332,Z3794⟩,⟨Z690,(R Z1494 u95 95),Z2691,Z3932⟩,⟨Z825,(R u98 Z1732 98),Z2995,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4033,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z912 82),Z1860,(R u59 Z3080 59)⟩,⟨⟨Z328,Z4105,Z328,Z328⟩,(R u82 Z1120 82),Z2059,Z3560⟩,⟨(R u75 Z593 75),(R u82 Z1319 82),Z2375,Z3857⟩,⟨(R (R (R Z750 u11 11) u31 31) u47 47),Z1529,Z2776,(R Z3955 u115 115)⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4050,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u18 Z971 18),Z1901,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z378,Z4131,Z378,Z378⟩,Z1188,(R u108 (R u107 Z2253 107) 108),Z3620⟩,⟨Z632,Z1407,Z2488,Z3900⟩,⟨Z787,Z1551,(R u127 (R u119 Z2846 119) 127),Z3973⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4067,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1027,Z1955,Z3399⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4148,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,Z1217,(R (R Z2299 u47 47) u61 61),Z3738⟩,⟨Z657,Z1444,(R u59 Z2608 59),Z3919⟩,⟨Z812,(R (R Z1656 u95 95) u128 128),(R u59 Z2926 59),Z3992⟩⟩,⟨⟨⟨Z281,Z4086,Z281,Z281⟩,Z1074,Z2028,Z3493⟩,⟨⟨(R u107 (R u75 Z545 75) 107),Z4164,(R u107 (R u75 Z545 75) 107),(R u107 (R u75 Z545 75) 107)⟩,Z1265,Z2342,Z3806⟩,⟨Z701,(R (R Z1499 u95 95) u125 125),Z2700,Z3936⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1740 98),Z3004,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4037,(R u65 Z29 65),(R u65 Z29 65)⟩,Z924,Z1875,(R u108 Z3113 108)⟩,⟨⟨Z332,Z4109,Z332,Z332⟩,(R (R Z1151 u31 31) u55 55),Z2083,Z3589⟩,⟨(R u108 (R u75 Z601 75) 108),(R u82 Z1332 82),Z2379,Z3868⟩,⟨(R u75 Z761 75),Z1534,Z2787,Z3960⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4055,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z982 18),(R u34 Z1916 34),Z3325⟩,⟨⟨Z399,(R Z4135 u115 115),Z399,Z399⟩,Z1192,(R u108 (R u107 Z2257 107) 108),Z3641⟩,⟨Z638,Z1418,(R Z2538 u115 115),Z3904⟩,⟨Z791,Z1620,Z2859,Z3977⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4072,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1046,(R (R Z1983 u47 47) u55 55),Z3451⟩,⟨⟨Z460,Z4152,Z460,Z460⟩,Z1224,(R (R (R Z2323 u105 105) u111 111) u125 125),Z3758⟩,⟨Z663,(R (R Z1469 u31 31) u61 61),Z2647,Z3923⟩,⟨Z816,(R u34 (R u1 Z1666 1) 34),(R (R (R Z2961 u105 105) u123 123) u125 125),Z3999⟩⟩,⟨⟨⟨Z288,(R Z4092 u115 115),Z288,Z288⟩,(R u18 Z1081 18),Z2042,Z3500⟩,⟨(R u107 (R u75 Z551 75) 107),Z1277,Z2358,Z3813⟩,⟨Z714,Z1503,(R (R Z2724 u55 55) u61 61),Z3940⟩,⟨(R u82 (R u65 Z862 65) 82),Z1765,Z3016,Z4019⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4042,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z941,Z1886,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z341,Z4113,Z341,Z341⟩,(R u119 Z1159 119),(R u34 Z2135 34),Z3602⟩,⟨Z619,(R (R Z1362 u11 11) u31 31),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3877⟩,⟨Z779,Z1539,Z2795,Z3964⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4059 u115 115),(R Z189 u66 66),(R Z189 u66 66)⟩,(R u82 Z1000 82),(R u98 Z1936 98),Z3335⟩,⟨⟨Z403,Z4139,Z403,Z403⟩,Z1201,(R u108 Z2262 108),Z3668⟩,⟨Z647,Z1426,(R u34 (R u18 Z2561 18) 34),Z3909⟩,⟨Z795,(R (R Z1631 u31 31) u64 64),(R (R Z2884 u55 55) u64 64),Z3982⟩⟩,⟨⟨⟨Z244,Z4076,Z244,Z244⟩,Z1057,Z2013,Z3462⟩,⟨⟨Z486,(R Z4156 u115 115),Z486,Z486⟩,Z1228,(R (R (R Z2328 u105 105) u111 111) u125 125),Z3763⟩,⟨Z667,Z1478,Z2664,Z3927⟩,⟨Z820,(R u98 (R u65 Z1695 65) 98),Z2978,(R Z4006 u115 115)⟩⟩,⟨⟨⟨Z308,Z4096,Z308,Z308⟩,(R u18 Z1094 18),Z2051,Z3521⟩,⟨(R u107 (R u75 Z557 75) 107),Z1286,Z2364,Z3827⟩,⟨Z722,Z1509,(R u119 Z2739 119),Z3945⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1824 u44 44),(R u63 (R u59 Z3025 59) 63),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4030,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z907 82),(R u98 Z1841 98),Z3071⟩,⟨⟨Z317,Z4101,Z317,Z317⟩,(R u82 Z1114 82),Z2056,Z3542⟩,⟨(R (R Z587 u11 11) u44 44),(R u18 Z1303 18),Z2370,Z3832⟩,⟨(R (R (R Z747 u11 11) u31 31) u47 47),Z1525,Z2757,Z3951⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4047,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z966 u115 115),Z1898,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z351,Z4128,Z351,Z351⟩,Z1184,(R u98 Z2161 98),Z3617⟩,⟨Z628,Z1400,(R u108 Z2474 108),Z3896⟩,⟨Z784,Z1546,(R u127 (R u119 Z2834 119) 127),Z3969⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4064,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1012 82),(R u98 Z1948 98),Z3373⟩,⟨⟨(R u1 Z424 1),Z4145,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1214,Z2276,Z3706⟩,⟨Z653,Z1437,(R u59 Z2596 59),Z3916⟩,⟨Z807,(R Z1653 u95 95),(R Z2911 u128 128),Z3987⟩⟩,⟨⟨⟨Z275,Z4083,Z275,Z275⟩,Z1069,Z2021,Z3488⟩,⟨⟨(R u107 (R u75 Z542 75) 107),Z4161,(R u107 (R u75 Z542 75) 107),(R u107 (R u75 Z542 75) 107)⟩,Z1259,Z2333,Z3799⟩,⟨Z694,(R (R Z1495 u95 95) u125 125),Z2693,Z3933⟩,⟨Z826,(R u98 Z1735 98),Z2997,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4034,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z914 82),Z1866,(R (R Z3097 u44 44) u64 64)⟩,⟨⟨Z329,Z4106,Z329,Z329⟩,Z1126,Z2061,Z3561⟩,⟨(R u108 (R u75 Z598 75) 108),(R u82 Z1323 82),Z2376,Z3860⟩,⟨(R u75 Z751 75),Z1530,Z2778,Z3957⟩⟩,⟨⟨⟨Z141,Z4051,Z141,Z141⟩,(R u18 Z972 18),Z1903,Z3317⟩,⟨⟨Z387,Z4132,Z387,Z387⟩,Z1189,(R u108 (R u107 Z2254 107) 108),Z3632⟩,⟨Z633,Z1411,Z2499,Z3901⟩,⟨Z788,Z1552,(R u127 (R u119 Z2847 119) 127),Z3974⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4069,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1032,Z1958,Z3434⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4149,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,Z1218,(R (R Z2300 u47 47) u61 61),Z3739⟩,⟨Z658,Z1446,(R u59 Z2609 59),Z3920⟩,⟨Z813,(R (R Z1657 u95 95) u128 128),Z2947,Z3994⟩⟩,⟨⟨⟨Z282,Z4089,Z282,Z282⟩,Z1075,Z2031,Z3495⟩,⟨⟨(R u107 (R u75 Z547 75) 107),Z4165,(R u107 (R u75 Z547 75) 107),(R u107 (R u75 Z547 75) 107)⟩,Z1268,Z2343,Z3808⟩,⟨Z707,Z1500,Z2719,Z3937⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1742 98),Z3010,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4038,(R u65 Z30 65),(R u65 Z30 65)⟩,Z935,Z1877,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z334,Z4110,Z334,Z334⟩,(R (R Z1153 u31 31) u55 55),(R Z2088 u43 43),Z3591⟩,⟨Z605,Z1341,Z2380,Z3873⟩,⟨(R (R Z774 u95 95) u111 111),Z1535,Z2788,Z3961⟩⟩,⟨⟨⟨Z172,Z4056,Z172,Z172⟩,(R u82 Z997 82),(R u34 Z1917 34),Z3327⟩,⟨⟨Z400,Z4136,Z400,Z400⟩,Z1197,(R u108 (R u107 Z2258 107) 108),Z3651⟩,⟨Z639,Z1421,(R u34 (R u18 Z2551 18) 34),Z3905⟩,⟨Z792,(R (R Z1628 u31 31) u64 64),(R (R Z2880 u55 55) u64 64),Z3978⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4073 u115 115),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1048,(R (R Z1984 u47 47) u55 55),Z3452⟩,⟨⟨Z463,(R Z4153 u115 115),Z463,Z463⟩,Z1225,(R (R (R Z2325 u105 105) u111 111) u125 125),Z3759⟩,⟨Z664,(R (R Z1470 u31 31) u61 61),Z2652,Z3924⟩,⟨Z817,(R u34 (R u1 Z1668 1) 34),(R (R Z2962 u105 105) u123 123),Z4000⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4093,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u18 Z1083 18),Z2044,Z3505⟩,⟨(R u107 (R u75 Z554 75) 107),Z1280,Z2361,Z3817⟩,⟨Z718,Z1504,(R (R Z2726 u55 55) u61 61),Z3942⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1770 u43 43),Z3017,Z4020⟩⟩⟩,⟨⟨⟨⟨Z88,Z4043,Z88,Z88⟩,Z948,Z1887,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z342,Z4124,Z342,Z342⟩,(R u119 Z1162 119),(R u108 (R u98 Z2154 98) 108),Z3613⟩,⟨Z621,(R u75 Z1370 75),(R (R Z2457 u44 44) u47 47),Z3878⟩,⟨Z780,Z1540,Z2799,Z3965⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4060,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1007 82),(R u98 Z1937 98),Z3337⟩,⟨⟨Z405,Z4140,Z405,Z405⟩,Z1202,(R u108 Z2266 108),Z3680⟩,⟨Z648,Z1427,(R u98 (R u82 Z2577 82) 98),(R Z3912 u115 115)⟩,⟨Z796,Z1643,(R u119 Z2889 119),Z3983⟩⟩,⟨⟨⟨Z247,Z4077,Z247,Z247⟩,Z1058,Z2016,Z3463⟩,⟨⟨Z497,(R Z4157 u115 115),Z497,Z497⟩,Z1230,Z2329,Z3764⟩,⟨Z668,Z1479,Z2665,Z3928⟩,⟨Z821,(R u34 (R Z1729 u2 2) 34),Z2989,Z4008⟩⟩,⟨⟨⟨Z309,Z4097,Z309,Z309⟩,(R u82 Z1103 82),Z2052,Z3524⟩,⟨(R u107 (R u75 Z558 75) 107),(R u18 Z1290 18),Z2365,Z3828⟩,⟨Z723,Z1510,(R Z2751 u125 125),Z3946⟩,⟨(R u82 Z901 82),(R u108 (R u98 Z1836 98) 108),(R u63 (R u59 Z3029 59) 63),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4031,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z909 82),Z1852,(R u59 Z3073 59)⟩,⟨⟨Z318,Z4102,Z318,Z318⟩,(R u82 Z1115 82),Z2057,Z3543⟩,⟨(R (R Z588 u11 11) u44 44),(R u18 Z1305 18),Z2371,Z3849⟩,⟨(R (R Z748 u31 31) u47 47),Z1527,Z2762,Z3952⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4048,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z967 u115 115),Z1899,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z353,Z4129,Z353,Z353⟩,Z1185,(R u108 (R u107 Z2250 107) 108),Z3618⟩,⟨Z630,Z1401,(R u108 Z2479 108),Z3897⟩,⟨Z785,Z1547,(R u127 (R u119 Z2840 119) 127),Z3971⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4065,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1021,(R u98 Z1949 98),Z3392⟩,⟨⟨(R u1 Z426 1),Z4146,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1215,Z2285,Z3733⟩,⟨Z654,Z1438,(R u59 Z2602 59),Z3917⟩,⟨Z809,(R (R Z1654 u95 95) u128 128),Z2912,Z3988⟩⟩,⟨⟨⟨Z276,Z4084,Z276,Z276⟩,Z1071,Z2025,Z3489⟩,⟨⟨(R u75 Z543 75),Z4162,(R u75 Z543 75),(R u75 Z543 75)⟩,Z1260,Z2339,Z3801⟩,⟨Z695,(R (R Z1496 u95 95) u125 125),(R Z2696 u115 115),(R Z3934 u115 115)⟩,⟨Z829,(R u98 Z1736 98),Z2998,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4035,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 (R Z916 u66 66) 82),Z1867,(R u108 Z3111 108)⟩,⟨⟨Z330,Z4107,Z330,Z330⟩,Z1129,Z2062,Z3572⟩,⟨(R u75 Z599 75),(R u82 Z1325 82),Z2377,Z3861⟩,⟨Z752,Z1532,Z2779,Z3958⟩⟩,⟨⟨⟨Z146,Z4052,Z146,Z146⟩,(R u18 Z974 18),Z1904,Z3318⟩,⟨⟨Z389,Z4133,Z389,Z389⟩,Z1190,(R u108 (R u107 Z2255 107) 108),Z3635⟩,⟨Z634,Z1412,Z2512,Z3902⟩,⟨Z789,Z1606,(R u127 (R u119 Z2852 119) 127),(R Z3975 u115 115)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4070,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1038,(R (R Z1979 u47 47) u55 55),Z3439⟩,⟨⟨(R u65 Z449 65),Z4150,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1222,(R (R Z2302 u47 47) u61 61),Z3741⟩,⟨Z659,Z1447,(R u59 Z2614 59),Z3921⟩,⟨Z814,Z1659,(R (R (R Z2959 u105 105) u123 123) u125 125),Z3997⟩⟩,⟨⟨⟨Z283,Z4090,Z283,Z283⟩,Z1076,Z2039,Z3496⟩,⟨⟨(R u107 (R u75 Z548 75) 107),Z4166,(R u107 (R u75 Z548 75) 107),(R u107 (R u75 Z548 75) 107)⟩,Z1273,Z2345,Z3809⟩,⟨Z711,Z1501,(R (R Z2721 u55 55) u61 61),Z3938⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R Z1745 u66 66) 98),Z3013,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4040,(R u65 Z31 65),(R u65 Z31 65)⟩,Z936,Z1880,Z3177⟩,⟨⟨Z335,Z4111,Z335,Z335⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2125 34),Z3595⟩,⟨(R u108 Z607 108),(R u59 Z1345 59),Z2381,Z3874⟩,⟨Z777,Z1536,Z2793,Z3962⟩⟩,⟨⟨⟨Z184,Z4057,Z184,Z184⟩,(R u82 Z998 82),(R u34 Z1922 34),Z3328⟩,⟨⟨Z401,Z4137,Z401,Z401⟩,Z1198,(R u108 (R u107 Z2259 107) 108),Z3652⟩,⟨Z645,Z1424,(R u34 (R u18 Z2557 18) 34),Z3906⟩,⟨Z793,(R (R Z1629 u31 31) u64 64),(R (R Z2881 u55 55) u64 64),Z3979⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4074,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1051,(R (R Z2006 u99 99) u111 111),Z3458⟩,⟨⟨Z471,(R Z4154 u115 115),Z471,Z471⟩,Z1226,(R (R Z2326 u111 111) u125 125),Z3761⟩,⟨Z665,(R (R Z1471 u31 31) u61 61),Z2653,Z3925⟩,⟨Z818,(R u34 (R u1 Z1669 1) 34),(R (R (R Z2964 u105 105) u123 123) u125 125),Z4003⟩⟩,⟨⟨⟨Z300,Z4094,Z300,Z300⟩,(R u18 Z1087 18),Z2045,Z3506⟩,⟨(R u75 Z555 75),Z1282,Z2362,Z3823⟩,⟨Z719,Z1506,(R u119 Z2727 119),Z3943⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1802 34),(R u63 (R u59 Z3019 59) 63),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4044 u115 115),(R u1 Z89 1),(R u1 Z89 1)⟩,Z949,Z1888,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z347,Z4125,Z347,Z347⟩,(R u119 Z1168 119),(R u108 (R u98 Z2157 98) 108),Z3614⟩,⟨Z622,(R u75 Z1381 75),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3879⟩,⟨Z781,Z1541,Z2801,Z3966⟩⟩,⟨⟨⟨Z194,Z4061,Z194,Z194⟩,(R u82 Z1008 82),(R u98 Z1942 98),Z3339⟩,⟨⟨(R u1 Z411 1),(R Z4141 u115 115),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1210,(R u108 Z2267 108),Z3682⟩,⟨Z650,Z1429,(R u98 (R u82 Z2583 82) 98),Z3913⟩,⟨Z797,Z1644,(R u119 Z2891 119),Z3984⟩⟩,⟨⟨⟨Z249,Z4078,Z249,Z249⟩,Z1059,Z2017,Z3464⟩,⟨⟨Z498,Z4158,Z498,Z498⟩,Z1231,Z2330,Z3774⟩,⟨Z671,Z1481,Z2671,Z3930⟩,⟨Z822,(R u98 Z1730 98),Z2992,Z4009⟩⟩,⟨⟨⟨Z310,Z4098,Z310,Z310⟩,(R u82 Z1107 82),Z2053,Z3536⟩,⟨(R u75 Z559 75),(R u18 Z1293 18),Z2367,Z3829⟩,⟨Z724,Z1513,Z2753,Z3947⟩,⟨(R u82 Z902 82),(R u98 Z1837 98),(R u63 (R u59 Z3031 59) 63),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4032,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z910 82),Z1854,(R u59 Z3075 59)⟩,⟨⟨Z320,Z4104,Z320,Z320⟩,(R u82 Z1119 82),Z2058,Z3553⟩,⟨(R (R Z590 u11 11) u44 44),(R u82 Z1316 82),Z2374,Z3854⟩,⟨(R (R (R Z749 u11 11) u31 31) u47 47),Z1528,Z2768,Z3954⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4049,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z970,Z1900,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z377,Z4130,Z377,Z377⟩,Z1187,(R u108 (R u107 Z2252 107) 108),Z3619⟩,⟨Z631,Z1406,(R (R Z2485 u111 111) u128 128),Z3899⟩,⟨Z786,Z1548,(R u127 (R u119 Z2841 119) 127),Z3972⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4066,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1023,(R u98 Z1950 98),Z3395⟩,⟨⟨(R u65 Z437 65),Z4147,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1216,(R (R Z2297 u47 47) u61 61),Z3735⟩,⟨Z656,Z1439,(R u59 Z2603 59),Z3918⟩,⟨Z811,(R (R Z1655 u95 95) u128 128),Z2922,Z3991⟩⟩,⟨⟨⟨Z277,Z4085,Z277,Z277⟩,Z1072,Z2027,Z3491⟩,⟨⟨(R u75 Z544 75),Z4163,(R u75 Z544 75),(R u75 Z544 75)⟩,Z1262,Z2341,Z3803⟩,⟨Z700,(R (R Z1497 u95 95) u125 125),(R Z2697 u115 115),Z3935⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1739 98),Z3003,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4036,(R u65 Z28 65),(R u65 Z28 65)⟩,Z917,Z1874,Z3112⟩,⟨⟨Z331,(R Z4108 u115 115),Z331,Z331⟩,Z1132,Z2071,Z3582⟩,⟨(R u108 (R u75 Z600 75) 108),(R u82 Z1329 82),Z2378,Z3866⟩,⟨(R u75 Z755 75),Z1533,Z2781,Z3959⟩⟩,⟨⟨⟨Z159,Z4053,Z159,Z159⟩,(R u18 Z981 18),Z1905,Z3321⟩,⟨⟨Z395,Z4134,Z395,Z395⟩,Z1191,(R u108 (R u107 Z2256 107) 108),Z3639⟩,⟨Z637,Z1413,(R Z2537 u115 115),Z3903⟩,⟨Z790,Z1617,(R u119 (R Z2855 u115 115) 119),Z3976⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4071,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1044,(R (R Z1982 u47 47) u55 55),Z3445⟩,⟨⟨Z459,Z4151,Z459,Z459⟩,Z1223,Z2311,Z3756⟩,⟨Z660,Z1455,(R Z2617 u55 55),Z3922⟩,⟨Z815,(R u34 (R u1 Z1663 1) 34),(R (R Z2960 u123 123) u125 125),Z3998⟩⟩,⟨⟨⟨Z287,(R Z4091 u115 115),Z287,Z287⟩,(R u18 Z1077 18),Z2041,Z3498⟩,⟨⟨(R u75 Z550 75),Z4167,(R u75 Z550 75),(R u75 Z550 75)⟩,Z1274,Z2357,Z3810⟩,⟨Z713,Z1502,(R (R Z2722 u55 55) u61 61),Z3939⟩,⟨(R u82 (R u65 Z859 65) 82),Z1752,Z3015,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4041,(R u65 Z32 65),(R u65 Z32 65)⟩,Z938,Z1882,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z340,Z4112,Z340,Z340⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2126 34),Z3596⟩,⟨Z618,(R u59 Z1350 59),Z2435,Z3875⟩,⟨Z778,Z1538,Z2794,Z3963⟩⟩,⟨⟨⟨Z185,Z4058,Z185,Z185⟩,(R u82 Z999 82),(R u98 Z1932 98),Z3331⟩,⟨⟨Z402,Z4138,Z402,Z402⟩,Z1200,(R u108 Z2261 108),Z3661⟩,⟨Z646,Z1425,(R u34 (R u18 Z2560 18) 34),Z3908⟩,⟨Z794,(R (R Z1630 u31 31) u64 64),(R (R Z2883 u55 55) u64 64),Z3980⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4075,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1052,Z2011,Z3460⟩,⟨⟨Z472,(R Z4155 u115 115),Z472,Z472⟩,Z1227,(R (R Z2327 u105 105) u125 125),Z3762⟩,⟨Z666,(R (R Z1473 u31 31) u61 61),Z2654,Z3926⟩,⟨Z819,(R u98 (R u65 Z1692 65) 98),Z2965,(R Z4005 u115 115)⟩⟩,⟨⟨⟨Z307,Z4095,Z307,Z307⟩,(R u18 Z1089 18),Z2046,Z3517⟩,⟨(R u107 (R u75 Z556 75) 107),Z1285,Z2363,Z3826⟩,⟨Z721,Z1507,(R u119 Z2738 119),Z3944⟩,⟨(R u18 Z891 18),(R u34 Z1811 34),(R u63 (R u59 Z3023 59) 63),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4045,(R u1 Z100 1),(R u1 Z100 1)⟩,Z951,Z1892,Z3221⟩,⟨⟨Z348,Z4126,Z348,Z348⟩,(R Z1176 u95 95),(R u108 (R u98 Z2158 98) 108),Z3615⟩,⟨Z624,(R (R Z1389 u95 95) u123 123),(R (R Z2459 u47 47) u64 64),Z3881⟩,⟨Z782,Z1542,Z2802,Z3967⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4062,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1009 82),(R u98 Z1943 98),Z3341⟩,⟨⟨(R u1 Z414 1),(R Z4142 u115 115),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1211,(R u108 Z2268 108),Z3684⟩,⟨Z651,Z1432,(R u98 (R u82 Z2586 82) 98),Z3914⟩,⟨Z805,Z1646,(R u119 Z2892 119),Z3985⟩⟩,⟨⟨⟨Z261,Z4079,Z261,Z261⟩,Z1063,Z2019,Z3465⟩,⟨⟨(R Z509 u66 66),Z4159,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1235,Z2331,Z3784⟩,⟨Z688,Z1490,Z2690,Z3931⟩,⟨Z823,(R u98 Z1731 98),Z2994,Z4010⟩⟩,⟨⟨⟨Z314,Z4099,Z314,Z314⟩,(R u82 Z1109 82),Z2054,Z3538⟩,⟨Z565,(R u18 Z1297 18),Z2368,Z3830⟩,⟨(R (R Z745 u11 11) u31 31),Z1515,Z2755,Z3948⟩,⟨(R u82 Z903 82),(R u108 (R u98 Z1839 98) 108),(R u63 (R u59 Z3036 59) 63),(R Z4028 u115 115)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
