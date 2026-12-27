import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2568015 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 96768768655502) (lf 4501428942933745877018) (lf 136349643374616)) (node (lf 114910844559501) (lf 828762948696850582) (lf 9150666052579048063144) (lf 12214550582)) (node (lf 50031738740763) (lf 4228309023) (lf 139104933028083) (lf 136355683172466)) (node (lf 100617059377319) (lf 13960265870) (lf 576527829895462974) (lf 100617059377319))) (node (node (lf 13356032135) (lf 132503030833297) (lf 6376087583) (lf 10940039198)) (node (lf 7748434236364146507923) (lf 1116994424628740248) (lf 68727060930667) (lf 133053390143546)) (node (lf 121506572230805) (lf 1876173) (lf 1892535) (lf 121506572230805)) (node (lf 15637749927) (lf 14027399313) (lf 3326245) (lf 15637749927))) (node (node (lf 13624369291) (lf 102816619585683) (lf 827491) (lf 12482723875)) (node (lf 47832447049751) (lf 103366643826842) (lf 7584211051) (lf 133055269191766)) (node (lf 18144022470681) (lf 13490512009) (lf 8389615723) (lf 18144022470681)) (node (lf 129204361715851) (lf 16443482325) (lf 3187075) (lf 129204361715851))) (node (node (lf 87420906365063) (lf 16443187381) (lf 15638257831) (lf 16912769148)) (node (lf 7896026205551422750854) (lf 103916399599773) (lf 132506990739632) (lf 16108003440)) (node (lf 1859747) (lf 14832738507) (lf 139104127525053) (lf 1859747)) (node (lf 1433647) (lf 119311441764505) (lf 136349106503696) (lf 1433647)))) (node (node (node (lf 1204363) (lf 3288719401) (lf 68725718605909) (lf 95667980976156)) (node (lf 936845489248239752) (lf 3825655833) (lf 1925227) (lf 131953610063926)) (node (lf 102814874558611) (lf 576494841190875168) (lf 139104933028021) (lf 102814874558611)) (node (lf 100617059360903) (lf 16174948557) (lf 8658034801) (lf 100617059360903))) (node (node (lf 110511187435657) (lf 1080961229026328720) (lf 1802456) (lf 10603749406)) (node (lf 99516339658901) (lf 1531963) (lf 139104396091627) (lf 737347)) (node (lf 990895282651873420) (lf 14430052551) (lf 576527280542384216) (lf 990895282651873420)) (node (lf 12416524425) (lf 63228026216531) (lf 3350935) (lf 12416524425))) (node (node (lf 112710479093899) (lf 8929061901273753084066) (lf 1908965) (lf 14362632278)) (node (lf 87421443301511) (lf 4094124085) (lf 7449960495) (lf 1876058)) (node (lf 2214846489) (lf 15638143177) (lf 8255332443) (lf 2214846489)) (node (lf 8633913990596238000266) (lf 1761367) (lf 10939924496) (lf 8633913990596238000266))) (node (node (lf 10671497359) (lf 9002857885867424759956) (lf 15503777959) (lf 117659421818926)) (node (lf 972861642219094152) (lf 139100905906333) (lf 1990771) (lf 128658296356966)) (node (lf 1482915) (lf 15906513101) (lf 139104060407996) (lf 1482915)) (node (lf 2287612463763440320526) (lf 119311441666201) (lf 10939990040) (lf 2287612463763440320526)))) (node (node (node (lf 9597689991) (lf 7583703085) (lf 14832803997) (lf 10469720092)) (node (lf 10134659219) (lf 8120639541) (lf 130307900137643) (lf 12482797626)) (node (lf 711654513434574986) (lf 614467) (lf 2040051) (lf 711654513434574986)) (node (lf 8486322024707362447522) (lf 14027399313) (lf 3187075) (lf 8486322024707362447522))) (node (node (lf 1138699) (lf 63225610018867) (lf 1859683) (lf 126454441230366)) (node (lf 954862087519248530) (lf 4501284810151336230938) (lf 139104127639725) (lf 16643981379)) (node (lf 3468267126628559306766) (lf 15503909063) (lf 16712114409) (lf 3468267126628559306766)) (node (lf 1400875) (lf 117661972979858) (lf 3162451) (lf 1400875))) (node (node (lf 1171471) (lf 4094074931) (lf 495453140528414790) (lf 15435874339)) (node (lf 118207768879239) (lf 68723570860061) (lf 4722875450107926216752) (lf 16241279066)) (node (lf 2214830097) (lf 1663051) (lf 8255135803) (lf 2214830097)) (node (lf 11879686315) (lf 423386749323493398) (lf 9664225296) (lf 11879686315))) (node (node (lf 11745222795) (lf 279253966913847318) (lf 66528037642313) (lf 128654538260526)) (node (lf 972878684850651272) (lf 516155) (lf 549502933931933746) (lf 138553901154406)) (node (lf 1482925) (lf 8707854109071898132620) (lf 1056863) (lf 1482925)) (node (lf 4058562945234340462606) (lf 136903762026649) (lf 10201096216) (lf 4058562945234340462606)))) (node (node (node (lf 11208351879) (lf 132503030849709) (lf 139103053717661) (lf 131951865233436)) (node (lf 12013723795) (lf 101717107875993) (lf 1062978719843958954) (lf 15369453626)) (node (lf 837756402512576650) (lf 1679561) (lf 1990887) (lf 837756402512576650)) (node (lf 1384489) (lf 16174948557) (lf 3178789) (lf 1384489))) (node (node (lf 10403045515) (lf 92487031319405306755432466) (lf 133606435250403) (lf 136350046027806)) (node (lf 47830836387863) (lf 103916399583387) (lf 9298240007368016167084) (lf 15369683030)) (node (lf 10671571094) (lf 1646665) (lf 136905641238745) (lf 10671571094)) (node (lf 129204361732267) (lf 14832804051) (lf 3342691) (lf 129204361732267))) (node (node (lf 25840603750407) (lf 12148170901) (lf 15638257891) (lf 16107044899)) (node (lf 118208171532423) (lf 8389107757) (lf 132507057856689) (lf 15436914790)) (node (lf 811043) (lf 15772246155) (lf 4722929499901061201980) (lf 811043)) (node (lf 11879686285) (lf 972895731106496662) (lf 126453501706256) (lf 11879686285))) (node (node (lf 11745353871) (lf 100617327796375) (lf 132506789404841) (lf 138550143057966)) (node (lf 50029859676187) (lf 4228341815) (lf 16309313715) (lf 138554169589866)) (node (lf 1368103) (lf 13624729743) (lf 1007679) (lf 1368103)) (node (lf 96218744414351) (lf 136903761928345) (lf 126454038577176) (lf 96218744414351))))) (node (node (node (node (lf 1138823) (lf 96218677297294) (lf 4501428942933745811482) (lf 138548666662936)) (node (lf 936828446616682632) (lf 1515577) (lf 8855486620552901755048) (lf 15369420854)) (node (lf 87421711769747) (lf 4228243487) (lf 139104664576213) (lf 138554706460786)) (node (lf 96218610196615) (lf 13557612686) (lf 8658067577) (lf 96218610196615))) (node (node (lf 84122371432583) (lf 132503030800529) (lf 6376054815) (lf 95668115193886)) (node (lf 1220629) (lf 9150418326558640242840) (lf 68727060930637) (lf 136351925076026)) (node (lf 121506572230797) (lf 1876181) (lf 1761463) (lf 121506572230797)) (node (lf 12416589993) (lf 132505178546321) (lf 3326251) (lf 12416589993))) (node (node (lf 13624500363) (lf 133603213631667) (lf 893029) (lf 12483584058)) (node (lf 87421443301523) (lf 103366643761306) (lf 7584211047) (lf 136353804124246)) (node (lf 18144022470673) (lf 14564335817) (lf 8389615707) (lf 18144022470673)) (node (lf 129205167022219) (lf 14832803989) (lf 83572547584016) (lf 129205167022219))) (node (node (lf 96216999387271) (lf 12685058197) (lf 128108608413863) (lf 100067235512366)) (node (lf 1253401) (lf 139100906021037) (lf 132506990543024) (lf 16242221170)) (node (lf 10773348927599370633250) (lf 15906480331) (lf 139104597410012) (lf 10773348927599370633250)) (node (lf 61026184060967) (lf 14564384969) (lf 138548129792016) (lf 61026184060967)))) (node (node (node (lf 1335435) (lf 3288719377) (lf 68725718605901) (lf 100066027552796)) (node (lf 1204243) (lf 8120639543) (lf 4501501009324950700074) (lf 133053121708086)) (node (lf 102814874558603) (lf 576494841190809632) (lf 139104664330421) (lf 102814874558603)) (node (lf 127005875364007) (lf 14027432081) (lf 1056889) (lf 127005875364007))) (node (node (lf 110512261243017) (lf 1080961229026295952) (lf 1802448) (lf 117658348077086)) (node (lf 117108525703317) (lf 33539064487979) (lf 132507057873101) (lf 15435874371)) (node (lf 990895282651824268) (lf 15503794375) (lf 576527280542384184) (lf 990895282651824268)) (node (lf 15637881001) (lf 102158438002440724053245970) (lf 3178821) (lf 15637881001))) (node (node (lf 112710479126669) (lf 8929043885775664726162) (lf 1941733) (lf 737315)) (node (lf 100615985504407) (lf 4094124077) (lf 7449927727) (lf 15435874394)) (node (lf 2214846481) (lf 14564270217) (lf 8255332411) (lf 2214846481)) (node (lf 1417261) (lf 52232641470487) (lf 95667175669776) (lf 1417261))) (node (node (lf 11745239183) (lf 1499191) (lf 1044962122311188646) (lf 11677679662)) (node (lf 972878684850667668) (lf 851282596235411612) (lf 67627817787443) (lf 131956831289446)) (node (lf 1417385) (lf 14027432077) (lf 1139544861982818492) (lf 1417385)) (node (lf 4058562945784431853606) (lf 136903762043033) (lf 95667712540696) (lf 4058562945784431853606)))) (node (node (node (lf 11208302727) (lf 7583703081) (lf 16980353229) (lf 15369207836)) (node (lf 10403094675) (lf 8120639529) (lf 129207851638955) (lf 117660227125306)) (node (lf 837756402579759250) (lf 680003) (lf 2040039) (lf 837756402579759250)) (node (lf 8486285992611741450374) (lf 1974481) (lf 3285391) (lf 8486285992611741450374))) (node (node (lf 2885787659) (lf 32439284424723) (lf 63229100089443) (lf 128653464518686)) (node (lf 954862087519273109) (lf 4501284810151336165402) (lf 139104396091597) (lf 16912449603)) (node (lf 3468267126628559273998) (lf 14430036103) (lf 16712114393) (lf 3468267126628559273998)) (node (lf 58827831894059) (lf 133055135768722) (lf 3318163) (lf 58827831894059))) (node (node (lf 17043571204107) (lf 7852171315) (lf 495453140528414758) (lf 15436374118)) (node (lf 100615985488019) (lf 4094074909) (lf 4722875450107926020144) (lf 16643981402)) (node (lf 2214797329) (lf 12175328511995280900106) (lf 2072701) (lf 2214797329)) (node (lf 12684992683) (lf 423386199232135190) (lf 117657408552976) (lf 12684992683))) (node (node (lf 96217938911367) (lf 279253416822489110) (lf 66528037642281) (lf 131953073193006)) (node (lf 1269787) (lf 516151) (lf 549502933931802674) (lf 131957099724906)) (node (lf 1876141) (lf 14027415751) (lf 1056831) (lf 1876141)) (node (lf 97318524510375) (lf 16711885001) (lf 117657945423896) (lf 97318524510375)))) (node (node (node (lf 13355835527) (lf 97318524493969) (lf 139103053652125) (lf 133051376877596)) (node (lf 14161207443) (lf 136901614280857) (lf 129758144315562) (lf 126456320278586)) (node (lf 1286173) (lf 1745097) (lf 1990871) (lf 1286173)) (node (lf 11879653543) (lf 14027432081) (lf 3227941) (lf 11879653543))) (node (node (lf 11476787339) (lf 102816619602099) (lf 1053968771944571042) (lf 138549069316126)) (node (lf 47832447000599) (lf 102816351084699) (lf 8855504637150434525356) (lf 126458199326806)) (node (lf 10671571086) (lf 14027399367) (lf 136905641107641) (lf 10671571086)) (node (lf 129205167038635) (lf 14832836821) (lf 3244397) (lf 129205167038635))) (node (node (lf 87420906365067) (lf 16443154611) (lf 128108608643271) (lf 16107462768)) (node (lf 118209782210711) (lf 8389107741) (lf 132507057660081) (lf 15704342629)) (node (lf 1368227) (lf 128656552321162) (lf 4722929499900524331068) (lf 1368227)) (node (lf 15906250925) (lf 1777753) (lf 128652524994576) (lf 15906250925))) (node (node (lf 6420178585566483398790) (lf 12282388647) (lf 136905372803273) (lf 102266795671606)) (node (lf 50031738724379) (lf 4228341807) (lf 1099011914909499570) (lf 133057014022256)) (node (lf 30239724216359) (lf 13960298694) (lf 909407) (lf 30239724216359)) (node (lf 96768768688294) (lf 9150562459341049888920) (lf 128653061865496) (lf 96768768688294))))) (node (node (node (node (lf 1204359) (lf 1450033) (lf 4501428942383386017818) (lf 86871887822876)) (node (lf 936845489248256140) (lf 3825655861) (lf 9150634525732254580904) (lf 126456051843126)) (node (lf 87421711769739) (lf 279256166004293664) (lf 139104664576181) (lf 138555109113976)) (node (lf 127005338443943) (lf 1712209) (lf 8658067569) (lf 127005338443943))) (node (node (lf 92919001325703) (lf 797232803100295312) (lf 14832836817) (lf 100066161770526)) (node (lf 86321931657363) (lf 1116994424628641944) (lf 68727060930605) (lf 138550948364346)) (node (lf 990878240020267148) (lf 125358554317000) (lf 1117025763931635894) (lf 990878240020267148)) (node (lf 11879653513) (lf 16174948497) (lf 3277107) (lf 11879653513))) (node (node (lf 42333143965709) (lf 133603213598867) (lf 958565) (lf 1335363)) (node (lf 100615582834835) (lf 102816283967642) (lf 7584210991) (lf 138552827412566)) (node (lf 2214846493) (lf 15638077641) (lf 8389615675) (lf 2214846493)) (node (lf 6862972516324592599178) (lf 16443416725) (lf 85771570872336) (lf 6862972516324592599178))) (node (node (lf 9731956871) (lf 16443220149) (lf 15504007335) (lf 102266258800686)) (node (lf 119307280507017) (lf 139100906021021) (lf 132506722107568) (lf 16644874360)) (node (lf 1384611) (lf 13758980237) (lf 139104597409980) (lf 1384611)) (node (lf 61026184060943) (lf 16711885015) (lf 85772107743256) (lf 61026184060943)))) (node (node (node (lf 1335443) (lf 7583703087) (lf 68725718605853) (lf 102265050841116)) (node (lf 3422740499) (lf 66524279136297) (lf 4501501008774590709802) (lf 136351656640566)) (node (lf 102815008776339) (lf 576494840922374176) (lf 9298276040563618513076) (lf 102815008776339)) (node (lf 127005338427527) (lf 1712329) (lf 1056881) (lf 127005338427527))) (node (node (lf 900812294115631238) (lf 1080961228892078224) (lf 1769680) (lf 10603937822)) (node (lf 117110136316053) (lf 67624059232283) (lf 132507057873069) (lf 15704342595)) (node (lf 1302559) (lf 13490512007) (lf 576527280542253112) (lf 1302559)) (node (lf 15637749897) (lf 118211795902611) (lf 3342661) (lf 15637749897))) (node (node (lf 918828891648401546) (lf 8929061900174174208146) (lf 2007269) (lf 1335386)) (node (lf 118208171548823) (lf 4094124061) (lf 1974385) (lf 15704342618)) (node (lf 18143888220177) (lf 15638012041) (lf 8255266907) (lf 18143888220177)) (node (lf 3020251149) (lf 423386749323591750) (lf 100065222246416) (lf 3020251149))) (node (node (lf 96217938911371) (lf 279253966913945638) (lf 1908841) (lf 15369355310)) (node (lf 7969822186296669536392) (lf 1135011022429913260) (lf 67627683438643) (lf 133056342933606)) (node (lf 1482921) (lf 15906611405) (lf 1056891) (lf 1482921)) (node (lf 4058562945784431853582) (lf 16711885013) (lf 100065759117336) (lf 4058562945784431853582)))) (node (node (node (lf 13355786375) (lf 7583703057) (lf 14832738461) (lf 126454307012636)) (node (lf 12013707411) (lf 8120639513) (lf 129758144512202) (lf 12482986042)) (node (lf 837756402579759242) (lf 811075) (lf 2040023) (lf 837756402579759242)) (node (lf 8486322021408760414342) (lf 1712273) (lf 3293443) (lf 8486322021408760414342))) (node (node (lf 10403029131) (lf 63225878470707) (lf 106993846205060452603936802) (lf 131951999451166)) (node (lf 1237015) (lf 103916399648939) (lf 139104396091565) (lf 14362034262)) (node (lf 87421577519247) (lf 15503777927) (lf 16712016089) (lf 87421577519247)) (node (lf 90068884478223274941366282) (lf 1744981) (lf 3162467) (lf 90068884478223274941366282))) (node (node (lf 25840603766799) (lf 12416622771) (lf 495453140528185382) (lf 15704342563)) (node (lf 118208171532435) (lf 8389107765) (lf 4722875450107657584688) (lf 16912449626)) (node (lf 352291) (lf 15772262603) (lf 4722929499901061333084) (lf 352291)) (node (lf 15906218155) (lf 119311441748119) (lf 9664413712) (lf 15906218155))) (node (node (lf 10671480967) (lf 12416639155) (lf 136905372803303) (lf 133052584837166)) (node (lf 17044376608787) (lf 516143) (lf 549502383035138098) (lf 133056611369066)) (node (lf 1876149) (lf 14027415695) (lf 1007727) (lf 1876149)) (node (lf 97318524510351) (lf 14564270233) (lf 10201284632) (lf 97318524510351)))) (node (node (node (lf 11208417415) (lf 132503030849705) (lf 1135028616360984732) (lf 136349911810076)) (node (lf 12013756563) (lf 136901614182553) (lf 129207784521898) (lf 128655343566906)) (node (lf 3394471143134332141588) (lf 1876169) (lf 1990839) (lf 3394471143134332141588)) (node (lf 12416524455) (lf 132505178579089) (lf 3260709) (lf 12416524455))) (node (node (lf 13624270987) (lf 102816485367955) (lf 1089997568963535010) (lf 11678277678)) (node (lf 30238650327059) (lf 846779546229620890) (lf 9298226494919463764140) (lf 128657222615126)) (node (lf 10671538318) (lf 14564270279) (lf 1121530463204868280) (lf 10671538318)) (node (lf 102816082649227) (lf 16443449557) (lf 3285391) (lf 102816082649227))) (node (node (lf 96216999387275) (lf 12685090997) (lf 128108608643239) (lf 16241680498)) (node (lf 118209782145159) (lf 103916399665309) (lf 132506789224625) (lf 15705350250)) (node (lf 1400995) (lf 7315628109) (lf 139104664527069) (lf 1400995)) (node (lf 15906349229) (lf 66526426882073) (lf 131951059927056) (lf 15906349229))) (node (node (lf 1187857) (lf 12282388631) (lf 136905372803241) (lf 12214362166)) (node (lf 50029859659795) (lf 4228341791) (lf 2007157) (lf 136355548954736)) (node (lf 56628540153895) (lf 114362766901390) (lf 909375) (lf 56628540153895)) (node (lf 792729753094504590) (lf 67626072694811) (lf 131951596797976) (lf 792729753094504590))))) (node (node (node (node (lf 1335431) (lf 3288719405) (lf 1810525) (lf 10940022812)) (node (lf 936845489248256136) (lf 3825655849) (lf 9150666052578913616040) (lf 128655075131446)) (node (lf 102815008792731) (lf 576494841190875184) (lf 139104933028053) (lf 102815008792731)) (node (lf 100616656707719) (lf 1712333) (lf 1056893) (lf 100616656707719))) (node (node (lf 92919001391241) (lf 1080961229026328744) (lf 14765719760) (lf 102265185058846)) (node (lf 117108257235091) (lf 1116994424494424216) (lf 110016382146554406048989228) (lf 14362001475)) (node (lf 990895282651873428) (lf 1630279) (lf 2039929) (lf 990895282651873428)) (node (lf 15637815465) (lf 1728595) (lf 3309875) (lf 15637815465))) (node (node (lf 86321394720907) (lf 6863008549520194945170) (lf 1876195) (lf 14362001443)) (node (lf 118207768879251) (lf 1548349) (lf 7449960551) (lf 827482)) (node (lf 18144022437905) (lf 14027399305) (lf 8255332459) (lf 18144022437905)) (node (lf 8633859947400709554314) (lf 9003002018649834406036) (lf 86871082516496) (lf 8633859947400709554314))) (node (node (lf 96217938927759) (lf 16443154581) (lf 127008828350631) (lf 11677491246)) (node (lf 828746454143238280) (lf 139100905971869) (lf 1085497268139327664) (lf 16913309820)) (node (lf 1417379) (lf 14832771277) (lf 139104597278908) (lf 1417379)) (node (lf 61026049777679) (lf 14564384921) (lf 86871619387416) (lf 61026049777679)))) (node (node (node (lf 89070240874630) (lf 62125695688721) (lf 16980353237) (lf 117658213859356)) (node (lf 3422773267) (lf 66524279136281) (lf 130307900334283) (lf 138550679928886)) (node (lf 102815008776331) (lf 581699) (lf 9150688575524852891828) (lf 102815008776331)) (node (lf 6715398561535624495238) (lf 16174948553) (lf 3162371) (lf 6715398561535624495238))) (node (node (lf 900812294652502150) (lf 1466419) (lf 14765719760) (lf 15369224222)) (node (lf 954862087250813074) (lf 4501284810151336230954) (lf 139104127639757) (lf 16107044931)) (node (lf 3468267126628559306774) (lf 118210990497927) (lf 576527279736946744) (lf 3468267126628559306774)) (node (lf 8560118009301034123400) (lf 133055269994707) (lf 3342667) (lf 8560118009301034123400))) (node (node (lf 918828892453707914) (lf 1482805) (lf 1892455) (lf 1876131)) (node (lf 100615582834823) (lf 8389107771) (lf 4722875450107926216784) (lf 16107044954)) (node (lf 2214830105) (lf 8560262142083443769480) (lf 8255266875) (lf 2214830105)) (node (lf 7315267629) (lf 423386749323591702) (lf 102264245534736) (lf 7315267629))) (node (node (lf 10671480971) (lf 279253966913945622) (lf 66528037642343) (lf 126455514972206)) (node (lf 972878684850667656) (lf 1135011022027194524) (lf 549502933931933778) (lf 136354877866086)) (node (lf 1876137) (lf 14832738445) (lf 1056879) (lf 1876137)) (node (lf 4058562945784431820814) (lf 14564368537) (lf 102264782405656) (lf 4058562945784431820814)))) (node (node (node (lf 10134610055) (lf 97318524526737) (lf 16980353181) (lf 128653330300956)) (node (lf 10403111059) (lf 101717107974297) (lf 129758144512170) (lf 12483076154)) (node (lf 837755303000948874) (lf 11953940565911115726914) (lf 2039991) (lf 837755303000948874)) (node (lf 8486322024707295297670) (lf 16174948497) (lf 3350935) (lf 8486322024707295297670))) (node (node (lf 13624254603) (lf 63225610002451) (lf 106994141370980030466244642) (lf 133051511095326)) (node (lf 30238650343447) (lf 103916399648923) (lf 139104127393965) (lf 14362124374)) (node (lf 87421510402190) (lf 1035945575462789254) (lf 16711884985) (lf 87421510402190)) (node (lf 102816082665643) (lf 14564368595) (lf 3260771) (lf 102816082665643))) (node (node (lf 25840603750411) (lf 12685058227) (lf 495452590436827174) (lf 15704809578)) (node (lf 100615985488007) (lf 4094009373) (lf 132507057856721) (lf 15435874405)) (node (lf 417827) (lf 13758980235) (lf 4722929499901061333052) (lf 417827)) (node (lf 12685025453) (lf 14564384967) (lf 15369109520) (lf 12685025453))) (node (node (lf 11745222791) (lf 12416639143) (lf 132506789404873) (lf 136351119769646)) (node (lf 32437673631771) (lf 516127) (lf 16443662515) (lf 136355146301546)) (node (lf 1026919682631073954) (lf 14027382927) (lf 1007711) (lf 1026919682631073954)) (node (lf 97318524477583) (lf 16711884953) (lf 15369175064) (lf 97318524477583)))) (node (node (node (lf 13355901063) (lf 132503030849681) (lf 6376087639) (lf 138548935098396)) (node (lf 14161240211) (lf 1116994424628740264) (lf 1941613) (lf 131953878499386)) (node (lf 3394471143134332141580) (lf 1745101) (lf 1892567) (lf 3394471143134332141580)) (node (lf 11342766217) (lf 16174948553) (lf 3309861) (lf 11342766217))) (node (node (lf 11476885643) (lf 133603213615283) (lf 1089999767986790562) (lf 12215148598)) (node (lf 30238650327047) (lf 103366643826858) (lf 9298240007367613317292) (lf 131955757547606)) (node (lf 87421510402190) (lf 15638012103) (lf 8389615731) (lf 87421510402190)) (node (lf 129205167055019) (lf 14564368533) (lf 3252619) (lf 129205167055019))) (node (node (lf 9731956875) (lf 12416622741) (lf 15638257863) (lf 16644333688)) (node (lf 7896026202252887867526) (lf 139100906021045) (lf 132506990739664) (lf 16107044965)) (node (lf 1466531) (lf 14027432139) (lf 139104664527037) (lf 1466531)) (node (lf 15906218125) (lf 14564384981) (lf 133050571571216) (lf 15906218125))) (node (node (lf 114908697059465) (lf 12282290327) (lf 132506789159081) (lf 117659958689846)) (node (lf 50029859659787) (lf 4228309039) (lf 68727597867123) (lf 138554572243056)) (node (lf 56628540203047) (lf 13960298638) (lf 778303) (lf 56628540203047)) (node (lf 96768768688270) (lf 4501428942933745877066) (lf 133051108442136) (lf 96768768688270))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c1e10a820d0b95 0xdfa384c3430649 0x19ba385c3830676 0x19ca386c6eb098a) (w 0x1c3638684c30996 0x4ba387c20b0619 0x1ea388c2f70202 0xe2c1bf47138076)) (q (w 0x1c5e10a830c8e2b 0x14a21f4c3e90649 0xbcc331471988de 0x15442c0471b85ea) (w 0x1c7e17b81328e3b 0x9b2390c4c30b01 0x114a391c2f30516 0xd7c384472582f2))) (q (q (w 0xe4419247278702 0xd5c192438b8716 0xe460df820286af 0xc32394c38509a9) (w 0xb3430c472b841a 0x4f404b813a8e5b 0x188c0df86268e5f 0x1cce064813c8e63)) (q (w 0x1cd62a6854f0d29 0x1cde17882f30cf5 0x1ce626084c70dd5 0xe0a39dc1010261) (w 0x6cc0f647278e4e 0xbd417886648e7b 0x57c122800e8e7f 0x1d0e1ca83808e83)))) (q (q (q (w 0x12123a2c0db027d 0xc1a3a3c33f08c6 0x8340f54749859e 0x11bc22a474b85f6) (w 0x1d36237852e88ab 0x1d3e19d83890649 0x137a3a8c4a909bd 0x12a424a47538726)) (q (w 0x1d5e17b830a8eab 0x10b23acc3f50859 0xb94160475b8726 0x1d7e066813c8ebb) (w 0x4ea3b0c0cd0271 0x1924007476380f2 0x3a23b3c06d0ecb 0x198a3b4c3e7019a))) (q (q (w 0x1b4007476b80f2 0xc2a3b6c6630c7e 0xe7c216476f85e2 0x1dce20f862c8ee3) (w 0x1a923bac2f90c4d 0x3a3bbc6950a86 0x424085864d8c9a 0x107c36247798d2a)) (q (w 0x1984007477b8daa 0x190e321800e8efb 0x168418b85970b59 0x103c1c683248b5b) (w 0x1dfe214842d0826 0x10aa3c0c33106f5 0xc942098783870e 0x1e163bf83f507de))))) (q (q (q (q (w 0x1e1e209840f0649 0x1e121f0c3e107d1 0x1e433543e98d92 0x1e2e35c87848f13) (w 0x1bc326478d883e 0x1e46037800e8f1f 0x2408947938c92 0xe1c1924113822a)) (q (w 0x19fc20f8680822b 0x1ae420f86c88f2b 0xc94327800e8f2f 0x112c22685628c9f) (w 0x18fe31f800e8f33 0x1e6e33f828b0d85 0x43c3cec06f0275 0x1e8603c81fe8f3f))) (q (q (w 0x16923d1c53f0ab1 0x164e2ce82390b26 0x167635c864902ed 0x1926225844d0ac9) (w 0x1986373866102ed 0xc043a0810f0c45 0x43c3a047a58cc6 0x1e9418182ff0c4a)) (q (w 0x1e9e13f82028f4b 0x165e0b185970b41 0x4ea2d0c2f30c49 0x30c09c47a980da) (w 0x19323d6c10d0f57 0x7ea3d7c10f021a 0x1b409f47b1837e 0x1daa3dac10f0f67)))) (q (q (q (w 0x3a3dbc2f505e6 0x126a3dcc10f021a 0x1e409f47bb837e 0x1efe21c84968f7b) (w 0x18ea3e0c39f0f0d 0x1f0431a47c38b06 0x18e23e0c62f0c76 0xca41c047c58b16)) (q (w 0x1f261c986fe8f8f 0xe1c1bf83610855 0xd8419247cb80f2 0x1b323e6c42b06f6) (w 0x1cd639a869d0aa2 0x19923e7c3870f99 0x189a3e8c62305fa 0x1f463e8830305f6))) (q (q (w 0x1ad23b9c7730c55 0x1dce3b984230842 0x1f4e31a84c10c65 0x1b2a3eac18b0405) (w 0x1f6637687d78752 0x1f6e16782cd0c3d 0x18523eec53f0b01 0x1a823efc69b059a)) (q (w 0x19e23f0c61b059a 0x188a3f1c60905b6 0x1b4a3f2c2f705ea 0x3a3f3c6390842) (w 0x48405847e98c7a 0x18ca090c0930786 0x2c23f5c6370866 0x6f40ff47ed84b2)))))) (q (q (q (q (q (w 0xc0e18181ee8fdf 0x64a3a7c74f09c9 0xd14242419382b6 0x1bca3f8c4e309c2) (w 0xafa3f9c4c70986 0xd2427247f58476 0x132433947f78686 0x130433847f98de6)) (q (w 0xd3a3fcc7f9098a 0x12fa1a7c38f08ee 0x14b23fdc44b06d2 0xcd41c047fd89fe) (w 0x200616d83088fff 0x200e16881b30565 0xa86152816d0541 0xa8e0b581710545))) (q (q (w 0xac2152c3dd0a59 0xd7c1ad4805846a 0x20261c088078706 0xa7a405c46f099d) (w 0x45a406c16b02e2 0x68c112480f800a 0x6460ce81909023 0x204e340817f0d95)) (q (w 0x1bea2aac4a10aa9 0x12f240ac6bf0a36 0x146c37648178896 0x146436048198a3e) (w 0xb0240cc8190d76 0x71a40dc25504ba 0x1ee416082c503a6 0x14aa40ec06f00ea)))) (q (q (q (w 0x1842ea481f88da 0xdd427248218f5e 0x209627f86389047 0x15dc27983cb04dd) (w 0x5e422b43cb8afe 0x2076120881c904f 0x1b0a414c3bf0161 0x20b6377882b8a3e)) (q (w 0x20be28985150d75 0x209431d482d905a 0x144428a86c0904b 0x1c0428d86c29063) (w 0x147436048319062 0x1a2a41ac67f1067 0x20d641a85230a36 0x241bc20b03d9))) (q (q (w 0xcda2c7c5910b1e 0x8bc13945918676 0x20ee250855a9073 0x13ca41ec01f0701) (w 0xa3c138483f89fe 0x210e14482709083 0x16461c1859106fd 0x722422c1b10565)) (q (w 0x1e6c184484783a2 0x80c42382009093 0x212e102830a908f 0xc32426c2c70611) (w 0x574101484f840a 0x211e423885182b6 0x214e144828b0c01 0x9c242ac28b0cc5))))) (q (q (q (q (w 0xa3c296485782fe 0x216e1c7832490b3 0x10f20f8c17f03e1 0x4f242ec161088e) (w 0x10424e485f80ea 0xf424e4861807e 0x13fc1e548638076 0x2196145830c8797)) (q (w 0xc22433c4a9092d 0x21a62bf8571059a 0x9b2435c1bf03fd 0x12a42b1486d846a) (w 0x21c611a84f490df 0x21ce28985110879 0x21d628e85210879 0x1d403c87b90389))) (q (q (w 0x57409c813d007e 0x21e610781ec90ef 0x21ee2bf857b03e1 0x7ba43ec3bd0a1d) (w 0x2dc137487f82fe 0x9ba441c28f1103 0x2d41384885846a 0x15a41328562910f)) (q (w 0x74c0eb81fe9113 0x22360cd81fe9117 0x80c0cd801d0329 0xfc101488f83fe) (w 0xe3c1c04891908e 0x225626d84ba9127 0x225e06480c3001d 0xc2a44cc47709bd)))) (q (q (q (w 0x35409c489b858e 0x227e1e08568913b 0x16ae2d585c10b61 0x1fa22d8c393084d) (w 0x1cca450c07500f2 0x11b4297473380ea 0x15fc2b887169147 0x19cc10585dc914b)) (q (w 0x22a60f0820d114f 0x1d32383c707114d 0x7409f48a78ae2 0x128426948ab80ea) (w 0x22be1dd8324915b 0x8b2458c07906fd 0x69c24248b382e2 0xc9245ac4df09c6))) (q (q (w 0xef421448b7877a 0xf7c1f183249173 0x22f61c984e29177 0xc9245fc3f30649) (w 0x13fc27748c1867a 0x231645d842c9187 0x8a6115816b0451 0x1352115c46f09a1)) (q (w 0x80a268c57b0ae2 0x128426748c78382 0x4561c681149193 0x1cf62bf857b0e79) (w 0x232e1ca806906f9 0xdea466c0790705 0x107c3b248cf8726 0x17a400748d18c9a))))))) (q (q (q (q (q (q (w 0x234e27e852c8bd3 0x4ea0b2c165001d 0xd9c21448d580b6 0xc6418f83fb085a) (w 0x236623784d491af 0xb1246dc0970279 0x16b40b148dd8486 0x15ec2b888d88b5b)) (q (w 0x10ac1a1842891b3 0x23861de856291bf 0x238e349841f0d29 0x239635a80fb0c1d) (w 0x239e35d841f0d95 0x23a6334841f0cd5 0x23ae2f9841f0be9 0x15c4250840d0ab5))) (q (q (w 0x107c36748ed8aee 0x111c21d48ef8d7e 0x23c6166876e8877 0x23ce2bc856d0611) (w 0x9ba47ac5110ced 0x1542e648f790aa 0x164e2c9816291f3 0x1b3a129c25309d6)) (q (w 0x153436744eb8aa2 0x108c05c812e91f7 0x23fe233885c91fb 0x240617e82cf0561) (w 0x10f2481c39b0855 0x100221ec51b0a3e 0x161c40049058752 0x241e2c583089003)))) (q (q (q (w 0x160225ec36d0979 0xd0401749098b1a 0x4042014341802a 0xfd41f783249217) (w 0x22fe1f688be921b 0x12f242dc39910b5 0x243e27284df03b6 0x244612d8265057d)) (q (w 0x244e2e181430bc9 0x2240428011005d 0x22364468202805f 0x2456020803906fd) (w 0x245e1aa84af0929 0xf4248cc0690701 0x12a433c491b8176 0x24762c485830ce6))) (q (q (w 0x247e18080c1025d 0x1602056c0ad01d9 0x77c09549218a8a 0x248e38c867283bf) (w 0x2202228c46f08a1 0x1bc09f48818602 0x198c18088f6924b 0x19cc386880a924f)) (q (w 0xe142888677119e 0x127c28d833706f6 0x1c6c2c049298cde 0x24b62a185809257) (w 0xf04214492f8cf2 0xbe42c04931877a 0x248e491866e9267 0x4e431180c1124d))))) (q (q (q (q (w 0x18f4007809d0132 0x14741ac822f0cc6 0x144433b851b0cd2 0x24a4247893109f6) (w 0xb4407d82b0924f 0x24d607c86229253 0x240249bc7870851 0x6c1bd49018202)) (q (w 0xf7442c401b86fe 0x133c1c2801a9273 0x127c339870d08de 0x7c1c1493b8cde) (w 0x24fe1c284ce927b 0x249c288893b0ced 0x25061c9801a9277 0x24ea495c51d1255))) (q (q (w 0x14ba49dc9271282 0x19bc339846f10aa 0x24ce499866490ab 0x17ac4a1c28f0a5d) (w 0x198c06088f6928b 0x7c09e48f78afa 0x188c4508381128f 0x1474002800311ee)) (q (w 0x144433b851b0cd2 0x150c4958393045e 0x147442a84a90cf2 0x23a433585110cee) (w 0x1e1449748558a36 0xc043ad866d0e1a 0xf742f587330c46 0x123c27d885507b6)))) (q (q (q (w 0x198c33588e91276 0x19dc28d86690a3a 0x146449389310a22 0x215448e88f490ab) (w 0xdec00d833690ab 0xc04121866291eb 0x146c47a47d18fa2 0x2154192836906c6)) (q (w 0x100242ac5190cda 0xda421348f78202 0x404159492786da 0xd8c1b488f49257) (w 0xee449f8426925f 0x11bc4978325076e 0x127c33686730e1a 0x146c28c866f10aa))) (q (q (w 0x24762888677123a 0xc941db83b90b61 0x19b442a891d0956 0x2476280856290ab) (w 0x454497c35511e9 0x10842c0493b864a 0xc2249fc3010a86 0x14a24a4c295029e)) (q (w 0xc5a294c46f0b12 0x154448543178b56 0x154407d84028b57 0x252e1c988b49217) (w 0x158a3e8c7d10c45 0x253e281894d881e 0x198a4a8c5830cf2 0x4ea49fc70d127e)))))) (q (q (q (q (q (w 0x24cc3dc87ad0f22 0x18f41ee85eb0e66 0x1ccc4a247918a86 0x25123dcc63d0f72) (w 0x4e409d806f112e 0x10b231ec63d0f72 0x19923dcc42b0776 0x147433182f90c7a)) (q (w 0x1e442c085110cee 0x198c2a1893f0c46 0x19e428d86690a3a 0x11bc3868855129a) (w 0x19bc28886770ce6 0x2154336866b1296 0x1e1c2b1463d8a22 0x225e42d88b48f23))) (q (q (w 0x19b431e851b1275 0x19b4498893a8c7b 0x18f628d88e90c7a 0x16244a888970ce5) (w 0x19b428886770c7a 0x74c0e2463d90aa 0x11d426f4855856a 0x18f628c863c912f)) (q (w 0x241a498c5850b01 0xa241864933852a 0x1fb604a87ec927f 0x93221dc1610875) (w 0x56c0c7424d82be 0x65e0ad8196831f 0x10fa287c44d0a1d 0x57c125443f82c2)))) (q (q (q (w 0x7160ae81c48497 0x71a0e4c15d0391 0x56c0ca41c782ba 0x1d1e2248746832b) (w 0x922286c44d0a19 0x57c123424982be 0x12ee22584ba848f 0x120a240c4490901)) (q (w 0x112424344838892 0x12fe22584be890f 0x121225cc44b0971 0x1bc45044858892) (w 0x6460ad81909143 0x21ca43ec44d10f9 0x58443a487382c2 0x10f60b0843c90eb))) (q (q (w 0x6d242ac15f10a9 0xc441a9415582aa 0x8e60ab8238836b 0xeaa1a9c443094d) (w 0x56421a43ab8626 0x10de0ac8436886b 0x22521a7c32b069d 0x108438844a78896)) (q (w 0x225603688c68e23 0x1e923a4c2f10e91 0x214444747a58486 0x200e2a2880290a3) (w 0x94a447c4110851 0xbe41394253888a 0x220e1808882888b 0x133a463c30104dd))))) (q (q (q (q (w 0xc643e749458986 0x1f762c387dc8f9f 0x240ec00d1039 0x16640b140018b2a) (w 0x16662cd81628b2b 0x16d20b1c59f02c5 0x16fc2cc459b8b82 0x167e2de85b68b33)) (q (w 0x168a000c5b30001 0x56c00745a38b52 0x5a60b4800e82b7 0x3a0b0c161001d) (w 0x57c007415d82ba 0x59e0b3800e82bf 0x3a2d4c645001d 0x194c00745b38c42))) (q (q (w 0x16de32e800e8b6b 0x3a2dec65b001d 0x197c00745bf8c0e 0x181e32b800e8b83) (w 0x5da007c5c9001d 0x2c0bb4007800e 0x3600681768017 0x10da0bbc3150869)) (q (w 0x11040bb4435862a 0x10d6220843482ef 0x1d1a21bc447087d 0xda4253443f8342) (w 0x129e2c387488883 0x200a2e4c423123d 0x55c12942fb85f6 0x16ae21085aa84a7)))) (q (q (q (w 0x1f3a310c4c50e95 0x1e440e46458642 0xee41db84288ca7 0x196e193837a8caf) (w 0x127c25087910cf1 0x131c336846f099e 0x160232ec63d0ce2 0xe4c339465f898e)) (q (w 0xeec21683850cba 0x5ac24284e48cbb 0x22d43a3c81703b6 0x2c003815e8e93) (w 0x1e462a685808e97 0x71a3e7c36d09c5 0x74c0e34803807e 0x1dba40ec2c50582))) (q (q (w 0x404158491f859e 0x169e00085a69297 0x253633180bb079d 0x43c3d2835b1279) (w 0x1f44450813d0276 0x19723d2c2450c7a 0x144433b866f0782 0x199232ec66d064a)) (q (w 0x147433182f90f4a 0x10a41db83bd09f6 0x19b4192863d0876 0x19bc26385810cba) (w 0x19ac2a6851b11d2 0x1ee217cc63d0ce2 0x1624339863d8726 0xc94288867705f2)))))))) (q (q (q (q (q (q (q (w 0xd8447a42f98cda 0x197628d82f906ce 0x1e0a3d2c0f90b91 0x22d217cc2f90cba) (w 0x304463465d8966 0x24f6079813a8fa3 0xd6a4a8c7f90b01 0xe041bd8953807a)) (q (w 0x13940ed881692ab 0x77425d495789be 0x41c16049598ace 0x165e16c859692b7) (w 0x2ba17cc51905f1 0x494094809104c6 0x105448142638272 0x257616d830a9207))) (q (q (w 0x10124afc84f09c5 0x52447e496181e6 0x2596060813292c7 0x15a423c81d70449) (w 0x259e25984df09c6 0x15624b4c3930855 0x24f4201496b8fc6 0x24f624a835106ea)) (q (w 0x19ac49e89350805 0x25aa49ac49506a2 0x19ac2a48411080e 0xbe433a867709fe) (w 0x19b4192840f0cf2 0x25ae2a48904927b 0x24d24b6c28f0a55 0x1c6c2ad8951093e)))) (q (q (q (w 0x152430486790fc6 0x101c28b86750cd6 0x1044207885d0f72 0x24f417c866d064a) (w 0x23a22adc93d0a26 0x18f449e855b0a2a 0xe022adc66d064a 0xf601e8003066e)) (q (w 0x15242c047e386b6 0xf7405c83ce926b 0x103416d8558927b 0x1fa24b7c4ff0a92) (w 0x159a4b8c0d701a6 0x75425f497385ca 0x25de2ad842892eb 0x56a4bcc4ff1245))) (q (q (w 0x1484491497b8032 0x248e27f88590cc6 0x127c290880b0cdd 0x248c33c85630e36) (w 0x202e2be83850ce6 0x24d438685211299 0x156c3dc880b1247 0x17ac1de83db0cee)) (q (w 0xf7c33483a907de 0x19d4336832512ee 0x13f4277480b85f2 0x19b431e8324929b) (w 0x18409e480b9016 0x14a627f852892fb 0xc324bfc5470b01 0xb407649818506))))) (q (q (q (q (w 0x26162a585809307 0x2292405c80b0cd5 0xf7c4744987852a 0x19b4192880b0852) (w 0x2d409e455b8ab6 0x129425185ac9017 0x156c1f689768947 0x13ba252c66d064a)) (q (w 0x2e409944ef8752 0x16b64ac85628ab7 0x3cc2e449598a0e 0x262625684e092ef) (w 0x1002476c2db11d9 0x15a24c5c0f9081a 0x994287498d84ca 0xeaa132c5630ad2))) (q (q (w 0x106c1924317862e 0x75c2b443ab8832 0x23861dd88e08837 0x13c21a9c5bb06a5) (w 0xcec26f45bb82ee 0xd14270433b867e 0x10e424a498f89c6 0x2646102876e8873)) (q (w 0x15524c9c3650105 0x95c125455589fe 0xb144cbc2c3132b 0xd0c1a487509333) (w 0x267608582c29337 0x216c215499f8386 0x12540dd84be9343 0x11dc4ab49a3893a)))) (q (q (q (w 0x266c3b849a58632 0x26a62598264934f 0x25d24d5c0f30561 0x25d624a849d06da) (w 0x12524d6c4b30ac5 0xfc419249af8956 0xd9c38443f987f2 0x12ac26f47098776)) (q (w 0x12c417185689363 0x142416f85669367 0xb0c04e824a936b 0x74411249b7857e) (w 0xc6c18f84a49373 0x26f642d87509377 0x159a4d8c85b1361 0x12d42b249bf83ba))) (q (q (w 0x196e1a8865a9383 0xffa4e1c0690275 0x19ba32dc3cd0cb6 0x19c426387f908ea) (w 0x271625583248ce3 0x23d24e3c3a90799 0xc924e4c37b067a 0x256419249cb86aa)) (q (w 0x27362a3865e92b3 0xcdc00f801501d9 0x196e1d4865a802b 0x99619284af04c9) (w 0x196a4d7c355135d 0x29c05049cf8a92 0x274e27f87a293a3 0xdfa457c361115d)))))) (q (q (q (q (q (w 0xd5438a49d586b2 0x275e1b184de8e2b 0x24ba4ecc35506f5 0x2384192492f8632) (w 0xe024edc4a91336 0x254e198878112a6 0x27761c180410275 0x1d1a4efc32912a9)) (q (w 0x275c4ab474786c6 0x1d1e3a388b493c3 0xd6a4f1c2450589 0xf645a803d0966) (w 0x150c2c085190e19 0x19c42c049e58cf2 0x125c1ac81c48ce3 0xc7c4d449e7892a))) (q (q (w 0x63e0cd818e9353 0x12ea4f4c3690649 0xcb41c049eb863e 0x27be1d483ce93db) (w 0x188a09bc103026d 0x5242adc6690ab6 0xe0402880690c46 0x243445d833d0bd6)) (q (w 0x4542168903094a 0x27ba311c66d1376 0x45421549f18172 0x4e24f9c66d1376) (w 0x13fc42c49f581a6 0x279442784e493ef 0x198c14789f70cea 0x156c450810313ea)))) (q (q (q (w 0xd241ed86790cd6 0x22ec48685eb0cee 0xcf41c08051117e 0x27cc20a84a5085a) (w 0x54c33689bb022a 0x454216890d0bd6 0x188c2e5866d1376 0x25e22adc9f3082a)) (q (w 0xf941988677116a 0xf6c33689bb022a 0x172c32d86688b97 0x107418c864506da) (w 0x454216842b07b6 0x103429f866d1376 0x156c30486790cd6 0x45420e842a8b97))) (q (q (w 0xc642ad866d1376 0x156e2e5867505f2 0x25442e5c5131275 0xf9433689bb0a92) (w 0x1e1c132462387e6 0x17ac1ed892284cb 0xf8c33483a907ea 0x156c33689bb04ca)) (q (w 0x2552311c6750c46 0x1fe449a4645867a 0x188e33a866b0c46 0x137c23a893b0ce1) (w 0xfcc45f83e50966 0x156c33689bb022a 0x12943c389a88cb7 0x152432d855b0cda))))) (q (q (q (q (w 0x266c4aa465b8cea 0x196c338c319067a 0x19b44dd81150c46 0x454216866b0ab6) (w 0x198a311c66d1376 0xfcc33b828f0a3a 0x14bc17c83f50bd6 0x19cc28c866f08de)) (q (w 0xbe41f9867707b6 0x26ec08a842d0c46 0x276c322465b8cda 0x26ec08a842d0632) (w 0x188c32d82f90cda 0x161c33c42f98ab6 0xfcc3c3455b85f2 0x10aa311c42d0856))) (q (q (w 0x14142b3465b8f0e 0x135e26b85628cdf 0x248e192836d09bd 0xfcc45f87870f05) (w 0x25e62ad866d12a3 0x19dc2c489690ce5 0x19c43c382f912f2 0x19dc2c486730726)) (q (w 0x156c17c866d12f2 0xbe62ad866d0efe 0x4f22adc387117d 0xd9402646738196) (w 0x25e609d862486cb 0x126a4f2c54d0d0d 0x6f416149f38382 0x27e60d881ec93ef)))) (q (q (q (w 0x1a324fdc4c50ed5 0x6fc16249fd852a 0x11c423984a293ff 0x11ce26088ac88e3) (w 0xc2a251c1c30589 0x150441d48ad842a 0x280642581fe9077 0xc22501c20d0615)) (q (w 0x21aa502c29105aa 0x10441924a0780d6 0x282e2138a09882a 0x81e103820902c5) (w 0xb12506c1450615 0x18fa507c2c304ae 0x2846341800d0016 0x63a509c40f0ad1))) (q (q (w 0x1c7a0c7c01903ee 0x18942e680b90296 0x132c331876b00d6 0x63c247846b0d0a) (w 0xdec2bd84e509be 0x27c4345418f80a2 0x1a1431281f78a32 0x63c34484c313f6)) (q (w 0x1c9c4aa857b0d02 0xfd41f185ed0cfe 0xc6c1a4833d0686 0x63e1ed86830632) (w 0x63c34187b90f99 0x28460038a1093e3 0x7ea50ac53509bd 0x18c1004a1788c2))))))) (q (q (q (q (q (q (w 0x286e0df82c29433 0x247a50ec39313e1 0xea44b04a1f8416 0x1a2c45d867f0276) (w 0xc7c1a885190d02 0x27ec34287270706 0x1a0c50e86890986 0x1a12393c57b0aea)) (q (w 0x130c33f85ed03ee 0x45434483df07de 0x27c42bd83db0726 0x1a0439386250d06) (w 0x1c9e26e820083ef 0x1a224b0c21903fd 0x118439349f18726 0x1c9e038838288c3))) (q (q (w 0x1a2a1dbc3b70761 0x65410149fb938e 0xb1c1594a1d911a 0x288e12b85669443) (w 0x1a02512c4690405 0x27ea513c68b138e 0xc9c2bd83db0a32 0xc9c1ed89c693f7)) (q (w 0x28a633f857b03ee 0xe2425588731169 0x1a142618689135e 0x10e45134a2b8d06) (w 0xcc433f8327144f 0x28b41b6842a945b 0x63c51583550af6 0x289a516c1f707b6)))) (q (q (q (w 0xcc433f8a2d06d2 0x15ec1ed83551456 0x289e0fb8327031e 0x1a02515c4910405) (w 0x7dc1eb868b1452 0x28b601082029453 0xcdc1bc80211455 0x22ec1c988f5116a)) (q (w 0x130c34481f7117e 0x146434284cb0cc6 0x1a0c0c78a271452 0xde627488fe831f) (w 0x19fa513c2e70acd 0x131c342833113f6 0x1a040fb818f0d0e 0xfb44d888be831f))) (q (q (w 0xcc610f820083ef 0xe024fdc1070275 0x13ec2924a2980f2 0x201c5144a2b8876) (w 0x25e2517c1bf100f 0x28bc101497985ee 0x25c31f801d003e 0x1c6c39b8979021e)) (q (w 0xfea39bc2f70c4a 0x1dac39b497991be 0x1cde17b862505ea 0x18fa3b5c0790279) (w 0x1892517c10f021a 0x1c6c39b82f70ed6 0x28463418a108e6f 0xb02518c3950855))))) (q (q (q (q (w 0xd844604a33848a 0x2432460c37f0702 0x6941a04a359206 0x802042c083010a) (w 0x14542424a3780d6 0x28e622f833f11ea 0x4aa234c4690329 0xba094c1290126)) (q (w 0xbe04481ad069a 0x7ea044c1a10329 0x27415f4a3b830a 0x75c2714a3d8586) (w 0x3e42108130947f 0xccc03283809483 0x7be0bc81ee9487 0x11ca522c38f06f5))) (q (q (w 0x96c1254473841e 0x26400b815e948f 0x292e0d9848c9493 0xc224a6c94d0ac5) (w 0x95c1774a4d8512 0x57a528c1d7149f 0x6f44cc4a538132 0x295e0bc827294ab)) (q (w 0x29660ae815b0405 0x296e2bf8571127d 0x2772421c57f1085 0x35432649dd80de) (w 0xe5c2ea4a5d81b2 0x297e106820b0d9e 0x23c2530c0d90279 0x54c4524a6382a2)))) (q (q (q (w 0x299e1a8848c94cb 0x29a62f980d50bd1 0x1b42535c79b0619 0x83449f4a6d900a) (w 0x112c26f86e094df 0x81448f4a718892 0x29d60d982ae94e7 0x1d9253bc20d03d9)) (q (w 0x37a53cc0d701a6 0x183a06fc0030012 0x15c43b748f191e2 0x224e196889294f7) (w 0x255c53ec33f0701 0x54c52d4a7f871e 0x10b4208811494b7 0xfdc541c4291503))) (q (q (w 0x30c064864c950b 0x2ac08a842c950f 0x10aa544ca8701d6 0xfbc4868115082a) (w 0x5444ae4a899512 0x1e1436a8a890c22 0x15fc2b88a5b0bea 0x257620f87970ee6)) (q (w 0x1a452dca870279 0x23ac05d88429517 0x1dcc4ae85d51516 0x6b41a04843883e) (w 0x2a2c27280870702 0x297c2ea88ef00d2 0x210c102820b041a 0x21021a0c41f0ee6)))))) (q (q (q (q (q (w 0x1d43ff48418176 0x2576105830a9087 0x230225bc4b70ad1 0x2a2e2168a5f8f72) (w 0x2a3603483951462 0x1e5c546870f0ba9 0x1b4c14585710ee6 0xd040bf88e70a26)) (q (w 0x17d21a0c57f083e 0x5440a986111512 0x1e5c54685d50682 0x4ea1a0c41f0ee6) (w 0x2a26326811700ea 0x1b424a8c9510efd 0x229c47385190ffa 0xd061a08794951f))) (q (q (w 0x34c04e81ef0501 0x14403a878f13ea 0x7be3b9857b0afe 0x1dcc06b80d311a1) (w 0x4f410581ee9523 0x2a342ea83411522 0x7be20f87970ee6 0x7bc141815110d1)) (q (w 0x1ebc47180690baa 0x1d43c781030c22 0x1dcc5488139027a 0xcac3c34341883e) (w 0x1c2432287868f1f 0x45425d88e090d3 0xa8c434842b0726 0x1e143bf895111ae)))) (q (q (q (w 0x11cc47742a38f2e 0x10ac239c3850726 0x1e5c54685d50ae2 0x155436848698ee6) (w 0x15c445388e70a32 0xd8451c4a938aee 0xd240d583250f9a 0x1b4c54988ef121e)) (q (w 0xf6c29b87090776 0x21a420387970506 0x10b2434c6cd0daa 0xa8c36a886908e6) (w 0x2a342ea85710d9a 0x134a151c7730f2e 0x13fc118852b08e2 0x239c28c86d10796))) (q (q (w 0x1b1c2bd857111b2 0x8c620f86a90c96 0xdd40bf88870279 0x21cc289897511ce) (w 0xed410782310da6 0xe141c9811511de 0x1e5c54685d50afe 0xf2e20f86d50ee6)) (q (w 0x11c620f8571151d 0x239a239c5710ff9 0x11cc368851910fe 0xf6c20f857b0afe) (w 0x138c3fb89c488e7 0x23bc239820509a7 0x2304369805108e2 0x10b43dc83db0a6e))))) (q (q (q (q (w 0x1b543cb82830796 0x83c11843cb883e 0x45436988ef076a 0x10ac29b83850726) (w 0xa0c36a83cb0852 0x1e5c54685d50f2a 0xa82118c41f0ee6 0xa8c118878512a2)) (q (w 0x7bc20f87970682 0x10a42ad842a83df 0xc1ac85908463 0xa8e19f83368543) (w 0xdfc1dd833d06ad 0xe4c1c0842d0856 0x238c2b88a628683 0x83c001813b0f5e))) (q (q (w 0x1dcc037834111de 0xd063cb841f03de 0x17541ca80851195 0x4ec02080350682) (w 0x7bc037841f01c6 0xcf419b40858ee6 0xa8428c8a6c8683 0x238c16882fb0d9a)) (q (w 0x32c07987af0f2a 0x15dc2bf813d0276 0x1bc3c286d50006 0x2142fa87970ee6) (w 0x4ea042c1ef083e 0x21430882fb820a 0x107c3b981ef00de 0xfc5128336810b)))) (q (q (q (w 0x4f454380c913ba 0x21447487890276 0x7be1c6841f0ee6 0xfc06f87d5066d) (w 0x4ec09e800313ba 0xefc510812a86af 0x2a2402684110852 0x6c40df81b911c6)) (q (w 0x7400f8203100e 0x15fc0f783570c9a 0x4ec04b80f30aee 0x2143c488e9027a) (w 0x4541c383950ee6 0x7be1c68797083e 0xe0448a801f0c99 0x4f409d809703de))) (q (q (w 0x2143b9841f0f12 0x7be21984f0810b 0x12721abc47b09bd 0x1d5a1dac49706c6) (w 0x3041e743cb841a 0x11ce083813888e3 0x1bfa29bc4ad092d 0x161426747898b1a)) (q (w 0x21a628e8674899f 0x1b8c00580070b6d 0x1c0ae81fa910f 0x2c003815b0016) (w 0x2c00386429183 0x1c32646438d32 0x1cc09e48cb8016 0x1dd431248d98192))))))))) (q (q (q (q (q (q (q (q (w 0xe451e85b28eeb 0xb0c0ff81fb0032 0xe44bd48e3836e 0x190a473c1ff03f6) (w 0x43c1614643801a 0x271651e88e692f7 0xb0a460c00d1181 0x28860db89c5938a)) (q (w 0x13ca536c2f70b41 0x2c2d944f38752 0x18bc006862f000e 0xb6c206883a9513) (w 0x15941e0850e9077 0xafa549c569151f 0x7440eb8a9584ea 0x7ea54bca890c4e))) (q (q (w 0x2a240db8a9704ee 0xa5c3f282f10c4e 0x2a5e17b8a6d0532 0x13842728369102d) (w 0x30c086813e9533 0x2a7609c8a969537 0x7ea54fc25d057d 0x26ca550c1a3033a)) (q (w 0x2a3e17184b1151e 0xec2551c2e3136d 0x227c28743b18772 0x80c0dc8846913f) (w 0x2a9e2588496954b 0x1cc09f4aa98372 0x6dc44582c29557 0x30c3b6813a955b)))) (q (q (q (w 0x2a5c54e80cb0192 0x2a7a54ec2f305ea 0x23645174a9f84aa 0xbc454b871b0cf6) (w 0x1432557ca9d05e6 0x624101450d913e 0x2a5c3398aae913f 0x2abe54b80790ce7)) (q (w 0x43408780750fd1 0xbd454e8a970e7e 0x1392339c673155e 0x12a427047e990b6) (w 0x2a76081889c952f 0x1054215836b0255 0x2276086889c955f 0x78403982f30ed9))) (q (q (w 0x178c27f85de8edb 0x4ec01d82c29563 0xbfc3344ab3821e 0x29241604ab58cfe) (w 0x14042b24a498276 0x29265598a48956f 0x94077882901cd 0xdb425d40258192)) (q (w 0x2ace16f82be9053 0x4ea55cca530271 0x1db409d4abb821a 0x43c4034abd8e36) (w 0x4f400e8391003e 0x4f255fc71b145e 0x2b0e1c88ac1803a 0x1c6c3b682f3157d))))) (q (q (q (q (w 0x6fc24e476d957a 0x28ae28c8a2a957b 0x1db63db8abb0ed9 0x1ede18c831b0839) (w 0x146421d4abb91be 0x27c51e84fb037e 0x20a42b34abf9466 0x2b1613088298aca)) (q (w 0x2b1e0fd81bf1531 0x2b2627d851b0761 0x29b2565c18d0401 0xfdc214476d8eda) (w 0x5c00e8200959b 0x87410c8a88959f 0x7740ed88e295a3 0x2b4e317887491c7))) (q (q (w 0x135256ac1b90a6d 0x150c31644d5898a 0x18bc3c38ad78c76 0x80401d81c895b3) (w 0x68c0ce816b1542 0x132c106822a95b7 0x18dc2a4862c8457 0xc6c42d89a495bb)) (q (w 0x12a44c6886e934b 0x2b7e3c38568931b 0x2b8628482df0ac9 0x2b8e3c383f30ee1) (w 0x14f2572c62f136a 0x137c272855d0346 0x1e1c3e083f308fa 0x2b9e26685530c5e)))) (q (q (q (w 0x10a2574c85b084d 0x12cc45f4aeb95ce 0x14cc577c56315db 0x2bc6573862f15d6) (w 0x2a22579c7eb09e1 0x2212572cae515e2 0x18ac31b85e70176 0xa0c14d86250eea)) (q (w 0x14f428b85150a22 0x15923bac5090c4e 0x135c2134af18952 0x14243ba847b0f0e) (w 0x2b943178aeb1512 0x22fc3c389ac89af 0x135c23d85390c5e 0x1dd62b084de8a73))) (q (q (w 0x1dd42848aed0ac9 0x2a223bac62f0e12 0x14e426b877515ce 0x14cc3178aee8a73) (w 0x189226bc53909ae 0x271c31b851d1236 0x1d443168955064e 0x154c26687c10826)) (q (w 0x14e631c862b07ba 0xbc430287c51291 0x14e42b382c705ce 0x14e62f386390c4e) (w 0x71a3bac54d0c59 0xb0401f8111157e 0x25523e2c23f057e 0x1f1431b89c7064e)))))) (q (q (q (q (q (w 0x12cc3e084170c5a 0xb7c2b385650952 0x154c31583dd0a72 0x179c26b8639099a) (w 0x22ec3e0842c8a73 0x159c26685530c5e 0xc923e0c5650966 0x1f0429c47c58746)) (q (w 0x1614464453985be 0xe54035837e8f83 0x19dc1ee86689193 0x198c2f585170a46) (w 0x17b429185f29237 0x1a341ee85ec9293 0x271e1a28486935b 0x7ea572c4070f45))) (q (q (w 0x6045444ae78076 0x1c962be872495d7 0x802576c3470059 0x24343b84ae795ce) (w 0x146431b4aef8632 0x69c0d0820095eb 0x29fe18c8a7e95ef 0x2be618c835b0e15)) (q (w 0xb1257dc47d1531 0x34c120813f03f2 0x2bfe179867e95fb 0x4522d1c5a30b5d) (w 0xc922d7c42b07be 0x32431f4b018a16 0x111c4394b038186 0x21d6223887490e7)))) (q (q (q (w 0x21221ec4470879 0x76c22040858792 0xde01b83648883 0x29e21b2c44b0979) (w 0x8423444bd81b6 0x29e60658b0288d3 0x1d2a48fc587123d 0xe3c1ab474b801a)) (q (w 0x274e2c189d286af 0x27ba238c42308e1 0x3244be49ef883e 0x25860dc896092fb) (w 0x24a24c5c4211315 0x108439d49298a86 0xd0e1a186708e77 0x2592338c5831409))) (q (q (w 0x5c454749658846 0x8ae2c4822a940b 0x1ff24b5c41f12d5 0xc4c18b47fd8b06) (w 0x15562a38554862f 0x29da537c2f314dd 0x5b40124a8f85ea 0x2bee0b58afa804b)) (q (w 0x25ba581c5830b01 0x108c49e496f8b06 0x15662c385588847 0x7b249ec41f0809) (w 0xbcc49f41ed85ea 0x24861788920927f 0x1caa41dc58d1075 0x162c4af4b0585ea))))) (q (q (q (q (w 0x262e2a1898a960f 0x259217ec2fd0e75 0x91455f473b8602 0x15562c48554848b) (w 0x297a4b2c587143d 0x2452a4a1f8e12 0x29be2c68a6e94ab 0x92547c4c5151d)) (q (w 0x1e44034025800a 0x24862c38920900f 0x273a55fc58d1609 0x13e442e441f883e) (w 0x1a6432149cf88ca 0x2c1616d85588c87 0x45a228c4c308a1 0xc4074b0981be))) (q (q (w 0x842318088901f 0x2c360ea81c89617 0x2c32587c4910086 0x205a573c1fb15ce) (w 0x145c2424b0d8632 0x112422584e09623 0x5b429081929627 0x62c0c087f08327)) (q (w 0x2c365868484962b 0xcda58bc10313e9 0x2c6e4038b1995f2 0x24f258ec0430b21) (w 0x10aa58fc37f06a2 0x1b417d4b21915e 0x2c8e065813885f7 0x4f2592c0751125)))) (q (q (q (w 0x35c52c4b2780ce 0x1e9c3de4b2981a6 0x22c403c89150086 0x2cae594813c8f4f) (w 0x16ca49ec3a91279 0x18b2596c07700e2 0x1dc41e4b2f93de 0x7d40e08b2a9663)) (q (w 0x125c1da84be9657 0x2cce0068a58897f 0x1c005800d0b81 0x34c09f4b358dca) (w 0x1b0427f86c4966f 0x2cee1eb837a9673 0x7ea59ec0970221 0x25c1604b3f8372))) (q (q (w 0x2d0e20689d29683 0x27025a2c4b50ad1 0x22ea286c4b50a1a 0x10344b54b47882a) (w 0x13fc373496b81f2 0x221a5a4c6e50dc6 0x342e0877d09fe 0x1df65a480070016)) (q (w 0x5825a5c0050221 0x111c003800b001a 0x2d3e11d874a969b 0x13d25a8c00d02b5) (w 0x13fc37d4b538866 0x10343694b558dfe 0x15e40f74b578c3a 0x6f4049811083df))))))) (q (q (q (q (q (q (w 0x2d6615f82c104d2 0x28f416180410221 0x26b64d6867e96b7 0x27125aec0b91069) (w 0x119c1be4b5f837e 0xd6424e44678ff6 0x2d8e031820296c3 0xa04100821b169d)) (q (w 0x2d96067818900c6 0x16ca5b3c243057d 0x2b4c24b4b698312 0xbc431381bf11c6) (w 0x2b4e56887e491c7 0x25c5b5c0390b65 0x145c2874b6d802e 0xc7c1b6856716df))) (q (q (w 0x14740b5816d0976 0xe4451e8b2c96e3 0x2dc41788627037e 0x1f9410e8a6d0302) (w 0x6fc43a84be96e3 0xbc43138b710972 0x1f9410e8a6d02d6 0x15e43f5848a8973)) (q (w 0x18ec31984a10afa 0x2cbe1ee8b2e96e3 0x209423785390c69 0x15fc2b9852d0a5e) (w 0x19cc14182f10c4e 0x18c431b82610c72 0x18e41ee851d0a42 0x18ac33985e70a2e)))) (q (q (q (w 0xa0c2b988a30a46 0x179c28b863907ba 0x2a24291862b0ce6 0x1f941788627036e) (w 0x1d3431a452f94da 0x15cc245849f09c2 0x1fac319857d0af2 0x18c417886270f62)) (q (w 0xa0c0d581a30fca 0xf7428e852104ee 0x19cc2f385230c56 0x9de0d8852f0c72) (w 0x1f92245c1711589 0x9dc54f82a71542 0xbc431385a10a2e 0xf744f742778ce6))) (q (q (w 0x14be1718a88854f 0x20a454989eb0a1d 0xb1401c888a8a73 0x145c2d0474d857e) (w 0x18ec16f852e9147 0x14740c086371686 0x42414086050c5a 0x28f416282c7012e)) (q (w 0x904451863904ee 0x14be17886270b42 0x1f924f5c241057d 0x2da43f2452f8a5e) (w 0x168417886270216 0x18ec5a1862c958b 0x18dc16388a30c72 0x2b1430285a10a3a))))) (q (q (q (q (w 0x14bc1788627058a 0xb7c1718aea958b 0xbc43138ac50fca 0x5c5b54ac58b42) (w 0x2bac10187e495d7 0x168413b8ac50502 0xbc431382c50a5e 0x218e4318390958b)) (q (w 0x2d3c0c08b2d0405 0x1684297862f05c6 0x2bae1788627158a 0x18ca5b4c52f1659) (w 0x1f541c8863103de 0x2bac412822f16d2 0x168456282430c6e 0x7be45182f10c4e))) (q (q (w 0x2d3c31888e315e5 0x20940f781810316 0x228c2bc862f15d6 0x2b141218637045e) (w 0x1f9417886270b42 0xbc431382bf03df 0x14e40ed8a928487 0x12fc0ed8496958b)) (q (w 0x125c25c88e695d7 0x168431788e3169e 0xbc431382c30a5e 0x2bcc25cc7e503de) (w 0x113c42e8243045e 0x7bc5b386370af2 0x90e17886270b42 0x18c2471c5210b41)))) (q (q (q (w 0x16841218af38a42 0x12e456288e68487 0x13343f288e310ba 0xafc11d82c30a5e) (w 0x2d9c31b8243104a 0x189c2d081ef1146 0x239c3f2424385e2 0x8ec121863515a6)) (q (w 0x14bc0f782bf0586 0x7be2d082f10c4e 0x6c431a853916e1 0xbc431381bf036e) (w 0x1484318851703de 0x440d742438b42 0x16cc1218ad30402 0x8ec1208b4f04f6))) (q (q (w 0x6dc2d082770c5e 0xbc431381ef037a 0x14be5b682808973 0x2a2456981810402) (w 0x7bc0db85a104ee 0x14ba451c2f10c4e 0x7bc2d0827703f2 0x12341a883828a5f)) (q (w 0x7bc0d8857d0af2 0x624140801f091b 0x6fc31985a104ee 0x7bc17886270fca) (w 0x1394285885a91c7 0xa045ac81f31532 0x238c2d980970212 0x168413b862f1146)))))) (q (q (q (q (q (w 0x7bc0df81bd036e 0xbc431382c10a5e 0xa5415248a38fca 0x8b42d98b650bce) (w 0x1c941408201012e 0x11bc0b6882909fa 0x228c31a824316e2 0x18bc25c82c10a5e)) (q (w 0x6dc0d882770ae6 0x18ac28b8639037a 0x148431887eb0a46 0x189c3f281bf0b42) (w 0xa02121c1ef05e2 0x238c2d980970e4a 0x168413b82c10a5e 0x189c0f787e5037a))) (q (q (w 0xa96236863105e2 0x2d3c2d9807715ed 0x1fac12182a50482 0x168431785210c62) (w 0x1f940df81bd036e 0x90e0f782f10c4e 0x7c31887eb0919 0x6241408521002e)) (q (w 0x6fc31985a104ee 0x7bc12182b50fca 0x2a62152c2f10c4e 0x18d458a848d961a) (w 0x7cc54482df16e2 0x6dc0d8862f0302 0x7bc1788627037e 0x12e62d08517089e)))) (q (q (q (w 0x2d40628b2f0bcd 0x145c31c84b90502 0xad431b85a104ee 0x6f415285b30486) (w 0x7bc17886270fca 0x7be1ee87fc818b 0x148c31580c515e5 0x3162d0851d0b42)) (q (w 0xee01d804306fd 0x18e2121c5290c69 0x130c318427793a6 0x12e629f8af4854b) (w 0x12842c284ff0aad 0x14be16f82c08943 0x1cf42fd89f90935 0x170c44e820f0bde))) (q (q (w 0x1bc03485fd0bd2 0x6c1bf88b500a2 0x1e042bd857f0bee 0x10842f388b10bd6) (w 0xf8c45d88af06da 0x10942fb85f511d6 0x147c47545a18a4e 0x1cf616d88ac8e4b)) (q (w 0x10b23f2c51511d5 0x16863f286010b42 0x15fc2b881510e79 0x7401f815a8e7b) (w 0x80409e813b0e5e 0x83c2f5807903fe 0x179c23784d1040a 0x23ac28a84210c02))))) (q (q (q (q (w 0xe542fe85c30bea 0x17e42d083850726 0x36453444d18e4a 0x342f445a18792) (w 0x17dc00385f70016 0x2c00386068e4b 0x572397c6dd001a 0xaca3f2c00d000e)) (q (w 0x132437442b385e2 0x1cfc17c47eb8996 0x20a607b86108e7f 0x2012451c0550605) (w 0x40441448058a96 0x152c2a3869c9053 0x30405b85f291c7 0x49c01a804c94d3))) (q (q (w 0xbc4436404d8256 0x640e481fe90db 0x4043024ac58006 0x2b140ca4ad381f6) (w 0x19fa0c8c19d0322 0x67653485ed0172 0x16d2579c00b001d 0x1b64005800d000e)) (q (w 0x221e0068886961b 0x9c258ac39709c9 0xbc41584b2f8182 0x2d960a8830896b3) (w 0x2a9a5b4c20d060d 0x5fc4204aa78376 0xa240a4830896d7 0x31c068815c96db)))) (q (q (q (w 0x2dc602a871e818f 0xb25b9c2f70189 0x89a03fc34700fe 0x162c37e4b758346) (w 0x5243184b778b1a 0xef41fd4b798bf2 0x2df619e842c96f7 0x2dfe08a807513d9)) (q (w 0xc920c1c1830401 0x1ae442d88cf16fa 0x2e0602882fc96fb 0x1daa5c1cb390a55) (w 0xb542cb4b858196 0x2e1e08287648b2f 0x2e1c09d4b8991b2 0x41c5248138970f))) (q (q (w 0x2e2e0ee89c49493 0xb025c6c06713f5 0x41c4e14b8f847a 0x1d360de874c9723) (w 0x1eaa5c9c1090ec9 0x19c09d4b958206 0x6e60dc87be972f 0x7fa3dfc05d0fdd)) (q (w 0x41446a47ef80e2 0x2e6e03987649733 0xb3c2a282f11255 0x81448f492b8d6a) (w 0x2e7e1788308973b 0xd4a5d0c2cf0b0e 0x1c8435f43538b32 0x6c4495862a8b33)))))))) (q (q (q (q (q (q (q (w 0x8642ce492b8d26 0xbc42c04ba3843a 0x2e9e3b98920974b 0x2ea645a833b0701) (w 0xe4c47a831b16f9 0x2eae1aa849a96fb 0x123c45a4bad8956 0xe9c18b84fb0672)) (q (w 0x1014119840b0812 0x151417882b10b56 0xd44288851909d2 0xce445b448f8202) (w 0x102c20483170b62 0x16ac2028233080e 0x1ad4080848f0562 0x2eb41c98b7d06a2))) (q (q (w 0x1adc2bd84c30d7e 0xb3c2a282f10d72 0x2e9c27488190a32 0x8ce35e862b0cfe) (w 0x1514178894b0d69 0x1b0411a82cf062f 0xe5421643398cfe 0x8cc19c862a8813)) (q (w 0x102459088c88467 0x52c2e989a50726 0x131c35d8ba10d72 0x154c24484c10d7e) (w 0xce4289879a8673 0x102219cc4c70d76 0x10441c5440b946a 0x16ae216848f8852)))) (q (q (q (w 0xce63158339174d 0x22de2e9840b0c1d 0x1a4c49583390465 0x52c0a288b68467) (w 0xce60a485f30d72 0x1d8a45bc5110f35 0x151417882b101e6 0x24ae3608235059e)) (q (w 0x4ec42880f31089 0x1a4a422c2f1027a 0x2e54307494b9742 0x1d940a981510be6) (w 0x19c039806d0ba6 0x15144a58845146b 0x21161198693059e 0x21124a5c03f0ec9))) (q (q (w 0x30c09b4845916e 0x211628c8844826f 0x24ae33f892b0d25 0x2e825bec0f316b1) (w 0x21144954b958516 0x2b3c4a542338466 0x183a422c09703fe 0x54c0a885f31712)) (q (w 0x28d409e813b012e 0x28d44d5813a9257 0x2e2628c86ba9297 0x2d42224ba78986) (w 0x23945ac444582f2 0x2ebe20686b491cb 0xb3c119822f062d 0x163a18bc62b0d26))))) (q (q (q (q (w 0xe1c486458f817e 0xcdc1c98a289763 0x2e9c35f8aef0a32 0x17ca19bc8d90d72) (w 0x1b45294ba7949a 0x26ac46c81390276 0x8cc117854505e2 0x2e9c18b8693059e)) (q (w 0xb3c2c3867f05e2 0x1514178894b0d26 0x1a4c1678233045e 0x1c4435a4233862e) (w 0x26404e8138862f 0x1afc26188189297 0x2ece274821d1357 0x2ed617382e90b39))) (q (q (w 0xbc45dbc8b70611 0x2eee23c8a969773 0x12a4573834f0321 0xeaa0c8c2330d8a) (w 0xd3e25a8569131e 0x1af435d84b10371 0xd3c35f84c10986 0x61435d41b98d72)) (q (w 0x12a435e8ae7098e 0x2a44c08268977b 0xbc410c859d0a0a 0x2ecc5da82050ade) (w 0x216a4c0c4e91356 0xeac5d9c5630a06 0x1ae45de84e3131e 0x13925dec4e91356)))) (q (q (q (w 0x1fdc0c8834d068e 0x159413483ab1356 0x167428280a90ace 0x26045de8bb50372) (w 0x1b1427486930d72 0x16345dc41918466 0xb1c5da821d0d7e 0x141420b85668373)) (q (w 0x1b1410c821d0b3a 0x140453542698466 0x105c2c682050ace 0xbc40dc82690d7e) (w 0x6e611986c50d26 0x9a635c8bb309c5 0x9a4259890d0851 0x9a611986c50d72))) (q (q (w 0x9a41d58561131d 0x9a611986c50d72 0x1a4a4c0c5510d69 0x1afc2c682c71772) (w 0x382134c1b904d2 0x2b1407780f1014a 0x2b9c56d87f70056 0x12cc25483250b3a)) (q (w 0x159c2b485030a0a 0x1ae411986c5069e 0x38611986c5082e 0x1dcc2a8858d1749) (w 0x9a407086bf0d6a 0x38634981910372 0x2220c8c58b10c9 0xb345dc41b98032)))))) (q (q (q (q (q (w 0x15445d242698c1e 0x2e7c2c58830869f 0xb342748693116e 0x38634980e10c1e) (w 0x18ac0ce83170d25 0x131c35e40e181c2 0x1aec26186bf152e 0x167218bc1850342)) (q (w 0x109a337cbb50cde 0x2b3436149ab822a 0x152c5d24acd8b16 0x1e2e3c586c495b7) (w 0x207a5d9c4c70d75 0x8cc3c5481f8f36 0x8d407086c08f17 0x38633f8693045e))) (q (q (w 0x67414482f104dd 0x1e2c2f9867f0c56 0x1fa2070c69301c2 0x86c337447b88f6) (w 0xce4070466f842e 0xcdc2c040e18c56 0x19fc11a86c105e2 0x1ad43c686930aa2)) (q (w 0x2e9c11986c501c2 0xcde33f869305e2 0x1d945da80a5024d 0x7ec039806d062e) (w 0xabc07981b103fe 0x1ad42a882f10562 0x38419b89910d8a 0x1d9a157c6930466)))) (q (q (q (w 0xac609c813b0186 0x15443c682af0b01 0x1b1434982f10d6a 0x1a4c1788ba70466) (w 0xfb421442af8cfe 0x1b0c35f83179342 0xcde35c858b0b1a 0x2a60548b7d024d)) (q (w 0x2a42f98289060d 0x2ed42ce854b046a 0x19bc10b821b0d82 0x174c19b82f1040a) (w 0x23645c340a99256 0x211409d4137826e 0x174c0338b270cdf 0xcdc15780a91256))) (q (q (w 0x19fc11986c501c2 0x40c3b240a98d26 0x236409b82b100da 0xbc4427413781c2) (w 0xabe2f98289066e 0x4f2158c9790851 0x40c5cd43378cde 0x49a337c139027a)) (q (w 0x1d9433781030122 0xabc19b807300da 0xb1c070867f026e 0x4aa048c6930152) (w 0x10ac1c58081077e 0x174c35c81278852 0x174c03383371256 0x2a416380911256))))) (q (q (q (q (w 0x298c2e9409181c2 0x4de17888048153 0x814349809111e1 0xfbc1c542af959a) (w 0x174c19bc4290856 0x38435c82af1256 0xa240a78304855f 0xbc410282af0be6)) (q (w 0x24430782cd0cfe 0x8543b742af8d26 0xbac0b681948cdf 0xbae0ee8ae7158a) (w 0x9a6349809104d1 0x1b042a5823511c9 0x183c166867f04d2 0x1382134c6930122))) (q (q (w 0xbaa298c55f0a62 0x144c298856310de 0x141c2998ae885d7 0x1b0c35f82eb0ace) (w 0x1b1435c858b0b1a 0xabe15780910466 0x53c2e983370be5 0x1ae415782691256)) (q (w 0x246048860f01c2 0x2c22134c23516b1 0xe8409d80970eb2 0x1b1435c8787164e) (w 0x38403380910466 0xabe263898481c3 0x24411984170d89 0x81407080a885d7)))) (q (q (q (w 0x2a634982eb0c1e 0x1e6c0708b650ba5 0xbac30782cd05e2 0x197c35e45318d26) (w 0x11ec33786be8a67 0x183c0a882cd0d72 0x1e1c20780e10ba6 0x1ae417580a90a62)) (q (w 0x24411986c50d26 0x1b0c57186be8153 0x1ae4054858b0b1a 0x24604882330d8a) (w 0x1b0c59c8ae50855 0x1b041c986c50b0e 0x1afc35d85190a26 0x2a633484c50996))) (q (q (w 0xe943dc84d30859 0x83410586bf0ba6 0x129c070c6b9040a 0x1a4c04886c50cd2) (w 0xdb419242338f36 0x11ee27187f705d7 0xe943dc89a1085a 0x81410584d38ba6)) (q (w 0x5fc31086bf094e 0x1af40d986c50d72 0x1ee417589a08a63 0x174c4d283a509c6) (w 0x814106820b0d7e 0x8cc29886bb094e 0x19a433f86b90f36 0x8ce34980910d8a))))))) (q (q (q (q (q (q (w 0x183a298c2f103d5 0x102454285d30e7a 0x1d6c35f83f70d72 0xa242f983f71242) (w 0x19fc07086c5094e 0xdbc01784e68abf 0x10ac45f83f706da 0x1afc2e983a5085a)) (q (w 0x1ae4102820d0416 0x14c40bf882c805f 0x157c35e81b3005e 0xb3c05482330a4e) (w 0x1b1404886690cfe 0x132c5c440a98d26 0xdbe0f1886c8467 0x10b205ec0bd0b1d))) (q (q (w 0x105408a8531917e 0x8c6118855f8822 0x10ac2168415117d 0x1886283885a8b1f) (w 0x602c80570001 0x2e9202bc4a909c5 0x19be26580598b16 0x174c39ec3a500ad)) (q (w 0x814106820b0d7e 0xbc435e83070ecf 0xd2c3c3478b8b16 0x144216842b010e) (w 0x174c1d2887b0d72 0x814106820b0d7e 0xbc43c581b3060e 0x1afa0d9c66f0b16)))) (q (q (q (w 0x7ac35c820d1342 0xaac36085670a06 0x5fc26582f1046a 0xb343078417058e) (w 0xe9421541b38366 0x5fc0d9872283d7 0x6cc11a88188367 0x19a405486c30f36)) (q (w 0xaae349867f0122 0x1e2a337c2f1060d 0x1e6c17882ab14ea 0x24433480a90d86) (w 0x13c4360478b8d26 0x16542cd81770a32 0x191c35b872302f6 0x6cc2b384fd0d76))) (q (q (w 0x25a435f4177882e 0x105c2b4417b882e 0x13f60ce862a8367 0xfec1df81df0975) (w 0x237c2148369121a 0x5ec26681b30856 0x5dc20b84890d72 0xb34164860f0556)) (q (w 0x1e6c3c582c70596 0x244334867f0d26 0x11ea0bbc6c30152 0xf6c213417b8776) (w 0x13ec04f8ac88367 0xaae1c984e483bf 0x54c31183a50ba5 0x5da182c3050d72))))) (q (q (q (q (w 0x1424057447b8a22 0xdac1b481290ad6 0x22fc1fb83ed155e 0x183c20b858f0852) (w 0x2be35c82c7059a 0x4a61fb8aef126d 0x1afc09483050be5 0xbc435c866f0b1a)) (q (w 0xbe0578669005e 0xfdc214841711c9 0x2bc01782890be6 0x1a4c23d86c1046a) (w 0x5dc05480910cfe 0x1474017c6931302 0x7440ed849a8123 0x2be1ce87c48153))) (q (q (w 0x4a611182210b39 0x5de130825d0ac9 0xba130c98f15bd 0x1cac35f43059656) (w 0xe761d1889886d3 0x8aa23dc521005d 0xe8c272422b893e 0x11bc26a43a388ee)) (q (w 0x1d6a23bc6c30d76 0xa542f984bb921a 0x1ae41c9892f120e 0x1b1434982cf05e2) (w 0x161c2a282f10b32 0x14cc35d86930d8a 0x161c2a282f10d76 0x148436186930d8a)))) (q (q (q (w 0x2e143b94533805e 0xc2414a85f30b33 0x1a4c167858705e2 0x14cc362802f0d86) (w 0x38418545338cd2 0x1a4c16782f10b0e 0x134a070c5330d8a 0x247c4b286bf040a)) (q (w 0xb3c2a286b90942 0x24436080e10d7a 0x1a4c36286c30a66 0x38628b802e8123) (w 0xbc415740918122 0x128653e88b4855f 0x1afc25483931751 0x261417e84c300a2))) (q (q (w 0x1aec35a82f10d72 0xa543c285f289a7 0x162c17886b9061a 0x1afc25488bc8a67) (w 0x134a2cdc6bb0986 0x24428e86c10a42 0xbc34986c30b16 0x148432f86ba89a7)) (q (w 0x1a4c2a8864785e2 0x1ad426986bd005e 0x219a269c6c30b16 0x130c2cd86bf060a) (w 0xbc29086bb10ea 0xbc4269862b0b02 0x1b042a586c30b16 0xbc04886930a3a)))))) (q (q (q (q (q (w 0xbc3238692860b 0x152c361858b0d7a 0x147418286930d82 0x1d9c2994305805e) (w 0xc1433486c30122 0x154402c44d38d26 0xc9202cc6930992 0x16435e453388fe)) (q (w 0xc1433486c309a6 0x15aa02cc0e10d6a 0x183c20b82b11172 0xc24070c2c7059a) (w 0xbc42cc85f3052a 0xbc36185710d26 0x29ea158c09100b2 0xe4c2718305840a))) (q (q (w 0x16435a878d01c2 0x29ea269c6930122 0x38426986bf041a 0x24434986b50f1a) (w 0x386158866900b2 0xe4c45887a706b5 0x174a158c4a90966 0xac435f88a5151a)) (q (w 0xa54070802f0d72 0x1ad43b9878d0be6 0xac6361809100b2 0xcfc16683050e9d) (w 0x105c3c3840f0c1e 0x12cc1c9895512d2 0x19a41b486b90952 0x1e342f982950562)))) (q (q (q (w 0x24434982f10d6a 0x38436180590ae2 0x10a202cc02f0a2e 0x10ac1cd8091917e) (w 0x3841d0878681c3 0x274c41a42b18c46 0x1b14167826b0d86 0x10ac01784070d26)) (q (w 0x225c4e443058726 0xc1445f836d06c2 0x1ae43ad83930856 0xda60a985f2860b) (w 0x10a44d085d307de 0x20ca1cdc6b903d6 0xbc34982cf13a6 0x104442d858e89a7))) (q (q (w 0x53c3ac85f28b33 0x105c3c3860f073e 0x16418286b90736 0x4140a7860e860b) (w 0x4ec19b84bd0be6 0x24ac51a85d3027a 0xe6e19c862b0d72 0xe142c6847b08ed)) (q (w 0x1641cd86690856 0xe7e18286bf005e 0x3841fb83690ba5 0x1641cf84290d72) (w 0xbc1cd8669041a 0x38618286bf00b2 0x145c361840709a5 0xc16362802f01c2))))) (q (q (q (q (w 0x1d62072c0e50105 0x17cc2e9839b8742 0x1e1c307814f02a2 0x1ae418280e1082e) (w 0x544307405980b2 0x186c27f861e81c3 0x1ce43f986e8860b 0x11de1458308873f)) (q (w 0x11ee2a085430d99 0x8e2269c53f0da1 0x8bc391459b8b4e 0x191e10588648b4f) (w 0x27ba32fc1bd1339 0x11e458a466f816a 0xb140e982ee8d27 0xc4c1e946b78582))) (q (q (w 0x23c2cd46e9861e 0x82c0f6408f82ae 0x1ce603b8aca8b37 0xa9631a85190549) (w 0x2232238c3db08e1 0x150c269474f80e2 0x1d9e2e4868e89a7 0x1b523c5c1bf16c5)) (q (w 0x80a3d3c7030a92 0x130436747c580ee 0xd361a6802c8fe7 0x1392269c4d30f4d) (w 0x1e9e1cb847d0446 0x1fde42989fd0bd9 0xf240ce80bb0bcd 0x86c0c08200900b)))) (q (q (q (w 0x1f9600587e49067 0x20da41ac4af1755 0x2c08848378362 0x153437a4845801a) (w 0x272c24a484f8a92 0x21b6265887e90a7 0x1caa43dc28b0fa1 0x88c02b487f8516)) (q (w 0x27e415f48a5872e 0x221e37188869173 0x23962f0828b0b99 0x23c618583090416) (w 0x248604983c50161 0x24ae30c82db0dfd 0x1b3a4b2c0390221 0xb124bcc61901f2))) (q (q (w 0x1b024c0c74b0fca 0xb4c18449858a7e 0x189423b863885a7 0x13ce2ba84f29323) (w 0x2d124cecaf50c61 0x151436a42e985d2 0xbf40f2891e9397 0x1a0217ec5510b02)) (q (w 0x7b24fcc6b50182 0x14452049fd8362 0x1b342a386d0946b 0x42c5c9484f909e) (w 0x29ee0018b4a94eb 0x29f6003800d15e5 0x272a025c04b0249 0xf6c4f749cb8aa2)))))))))) (q (q (q (q (q (w 0x21fe2c5887e950b 0x1a4a4bbc9770581 0x161c17e46938446 0x9c07342fd85ee) (w 0x18c40bf8722955f 0x1b542a686f8958b 0x23ec379447b88f6 0x27964f2868091f7)) (q (w 0x2b2637f85430d9d 0x2b2e17082dd1511 0x2cd2566c2dd0b39 0x16fa508ca110516) (w 0x2b960058007001a 0x16f2573c2f50615 0x2ba60058007001a 0x2a62579c5510c59))) (q (q (w 0x214a57ac4e103ba 0x1f92584c325095e 0x151c35e4b2b83a2 0x153c37b4b458d82) (w 0x15343694b4b8d46 0x151434e4b598dee 0x153c2a086a496c7 0x18cc2a0863a96cb)) (q (w 0x1dde4e5877696fb 0x17524e5caf30c4d 0x150c3654af38a86 0x2bce57985e2970b) (w 0x29025c3c5430d91 0x15443504b898286 0x152c3684b938a92 0x17ba5c9cb930d2a)))) (q (q (q (w 0x17fa5cdc5f50aa2 0x19ea5d3c5f50a92 0x232a5d4c6810aa2 0x1b8457448cb801a) (w 0x232e36488ca95d3 0xb0a53ec5d714f9 0x2d945b14bab820e 0x279e25489e696c7)) (q (w 0x1be25dac5210e19 0x1b525b1cb6516c6 0x12725b2c6a50202 0x1c5a84bb98386) (w 0x13ac34f4b518016 0x2ef623c8a9889d7 0x1272572c61315c9 0x4143ce4bbf96b6))) (q (q (w 0x1fe008807e8f3b 0x2cb2133c2671241 0x3342d0492180f2 0x201613588048b43) (w 0x2692494c2f11251 0x97424549a5863a 0x26c619089b08917 0x2db2596c0991681)) (q (w 0xbd43874b4185e6 0x1fc658987f08e1f 0x2bf2286c1710a19 0x110c1a94afd821a) (w 0x110e17a864686a7 0x2dc2323c2ff10d9 0xbfc43f486d8296 0x2db617a830690ff))))) (q (q (q (w 0x21925b8c5830a55 0xc6c5bf4bc185e6 0x2646062899096ff 0x2bba498c53f1261) (w 0xc045974aef863a 0x22161788884965f 0x2f02221c58b0885 0x2c4c0bd4bc18b16)) (q (w 0x35c069815c82f7 0x2f160ea87e49787 0x2f1e2e785510ba9 0x2f2621687b907f5) (w 0x2d0a5e5c0d710bd 0x3ec30f4b4385a2 0x95c0c98280979b 0x95e0a385c48327))) (w 0x95a489c9130bcd 0x12bc9130282 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,122406174417886809864421391),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(10,569517707961641409315949715604),(13,13960298631),(18,6789163014883785252999),(23,117660227911766),(27,111611974123661),(29,13960044683),(30,42041866001037499677377997790921711816),(37,8117490716677812420753),(38,66498447197157976588845200),(43,1139543212648169648),(44,14362820694),(63,114910240563337),(66,778327),(68,1049465169229701254),(71,282270278373146871828672757766),(72,136904500281548),(84,129206173704365),(86,65289853400927223210492040),(87,1085492868750647441),(94,117570471175457090184601610),(98,10603716638),(99,968367938397724810),(111,963870386017198219),(112,963856087935885329),(114,65591900248762061748813964),(137,102265185861787),(138,15302557905),(144,121508115734677),(147,8412706192895549612177),(148,8892294512816187121750),(155,517946946456313882),(170,10994736874783114616842),(173,91819019944070),(174,94018043199622),(175,98416089710726),(176,124804368777350),(177,14905419600110310195234),(178,92918531571846),(179,95117554827398),(180,99515601338502),(187,139104060121269),(189,1085489020795486384),(193,792729753027199111),(199,119309226336310),(200,544969643463671840),(201,57128534202868602909147270),(202,1035927981128999046),(203,1035927981531652230),(206,963870386016215063),(217,14765654105),(218,1486246156249423882),(220,1049465169229701263),(226,837765199746654346),(227,1053937981860438154),(228,1053944578930204810),(239,9003105606939358675099),(245,16175038609),(246,495422350444281870),(247,4612231017210057261081),(248,33249260347934903093248014),(251,9187564045425740382425),(259,14905419600110645796898),(276,131953275027600),(277,1067419639724433455),(280,16711975069),(281,1094492364644991023),(284,11289920815357093109778),(289,594258976039088327015111786526),(290,9003105586046356021395),(291,837769598330101906),(292,1089973376620331187),(293,1089971177462849682),(294,1089973376486105234),(297,37178785752499914044407826),(299,5829873772406635765791),(304,9335137998564903846064),(305,66498742214450520209424524),(306,76473708765686172980248776),(307,134700644655253),(308,4501523500931586908186),(315,74959230550247482564509726),(336,1058472370631721099),(337,1049465171377447046),(338,1094506661450473502),(339,4464630029828476837910),(341,16175136944),(343,4722884455657577889851),(344,139104932888721),(345,549472143847800858),(361,4722645736836424794141),(372,1139543211641249949),(373,1067478470845169864),(380,95663820357678),(381,96217939026059),(382,37782400260703023943385119),(385,4058499894839288782862),(386,9298248970029465772060),(395,136905372762332),(408,1085463728604979342),(411,125359090770065),(412,117653515804703),(413,132506990485703),(416,1035947225669755014),(417,139104395927753),(422,1049431081818857606),(423,576521231751929915),(425,277331515939561726010775109666),(427,136905372827849),(434,1135037413930541228),(436,963853888912629777),(439,34760712756848120325087279),(444,124807925784691),(453,125358554357905),(456,1058448728514674830),(461,13490135185),(462,1085497268072161425),(463,131957100691567),(465,1085494517279621265),(469,1139536064882999453),(472,121510397894802),(474,129207784546474),(475,119311374639250),(485,4722875422616041291807),(496,1026940026482163865),(500,16979796058),(508,1121521666105114777),(516,1769617),(517,125354862911633),(525,1139540462862213293),(527,7674363499203963584599),(529,544983389170819097),(538,194621209395299),(539,16242262243),(540,1094504467595583690),(541,15705358563),(542,1859799),(543,136355079839911),(544,130307833077937),(545,544965794635972625),(546,752184154858643506),(552,544997684231815238),(554,4464621033075656671270),(560,8892380109248801398926),(563,5111761502976456159723668949491854),(564,109413622153383),(568,977328953398583327),(569,102815008792726),(571,4722911452513444487200),(573,16913350779),(576,1117024664621465768),(577,1080992019110232232),(578,1117020816129196200),(579,1117024664621220008),(581,1139542662825058485),(582,5111781311226231937892171847663784),(583,1026939476323311761),(592,614091105974093065720967069838),(593,1058448728715903115),(594,918844286824349742),(595,68723436617776),(603,1139531665762648237),(604,1040418383730794526),(605,132506453639321),(606,824246153117778006),(607,9298240006267967209642),(615,4612194985665668907088),(616,121506236194840),(617,16913416315),(618,4722875446807511826479),(619,9335174030106943537182),(629,131953878589552),(631,4501528034770401583191),(633,4280162600086766542898),(638,7896026205551489368087),(646,9335169527061702738093),(647,1117027414004367540),(660,4612231017211802476632),(663,1139513522210095258),(664,136904500183244),(665,8892380107599735521449),(667,1085496717980573866),(668,626472622208523650349258932396),(682,4612231017211802509404),(684,563017031415988284),(685,136904500256977),(687,136904500289693),(711,136904500183197),(712,1035945575596540038),(713,2312442300355490579888528234397714),(714,14315123789751604543522),(715,15089999657227509891106),(716,1121528813669032093),(717,495421800352718862),(718,963869287847886934),(719,3285347),(720,968361341193633816),(721,2711851),(723,98414411309094),(724,80273610948675),(725,125358822367377),(726,9335151511563212128460),(727,125359091294423),(728,16175038680),(729,711649014735487006),(730,1035908187906162790),(731,1089951383434608754),(733,106994436563929452900040754),(734,1080944184179867760),(735,702641815480746012),(736,1116972981198831736),(740,391843406298734618),(741,9187537019978477371592),(756,684627416971264024),(771,1053922586415644778),(784,9335174032310597877969),(785,139104932888784),(798,1974485),(799,819735405792378934),(801,837768498281513018),(802,1053961623776624841),(803,463901001410535438),(804,16980418748),(806,80273610948698),(807,7822338331537795268742),(809,8633918500242373894287),(811,1745107),(813,139103523438792),(814,626472622171585122908373622984),(815,846779546028187787),(816,1135006073687965820),(823,680106771759169623),(824,563016478035976224),(825,12416393279),(841,132506654679185),(859,9298001285247925452954),(884,51682885525526),(899,131953073455153),(900,125359158403281),(901,13557637262),(902,131956831797359),(903,576491541783379985),(904,409860003831472150),(905,6420237140058287759494),(906,129206374768782),(907,4722875423716156899345),(908,4722911482203815600216),(909,12215238719),(910,4722861930511809888315),(911,423355959239426062),(912,4722915984153504366654),(913,66524144877606),(914,810742502202212376),(915,111063963394187),(916,7711315545692685795376),(917,4722875423716157022240),(918,1080949679992578107),(919,1053941280395296874),(920,8670739917045080899614),(921,10671562887),(922,15704998011),(923,12214329398),(924,127005405601927),(925,391843406298734606),(926,1139543212647907473),(927,102266259095598),(928,1094477525801844870),(929,13288743054),(930,968374535870169230),(931,5111781311226121239412233716981960),(932,5111781311226121239412233716990152),(933,1026919683100868776),(934,842270998598623371),(935,96218677321867),(936,1139543212648366288),(937,16175169768),(938,1139543212648317130),(939,576493740873744415),(940,13960290457),(941,1974488),(942,1139513522008596634),(943,118208171548814),(944,118208171557017),(945,11745353882),(946,963850593868234838),(947,76169041809058652980764698),(948,968361341327933576),(949,11745353878),(950,12550848575),(951,576493741612072992),(952,16175005897),(953,14362591327),(954,86869673861150),(955,16912957563),(956,707150362641645626),(957,138552827412575),(958,76171477310752275358351477),(959,16980410584),(960,127008023118026),(961,1802445),(962,16980410521),(963,139103523545288),(964,138554572284028),(965,8670811983992216232071),(966,1139528363737342043),(967,1139537714620375239),(968,4722861937658837033022),(969,7895922616162386493526),(970,117659958763574),(971,15369683039),(972,16980418780),(973,1117010367546572857),(974,10671595659),(975,12550660235),(976,96768768688287),(977,4722929496602459209788),(978,3357699264821437128733),(979,136905372278929),(980,96217939001483),(981,87421510426771),(982,102815008759955),(983,842260551895662682),(984,1058448728581857446),(985,788217356300238987),(986,842269348257251467),(987,138553297805468),(988,1745104),(989,1062978718233223343),(990,96217939001494),(991,842269899086766219),(992,4612194985665601798224),(993,1134993976173994014),(994,96218677297287),(995,118211460276366),(996,138552491868272),(997,13758750879),(998,1026937277233299654),(999,1085489020191482032),(1000,391843957598208031),(1001,1080992564033478686),(1002,1040432130981970062),(1003,1035891143059628115),(1004,1089997560506671187),(1005,138548934582331),(1006,563013182722654270),(1007,1035930179346415677),(1008,1089973374874959933),(1009,70730646913614396272500936),(1010,1026919682631098536),(1011,136350046027871),(1012,1085495068847669424),(1013,128658296397871),(1014,116560246309013),(1015,96768768688267),(1016,9150670557827942449320),(1017,131948845293658),(1018,846779546565255338),(1019,136351656902713),(1020,131957100232815),(1021,1135039063399211180),(1022,563016481593032760),(1023,127007552815239),(1024,562984042040131613),(1025,1053937981860438171),(1026,711652309847171095),(1027,1053951176201199754),(1028,128656149168266),(1029,10671472663),(1030,136351858475181),(1031,102265051635847),(1032,833263249520951440),(1033,1035927975893524519),(1034,131949046661206),(1035,1135037413930401964),(1036,7651246166),(1037,102816753819802),(1038,8633918497494601515146),(1039,614088687310567357556127072342),(1040,6899798441129872670736),(1041,1085495067169652879),(1042,9298275992726473170974),(1043,752161617823416390),(1044,85765866643483),(1045,136354944974934),(1046,8053899350),(1047,16710942806),(1048,8053997654),(1049,824254950418817166),(1050,139103993176234),(1051,6309281903255692124174),(1052,806178421851078678),(1053,563012083009675293),(1054,114359343890567),(1055,4612235524110098776114),(1056,4464503913093844484121),(1057,127007552954503),(1058,68915413320611903885770907),(1059,8633913992245169733770),(1060,614082943732089349876553842720),(1061,797207506949996576),(1062,851250702478409760),(1063,16242262139),(1064,8486322025257252348046),(1065,8707921674062834335944),(1066,851278747542053002),(1067,3800308533151081553942),(1068,4722911482202137485337),(1069,132506453704913),(1070,16242229475),(1071,10671538311),(1072,129207784136843),(1073,8670987630975357599883),(1074,4722911452513108885536),(1075,1139543212648317098),(1076,100616991817774),(1077,1058448728581857422),(1078,423364205576634385),(1079,1139544862318485724),(1080,4501523521823851372599),(1081,2040035),(1082,1859767),(1083,94569476907158),(1084,34156212967058508525740046),(1085,544983387359035423),(1086,1117027414004408500),(1087,544997681010171936),(1088,252231819058208793),(1089,544965794837291033),(1090,517946396499173398),(1091,1089970077414260850),(1092,139104060407989),(1093,103915594293390),(1094,96218677321870),(1095,14497259677),(1096,8633913992245169840270),(1097,132504641192071),(1098,1058442130840871051),(1099,1121528814205984976),(1100,1085497268072218825),(1101,851250702478344224),(1102,118210050646163),(1103,824254950485901447),(1104,87420973473838),(1105,4058499894839288782865),(1106,1139543212647850129),(1107,4464621029226829250616),(1108,131951059410991),(1109,91819892490375),(1110,4722875423716425334801),(1111,1026942225639629000),(1112,114362766712991),(1113,1080963428250878096),(1114,74962293209726508034818248),(1115,1094492369409720377),(1116,465521978620906287563681423374),(1117,125358889951436),(1118,16175169712),(1119,136904500256972),(1120,8412526042313250930856),(1121,4612235524110098907218),(1122,125358755676364),(1123,252231819058208790),(1124,13557424273),(1125,98967590600794),(1126,111063963394207),(1127,16174891206),(1128,963850593868234847),(1129,1103452285570842680),(1130,87421510361227),(1131,136353804820632),(1132,96217938993287),(1133,87421577486478),(1134,1094477526070542490),(1135,1802441),(1136,139104060383445),(1137,128655343706227),(1138,1116992772810154000),(1139,792729753094414482),(1140,117659421892654),(1141,117657945497624),(1142,4612194984015528943645),(1143,131955757547615),(1144,614073270923579870046956412960),(1145,67623992098848),(1146,1035945575999684808),(1147,36875705900513246224801823),(1148,6715263390866586460175),(1149,131957099815024),(1150,3210012709596625584153),(1151,133056142303399),(1152,4612235507613666000927),(1153,13758603409),(1154,36876480672772091640733722),(1155,544969643799281696),(1156,549501284328915006),(1157,3468402267055859392541),(1158,125358889861273),(1159,76171219020335037466517712),(1160,134702725243050),(1161,5829873772406635765784),(1162,13959913611),(1163,139103993348301),(1164,114362498146449),(1165,783709904019308590),(1166,1139547611231781084),(1167,68723436552224),(1168,96217066496030),(1169,72846340947973834312122568),(1170,87421510402187),(1171,15906570445),(1172,562999985160208413),(1173,1135039057962598461),(1174,4722929493302515032126),(1175,1058472370632261837),(1176,4612203994514325225534),(1177,544969643799085081),(1178,4722884457306241327166),(1179,139103523504328),(1180,4722911482202070376473),(1181,8671005667916473073864),(1182,4501523517975896342554),(1183,576490992094674969),(1184,16174891143),(1185,4722911475605067718681),(1186,4722875449008146145360),(1187,109412078436487),(1188,83568655515672),(1189,12013789331),(1190,76473265944687082157654098),(1191,139104530301141),(1192,16980582628),(1193,1053969320827814092),(1194,128656820764870),(1195,9298244509318241714380),(1196,626472924366164552817562976456),(1197,846779546229530781),(1198,4722645739035045396497),(1199,72846488431803294082859040),(1200,1085496714558021774),(1201,391847254522282009),(1202,711654513434574991),(1203,626470506182420868841535291536),(1204,1974492),(1205,4612203982418153299997),(1206,4722911482203211227161),(1207,563016481593057309),(1208,6752292044734167334958),(1209,1139544860908806301),(1210,9298240006267967611082),(1211,56826413405859704702500895),(1212,1080949679992332315),(1213,846779545692659851),(1214,87421443252359),(1215,4722884457307113766974),(1216,8412557569709464420506),(1217,4381495706021261461097490666356870),(1218,1089988765957447766),(1219,4464621024824554364945),(1220,1085496718383251629),(1221,562999986703556637),(1222,1139543212648267957),(1223,132506990485680),(1224,74960116142588953004081182),(1225,7674768884196946591880),(1226,1089975025887764626),(1227,73146911988722182323912850),(1228,8929066404872709161106),(1229,1139543212648243401),(1230,86869069840414),(1231,1058449279075721355),(1232,132506453770452),(1233,76171182131347189529133243),(1234,1135039612953878729),(1235,139104396075209),(1236,9335169527061703000269),(1237,125359091286228),(1238,9150548930945954291766),(1239,132506923581645),(1240,1085496718383546573),(1241,1139539913106481325),(1242,1139547609687875765),(1243,8929070911221921120426),(1244,797232803033186448),(1245,117109666349102),(1246,9335137998015416795348),(1247,1139544862049927341),(1248,1139544862318100653),(1249,10671571089),(1250,846779546095444138),(1251,1117024664621293736),(1252,1035947225669828810),(1253,102265185591326),(1254,4722884455657577889854),(1255,15235178663),(1256,64383048328715367900954771),(1257,563016481593065532),(1258,129206576070795),(1259,1085495067505434827),(1260,129206576586950),(1261,9335137998015148269772),(1262,13288857739),(1263,1053960524264997065),(1264,9298244509318241714379),(1265,1094477525197996179),(1266,128655075270710),(1267,76473450479738993033724076),(1268,1067478470241165512),(1269,846779546565165203),(1270,114362699333767),(1271,517963990832963606),(1272,114911179833398),(1273,1062978718233125003),(1274,100615985512595),(1275,846779546028163211),(1276,963870381855465495),(1277,102815008792718),(1278,770176012641493006),(1279,1058448728716075162),(1280,52896777140706607632973856),(1281,4722875423716425457696),(1282,9335169527061300076717),(1283,1058448728581857425),(1284,125359158263965),(1285,1026939476256555165),(1286,4722645739035112497181),(1287,102816485294234),(1288,9150404814659709632569),(1289,139104060350652),(1290,1121528814205870288),(1291,1049465718582927530),(1292,792729752825897095),(1293,1058449279075868826),(1294,8486322025257252274310),(1295,125359158403214),(1296,846779546095444141),(1297,1139544860908757171),(1298,1040440927074992270),(1299,1139544860908757149),(1300,114362498277535),(1301,614092012926716688527107997874),(1302,896312544523829383),(1303,6899902026121131114550),(1304,1802385),(1305,1094478076094660755),(1306,5276178666734030675997),(1307,96768768655505),(1308,1049453075944235176),(1309,1040428282691272873),(1310,103366643761299),(1311,1085497266528559277),(1312,3357586662186302021646),(1313,118211459817607),(1314,132504708784326),(1315,1103514961828012178),(1316,103366643671197),(1317,36876296263881447094837295),(1318,4722645739035582267417),(1319,1135011021960085660),(1320,1135011021960126620),(1321,98416425255046),(1322,8929066404873044705419),(1323,752135226322731030),(1324,788210208669253766),(1325,716156462922023002),(1326,968361341193633882),(1327,1026942225639669902),(1328,118208171458695),(1329,576493191117905937),(1330,508958988453486609),(1331,7489927593560938135594),(1332,963853886832238615),(1333,614082943732089349876553744416),(1334,12215107647),(1335,508936997617008665),(1336,15369633904),(1337,797207511177846816),(1338,7896048723000072126550),(1339,4169459590705384341518),(1340,716156463526002742),(1341,86871888846983),(1342,810742502202146832),(1343,1135039612953632910),(1344,125359158395037),(1345,15302590621),(1346,977344347165614102),(1347,716156463526002778),(1348,810742502202261534),(1349,125359158329486),(1350,15302123665),(1351,62125561430030),(1352,963870935705796703),(1353,9335169527061367193780),(1354,846779546699489450),(1355,1139543212648366256),(1356,9298244509318241452204),(1357,842260551761551502),(1358,118208171581587),(1359,102816753819818),(1360,101716571013289),(1361,76473487157030168680571050),(1362,6862977020473640075402),(1363,1139539913509134509),(1364,1139539913509036205),(1365,788217356300238983),(1366,842269349196808334),(1367,6789163011584847675537),(1368,9298248963432396005392),(1369,1139513522210095274),(1370,963870387493060671),(1371,1139547611231781052),(1372,806231754809622662),(1373,16913080476),(1374,1058470170803527855),(1375,62126165450784),(1376,91819892392071),(1377,8670811983991746445447),(1378,69519064343934264601337886),(1379,623994626140594960057253593254),(1380,138554572234864),(1381,6973711525362110013470),(1382,64684505060910222651138134),(1383,96768768532615),(1384,8892141388779454971934),(1385,711654509138894875),(1386,1085496717980590253),(1387,138549069307934),(1388,995405479415865374),(1389,576523981604765755),(1390,133051511169054),(1391,1139540463399272636),(1392,1139547610761617589),(1393,1139547611097497821),(1394,810742502202245148),(1395,576493740873867296),(1396,1080962878159519856),(1397,9298240006267967250602),(1398,941344690761965702),(1399,16174882969),(1400,1139544862318485692),(1401,138548129783824),(1402,9298244509318241558704),(1403,128104850071694),(1404,128656350494858),(1405,9298280541963685331113),(1406,6899906538517657018515),(1407,117659958689855),(1408,9335156008563756302517),(1409,4612235524109763330110),(1410,563017031415988253),(1411,72846488431799445792161824),(1412,9335110972568959090888),(1413,128106460790951),(1414,1035926881885814886),(1415,130305752514731),(1416,1049465170437791912),(1417,16175112368),(1418,132506721845393),(1419,100615985537171),(1420,70730646913609444308893830),(1421,579425459516180490733518667910),(1422,8486466138244425801862),(1423,62869382044766838754787354),(1424,1026940026012393672),(1425,100615985512601),(1426,132504641331335),(1427,96217938968721),(1428,6752296548333794738314),(1429,1026919682966642856),(1430,103366643605651),(1431,391843957598109727),(1432,114360954577031),(1433,564555066033151200969620537478),(1434,1116991675178483832),(1435,824246153319178382),(1436,9298249001915302977622),(1437,119311441723594),(1438,711654513434615946),(1439,1058442681200779430),(1440,576493741343498265),(1441,4612231017210325721117),(1442,1089999767046414422),(1443,1026942225639727261),(1444,1135043461781430389),(1445,1117021362931589240),(1446,124806650757288),(1447,8412557571359201657000),(1448,1026919682631073959),(1449,4501523526773063172146),(1450,9298249016208954138736),(1451,1116978477884440669),(1452,136355146326136),(1453,7490224873471770607772),(1454,513440046414766103),(1455,1058449279075877039),(1456,129207784259723),(1457,138554170097787),(1458,1135009369000501275),(1459,1094478076094898346),(1460,4722875423716425531439),(1461,36573806464468972835561497),(1462,576493741410746415),(1463,1103514963841310900),(1464,563016481660272696),(1465,1294399),(1466,1080965627274182828),(1467,16644964481),(1468,1035914785915191329),(1469,9150688561780017922200),(1470,1135035759562022942),(1471,125357815750791),(1472,644064778452729887),(1473,623994927707701334441653354552),(1474,126452226809958),(1475,15368953979),(1476,3357586661636411891726),(1477,8744598960837414461610),(1478,842269348257308817),(1479,846779546430816403),(1480,102815008792721),(1481,16241868923),(1482,563016477834666016),(1483,96217939001489),(1484,87421711687819),(1485,102264782938136),(1486,97315168149536),(1487,576493741612138528),(1488,68723436617760),(1489,8892294512816187367510),(1490,576527829895462971),(1491,133051108515864),(1492,102266796204086),(1493,846779545692659869),(1494,132506923409578),(1495,963839045975851037),(1496,125358889902233),(1497,1035945569489346646),(1498,131953677680751),(1499,601703543339235547127562600480),(1500,1058470170803527819),(1501,9335137998015349260457),(1502,76171219020334484220641449),(1503,71032730677460326423969948),(1504,66524144861216),(1505,824252750724522122),(1506,1067478468093370536),(1507,102264246067216),(1508,1117010369292337304),(1509,12282224775),(1510,9297861642867312123931)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568015,get4 s2568015 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568015 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f3e21483ef1341 0x1e1c3bf81150c89 0x19145e44bd1881e 0x1a9a322c8d7085a) (w 0x77425f48d78dd2 0x1af41ee85fa97a7 0x185407d86ca97ab 0x2f6615d813e97af)) (q (w 0x1bb25edc24102bd 0x1bc25eec6f5098e 0x1af25efc6f9098e 0x12343f84bb39766) (w 0x15562038554891b 0x3c2150c0710541 0x1a6a576c42d15da 0x185a5f0c69d098e))) (q (q (w 0x1b325f1c615098e 0x176a5f2c6cb098e 0x14fc37f4be780aa 0x11bc5864be98df6) (w 0x1df6574877d0a56 0x126c5f5c1f506fd 0x1a6c2a886ca97db 0x18140a685c697df)) (q (w 0x1a6a12bc2571226 0x1a7a489c69f0986 0x152c3514bf18a96 0x2b4c414862c97e7) (w 0x2fde0db87e497eb 0x2fe637e84c30ddd 0x2afa5fdc15d097d 0x16f42f48bfd852a)))) (q (q (q (w 0x34c57e828097ff 0x76c3fd4afd8482 0x1c40ff849b06fe 0x16d23fdc1c106b2) (w 0x16f2600c5bd0986 0x292257ecafd0f6a 0x27f41624c0385ca 0xb04120815c93fb)) (q (w 0x42c3024c058586 0x41c2df4c07821e 0x17c4ea4c09821a 0x2d865b0839e80bf) (w 0x1474427885d0939 0xb12605c03f0082 0x213a606c1bf0482 0x1b43a24c0f8a3a))) (q (q (w 0x1a8c2a886d29823 0x43408785c09827 0x64e40d8192982b 0x30340df815f0589) (w 0x16d42638606981b 0x197632e8324982f 0xc6419083631169 0x197260cc95506f6)) (q (w 0x7ea60dc31f0712 0x279a60ec21d0302 0x301260fc86703a6 0x96c51149f793ee) (w 0x26164c286c484b7 0x18ca511c96f17c5 0x16425f1c631098e 0x17a610c0410072))))) (q (q (q (q (w 0x68c5fb405f872e 0x217a5fbc2010406 0x2a4600187731522 0x308e36584210c61) (w 0x309636a84210c75 0x309e31784210d91 0x2962548c5231521 0x6f41624a5980f2)) (q (w 0x1b3c21086349853 0x17d421085e69857 0x30be3c38426985b 0x90e31882430c6d) (w 0x14a412184210da1 0x18ca121cc2b1846 0x18da294c6cd0842 0x1dca618c6d10842))) (q (q (w 0x2d2438c4c338a46 0x308409d47198ae2 0x2d26619806f1522 0x1d9409c810d00b1) (w 0x2d2404284bd1522 0x1972548c5231866 0x27825a4c3df07c6 0x1d223a3c7470892)) (q (w 0x2d224abc9570892 0x255a5a4c39307ca 0x306419488b506da 0x30d60df82249867) (w 0x30de224844b09bd 0xe4c61b8b49185d 0x275603789d4985f 0x1b82548c5211521)))) (q (q (q (w 0x1a0238cc6d90e32 0x108654886250842 0xf6c1f388591859 0x10843b985710b62) (w 0x216661887e709fe 0x216428f81b30485 0x22ea0d9c7e70ee6 0x12ac45d424386aa)) (q (w 0xf8c1218781116a 0x6cc61248598b62 0x309c45d87728367 0x14540d983870852) (w 0x22ec3bf41b38ee6 0x309c0d98c2d870e 0x13f20d9c42b0ee6 0x146c3b944fd900a))) (q (q (w 0x1b9419241b38366 0x1b92402c3e507c6 0x5d40b781730efa 0x31c4b684d08efb) (w 0x1b7423787c0818f 0x1b8437386e50db2 0xd844a9496d8af6 0xe4c3c0cc330f02)) (q (w 0x30ce61387730366 0x30cc60c83290f0d 0x147c61381b30726 0x15540d94c338ee6) (w 0x1e1c20989de8aab 0x1dcc0d98555184a 0x30922aac529184e 0xe141c38bd10f82)))))) (q (q (q (q (q (w 0x30cc615846f0aaa 0x309c0d9857b0a52 0x147c6118c310fce 0x22ec3ad45298ee6) (w 0x1dcc21e8c27135e 0x25d4457842c8aab 0x1f0661381b30f0e 0x277e23785710a55)) (q (w 0x1f041f1c3e30859 0x1dcc2948555087a 0xf6406384968f83 0x133c1ac8373093e) (w 0xee4612897509fe 0xe1421281150efe 0x1554615846f0f82 0x10f428f8c230a52))) (q (q (w 0x6cc2bd85711862 0x1f9c2108c270ee6 0xf9c4a184d0818f 0x146c06341b387b6) (w 0x31e3b985150ee6 0x1712210c1510b85 0x1b42267c14f02a6 0x13fc5aa86f51076)) (q (w 0x277c30a4305860a 0xc142ac82db1256 0xf5c3e643058aee 0x1df2294c42d0f72) (w 0xf9c268828f186e 0x1a0c4a9842d0856 0x15c429483210dca 0x196c294c51b1522)))) (q (q (q (w 0x10b40d9842a8aab 0x30bc36c86e108de 0xc84372868312a6 0x2a442b885290aaa) (w 0x1b3c20683048367 0x1792182c6190dfe 0x54c2fe44218842 0x2c142e245298bba)) (q (w 0x15562bb8ab10bc6 0x31c19980d907b1 0x1df61218b3a8ee7 0x147c14788a70db1) (w 0x1a0c61b85f715d2 0x5d40b781730dca 0x10b41ed83e70efa 0x2fea0d9c1b31522))) (q (q (w 0x6c3c947c182ce 0x1eb445780c706fe 0x10b40638bc90856 0x214548802f0f2e) (w 0xf8e1f181b38366 0x26416281b10b35 0x14408685d30272 0xe044688a8d11d2)) (q (w 0x191419e89d51452 0xf8c017842d16fe 0x31c548857b0eb2 0x6ce04281b3063a) (w 0xf621f1c5550bc1 0x5843e0432f865e 0x21c0ec804e8aab 0x1fdc186404f8106))))) (q (q (q (q (w 0x1f060a9800e8b37 0x30d23f3c2c71499 0x125c26f81a703a2 0x5ac23448a789c6) (w 0x23d2468c8470392 0x1e5c45788e98a26 0x10b421583f307ca 0x15dc58241b38366)) (q (w 0x3ac0d4807e8aef 0x31c066875f0ed2 0x1bf20d4c1b3084a 0xc160d98393060a) (w 0x133c182871707c5 0x2a442bf85710fee 0x38e07181b3072a 0xf7c45d87191009))) (q (q (w 0xe4c28f838707b6 0x54c4c343e38366 0x183c486888e8e2f 0x1e5c532883b11d6) (w 0x16f238cc0850d6a 0x10a23b4c10d021e 0xe341c388bb1412 0x1dfc18248058366)) (q (w 0x1bf414588bb100a 0xe1c54886e10d12 0x147c28d81b30726 0x38c0d484d0860b) (w 0x25b408a88050786 0xe141f18429080e 0x147c28d81b30726 0x8540a8830c81c7)))) (q (q (q (w 0x175c20b8a1115ca 0x10a40ba816f02e6 0x2a442bf85710efe 0x22ea0d4c1b3072a) (w 0xe1c0d484250f32 0x38e18280e30366 0x2a443ca828b0e31 0x23bc35e86c3070e)) (q (w 0x4541ca85d30726 0x1dec0d980850f2e 0xef43bf41a981c6 0x4540d487870b5a) (w 0xe4c1c380e30f2e 0x2872071c1b3071a 0x145407141a9837a 0x1af447686b4860b))) (q (q (w 0x183c0d9839311de 0x21407187970462 0x1e1c4ac43e3860a 0xc143cb83e30d8a) (w 0xe1c1c9838d01c6 0xc92071c1b3010a 0x2ec44243058dc2 0x134608788d487c7)) (q (w 0x36438cc075027d 0x4f406a85548f2b 0x25d43b9837506b2 0x31c21481150772) (w 0x22ec0d9839301c6 0x193a1dcc1b3070e 0x21dc1ac80d501b2 0xc8c22584bf092a))))))) (q (q (q (q (q (q (w 0x31c21e83b902e6 0xe341c9838701c6 0x21401783b98366 0x1e7c063464f9522) (w 0x174c38b88308ee7 0x13a428d85f311de 0x2140d983950726 0x6fc575886a8e2f)) (q (w 0x12940d888788f2f 0x294c0288079058a 0x1d9408681390276 0xe1c2bd857f0ae2) (w 0x23bc3b980c7071a 0xe4c32783950ba6 0x15ee04283b90366 0x27ec307840d0aed))) (q (q (w 0x1b0c59c857b00ea 0x31c3bd86b50e2e 0x15de32780850772 0x1e5c252820f127d) (w 0x268c3078375029a 0x174c2bb88730462 0x1ae42f9867f11de 0x2a442b880850772)) (q (w 0x193c1c68395070e 0x83e07181b30726 0xbc3d687730aa9 0x83c54887330772) (w 0x6cc1c980e3018e 0xae408b420f810a 0xd6443b813b01aa 0x159424a849706ea)))) (q (q (q (w 0x111c22681730896 0x31c21284170efe 0x31e071820f0366 0x31c3cc8c2d0365) (w 0x1ae449b40c7841e 0x31c10781b3071a 0xa3c53240e3810a 0x17cc071855b0d86)) (q (w 0x1ad447785d30f1a 0x21406386b90cfe 0xe541c9820f1522 0x133c21040858366) (w 0x38e0428580818f 0x6ce2c485830dfd 0x1bf2107cbcd0da9 0x17121dcc5830b0a))) (q (q (w 0x23da210c14b028a 0x514308455b810a 0x5242f245718c5a 0x15ee042890a8aef) (w 0x1c422bfc7711411 0x2e742714581816e 0x1c5e0428ba48c9f 0x88611182211195)) (q (w 0x22d2111c3670f9d 0x10b21b3c36706da 0x5f413847738742 0x8542ec428d851a) (w 0x6ce0d987048ef7 0x10022bbc1450aed 0x2140974401810a 0xe8e10f83a2825f))))) (q (q (q (q (w 0x263a1a7c085069d 0xb345cf478d8952 0x156e2a8855a8f2f 0x1c123e7c28b160d) (w 0x170a402c5870b16 0x53c0a885e909a2 0x301c46a84ce9063 0x4b441885e50b7e)) (q (w 0x179c0a786048bcb 0x4f403080c69063 0x179644e85e501b2 0x187a418c5771061) (w 0xbd4501483b828a 0x6ce1dc81b290ef 0x286243cc16b1779 0x574473488f831a))) (q (q (w 0x4c2475c10b0212 0x2141ff4131810a 0x23b61f3842c87ff 0x582477c7f716d9) (w 0x4c20b0c10b0212 0x161c3c448f781e6 0x242e0de815c8f13 0xc2410282c71389)) (q (w 0xdb41b087ba9257 0x1bac0bf86889287 0x1e46042879092a7 0x256630281510b8d) (w 0x17d2495c92b0619 0x2b7a4b6c5fb0a9a 0x261e32489758952 0x4ca210c42112b1)))) (q (q (q (w 0x2141e64133810a 0x100e0428402879b 0xf4a1e8c08507a1 0x2141e743d3810a) (w 0x10160428404879f 0x1f7238fc0850e3d 0x21458147dd810a 0x24d6042893492b3)) (q (w 0xbe24c7c08515b5 0x2144e642f9810a 0x25fe042897e9347 0x24b239fc0850e7d) (w 0x214157492d810a 0x24c60428930855f 0x1ba238ec0850e39 0x21443646e9810a))) (q (q (w 0xbf604282fc90db 0x1c82484c0851211 0x2144824721810a 0x21604288d6920b) (w 0x9e40af80170405 0x5c44f48d78482 0x27360798404913f 0x1f8a4eac4c701c5)) (q (w 0xe4c27188f506c6 0x22fc29a89d693bf 0x13f431249d78726 0x13f61e7819d833a) (w 0xf42373c5870dcd 0x2a42714a19864e 0x640ca40a9895a 0x7dc29e4a6583fe)))))) (q (q (q (q (q (w 0x7ec0dc81fe83ef 0x2a3602a81328373 0x1afa422c8451301 0x6fc5df496b92d6) (w 0x2a46205861a9303 0x4ca558c2c710ed 0x54c3874adb828e 0x2cee38786749607)) (q (w 0x10b25b6c7110da1 0x12d451f4b7f82f6 0x2e7e141870e947f 0x2e9609c81030b6d) (w 0x16da5dec4c501c5 0x20a5dfc0c90186 0x20409541238246 0x2f360bd842a8103))) (q (q (w 0x2bb607580c915d9 0x2f46214812101d1 0x38a251c10f0945 0x4043684bfb8982) (w 0x28241c68758980f 0x1b8c0a8861b0eb3 0x3942044c238bbe 0x4ec09e8bbf006a)) (q (w 0x3966118069072a 0x39431b81451521 0x10a2072c6e31846 0x1b8c548c42b1762) (w 0x2e3433a40e581ca 0x2ec617882f50d42 0x2e5c04b8acf0b6d 0x177c0a48637164e)))) (q (q (q (w 0x81407285ff02a6 0x7ac0bd857e9847 0x19d410686fb074a 0x177c37182051846) (w 0x17fc0a7861b02a6 0x2ec40714c2381ca 0x54c2ef814f0c36 0x3942ff81490c6e)) (q (w 0xcf448c45878b0e 0x1044504838b0ee6 0x177c0a486370dc6 0x17fc0a7861b02a6) (w 0x13142c34c2581ca 0x177c61281eb0df6 0x161e07285ff02a6 0x1bec5dec58d1779))) (q (q (w 0x161c381841703d6 0x177c0a486371762 0x17fc0a7861b02a6 0xb9c093458781ca) (w 0x129c3814127882e 0x2a9410d8887024e 0x1a2c00e8acf0512 0x25c59486a10b6e)) (q (w 0x19c5938b8d172e 0x1b8c611858705f2 0x177c0a7861b1762 0x17fc0a4863702a6) (w 0x414092412781ca 0xb945c94047808e 0x11c09384d30ace 0x10ac1c583bf077a))))) (q (q (q (q (w 0x177c30d85ab184a 0x5240a9814f0c6e 0x11e37180e50bfe 0x2422072c4af0ad1) (w 0xa54183412785ea 0x159c38085ff058e 0x163410683ed07de 0xc1e1de83bb05ea)) (q (w 0x162c253c84f01c5 0x132417a83ed0e02 0xc1c37d886f0dea 0x2172183c3bb077a) (w 0x1cf437d43bd9776 0x814105820d0bbe 0x1c022c3c84f09a6 0x147c360486f8a26))) (q (q (w 0x49e26281269213 0x80a5d8c0b90e3d 0x9fc06b8b29163a 0x6241c84b1d8a42) (w 0x1f14038815e9847 0x90404b82c4984b 0x30ae1d483d2984f 0x1f12533c43314cd)) (q (w 0x30b6120815f04f6 0xffa617c1bf1439 0x2ec15343ff8752 0xebc05980a09863) (w 0x26c423c865c8143 0x2ce18c831f0732 0x18e21d7c5331379 0x1b9c4eb44d789ae)))) (q (q (q (w 0xf9447488050f12 0x201445f839907e6 0x26e21ccc7890dce 0xe643ad453383ea) (w 0xd441ff43998f12 0x2c0038b3287ff 0x125a373c9610cbb 0x12a41d7878d0a66)) (q (w 0x1e1c19483811832 0x2d242d8840f0826 0x14545bb8393186e 0x14ce1cc843d0a3e) (w 0xec1ad8beb038d 0x1634182478983a2 0x68c0bb87e4900b 0x136c42d85070a7a))) (q (q (w 0x1bea474c1d109ba 0x1e3c4aa49618b1a 0x2014191877e8f1f 0xe64216838d070e) (w 0xc9444b892e9667 0x30da1abc35710b6 0x29940fd48978726 0x2fae439849694cb)) (q (w 0x2cca42bc85705f1 0xfcc5bb4b338eb6 0x30d62c58b349867 0x2ccc1cc83431865) (w 0x30cc32d83989867 0x201232dc393112e 0xfb44e48387870e 0x2ddc59985331866)))))))) (q (q (q (q (q (q (q (w 0x196c5bb85130cb6 0xea4219894c9873 0xfb45bb443392c2 0xe641aa89db100a) (w 0x253661c8c331666 0x2ddc3728393007a 0x30e461985330732 0x275c599403d8b16)) (q (w 0x1bca2c5cc39007a 0x1afc36786eb0866 0x22fc1b1891d0b16 0xe642b688af129a) (w 0x163461c8c330a66 0x1634538803d1666 0x10cc1c983868867 0xf46198b3307da))) (q (q (w 0xfb431e8b76807b 0x259c1cc43879666 0x222461a443396ee 0x137c23c84330432) (w 0x2434457836309c6 0x2ddc1fd88970726 0x30cc59985330732 0x144c1c3803d1872)) (q (w 0x1dc201ec395007a 0x10ac44b87870686 0x201418e8622870f 0x103c209865b16ee) (w 0xf601e83990856 0x28aa1ccc33f12a9 0x4da1fdc4fb10ea 0x104c4d44433859a)))) (q (q (q (w 0x162e1c5842a8a67 0x24da311c4170851 0x141c29e463d8ee6 0x1dc63b889368cb7) (w 0x4c2402c03d094d 0x1fac071488980aa 0x24de01e80e2923b 0xbe24a6cc370efd)) (q (w 0xf4184491d923a 0x25361c9894c92c3 0x2012310c44d0c41 0x1c6c17c48058fd6) (w 0x259e10c8a208e37 0x1bc24d4c149127d 0x6fc49549d7970a 0x29c60d384809457))) (q (q (w 0x5560da85a302a9 0x12da0dac58501c5 0x2dcc07144b785c6 0xe5c27145a3807a) (w 0x2dde28e88b69667 0x28ec22e89890b39 0x11760df8ba303f6 0x262619c8a490c55)) (q (w 0x18e0318023010d 0x21e3b28a75171d 0x29d61d28b7f03d5 0x1d9219cc3390c55) (w 0x18ac3d6897d09a2 0x2622268c059028a 0x16453a812905ba 0x53c26885f28253))))) (q (q (q (q (w 0x4a6094860f09a3 0x23ba4c4c92d0d69 0x1d945968669058e 0x18425e88bf041a) (w 0x11cc48185ab0cd2 0x2e3420589fb11aa 0xf409486bf0d72 0x4a6268860f00b2)) (q (w 0xce2025c4150095 0x41c19c41298252 0x134430780590252 0x4e408380588253) (w 0x52c31543398192 0x38409485d30672 0x174c1b481290ba6 0x28245e740e18252))) (q (q (w 0x1e4c4fd433995de 0x17cc307862b0f5a 0x1640a981510296 0x38609485d301c2) (w 0x2b32094c0510261 0xf0c058436985c2 0x5b40b882268163 0x13460db892a897b)) (q (w 0x29aa2f9c7910d69 0x2bfc071479181c2 0x235610689a88f27 0x2afa477c9350d69) (w 0x152436085110f36 0x1ad433480e1024e 0x1b0455a88ee93f7 0xcdc1cd8786959b)))) (q (q (q (w 0x2e1647786c096ff 0x14aa128c2510b25 0xc34109821104a6 0x23428886c308de) (w 0x9c435d86c101c2 0x1aec26180e304da 0x1b0428c8b770552 0x2bfc01e802f0cfe)) (q (w 0x20b426188ee8423 0x1af45a28bfa8427 0x19fc145821284a7 0x84e108803d15fe) (w 0x28aa477c18d0f89 0x13a4109825301c2 0x27ec01e8aff0422 0x13042f94211805e))) (q (q (w 0x26da109caff007a 0x3844da85111136 0x7ec1028aff007a 0x8440bc802f037e) (w 0x94e4fd82130d7a 0x7ec266887315d5 0x8440bc802f037e 0x226e4fd82130d7a)) (q (w 0x158451e80770ec9 0xe440df849710c6 0x27ec44d825310e6 0x1af41088179005e) (w 0x1e6c51542118426 0x2bfc10986bd0422 0x38401789fb007a 0x13941bb846a8423)))))) (q (q (q (q (q (w 0x24442b242138402 0x3845e0425385be 0x226e0df886690e7 0x2a4a439c8730cfd) (w 0x117c4aa49fb82ee 0x226c29983930556 0x149c01782110d7e 0x38a439c873040a)) (q (w 0x2bfc4398b8d9766 0x1afc44d8b45007a 0x14f2439c02f0422 0xf45c64b8f87f2) (w 0x21cc361851315fe 0x1afc017889b168a 0x113c41648738422 0x81457f8a6a905b))) (q (q (w 0x11b43cd8b709137 0xdd44354b718a4e 0x6fc24b849d09b6 0x149c070889a979f) (w 0x2f3c272489b8b06 0x1afc017889b16e2 0x2e2c54c489b8422 0x197c0434b7189c2)) (q (w 0x8145e0408786d2 0x2dc25c5c67f01c2 0x1afc0178b8b103e 0x1b142c185270422) (w 0x200240fc6c51136 0x29b429380e10f36 0x2dc6362807914db 0x80421f880714d9)))) (q (q (q (w 0x1b14043860f16e2 0x1afc39c88790a4e 0x2a640de802f0422 0x84435f88790b3a) (w 0x207c5c5802f036e 0x1b144168b391136 0x2ecc3c9408790e6 0x1b142c1802f037e)) (q (w 0x21c29385248b07 0x244426c81f68a4f 0x2e8c35c8497153e 0x1b0c35f8b8d037e) (w 0x13941ba849c8f27 0x29940dc81ff15f6 0x2e3240fc2110d7e 0x2bfc3c9881f037e))) (q (q (w 0x2614108802f007a 0x149c361808710e6 0x149e5c586c2810f 0xda43078baf0ab1) (w 0x2ce429389c5058e 0x1b0c0b686c5130a 0x1afc42e845d0a26 0x21c21b81bf0422)) (q (w 0x12a41294527805e 0x217422e81bf0a4e 0x1afc0178087086e 0x8943c640878422) (w 0x1e6c4af8adf015e 0x1ae4070859d0a12 0x15a41e0803d156a 0x84435f84a90aca))))) (q (q (q (q (w 0x1176017859d05be 0x174a293c28b120d 0xe4c35f45598886 0x21c56647938422) (w 0x21c55a8790903f 0x207c26586bb0a26 0x84435f84e5040a 0x1e463c980870cd2)) (q (w 0x38a40fc0e112bd 0x12a435e8b450992 0x1e6c40f8b830cd2 0x11b43c98087156a) (w 0x1afc3c884750d86 0x132c5c244758422 0x19a455a84750d76 0x12a44014087810e))) (q (q (w 0x5de0bb8a9f1036 0xfea043c03d010d 0x11d6122823f0762 0x1d940c1c0770305) (w 0x16745d189c5037a 0x159412284a908ea 0x11fc3f442458ace 0x140c35c84b3064a)) (q (w 0x2e8c13085051746 0x1ae412285050b3a 0x84435f802f010e 0x2eda122c0870a22) (w 0x2bfc01e808701c2 0x2132122c245058e 0x2bc2ac426181c2 0x11d635c80e112be)))) (q (q (q (w 0x174c10280af09c9 0xc9423f8443061a 0x1b0c3cd84750966 0x19fc07085010a06) (w 0x21c10886bf0d72 0x9143348aff007a 0x1af426485f2815f 0x98433485650952)) (q (w 0x84435f803d15fe 0x21c2ce80af116e 0x200c15f40af848a 0xb7c22e852f04c3) (w 0x21c057816d047e 0xb02057c245005e 0x1e6c23a424584c2 0x2adc28186690d86))) (q (q (w 0xb8c25a89c112ce 0x84435f867f015e 0x2bfc01e802f010e 0x38423e8848815f) (w 0x98610886bf007a 0x8e421a859f0b49 0x9b41388453011a 0x384400408d82fe)) (q (w 0x2ddc1b4860f0d8a 0xbc057808704c2 0x8e6017876d058e 0x98601e80e11091) (w 0x10d60df85190919 0xf404382331311 0x8ce57f80af0d8a 0xbe44b384351389))))))) (q (q (q (q (q (q (w 0x1afc05780870466 0x2bfc11c802f0422 0x2bc2c189c48467 0x11e43618239005e) (w 0x10d611982110d7e 0xf4221c4cb01c5 0x1aec21a866915fe 0x8cc10886bf08f2)) (q (w 0x98416a808c886b 0x150435e8b5f0cd2 0x1aec3cd84350aea 0xaa433f823308f2) (w 0x2bc362808709d2 0x11b401782110d7e 0x21a017caff0472 0xbe017808d8a22))) (q (q (w 0xbc102808d14d5 0xbe01e80e115fe 0x3842888bc10d85 0x21e10280870cfe) (w 0x84435f802f0555 0x1f0c31c402f810e 0xb8416e88c0810f 0x2be18c8398811b)) (q (w 0x2bc4aa845f0e91 0x147c1eb8c188423 0x23d41b087e28467 0x98628a87808473) (w 0x84416ac36106f5 0x98411c851308be 0x294a108c90f015e 0x9861c889ff003a)))) (q (q (q (w 0xe021ccc2cf0565 0x22ec2d843d783ea 0x35452a863e886b 0x214222ec51b01b2) (w 0x11d60de8a550a32 0x140603c85191635 0x1a142c884c714cd 0x1a2c2a382c50362)) (q (w 0x1a1c22e8a530a02 0x1ef403c847504c2 0x27bc3404559945e 0x1a2c2ac8513135a) (w 0xbc1308a790a02 0x1ef405a845d08ea 0x11aa22ec079145e 0x271a280c519086e))) (q (q (w 0x144c23584dd15ee 0x160e01e87168ab3 0x1a142c184c313e1 0x124c33d8ba90ab2) (w 0x2cc40018807037e 0xe0c00e87c5159e 0x1e409e8079003e 0x1e45128a1c8b3b)) (q (w 0x167c02188d08b3f 0x169603c838106fe 0x167c468803f0f51 0x174e2ce845d00f2) (w 0xe0c1af89dd06b5 0x117403c85a50ba6 0x27343b145a58b3a 0xd443408ba90752))))) (q (q (q (q (w 0x147c1c1868b005e 0x1e450e859f0a32 0x236a22ec59d08ba 0x11740e0863f00f2) (w 0x1e409d859d0b4a 0x16760398a6088bb 0x168a2d2c4a90f75 0x16f442e8b611816)) (q (w 0x1da40c58a3d16ce 0x38a2e9c18913ee 0x17ce01e8b7311f6 0x1da42e981bf073e) (w 0x174e0c5818913ee 0x174c16f82e315d1 0xe7c07145d38302 0x1bca33fc9ff0c7f))) (q (q (w 0x19fc15c84bf1346 0x1bec5f48afd16e6 0x97401e851d10ea 0x6043708b4f15d2) (w 0x62c37585d30312 0x19fe1cf8934897f 0x1bec24b86b98d9e 0x74c0ee851d10ea)) (q (w 0x62c3b48b73007a 0x18fa362c4bf0312 0x1ef45b9474997d2 0x237442e84970e92) (w 0x7740e9803d0d8a 0x74e2e9818b097e 0x12fe0e9818913ed 0x1b16084810b0b79)))) (q (q (q (w 0x74c0db827b057d 0x1d2601f82be84f7 0x6fc0d9867f0df5 0x1b3c4f585170a3a) (w 0x9ec5a787490b7a 0x174c0c0818b0dc2 0x2dcc0c484bf03a6 0x74e0c484bf0ed2)) (q (w 0x218c3da8b610be5 0x74c28e852110ba 0x75c574427b837a 0x12fe12e81fb1542) (w 0xae43de45d383a6 0x2dca2e9cb730ba6 0xad42de820300e6 0x74c2e982810482))) (q (q (w 0x2d4c37945d384f6 0x1cc3ea83910dd6 0x9ec11782410b7a 0x1afc36783a90af2) (w 0x74c28e86fb0a46 0x19fe54a82808be7 0x17ce2e981d30be6 0x90415d8aab0b79)) (q (w 0x122c37f46eb84f6 0xf740398bf70ffa 0x17f416086fd0ed2 0xa0414186730a2e) (w 0x1afc2f981bf0dd6 0x1bec3708b730a46 0x122e2e981d30a3a 0xe422e9c6b90df5)))))) (q (q (q (q (q (w 0x147429085d300ee 0x9042de848b03a6 0x19fa13dc03d04f6 0x74c13d8281097e) (w 0x1bec01e897e83a7 0xe7c379848b0a3a 0x74e29081d3037e 0x9ee14b829915d1)) (q (w 0x35c2de87691851 0x16f2245c1d301a6 0x74c101889f0072 0x6cc5b98a0c897f) (w 0x239c32e820505be 0x18d416386e11116 0x16f436280390c32 0xb1425f81810312))) (q (q (w 0x6ce0e98c270916 0xf431a814b0ead 0x174102806d0bba 0x9e410181fb11ae) (w 0x1760e982c70366 0x9e4101803911ad 0x17413e82be8367 0x148431f405d83a6)) (q (w 0x2dcc01e81bf04f3 0x74c02e81bd1786 0x1bcc28e86fb0a8e 0x17628b805d037e) (w 0xe540358a5f0811 0x1a8a0e9c3950856 0x1f4c071448b8516 0x28c225fcb73007a)))) (q (q (q (w 0x151e20483f5115e 0x1b3c37e896f0df5 0x174e26286ff0c32 0x174a2f9c45b0931) (w 0x214c22d85a31362 0x24bc21c89d909a6 0xe6c20585470f0a 0xfdc1f383950f72)) (q (w 0xcdc204890d06da 0x74c0348b7305f2 0x10e623d85a286db 0xdb421c82110ff1) (w 0x1a419b8785072a 0x151c1ca837f03a6 0x18dc023873a83a7 0x40434f42118d16))) (q (q (w 0x70c4cb436d8d9e 0x12d43f844398946 0x161439045d382d6 0x19ce10e8a3a8b0b) (w 0xd5a33fc9db1299 0xa2c43743578956 0x1bae06089088d73 0x1bce1ac81c10939)) (q (w 0xc323a4c6b90611 0x3041e947578d72 0x1e063f0830a8ecb 0x2f7426188670df5) (w 0x264a3c8c6ed10ba 0x69c3a8435f86be 0x1524465479380ae 0x27e4546479b910e))))) (q (q (q (q (w 0x1eee2bc85d50c5a 0x3923e1ca6f174d 0xc1c1858325058e 0x134c2bc856d0b0e) (w 0x1e1c21386e3109e 0x39602384d30dc6 0xfcc380804717f9 0x266c37d83f5174e)) (q (w 0x19d22c3c4d3109e 0x2e9c14a85871456 0x15b41f983f50e02 0x11c5c9884f0af2) (w 0x84603c82108b0f 0x3923f1c4170855 0x145c38040e58b0e 0x10b23f4c2950d16))) (q (q (w 0xc1c3bf40e581ca 0x39426986e3022a 0x43455c89fe81cb 0xc1e036807302ca) (w 0x2b7409980b716b9 0x2e4c2bc8051060e 0xe42183c047109e 0x7fe0df81ff0336)) (q (w 0xc1e5c9884f060e 0x1b8c1f783f704c9 0xb7c12d82be8fe3 0x1fc45d383070f36) (w 0x6fc4d988df0852 0x134c42780e50cea 0x161c3c340e59726 0x1dfc37184d301ca)))) (q (q (q (w 0x2eaa072c4d30dc6 0x15b4185430785ca 0x145c4db45878af2 0x20063c689748fe3) (w 0x87410c82530f35 0x213c0df84d30952 0xc1c30848039726 0xc1e0a581510c5a)) (q (w 0xc1c40dcb7f0ba9 0x3942a486c909a6 0x207e5c9884f037e 0x291c0ff80391859) (w 0x2d7c4d98567045a 0x6fc51e82bf1436 0x24445b78a46905b 0x21260df8a3d057e))) (q (q (w 0x6944db81b301d9 0x12c4116816d1542 0x24343f688490aca 0x20b420b8413081e) (w 0x286c26986c900fa 0x2d7c40181bf057e 0x2e4c0728549109e 0x243401480f080fb)) (q (w 0x2a7c12c89430f0e 0x86c10b879b04b6 0x2d7c15f807d0baa 0x3942a481bf0d92) (w 0xa65c984d3109e 0x1b3a03ec06b03fd 0x7ec0d08a97115a 0x207c0df85790ada))))))))) (q (q (q (q (q (q (q (q (w 0x1e6c03e85d5058e 0x134c01482df05c6 0x3942a48b93109e 0x15b401482c71096) (w 0x1e6a014c81f0af2 0x134c5c982df05c6 0x175410a86ce81e3 0x3c40d0807d152e)) (q (w 0x134c1028b5f03f6 0x213c0df80e50a92 0x1fc436941a19726 0xc2c18682c7052a) (w 0x5b403e85d502a6 0x3942a485790ada 0x2e9c5c9884f037e 0x193203ec1a10052))) (q (q (w 0x3942a4803900ee 0x1f40788a3d1436 0x6865c9884f037e 0x2d3c0c5885d1551) (w 0x9b6144826c8367 0xe440bc81b30d02 0x3c415f822f0342 0x1b24269857900fa)) (q (w 0x213c0df80e50a92 0xa60148ba71726 0x2e9a03ec09d12c9 0x134c56e888107d2) (w 0x4e407285490d02 0x8bc125809d0132 0x68613a82550506 0x1f8a0d9cabf0d9d)))) (q (q (q (w 0x1f443a849d06ea 0xfa643b86ce84eb 0x15c42b6887510ce 0x9d416182c705ca) (w 0x3942a4884f09a6 0x2e4c2bc802905f2 0x12a454786ce84eb 0x6c415a85171526)) (q (w 0x9d43cdc23b00a2 0x15242bc802905f2 0x2e4c269884f01ca 0xb1c183895c84eb) (w 0x1ebc02d82c30baa 0x134c5c9856d0c9a 0xa417c80e50a92 0x1e6c13a80750af2))) (q (q (w 0x213c2698b930482 0xa417c80e50a92 0x1f0c367405b8af2 0x44183827581ce) (w 0x1ebc41081350952 0x92c161825904a6 0x213c2698b93132a 0x6842bc802905f2)) (q (w 0x3942a4805b0d02 0x15b41e543079296 0xf2c45286ce8797 0xb1c17280f10ae2) (w 0x140048a3d00f6 0x152442784d31726 0x15e401482f901ca 0x1f203dc30715ba))))) (q (q (q (q (w 0x92c161825b082e 0x2e4c183807b132a 0x2e9a03dc05b09a6 0x220212dc14901ce) (w 0x22a40f643078512 0x291c0ae8af100c2 0xa417c84d30aea 0x6c402d80510af2)) (q (w 0x1ec15a884f0386 0x15d453b43cb9726 0x6c4028857905f2 0x2a4a3cdc02900f6) (w 0x12a43c98af10c42 0x8f4006879b0d9e 0x152436484d30796 0xad442781bb01ca))) (q (q (w 0x1b3a1e5cb9300f6 0x2abc389462194ee 0x8f404c8095001a 0x68401486c9000a) (w 0x213c5c9807b0376 0xf2c56e8307174e 0x3942a4805b0d02 0x2bc431041a1845e)) (q (w 0x6c415a81a1148e 0x2e4c2ba805b00f6 0x3942a4884f09a6 0x1442bc802905f2) (w 0x52c40d8ba680b7 0x152436484d30292 0x22e203dcadd01ca 0x2e4c0d0c5750af2)))) (q (q (q (w 0xbe4106805b00a2 0x1ec55885790052 0x15e401482f90ada 0x7b41028bba80f7) (w 0x126c24a81b110ba 0x15d4078879306ea 0x1442bc802905f2 0x7b6269884f0952)) (q (w 0x216c02b82050341 0x7b42b48af10782 0xa417c86c91726 0x12a402d80510af2) (w 0x3942a4807b0d9e 0x27f203dc4d3109e 0x8342ba857911ee 0x24342098566860f))) (q (q (w 0x39c07780f104ce 0x3942a486c9004a 0x962698b93020e 0x9961f783f504c9) (w 0x15b44fe8b9f0049 0x175410580110aea 0x2a1c3d6864d00c2 0x213c02d84a300a2)) (q (w 0x3942a4807b1726 0x462bc802905f2 0x4e40a881070c21 0x193403085d50022) (w 0x3942a48a870f5a 0x213c03d805b0946 0x300c30840119726 0xb944ad4025829e)))))) (q (q (q (q (q (w 0xafc41b882080c3 0x1442ba85790582 0xb1c0f683e88797 0x445d380250796) (w 0x2e4c2b6805b00f6 0xbe4072854909a6 0x219a008c5790052 0x81410686cf077a)) (q (w 0x2e9c012830a80b7 0x16e02d82c70ada 0xbe40788b930572 0x3942a485790052) (w 0x4452d84d3109e 0x4fa03dc0e50a92 0x15b450141ed950e 0x11f429243bd8af2))) (q (q (w 0x2f0c1028bbb152e 0x1b3c09f858714ba 0x7b45d38025077a 0x213c251807b058a) (w 0xa417c80e50a92 0x3c416380110af2 0x16a03dc4d31726 0x3c45c9807b056a)) (q (w 0x15242bc802905f2 0x16e269884f01ca 0x2a6c09f80cb0871 0x1ec15b805b03da) (w 0x440728549109e 0x70c4bd405b9726 0xa6414b88ca80f7 0x3942a48a5a83db)))) (q (q (q (w 0x213c02d807b0022 0xe3c58342979726 0x2ff436784a9130e 0x1844369814f052a) (w 0x134c5a780610a2e 0x2e9c2bc802905f2 0x213c0dd805b052e 0x3942a486c91726)) (q (w 0xa040c387ae8533 0x2f0c14c8bd90582 0x1ec00880e50a92 0x61e5c9884f00b6) (w 0x125c369822b0d9d 0x2174365851710ce 0x15e401482f90a42 0x3942a484d3030e))) (q (q (w 0x15b43954187909e 0xf0459288528533 0xade254856915e2 0x26f21deca6f0d9d) (w 0xadc509885d08b2 0x1b2426983bd0952 0x2e9c2bc802905f2 0x19340c38681052e)) (q (w 0x2e4c427805b00f6 0x2e4a0c3c0e50a92 0x3942a484d3004a 0x4fa012c297174e) (w 0x61c0868297965a 0x16c5c98011004a 0x27ec29d894c830f 0x940d984a915e2))))) (q (q (q (q (w 0xbe4072854909a6 0x213c02d85790052 0x12f2012c1870506 0x26dc523805b95e2) (w 0x92a0c3c2bf147a 0x9d202dca4700b6 0x152442784d315e2 0x15e401482f901ca)) (q (w 0x9d60128add04b6 0x3b443e871507f1 0x1b3c1148a6f174e 0xa417c86c9109e) (w 0x152434080110af2 0x9456e825b01ca 0x2a4c38488e884b7 0x96c25485690f26))) (q (q (w 0x25459581a504ea 0x1b2402d8b2d047a 0x61c07285490d02 0x2e4c269884f0052) (w 0x1b4c145895e80b7 0x1754110839715c2 0x2e4c2b681a100aa 0xa417c80e50a92)) (q (w 0x8140128add0af2 0x686269884f0952 0x68415bc4170ae1 0x213c26984a90ad2) (w 0x68601280e50a92 0xe2c0918b3d04b5 0x15942b483c10242 0x70c01280110d92)))) (q (q (q (w 0x69411484bd0582 0x1a0402d81a1044e 0x61c0dd80e50a92 0x213c5c984d30052) (w 0x9459e8274877b 0x9d64278b930386 0x9d420c838b0245 0x1b24269855d0242)) (q (w 0xb0400880e50a92 0x89c0d28229097a 0x2e4c0dd80290342 0xf140404123909e) (w 0x44364837f0716 0x134c2b380e50a92 0x2cf4133825a8103 0x124409185670102))) (q (q (w 0x8a411381a5077a 0x16c16081a1097a 0x3942a48681004a 0xa40c381bb0386) (w 0x16e4278b9309a6 0x2dd440881770441 0x6ec072854900b6 0x2e4c2698029030e)) (q (w 0x15c4185405b909e 0x81402d82c705ca 0x15e42698b930ada 0x16e0728549004a) (w 0x6bc01388a30ba9 0x287c29e4027853a 0x72c4658509136a 0xa1c11b800102c6))))))) (q (q (q (q (q (q (w 0x2cbc1818273050a 0x15e428a86b513f2 0x1aa436386c90aea 0xa6c2a486810c96) (w 0x20655385491196 0x2b8428484af171d 0x4404041238536 0x2e9c106844f10ba)) (q (w 0x16c54b86cf11aa 0xbe40bf802515ba 0x1a042b685790052 0x134c42780e50a92) (w 0xfe432d40819726 0x17541c087150716 0x20414e830300aa 0x1b3c10688d5174e))) (q (q (w 0x213c2ba856d152e 0x9456e80110d92 0xa417c817f00b6 0x3942a486810af2) (w 0x13b4229408189a6 0x5fc2ba857904e6 0x58c28a89f882c7 0x9456e808108da)) (q (w 0x1a042bc802905f2 0x215a040c0e50a92 0x1a0414585790052 0x206a0b1c0e50a92) (w 0x1c3a0bbc6c90296 0x1cf40d941878ada 0x5dc14581870baa 0x1b4c0b180b7174e)))) (q (q (q (w 0xbe442784d30102 0x9456e85790052 0x16c07285490d02 0xa2c28986d28103) (w 0x2dfc28f87ba82c7 0xbe401286c909a6 0x20436585790052 0x1752040c0e50a92)) (q (w 0x2e9c05b886d0e86 0x9456e80110102 0x15e401482f90d02 0x1752040c0e50a92) (w 0x52c15b8ba7066e 0x2b7436484d30292 0x5de0728549004a 0xdcc24a40818102))) (q (q (w 0x2b7c0788bbb10ba 0x134c25480570f1a 0x3942a486c9109e 0x21da078c08100b6) (w 0x2e4c16382e50ae2 0x15e401482f909a6 0x15b407886cf004a 0x520c3c0e50a92)) (q (w 0xa742b385150786 0x8ac54940158a0e 0xfc400a41a18da6 0x1b3c36481a11612) (w 0x134c0b686cb10ba 0x23545d38081109e 0x2b742bc802905f2 0x15b407886cf004a))))) (q (q (q (q (w 0x3942a481870d02 0x232c0dd8aa2802b 0xc9c2ba8454830f 0xa417c817f0102) (w 0x1a0407886cf0af2 0x61a0d0c0e50a92 0xcb40918197004e 0x134c5c98575067e)) (q (w 0x20402d86c9109e 0x1b4c2b688d5174e 0x1a04365817f0342 0x152407886cf041a) (w 0x15e401482f901ca 0x61a013c02515ba 0x2e4c00a84830246 0x2e9c364884f09a6))) (q (q (w 0x15e401482f911aa 0x3c4367802515ba 0x68436986810ada 0x9c07285490d96) (w 0x3c414c86ce802b 0xa417c80e50a92 0x1a040bb81630af2 0x5600a80e50a92)) (q (w 0x14cc25d40278a2e 0x3942a486c909a6 0x1ca4213405b804e 0x11bc10685750ada) (w 0x148436540818d9e 0xa417c87870102 0x16c00a86d30af2 0x1524364802704ca)))) (q (q (q (w 0x3c6269884f01ca 0x2d3c015827d01d9 0x15420b83070fda 0x1b2c2ea80810296) (w 0x3c418d852116fe 0x9456e86c904ca 0x9c50281ed0da6 0x545c9884f09a6)) (q (w 0x3942a4805b0d9e 0x9e2bc802905f2 0x1b4a015c5790265 0x3942a4851717fa) (w 0x542bc802905f2 0x2b740138ba70292 0x524015405b804a 0x9456e8027174e))) (q (q (w 0x2b8429084a08057 0x2ccc1cb82210ea2 0x1b245c980550baa 0x442bc802905f2) (w 0x12a400a802515ba 0x3942a4805b0d9e 0x52008c4d3109e 0x2e401540158a46)) (q (w 0x2e9c00880150d6a 0x2b740728549004e 0x1c240bd4011804a 0x9610c874a802b) (w 0x38a013c01101c5 0x14fc2ff40298e1a 0xf4013402b8c06 0x2824481809080b7)))))) (q (q (q (q (q (w 0x24620984b68103 0x19d433489ef0cd5 0x3c617a80e281cb 0x6fc24b4123807a) (w 0x5de135876c82c7 0x1d8a0bdc01d10bd 0x24ea0c3c07911b6 0x4f20cbc11513da)) (q (w 0x43c08689711142 0x3920d0c2f10cca 0x145c334867707ba 0x228409f8745016a) (w 0x17ac16080e58482 0xbc4332866d0f0a 0x39433241af8342 0xc9c61540e585e2))) (q (q (w 0x25c4021837d0cd6 0x19a433a813f016a 0x22844b880a08367 0x148c16281b300de) (w 0x6bc16f82e501ca 0x26ec2f581150342 0x199433685730f0a 0x19a2050c51d05e2)) (q (w 0x10342bc8523120a 0x182428e86750cf2 0x198c079866b020e 0x39606282f10cca) (w 0x19a4335891b0cdd 0x198c434866301b6 0x2840728b230272 0xbd417980c50cc6)))) (q (q (q (w 0xbcc22e80c48143 0x7043ea40e58142 0x1e406d8b290542 0x6be44582bc8343) (w 0x1dac06d80791639 0x28605080c501ca 0x308206dc0031841 0x2dca072c03f0faa)) (q (w 0x38c050c0a1025a 0x70e1c983868367 0x72e2918b7b0acd 0x2a8a0f6c47f13bd) (w 0x15b4432420d82e2 0xb8c44342218af2 0x15e42b68476844f 0x8ae2258bc48453))) (q (q (w 0x8de2fd8b7f0bb5 0x18431981490296 0x8da12dc6dd0e6a 0x96c30b814f02a2) (w 0x206c4b642378dba 0x1b24308814f02a2 0x91410d806284b7 0x2f144b685d50716)) (q (w 0x1414281877903aa 0xb0415f81490296 0x105c2b4862d0ace 0x1b2412d82e500c2) (w 0xaa442782370a9a 0x26c2030c47b0e6a 0x43c6044063863e 0x96e0dd8536846f))))) (q (q (q (q (w 0x2ba133c2f712c5 0x2c4c00a40af868a 0x9d661b890e802b 0x2b7a13ecc371169) (w 0xe4c42c42858c92 0x7c626581f08533 0xd9a14dc301025d 0x5bc1d7429d8632)) (q (w 0x2ce19080b28543 0x992119c5150465 0xe4072426587ee 0xade03c8b1a81cb) (w 0x10e217ac2f511e1 0x1a41bf42f78012 0xf41854301872a 0xc1e29f883e8607))) (q (q (w 0x7c21b3c5890e41 0xc8414e41f185fe 0x39600180e4853b 0x213a1b9c1dd102d) (w 0x29344b6437d8a22 0x15b416082c713ca 0xe1e0308c0f0af2 0xf741e88327100d)) (q (w 0x213c087851116b2 0xebe60789e50176 0xafa1dec54d0c0d 0xebc4b643c18fce) (w 0x234c1fd4387870e 0xf7414783cf074e 0x71c0ea8ab716b2 0xf24427856d0572)))) (q (q (q (w 0x303c4f280bb070e 0xf0423d810f12da 0x27942bc80610ada 0xb02147c96d181e) (w 0x25b44f2828f0fce 0x18460785790ada 0x4341de87ae851f 0xa3c09c88d9070f)) (q (w 0x3241de43a7837a 0x6f41d380c3150e 0x153446540c3851e 0xb7c039888d0e5e) (w 0xafc087838705c6 0x30e061847b058a 0x2bb21d3c51105e9 0x2442b4890d0242))) (q (q (w 0x9140b58c0f101a 0xb04087838712fa 0x213c55b828f0186 0x91432481d508f6) (w 0x8a2090c0c308f6 0x14445ac8121058e 0x303c4f28061109e 0x5c416f82448243)) (q (w 0x486061812108f6 0x184427856d074d 0xb1c2bc82f9181e 0x43c1c3897d057e) (w 0xa3c0618121058a 0x1ab42a786908187 0x30e06187348243 0x2d320eac5c90d19)))))))) (q (q (q (q (q (q (w 0x2d62114c2e305be 0xa2c312424586fa 0xdf63ba8632851f 0x185c1c3c2e512ed) (w 0x1cd423d80610f4a 0x30c1be8c0f13ca 0xb4c2c943a78a9a 0xaa414586c70c96)) (q (w 0x15b42bc884f09d2 0xb4e060828b118e 0xbe4268852f1089 0x15e42b681990412) (w 0xa2c39a847b00c2 0x303c4f280c3048a 0xc22104c3a70d92 0xb5e2bc856d05ae))) (q (q (w 0xb5c110820905a5 0x46c2e480f301ea 0x2794145873500c2 0x30c1be8245181e) (w 0xe1c30840f5874e 0x1cd423d806101ea 0x303c4f280c306fa 0x146c0174061874e)) (q (w 0x1864278c0f00c2 0x30e38589e906fd 0x18b431c83a9060d 0x8262a1868e81eb) (w 0x8862fa80b70d01 0x9162f782950d45 0x18e2169c9bf0ac5 0x122c33d42d7851e)))) (q (q (q (w 0x1a2414586fc860f 0xe1e5b989608613 0x1f6c30682db0d49 0x5fc1048812874f) (w 0x1414513420993ae 0xef60c68846875f 0x42012c21d0049 0x153436e43c18a36)) (q (w 0x309410143c38d92 0x69c24881fc8797 0x10fc19f8485116a 0x6c402881f083fb) (w 0x2af424e80c305f2 0x30e1aa831f092a 0x8ae24a822b0939 0xe541808b210811))) (q (q (w 0xe4c01d43e99576 0xfc661b833887df 0xfe637f84c30de1 0x13821d9c51b0765) (w 0x1e443587a1161e 0x124c0f985588833 0x80c23284968873 0x233420c84db0872)) (q (w 0x106603c8a2908c2 0x10fe33d854b0d15 0x114e1dd87091245 0x304c22ac5110021) (w 0x179c14a863888f7 0x85c10d8a8888fb 0x120e172883088ff 0x122e2418b5f06f9))))) (q (q (q (q (w 0x254025835b1191 0x20c408480090582 0x125606280e28097 0x3140c28be301c5) (w 0xb7423f8ad7140e 0x11fc51b803d1596 0x120e241883105ba 0x2062c783a10101)) (q (w 0x21c07143a18c5e 0x2df45f180c50742 0xf424580e2810f 0x21e5f180c5010e) (w 0x223c3df804b0b65 0x129a025c483010e 0x87c3e980c5047e 0x21e025847f007a))) (q (q (w 0xf404380610929 0x12e025821f0fa6 0x1e2c312817904d9 0xafc2d9822f0476) (w 0x286c4cf847f0212 0x784025873116be 0x120c2f382a9018a 0x101c13b404b9062)) (q (w 0x151c46440878c6e 0x12e025862f04db 0x18b213bc18d0405 0x18ec01e80c5125a) (w 0x231445d848e8743 0x8d4494447f9206 0x122e26581228907 0x6d631a82a50369)))) (q (q (q (w 0xbe2247c3f70811 0x144c0434495824e 0x18bc3c3863b0a32 0x128628f802e810f) (w 0x1e1c31d82db010d 0x21e3178a090c0a 0x28242038b050c09 0x1e1c412863b15b2)) (q (w 0x2722251c6370c5e 0x18bc1f28709115e 0x18d2251c4a3010e 0x18ec56c80c50b0a) (w 0x21c318862f0f0e 0x12bc251875a895f 0x9f2257c5110947 0x18bc1c987b905d6))) (q (q (w 0x6d4043c4af010e 0x1e1c56c863b0946 0x1dea062c62f018a 0x130c36c41b58986) (w 0x103c3c3830505d7 0x297c3b944af8826 0xe3418e870d00d6 0x3e420144b7895e)) (q (w 0xcf43bf44bb8c62 0x18d225ec4af063a 0x134630c86cf1482 0x185225ec1c30979) (w 0x12ee2ba86cb0976 0x101c25d84c309a1 0x1c34514857d082e 0xe04028837b06a2)))))) (q (q (q (q (q (w 0x70c25e84af071a 0x12ec3c282568977 0x12dc18e838d1452 0x12f40e1870d095e) (w 0xc4044257882e 0x1a7c260869c895f 0x12ee07d8402896f 0x3a2200c0f90801)) (q (w 0xafa12fc0ef04be 0x8b203ec2c300fa 0x12f60b78173186e 0x134607c8ad30c19) (w 0x134e20b86130f0d 0x134641484d10d29 0xa86254894f0541 0x1752270c14b0b99))) (q (q (w 0x143c2d644ed8296 0x1862282c3190636 0x1292283c635028a 0x213c01e8a2101e2) (w 0x26cc28281db0122 0x145c1718569096a 0x14841cf409182e2 0x26cc2b484b50122)) (q (w 0x28402d409185c6 0x244290825701e3 0xf742f340918a3a 0xfcc2e542e38c72) (w 0xc7c1ab43ed87da 0x287401084ae86af 0x10aa1f9c0790406 0x245449244a59412)))) (q (q (q (w 0x15c3c98224895f 0x5fc26584568a0b 0xe541c988a888af 0x6b60d6834c8a1f) (w 0xd362ee814b0c69 0xce2270c4e10c49 0x5240a585c30bae 0x14ee1d4855a8a6f)) (q (w 0x13ca29ec3590e4d 0x1ee22a3c4ff046a 0x35c38c4549872a 0x156e03b8c228a9f) (w 0x15762fd84c70bf1 0x158e37882db0c29 0x229c0038491153d 0xe3c522835b04b6))) (q (q (w 0x2c440018319065a 0x6ac224851d10ba 0x145c240456d8a42 0x6ae29081ab0ada) (w 0x120453881830051 0x4401e80a10a2e 0x2bdc48e41838a3a 0xf40508af9090a)) (q (w 0x148428b851d0022 0x201417c44818006 0x1474050848100ee 0x110c35d44818a42) (w 0x17e419c86148887 0x1bc42b6c42312de 0x1b2c37686ef0fb2 0x110c01384cb0c62))))) (q (q (q (q (w 0xe4c282838100ea 0x145c2248011007a 0x148442e818304b6 0x12042ad82f90a3a) (w 0x25bc37845738142 0x1bb437786150af3 0x219c01384cb0d96 0xf42a781070576)) (q (w 0xbe428e852110ba 0x17e22c3c0a10ab6 0x163e1c9861507e2 0x1bc44b784238846) (w 0x1b2c37686ef0fb2 0x28401384cb0c62 0x219c42a89868b27 0x164c22145ad8006))) (q (q (w 0x7c14085870b5a 0xbe42b9832d0042 0x60c28b84810ab6 0x2174008803d0142) (w 0x860d5851d0a42 0x60e01e80a10051 0x18fa0d5c4ed0c59 0x4401e80a10ab6)) (q (w 0x18d2196c5210a3a 0xa2221c5dd00aa 0x4401e80a1065a 0xe02196c51d0a42) (w 0x120600b801f0726 0xe4c19644ed865a 0x1bc42b686308ae7 0x1aec37686ef0fb2)))) (q (q (q (w 0x28402d84cb0d96 0x1e4c14085870a3a 0x8941ad85170336 0x137c0ed83631022) (w 0x15cc00d84e5097a 0xc05082f909da 0x8619680210a42 0x224c1c987470035)) (q (w 0xcb403b855b0a42 0x131c397401b8042 0x24dc14282df161a 0x1e220cdc0a10882) (w 0x6c0cd84bd1836 0x224c290851d0022 0x80410e87c5036e 0x842ad80770312))) (q (q (w 0xe5400dc517065a 0x18040a486388043 0x147400881828337 0xa1624585f883b7) (w 0x6c03288931791 0x13a010c02103b6 0xe5c4a083f106be 0x8401180650006)) (w 0x147400880290036 0x8629080a1007a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,122406174417886809864421391),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,1982587),(10,132505983983792),(13,963873136876585095),(16,9150548933696814432391),(18,8892357563211104788655),(19,133049497796670),(20,8855473078960982540350),(21,1135040157205880856),(23,14362787926),(27,111611974123661),(29,13960044683),(30,129),(35,16241279009),(37,6899870500373311791134),(38,66498447197157976588845200),(39,62871669594184056575180936),(43,1139543212648169648),(44,14362820694),(45,16241246270),(46,1080966727188471920),(47,132506922918027),(48,15704932475),(49,132506923630797),(61,1058449279075737739),(62,6936818038314202529935),(63,114910240563337),(64,136904499765393),(66,14361845782),(67,1085489019654225950),(68,1049465169229701254),(70,68915745429563624255717533),(71,282270278373146871828672757766),(72,139100771770541),(80,63),(84,1085496716772851885),(86,65289853400927223210492040),(87,15705383113),(88,995394484165582994),(89,9335169526511544410281),(94,117570471175457090184601610),(97,581900735574698425117124837431),(98,121509457936414),(99,85772108693537),(109,126458199761035),(111,963870386017198219),(112,14362001441),(113,70376932360254),(114,963870937316548747),(120,1982574),(122,74959230550247482228883486),(137,102265185861787),(138,15302557905),(144,128655343706179),(145,8188182575),(147,8188207151),(148,644048833722179610),(151,279240771163602966),(152,279240771163602958),(153,279240771163570190),(155,517946946456313882),(170,32039338462682140754927626),(173,91819019944070),(174,94018043199622),(175,98416089710726),(176,1022419930287661190),(177,1062978719843836079),(178,92918531571846),(179,95117554827398),(180,99515601338502),(187,12549873719),(189,11208482951),(193,131956831797370),(195,11745353875),(199,119309226336310),(200,544969643463671840),(201,467997858884264306003884032134),(202,1035927981128999046),(203,71032878431571747420618887),(205,1116979579208007713),(206,963870386419859479),(208,1058446529491361943),(212,69520134529876093897367686),(213,86871083008033),(214,128102769434758),(215,56523849896099208473297038),(217,8590934126),(218,1035907086716624945),(220,8597218666330316988586),(225,2072817),(226,837765199746654346),(227,1053937981860438154),(228,1053944578930204810),(229,626472621396763309622911492248),(233,15302074513),(234,74960115971429625296576538),(239,9003105606939358675099),(245,16175038609),(246,72846414757473075223462057),(247,4612231017210057261081),(248,463901001343385614),(251,75264635367615354770325688),(254,337600155745887182784435654594837435768974),(255,1058448728514699406),(259,14905419600110645796898),(260,9298194941127722131495),(262,9335142475223409205418),(263,1134992876326314011),(264,73146727489736452868857870),(265,72846340961487379557114022),(272,819738701105192983),(273,132505983885488),(275,76473487166040116714340466),(276,1139535512979595432),(277,1058470170803470504),(280,16711975069),(281,1085496167621124304),(283,842260551895662620),(284,8634112175920763240648),(289,1058471271322017995),(290,1116994972370288697),(291,837769598330101906),(292,1089973376620331187),(293,1089971177462849682),(294,1089973376486105234),(296,2312442301262406305528384630046738),(297,1139540460647653546),(299,139103657762927),(301,1085496717980688557),(303,972877035583225992),(304,71031291772857638706069642),(305,66498742214450520209424524),(306,9335142501614775640217),(307,47830836396057),(308,4501523500931586908186),(310,125356070871185),(314,9298244509318241820880),(315,1040427732599685255),(316,8855491098307294347326),(317,8855270421928506237040),(318,9150670557827942711496),(322,1035911485366591512),(326,4464575970687882436630),(327,819742001720664094),(331,6936818032266620067982),(332,9150670557278052778199),(333,247715573772009494),(334,1117025214175879373),(336,9335147008513407549609),(337,1049465171377447046),(338,1094506661450473502),(339,4464630029828476837910),(341,16175136944),(343,576523981403512891),(344,139104932888721),(345,549472143847800858),(347,70730646913596251310211206),(361,139104597278893),(362,121509995192518),(363,1116992773749678110),(369,9150296712869919252510),(372,1139543211641249949),(373,126459206049903),(378,74960116079538558221017120),(379,73148682898672905106964619),(380,11677450286),(381,96217939026059),(382,4612095878432226017311),(384,13557293201),(385,34088887386144),(386,1080980472493310064),(387,1116994974383554617),(388,1117024661197946937),(395,136905372762332),(407,7969961829224621981831),(408,1085463728604979342),(411,125359090770065),(412,132506453254297),(413,132506990485703),(416,1035947225669755014),(417,139104395927753),(422,1080950781652107297),(423,70376126898235),(425,277331515939561726010775109666),(427,9187564045425471832269),(434,1135037413930541228),(435,549505682576826430),(436,7896057746692873887830),(438,1080966172666748955),(439,34760712756848120325087279),(441,1135037413930401981),(444,124807925784691),(446,128653464657950),(451,86865445584928),(453,125358554357905),(456,1058448728514674830),(460,563017027590373402),(461,13490135185),(462,1085497268072161425),(463,131957100691567),(464,138549069201438),(465,1085494517279613073),(467,138550948626493),(469,1139536064882999453),(471,1139544311152943261),(472,121510397894802),(473,118211728793746),(474,129207784546474),(475,119311374639250),(476,136355549028477),(478,70730683680983608022089863),(480,1761403),(481,15705350267),(485,806240551976616082),(486,48384350765126),(487,48384350765078),(488,48384350666774),(489,47834259308566),(491,936857586023915691),(496,1026940026482163865),(497,4243142982560129671193),(500,1135032461094518929),(502,1121525515134116054),(503,16174637195),(505,8634112154477668941983),(508,1135039062928752751),(509,74962403921718345767469234),(511,7489927596308710514775),(512,4501419935184130924573),(513,549489738181591066),(514,549489187821797402),(516,1769617),(517,125354862911633),(524,8892389116447317942431),(525,1139540462862213293),(527,7674363499203963584599),(528,86871888756769),(529,596756616634752614512885751836),(537,517946396431851546),(538,1085492869287567564),(539,16242262243),(540,4766938248330156740082952647827598),(541,15705358563),(542,1859799),(543,1089973376619864118),(545,8855148803294063091727),(546,752184154858643506),(552,544997684231815238),(553,8892375604000712237256),(554,2039931),(555,463924642386993199),(558,100067303481398),(560,8892380109248801398926),(563,5111761502976456159723668949491854),(564,109413622153383),(568,977328953398583327),(569,102815008792726),(570,56523997470041351514079371),(571,4722911452513444487200),(573,12483256440),(574,1116979579207491614),(575,125358755258513),(576,16174473351),(577,4612203982416274448413),(578,1117020816129196200),(579,1117024664621220008),(581,8188125231),(582,623996742093032377854448730280),(583,16711360657),(586,95665699823678),(592,15503638614),(593,1089992619281596446),(594,125358285848733),(595,1089999761274945598),(599,114359880827019),(603,1080992565912526906),(604,1040418383730794526),(605,4501419935183594283037),(607,1080992564033568798),(615,85771570913305),(616,837756402578743323),(617,139103053611036),(618,4722875446807511826479),(619,9335137963375833579550),(624,819742003264143393),(629,131953878589552),(631,4501528034770401583191),(633,4280162600086766542898),(638,64684246675877801038110802),(640,1053969871657287846),(642,76473450479729096623751312),(643,1080950782457413665),(646,9335169527061702738093),(647,14026154031),(659,544969643799273504),(660,1080947483117223969),(663,1139513522210095258),(664,136904500183244),(665,1139547061408899277),(667,1085453831523016735),(668,626472622208523650349258932396),(669,4243165518152532975647),(670,129205905252491),(675,309521584070639497802768932919),(676,1745041),(679,100615985512583),(682,9298240006262598221958),(684,571996610170284746407102693518),(686,1053968766843346968),(687,136904500289693),(689,1135033560404377661),(696,86871888314401),(699,85772107784223),(700,76170812682994328076509213),(701,414381198463688733),(703,1085492869354684573),(704,3357573164031870754841),(705,8188182587),(706,563017031214751806),(709,125359091253393),(711,1085493960878817304),(712,1035945575596540038),(714,14315123789751604543522),(715,15089999657227509891106),(716,1121528813669032093),(717,74960116115567355374207008),(718,118209245339783),(719,7342623892687260213382),(720,968361341193633816),(721,10604200046),(722,9335137998013403193519),(723,98414411309094),(724,80273610948675),(725,125358822367377),(727,125359091294423),(728,16175038680),(730,1035908187906162790),(731,1089951383434608754),(733,106994436563929452900040754),(734,1080944184179867760),(735,702641815480746012),(736,1116972981198831736),(740,391843406298734618),(745,9335169526511208628397),(754,7932942212247070113825),(756,684627416971264024),(761,71335294376443485124878506),(771,1053922586415644778),(785,16980312221),(798,139103523504273),(801,837768498281513018),(802,1117021364811333784),(803,463901001410535438),(807,8892393607397661696032),(809,8633918500242373894287),(811,1745107),(814,8412526041763293757582),(815,846779546028187787),(816,1135006073687965820),(824,563016478035976224),(825,1085494515534741673),(831,1139543212648333516),(841,132506654679185),(859,9298001285247925452954),(860,1089998111067545655),(866,8855279414832968810608),(883,72846451628415734097707150),(884,5839020054),(885,8929264525865199591447),(889,129207784300683),(899,131953073455153),(900,125359158403281),(902,131956831797359),(903,576491541783379985),(904,409860003831472150),(906,129206374768782),(907,70376932360251),(908,87421510402183),(909,12215238702),(910,576521231550365755),(911,17594266599438),(912,576527830096863294),(913,66524144877606),(914,810742502202212376),(918,1080949679992578107),(919,1053941280395296874),(921,10671562887),(922,15704998011),(923,12214329398),(924,127005405601927),(925,391843406298734606),(927,12483674158),(928,1094477525801844870),(929,13288743054),(931,623996742093032377856596467912),(932,599232799203086725202068299808),(933,1026919683100868776),(934,842270998598623371),(935,96218677321867),(936,1139543212648366288),(937,16175169768),(938,1139543212648317130),(939,599232799203086725201732698144),(940,125359157911705),(941,1974488),(942,1139513522008596634),(943,118208171548814),(944,118208171557017),(945,11745353882),(946,391858252256043039),(947,76169041809058652980764698),(948,8855279415932480438384),(951,576493741612072992),(952,139104396017880),(955,16912957563),(958,1058471271322018000),(959,16980410584),(960,599219199820696807733807415328),(961,1802445),(962,16980410521),(963,139103523545288),(965,8670811983992216232071),(967,76473192207308664451236044),(968,9335142498862103412847),(969,1139543212648169641),(970,118208171556999),(971,576493191654801437),(972,16980418780),(974,10671595659),(975,12550660235),(977,4722929496602459209788),(978,3357699264821437128733),(979,136905372278929),(980,96217939001483),(981,87421510426771),(982,102815008759955),(983,842260551895662682),(984,1058448728581857446),(985,788217356300238987),(986,842269348257251467),(987,138553297805468),(988,1745104),(990,96217939001494),(992,5387097863744825597977),(994,96218677297287),(995,118211460276366),(996,138552491868272),(997,13758750879),(998,1026937277233299654),(999,72846488431799445792153632),(1000,391843957598208031),(1001,1080992564033478686),(1002,1040432130981970062),(1003,1035891143059628115),(1006,68727195156542),(1007,1035930179346415677),(1008,1089973374874959933),(1009,16980246685),(1010,1026919682631098536),(1012,1089933785812090905),(1013,128658296397871),(1015,96768768688267),(1017,131948845293658),(1018,846779546565255338),(1019,136351656902713),(1020,131957100232815),(1021,1135039063264714891),(1022,563016481593032760),(1023,127007552815239),(1024,9335137998015148032176),(1027,1053951176201199754),(1028,128656149168266),(1029,10671472663),(1031,102265051635847),(1034,131949046661206),(1035,1135037413930401964),(1036,7651246166),(1038,8633918497494601515146),(1041,1085495067169652879),(1042,9298275992726473170974),(1043,752161617823416390),(1045,136354944974934),(1047,16710942806),(1048,86871888822305),(1049,824254950418817166),(1050,139103993176234),(1052,806178421851078678),(1053,1134992876326101023),(1054,114359343890567),(1056,4464503913093844484121),(1057,127007552954503),(1058,68915671611059932532818076),(1059,8633913992245169733770),(1061,797207506949996576),(1063,16242262139),(1064,8486322025257252348046),(1069,132506453704913),(1070,16242229475),(1071,10671538311),(1072,129207784136843),(1075,1139543212648317098),(1077,1058448728581857422),(1079,133056410091634),(1080,4501523521823851372599),(1085,544983387359035423),(1086,1117027414004408500),(1087,544997681010171936),(1089,544965794837291033),(1090,517946396499173398),(1091,1089970077414260850),(1092,2287607951916737445905),(1093,103915594293390),(1094,96218677321870),(1096,8633913992245169840270),(1097,132504641192071),(1098,1058442130840871051),(1099,1974501),(1100,1085497268072218825),(1102,118210050646163),(1108,131951059410991),(1109,91819892490375),(1111,1026942225639629000),(1112,114362766712991),(1113,1080963428250878096),(1117,125358889951436),(1118,16175169712),(1119,136904500256972),(1120,8412526042313250930856),(1121,4612235524110098907218),(1122,125358755676364),(1126,111063963394207),(1127,16174891206),(1132,96217938993287),(1135,1802441),(1136,139104060383445),(1137,128655343706227),(1138,1116992772810154000),(1139,792729753094414482),(1141,6899875013319594303622),(1142,14430109849),(1143,127005338452103),(1145,67623992098848),(1146,1035945575999684808),(1148,6715263390866586460175),(1150,3210012709596625584153),(1151,133056142303399),(1152,4612235507613666000927),(1153,13758603409),(1154,4501523518525920698394),(1155,544969643799281696),(1157,842269349062525062),(1158,125358889861273),(1160,134702725243050),(1161,1080990366889271354),(1162,13959913611),(1163,139103993348301),(1164,114362498146449),(1167,68723436552224),(1168,96217066496030),(1171,15906570445),(1172,562999985160208413),(1173,56523739193092021818949664),(1174,576529479162880062),(1175,1058472370632261837),(1176,563013182924111934),(1177,544969643799085081),(1178,576523981604741182),(1179,8188182590),(1180,4722911482202070376473),(1182,4501523517975896342554),(1183,576490992094674969),(1186,4722875449008146145360),(1187,109412078436487),(1188,83568655515672),(1190,16980517080),(1191,139104530301141),(1192,16980582628),(1193,8855473083357954695207),(1194,128656820764870),(1195,623996742093032377856596476104),(1196,563017031751680062),(1200,34088887451680),(1204,1974492),(1205,594275901000535908575720235037),(1207,563016481593057309),(1209,1139544860908806301),(1212,1080949679992332315),(1216,71032730677460326759514268),(1217,4381495706021261461097490666356870),(1221,562999986703556637),(1222,1139543212648267957),(1223,70376462598203),(1224,74960116142588953004081182),(1228,8929066404872709161106),(1230,86869069840414),(1232,132506453770452),(1233,576523981403512894),(1234,1135039612953878729),(1235,139104396075209),(1236,576490992094666777),(1237,125359091286228),(1238,9150548930945954291766),(1239,132506923581645),(1243,8929070911221921120426),(1244,797232803033186448),(1249,10671571089),(1250,846779546095444138),(1251,1117024664621293736),(1252,1035947225669828810),(1253,102265185591326),(1255,15235178663),(1256,64383048328715367900954771),(1257,563016481593065532),(1258,576527829694210110),(1259,138553901146214),(1261,9335137998015148269772),(1262,13288857739),(1264,9298244509318241714379),(1265,1094477525197996179),(1266,128655075270710),(1267,76473450479738993033724076),(1271,517963990832963606),(1273,1062978718233125003),(1274,100615985512595),(1276,963870381855465495),(1279,1058448728716075162),(1280,52896777140706607632973856),(1284,125359158263965),(1285,1026939476256555165),(1287,102816485294234),(1288,9150404814659709632569),(1290,1121528814205870288),(1291,1049465718582927530),(1292,109407313256470),(1293,1058449279075868826),(1294,8486322025257252274310),(1297,579425457376132977309309067355),(1300,114362498277535),(1301,71031291772843339081515040),(1302,896312544523829383),(1304,1802385),(1305,1094478076094660755),(1306,5276178666734030675997),(1308,1049453075944235176),(1309,1040428282691272873),(1310,103366643761299),(1311,1139543210836074669),(1312,3357586662186302021646),(1313,118211459817607),(1314,132504708784326),(1315,1103514961828012178),(1316,103366643671197),(1317,36876296263881447094837295),(1319,1135011021960085660),(1320,1135011021960126620),(1321,98416425255046),(1322,8929066404873044705419),(1323,752135226322731030),(1324,788217355763269766),(1327,1026942225639669902),(1329,576493191117905937),(1330,8486322025807343861928),(1332,963853886832238615),(1337,797207511177846816),(1338,16174678161),(1341,86871888846983),(1342,810742502202146832),(1343,1135039612953632910),(1344,125359158395037),(1345,15302590621),(1346,977344347165614102),(1349,125359158329486),(1352,15302623385),(1356,9298244509318241452204),(1357,842260551761551502),(1358,118208171581587),(1359,102816753819818),(1360,101716571013289),(1362,6862977020473640075402),(1363,1139539913509134509),(1364,1139539913509036205),(1366,842269349196808334),(1369,1139513522210095274),(1373,16913080476),(1374,1058470170803527855),(1375,62126165450784),(1376,91819892392071),(1377,8670811983991746445447),(1378,69519064343934264601337886),(1379,623994626140594960057253593254),(1380,138554572234864),(1381,6973711525362110013470),(1383,96768768532615),(1384,8892141388779454971934),(1386,1085496717980590253),(1387,138549069307934),(1389,2287535890473804767246),(1393,1139547611097497821),(1394,810742502202245148),(1395,576493740873867296),(1397,9298240006267967250602),(1399,16174882969),(1400,1139544862318485692),(1401,138548129783824),(1402,9298244509318241558704),(1403,128104850071694),(1408,9335156008563756302517),(1409,576491541783322641),(1411,72846488431799445792161824),(1413,128106460790951),(1414,1035926881885814886),(1417,16175112368),(1418,132506721845393),(1419,100615985537171),(1420,70730646913609444308893830),(1423,62869382044766838754787354),(1425,100615985512601),(1427,96217938968721),(1431,391843957598109727),(1433,132506990280849),(1434,1116991675178483832),(1435,824246153319178382),(1437,73146432130146144218251281),(1438,711654513434615946),(1439,1058442681200779430),(1440,576493741343498265),(1441,4612231017210325721117),(1443,1026942225639727261),(1444,9335137995266369200343),(1445,1117021362931589240),(1446,124806650757288),(1447,8412557571359201657000),(1448,1026919682631073959),(1450,9298249016208954138736),(1451,1116978477884440669),(1452,136355146326136),(1453,7490224873471770607772),(1455,1058449279075877039),(1457,138554170097787),(1458,1135009369000501275),(1460,4722875423716425531439),(1461,36573806464468972835561497),(1462,8928737574470683975702),(1465,1294399),(1468,1035914785915191329),(1471,139103522988177),(1472,644064778452729887),(1475,15368953979),(1476,3357586661636411891726),(1480,102815008792721),(1481,16241868923),(1482,563016477834666016),(1483,96217939001489),(1484,87421711687819),(1485,102264782938136),(1486,97315168149536),(1488,68723436617760),(1490,73145878858448118838509682),(1492,102266796204086),(1494,132506923409578),(1496,391830761847857166),(1498,131953677680751),(1500,1058470170803527819),(1502,67077793103919),(1503,8928940288138948984946),(1504,66524144861216),(1505,824252750724522122),(1507,102264246067216),(1508,1117010369292337304),(1509,12282224775),(1510,132505715474608),(1512,7969804172997873025160),(1513,76171182140359338062487722),(1514,8634040080387332194393),(1515,1035913683047768091),(1517,842273747645841542),(1518,1089999768120082543),(1519,1135035764393869423),(1520,1053968769125048378),(1521,1053968767246000158),(1522,128658296397914),(1523,8633724803119682150415),(1525,136905037275306),(1526,8707921663066107158703),(1527,126456320450662),(1528,1080966173405634672),(1529,1116994970424639603),(1530,86871888060443),(1532,1117024664419237999),(1533,576527830096896062),(1535,594257163425198727807384281120),(1536,8855473063568490938479),(1537,139100771573917),(1538,6936818045460759527558),(1539,1089933785946120219),(1542,71031291808897980798419078),(1543,15704973435),(1544,7932924206644854997131),(1546,9150427321111833264248),(1547,8634112134683976319087),(1548,9150670556728431083718),(1550,1085468127255675049),(1551,76473450479738993235148974),(1559,71032878246906568029356166),(1560,4464630029828477083673)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568015 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e2c1988c0f04f1 0xf405080210312 0x6e28b801b00ca 0x23f2010c0b91509) (w 0x196301863b16ca 0x1b2a0edc0171079 0x93213cc63105fa 0x216c60c424d8a3a)) (q (w 0x936126828085fb 0x180a196c51d0021 0x27ca198c5f50a86 0xec24d435f86b2) (w 0x1c40d4403b86b2 0x51430941a98006 0x13142d143f18c5e 0x9b430882f90a86))) (q (q (w 0x10845bf883b0142 0x110630285770c26 0x126e4ff8a4f1435 0x187a25ec16d1165) (w 0x147c30a44ed93a6 0x151c308455b8986 0x148430a45478c1e 0x18342a3860b0986)) (q (w 0x2bac4e783ca8a8f 0x6fc15f8b5f147a 0x15ce5e984968adb 0x184427f853f09dd) (w 0x6fc2b685730862 0x185c2ad860f0a8e 0x24c426284c10c12 0x10c62a9861d099a)))) (q (q (q (w 0x13be06c80d50b81 0x2a42718bed0389 0xe245d683550956 0x71628a802e8153) (w 0x12822a3c51f0339 0xee407144a18182 0x13045a582f1099a 0x17021dcc6a30dee)) (q (w 0x2bac5af455b80e2 0x16da2b6c1bf0ae6 0x6ca2bbc07300da 0x124446745878022) (w 0x168e01e81b28b27 0x132c376829510dd 0xf459d45ad8cea 0x16ce2ff85df02a6))) (q (q (w 0x16b4345832d01c5 0xf405085b30512 0x28418645ad8bfe 0x172e02385b3807a) (w 0x8142ebcbcd0eb5 0x16b62d683a50b96 0x19d42d68abf0df5 0xa243f445ad808e)) (q (w 0x12622d6c5ff0b5a 0x12ac0d3845b1372 0x5445787cd08a6 0x10b457787b9121a) (w 0x132c37681d30726 0x131437d84c90dea 0x116e37185ad0cea 0xdc423c81d90449))))) (q (q (q (q (w 0x12ac031835509c6 0x74c22d85b1121a 0x1bd437d86ed0726 0x1b8c26484c50996) (w 0x18e07885ad0cea 0x12a402b841b0a09 0x141451f850c80af 0xf4050830a83b3)) (q (w 0xc2e5df8ba4844b 0x1bcc44a88ff13b9 0x23640c385b706e3 0x1ec3f0441b80c6) (w 0x233203dc2c71732 0x130c3768a290872 0x1e2c1018b9301c6 0x16dc567801f003a))) (q (q (w 0xf409e809700f6 0x18c0508067172e 0x24fc34540678df6 0x1bec10a858d01ae) (w 0x61c2db407b8bbe 0x15da03dc06300f6 0x1ec09e81390206 0x1ee02380630fc2)) (q (w 0x4342bb8ac30b6d 0xb1c03d80631436 0xdc420d85ff00ce 0x124c2ac406780c6) (w 0x63447787ff0706 0x1ee03b8739066a 0x3cc50d8b6d0d41 0xb1c03180c10b92)))) (q (q (q (w 0x206431b868b008e 0x1bec26186ed0a42 0x16242c3406780ce 0x19c37d85130e02) (w 0x236417d830a80cf 0x874109430b80c6 0xe42109c479030a 0x1c021b8c01d002e)) (q (w 0x106e289868b08ee 0x1bec1098219110d 0x18c21b86f50982 0x116e2328ad48873) (w 0x55207dc0fb0da1 0x100c0e68033008a 0x2442019c11f0566 0x4c431b4045837e))) (q (q (w 0x55616f8226823f 0x2840288079023d 0x15141cc411f80c6 0x284375812e839b) (w 0xe66050884a844f 0x147c2ff80bb0d81 0x1ae431b82710616 0x5e40c5868b044e)) (q (w 0x20045ee811f0402 0x1f8403180a10dc6 0x142c2b5411f858e 0x89e1c7885b0756) (w 0xc2e29087570d15 0x221c37184db044d 0x89e031821d0432 0x148438087cf0d15)))))) (q (q (q (q (q (w 0x26342b58bdd0a12 0xf5c3c8438f8142 0xe3c1d588990676 0x87410c88870dc6) (w 0xc2c5ee438f80c6 0x1f84113838f0952 0xacc163811f040a 0x73438182a90142)) (q (w 0x47e008803d0e2e 0x89e0db80910419 0x6c40df81cd0d41 0x10c40441cd80c6) (w 0x2e8435042a98706 0x11c03180a11456 0xe02185c28b0567 0x8421c7c2011616))) (q (q (w 0x47a108c06300a2 0x47e0d8804701f6 0x208a1d5c38f09c9 0x21ac55e80190112) (w 0x28409840198f62 0x4c660386368113 0x1c021ebc32b1489 0x113c40c44038f9e)) (q (w 0x11c050847688f3 0x1624290868b00ce 0x19e37d85130e02 0x64223bc30b0e01) (w 0x11c0508b5f040a 0xf4185419180c6 0x1a2c0c881550e06 0x144c29086730e02)))) (q (q (q (w 0x5560338063037e 0x1d220c8c5330cfd 0xf416380470142 0x106a185c5210d16) (w 0x11c05081fb0316 0x1a8438182d1007a 0x55437188010c36 0x62e031830b00ce)) (q (w 0x1c0c0c580fb0399 0x1a8403386e31002 0x3ee30d830b02aa 0x64208fc11f0d41) (w 0xf43c0418b8a26 0x11c05080fb040a 0x542bf40fb82aa 0x64625688bc802b))) (q (q (w 0xc7c1df83a5009a 0x544d0842b0852 0x3ec18580670dc6 0x11c0c58703173a) (w 0x19c37181550d42 0x13601e8b40802b 0xe4c2908211071d 0x19e03184790556)) (q (w 0x2840338bfb0df5 0xf400a86f5109e 0x144c1b2840280cf 0x5c41c981c30856) (w 0x28426084390df6 0x19c00a86f5008e 0xf407185210d16 0x560508015109e))))) (q (q (q (q (w 0x18c24888b10261 0x1bb426186fb0726 0x1c0c00a8bdd039a 0x7f429a8a0a80cf) (w 0x47c1c0861b0676 0x138c26f8bed03ea 0x2f7403186e300ce 0x1bb426186fb0726)) (q (w 0x138a033c6a1002a 0xe4c2b780470732 0x1bb407884c30df6 0x13640dc40fb802a) (w 0x47c53984e4823f 0x1bec1c9806304d6 0x15bc00a86ed0986 0x1c0c167806701f6))) (q (q (w 0x19e02386a101e2 0x11454f81f708ed 0x47c00c821d110e 0x19c0df816304b6) (w 0x217403186e30e06 0x1bec5ee856f04d6 0x5437680f10986 0x26343c98886808b)) (q (w 0xe4c02282571552 0x3c45ee84c30df6 0x5442e86ed00c6 0x19e39086fa808b) (w 0x1bb4050832d0386 0x114345803d002a 0xc64259827c808b 0x1bb4050806681f7)))) (q (q (q (w 0x4c6008803d002a 0x55600a892f17b9 0x1b8c45f83e501e2 0x17fc14a82b281e3) (w 0x2f7414c8155121a 0x4c4078870101c6 0xf400a80a10dc6 0x11600880450e06)) (q (w 0x14403c8bb10c6d 0x22ec54585ff0d82 0x11c371829d121a 0x1160228063002a) (w 0x14c41f2815501c5 0xf405086e3008a 0x1bb405080670022 0x116008803d002a))) (q (q (w 0x1d6c02283930261 0xf400a86ed00ce 0x48a00ac0110142 0x17dc3be40458992) (w 0x17ec26381b2808f 0x17dc5a485fd0b12 0xf042fc83e50c02 0x180c2a0895880c7)) (q (w 0x17ec26380a100c6 0x147c1f286010bf2 0x19e28d801480c7 0x17dc08a804700c5) (w 0x103425d404787be 0xf24179894880c7 0x4c6023875a81e3 0x17e4261851b00b5))))))) (q (q (q (q (q (q (w 0x3c409885fd0a3e 0x3c6311883080b7 0x52098c5190029 0x2ec34441558a22) (w 0xf7436941b38bfa 0xf441e983a90bea 0x13dc52341cd864e 0xf6c3ad409d813a)) (q (w 0x7f605b805a83ef 0x175a108c0f90535 0xe4c1bf42998726 0xc6c19f82fc8537) (w 0x7f453442b3890a 0xb462e4802e83fb 0x107217ec363119d 0xfa451883210646))) (q (q (w 0x1dc0df82a88617 0x213c4ea43198666 0xf428d80a10dee 0x136c39086fc8637) (w 0x146c18d81630022 0x1bbc18c88e7087a 0x1dc1c080050142 0x217a18cc03d0666)) (q (w 0x14001811909de 0xc6e26389368233 0x4a208cc3190231 0x280431c81298142) (w 0x28f4163803d0142 0x178218cc10d01e6 0x5040a1860104da 0xc640a0c61d0dca)))) (q (q (q (w 0x50e084810d0c72 0x394361814103a9 0x170428f86390216 0x39607988ef182a) (w 0x36c2e0801b03a9 0x75607280f30792 0x21744d18abd0ded 0x1040d4851d002a)) (q (w 0x10601e86ef0142 0x170408c81d50d85 0x18e2020c0e50082 0x28402880790266) (w 0xb1c0508a0081cb 0x1b9a08cc0e5007a 0x130c37b86fd0fea 0x1f5437786e5098e))) (q (q (w 0x46419680a101c6 0x90415e40e3807a 0x1c403b85c10286 0x80a071c11901c6) (w 0x1a3405080e514ae 0x46415e822f01c6 0x28441c82be83ab 0x5e4071868d0232)) (q (w 0x1f142ad820281c7 0x38e0ea814301c6 0x1e431c814b01c9 0x396446806b0bc2) (w 0x28437784c3004d 0x7ec10e86fd13c6 0x1d3c03b85c10286 0x20aa08cc03d111a))))) (q (q (q (q (w 0x464290868d0182 0x223403c863901ca 0x1bdc263893481cb 0x3b41f080c30da6) (w 0x30405b86c30c02 0xf404a80a10dca 0xb141178a5304e6 0x1e431c8aa10142)) (q (w 0x1bbc0cf8179002a 0x50c4f1818510ba 0x1d3c44680770b82 0x30e07281810d1a) (w 0x147c07180c10d85 0xb8431c8a650282 0x2cd434687bd03ae 0xb14507824114a6))) (q (q (w 0x140048143147a 0x1dc0b340e38186 0x2cd40eb888b0fde 0x38c0618a0f0586) (w 0xb740a0804081cb 0x239c06181d7166a 0x38c020411981c6 0x4c073819a8287)) (q (w 0x50432f85c1003a 0x2cd412a82590286 0xafc1e5812d0186 0x30e07180e50232) (w 0x85c2f0814b0081 0x38c07288e70186 0x30540bd82028083 0x39402086391242)))) (q (q (q (w 0x150c369404181c6 0x6fc02040c38e0a 0x3964f1801481c7 0x20c208cc4130f1d) (w 0x74a0a0c421091e 0x50e210883107e2 0x17620bdc03d1259 0xf45b441d58296)) (q (w 0x171c0a485c2842f 0x54c0a585e684ab 0xb3c09b425584aa 0xaf610c8b3e84b3) (w 0x263a17fc2ff126d 0x147400a4319807a 0x8fe11f8014863f 0x5219dc4fb0029))) (q (q (w 0x13a421b43638e82 0xe3e27c801486cb 0x92a186c03d0619 0x140c00a424b89d2) (w 0xefe01e852c8733 0x155a1e4c03d0a55 0x13a429243d1807a 0x926274824887a7)) (q (w 0x1e8a1f0c03d0edd 0x13a442e43f1807a 0x1036274887c8807 0x5220dc03d1289) (w 0xf449c4437929e 0x11de01e89348873 0x295223cc03d127d 0xf4531448589d2)))))) (q (q (q (q (q (w 0x77e0ef8014891f 0x5224cc03d09a9 0x13a428644bb9466 0x13662748b5489ab) (w 0xaba277c4e90a71 0xf41a742af807a 0xa961528014869f 0x1c3a27bc03d1321)) (q (w 0xf457344f9807a 0x140e01e859a89f7 0x14ca282c03d1255 0x13a44db450989d2) (w 0x144601e89a88a1b 0x2c0a1fdc3fb0029 0x13a45c94519807a 0x147601e87968a37))) (q (q (w 0xbda17ac03d05e9 0xf438e42f789d2 0x4627480108a4b 0x129a295c4e91331) (w 0x213a253c03d09d2 0x13a4132452d89d2 0xae274802a84cb 0x52106c4e90419)) (q (w 0xebc00a42a18542 0xebe274843e802b 0x9e01e84e9004d 0xa221fc4e90945) (w 0x13a40ec4029807a 0x7662748226807b 0x11ea0c5c4e90315 0x1a7a113cba90516)))) (q (q (q (w 0xbac19244a38e5a 0xe7c1158355060a 0x16740868a5885d7 0x167452c44e9821e) (w 0x35427487bc8a67 0x1b423a45338a66 0x13a42998c110f6a 0x1b40e08a1c88eb)) (q (w 0x4143d941c18006 0x159c2598b0089d3 0xbe2299c1750ad2 0xbe229ac57d0992) (w 0x1fcc36645398142 0x1a1c26086888a83 0x1a040c784768a8b 0x4d452f45578e6e))) (q (q (w 0x156624f83d0826b 0x24da2adcb7f0b99 0x53c30545679752 0x156a2b5c5ed082e) (w 0x156e2b5868302a2 0x156e2ad84170c15 0x4c4342846f0835 0xe142ab8437093e)) (q (w 0x18f42c586890d1a 0x1a0c0f582b10856 0x106e27082b18ab6 0x188c601818f0acd) (w 0x182a20dc7370836 0xac42e6841b02a2 0x106e0bd868e8563 0x1a3c39b817b0d01))))) (q (q (q (q (w 0x127e0c782b108df 0xac40a283e90c49 0x182c0a885cd0d06 0x97612e829e8563) (w 0xac414fc6831505 0xff41e742b1893e 0x18940ce893704ce 0x26b401785ed0142)) (q (w 0x284601841a84cf 0xfa45d485a287d3 0x10a2133c68104ce 0xe3446243e98b5e) (w 0x99c1f48a09082a 0x1a0c54042678d06 0x63c21443e9831e 0x1892133c26707d2))) (q (q (w 0x9a1f4c66308ba 0x155c14f441b8986 0x2a4224fc155053f 0x127c34182670eb2) (w 0x127e09885d284cf 0x1352270c1730ee1 0xc941a484e703ae 0x5cc38483bb0826)) (q (w 0x138420682d3096a 0x104c19242d382e2 0x216c21683430777 0x5cc2b485650732) (w 0x127a1a1c2d3096a 0xb4e169834303ae 0xc5a1a1c151001d 0xb4e0b982d315c6)))) (q (q (q (w 0xe660b581b714c9 0xf82206c2f30a4d 0x14d409143e1858e 0x12d62628582893f) (w 0x184a26ac07b14b1 0x4ea270c5f7029e 0x1a40278083006a 0x138431e834b0716)) (q (w 0x13843c380c71062 0xd620b840f0826 0x13e53e815115c9 0x5bc1dd83f50efd) (w 0x13e2078035009e 0xd402781750f09 0x13c0b98784809f 0x514062404f806a))) (q (q (w 0x13c01a839b09a6 0xd2e2a58bbc8107 0x12121ddc4ff0871 0x1cc13b440f821e) (w 0x121614484f884ef 0xa5a270c5210e35 0xa5e0868a3d03f2 0xc14273c4c1126d)) (q (w 0xc8418e81f31626 0x169c16241f38646 0x2d4459a872f03e6 0x56c086829705be) (w 0x5e4179840f0a5a 0x4345078b5083e7 0x6fc0b1815b0896 0x6140c6846503e6)))))))) (q (q (q (q (q (q (q (w 0x148422e8513081e 0x56c03c839082b7 0x13740d389c6830b 0x69e421833508d6) (w 0x4fc05a81cd100d 0x242c0e6ca9b021a 0x1e41018201034e 0x144c0ad818506ca)) (q (w 0x1384290802f081e 0x103c03c81cc82b7 0x1ce40c681a6830b 0x144c1b2818514b2) (w 0x15b20c2c521081e 0x9dc2cf84650832 0x148403c81bf0722 0x616290802f030a))) (q (q (w 0x6120d3c46d0791 0x73629c818582b6 0xc74223875305d5 0x5bc22584490646) (w 0xbcc34141f382ea 0x55423b86c8852f 0x145c14b851303e6 0x4043b1862e852f)) (q (w 0xd4434c893d01e6 0xbc11581630d92 0x148428f82f90dba 0x7cc26284c10262) (w 0x5bc22584470aea 0x2e1c49b42eb82ea 0x5d40b9816f0cc2 0x225c37042eb85d6)))) (q (q (q (w 0x1b82175c0a105d6 0x28436e889709ce 0x58c24a43058022 0x225c2bd86e10d32) (w 0x44182822b06a2 0x134c0b7844702ea 0x1e64203844b063a 0xc1605082eb0d92)) (q (w 0x58c17c8a11042d 0x225c2bd86e10d32 0xa5c223822b06a2 0x1594163831d09a6) (w 0x1e64203844b089a 0x5cc05082eb0d92 0xc1418f817502de 0x5bc1e1893682df))) (q (q (w 0x284182813103e6 0x5ce245863082df 0xcb42d14175865a 0x1fac1ac85b483e7) (w 0x2ef434f42178996 0x1b2c388869a8457 0xbe429a8be6852f 0xc0e383830285d7)) (q (w 0x2a42182c17f165d 0x130c365431d82de 0x15438f43218d9e 0xf0e60b89368647) (w 0x4521e4cbbd0c69 0x10b2207c16f0cae 0x10b204dc09b076e 0x26e207809b07aa))))) (q (q (q (q (w 0xc921eac16f08fd 0x5bc3c2432582de 0x10660b7877e881f 0x1f32223c16f0f0d) (w 0x5bc08a444982de 0x112e0b788ba822b 0x22fa226c16f10b5 0x5bc486447f82de)) (q (w 0x360b7800c892b 0x1a005c16f0015 0x5bc4ed400782de 0x13760b789a089a7) (w 0x1d2a270c16f0e11 0x5bc45744e782de 0x156e0b788c089f3 0x157a2b2c16f169d))) (q (q (w 0x5bc19b455f82de 0x102e0b7840a866f 0x2d222b3c16f0fc9 0x5bc121456b82de) (w 0x15be0b78b468487 0x19722bbc16f1411 0x5bc422457b82de 0x15fe0b785aa8afb)) (q (w 0xce2046c16f0119 0x5bc52f433982de 0x16260b788c48b0f 0x2dfa0e9c16f03a5) (w 0x5bc1c5458b82de 0x16360b7867e8717 0x65a2cdc16f12a1 0x5bc132419782de)))) (q (q (q (w 0x114e0b7845284cb 0x2021f6c16f07d9 0x5bc012408182de 0x9b60b7826c804b) (w 0x2a2a1abc16f06ad 0x5bc4d5459d82de 0x12960b784a48b4f 0xaca18bc16f062d)) (q (w 0x5bc0c542b382de 0x14c60b785308317 0x16622d5c16f1001 0x5bc08c459982de) (w 0x4d60b781348233 0x8c22d6c16f1505 0x5bc21a423182de 0x10d6265899c82df))) (q (q (w 0x1aa2025c04b0841 0x30404245af8a9a 0x230a2dbc6a7010b 0x1acc2e0c313062a) (w 0x1cfc29a8a4a8b87 0x122409083150622 0x30437441218d22 0x147c35343118c52)) (q (w 0x127e24f871a8a6b 0x172e28985c10d61 0x1acc169815b0621 0x16bc28f86a70b96) (w 0x9ac24f81e10262 0xc54438449f8b5e 0x1e440545cb8626 0xc44374849f0242)))))) (q (q (q (q (q (w 0x16dc31441218a6a 0x127e0f2830c8623 0x170229ac21f0bad 0xb1c2d545b78a7e) (w 0xa2c1868527040a 0xc540088870861b 0x62c09845278626 0x1aca090c1210d5a)) (q (w 0x144c35881210b6e 0x12042d441218262 0x70403c8187027a 0x18a20c5c12104d6) (w 0x19c353818b010a 0xe420c5c527010b 0x11a603c8a2908d2 0x18a2240c14b0a09))) (q (q (w 0x174410e848108d2 0x58c08f84e5043e 0x6fc09080850806 0x47e135818b0d22) (w 0x620c5c5270d21 0x62c201816309b6 0x4841358085023e 0x6422b86668033)) (q (w 0x4843558315061e 0xc5418784568033 0xaaa042c1210d56 0x6fc090826b0372) (w 0x62e26d8bea823f 0x9ac28a84690621 0x87414586b10316 0x21433381bf023e)))) (q (q (q (w 0x172c0aa40858032 0x21604284550d22 0x64042828b0d61 0x16bc18d401985e6) (w 0x1ab409086ab05e6 0x131417f40198032 0x199c00880190d5e 0x114208fc155010b)) (q (w 0x643578315061e 0x48409886aa8243 0x216042811f0d62 0x1aac08fc4c30b45) (w 0xe42090c0190d5e 0x4842a686ad104e 0xc3c354834f0d22 0x1abc35584c3062a))) (q (q (w 0xc4404280790032 0x106c357412180ce 0x1aac09080a10032 0x7840ad83108243) (w 0x214135820d0242 0x14fc35981210a3e 0x152c348852d037e 0x56e0908131010a)) (q (w 0x5de17881770d21 0x62e29381310241 0x27fc086851f0621 0x48409884f5045e) (w 0x13043568313062a 0x1abc0bb815b126e 0x2140c586910032 0xe44114846685e7))))) (q (q (q (q (w 0xd7c37983590e9e 0xbcc2d480710e9a 0x23bc27a822f057e 0x62c34881bf0262) (w 0xc5449b84c10d5a 0x5dc00c86af0626 0x660ad80850242 0x48a038c119084d)) (q (w 0xc7c33e40858a86 0x148433e41218032 0x122c355415b8032 0x484008866702b6) (w 0x130c0e186ae82b7 0x48435885c30d56 0x23643da85a882ef 0x1a440ad80cb0f5a))) (q (q (w 0x6433e8b7305e2 0x17c41ee83cc8197 0x24dc29186a70196 0x19f4189830f02ee) (w 0x19f429086b10032 0x6433e85170032 0xc9200cc1210022 0x15ea065c32b06aa)) (q (w 0x6fc0ff8aad141e 0x20c41ea82548243 0x5de1d689d082b7 0x2bca0c5c3971485) (w 0x53c0a9861f1722 0x52431d42298eee 0x1c3409142298452 0x78401442f183c2)))) (q (q (q (w 0x4cc25086888053 0xa41848937093e 0x4ce06089ee8053 0x5ea179c1ef0d45) (w 0x284013417b8142 0x9be050826e85ff 0x1e00385651565 0x132187c0a11481)) (q (w 0x6ec2864311858e 0x2fc449b41bb85c2 0xe7c2d143138142 0xc0e3de8302862b) (w 0x15da18dc1310e19 0x61c386432b87ea 0x1b3c18f852108ee 0x13ac2c1435f8142))) (q (q (w 0x120c09843cd8d3e 0x1a7c36783cd0e1a 0x1da40c3840f0dfe 0x1eac0818619000a) (w 0x14621afc35f0d12 0x61c18d43cd8512 0x1b3c54285ac87bb 0xd7c08189f50366)) (q (w 0x32a081c6bf07ba 0xe5418089190f72 0x2e5c065c70d0ff2 0x25c59380ca8367) (w 0x1745da40978366 0x128c05083028197 0x17740a680d30196 0x25c30c835f0bfa))))))) (q (q (q (q (q (q (w 0xa2428e40cb8206 0x5362ee814d0367 0xf3417c43018d12 0x6dc0d743038142) (w 0x26413082b7039a 0xc0c0f087bd00f2 0x32c34483010d3e 0xd7c2fe8009000a)) (q (w 0x40c04b85dd0c32 0x1e42c840cb87ba 0x10141a88bb50a42 0x1da434f814d0d12) (w 0x186404b80cb01e6 0x1435f83a90206 0x15d41af85fd0d9e 0x147c386409787ba))) (q (q (w 0x1b3a04bc097030e 0x24da065c0a10a4a 0x2843678551012e 0x53629186888207) (w 0x1bf20d7c0a116d5 0xd7c2fe81551266 0x1a7c08682c1058e 0x25c01380a10206)) (q (w 0x2b2449b42618142 0x98401383628603 0x1a7c04b8009000a 0x17f40a780a10206) (w 0xc02004c61906be 0x40c34f80091806 0x12ea004c0a1012e 0x2431a81090622)))) (q (q (q (w 0x9c1a7869e804f 0x1b1434f40278d9e 0x10ac1b581250196 0x142d68495082a) (w 0x9e01385fd014a 0x4c43868c2f073d 0xe542c38a30812f 0x16040a385dd0afe)) (q (w 0x25c34f86cf0bfa 0x18d4002826b004e 0x13842ce40978012 0x25e04b831d0b5a) (w 0x2b6a065c32b0639 0x16b406585fd03fa 0x25c028806b0bba 0x2431a80270636))) (q (q (w 0xc7c34440278142 0x32c2d64027804e 0x1afc47e85fd012f 0x2431a836d0a46) (w 0x2ed417f40cb8142 0x32e01380cb00ba 0xd32081c5230d7d 0x32c0a485fd0816)) (q (w 0x18d2065c0090c6a 0x32c344800908e2 0x1afc36780270752 0x1e0a092c5ad07ce) (w 0x51e2d6844b0ade 0x1bfc1dd855f0df9 0x17f40658689082e 0x9c0a386bf024a))))) (q (q (q (q (w 0x32c01084288197 0x9c36781470d7e 0x2431a81250bfa 0x9e442869e8043) (w 0x18d40108979025d 0x8428380a10012 0x44c0bb40cb8012 0xddc2858c2f0492)) (q (w 0xeb405383d9078e 0xf9c28f84270b4e 0x95c23b4113800a 0x4436781830226) (w 0x7f428f80b504d6 0x18d406580c10d7e 0x44e05080210012 0x496050870d08ed))) (q (q (w 0x15b40a3c39f08ed 0x1b3c37f84830d3e 0x51a124c0a10806 0x1b3c09282490226) (w 0x1afc28f80210c32 0x2431a80cb0182 0x25ac0a680cb8142 0x18d430c86cf0dfe)) (q (w 0x802089c0090042 0xb40c081a5146a 0x9ec1c680a701da 0x99455484270b4e) (w 0xbe42908403073e 0x186400283131112 0x1a2448284070a0e 0x844bc80110196)))) (q (q (q (w 0x162c2ee80b50d9e 0x2431a80b90bfa 0x60a016c0a10226 0x44016805d0a42) (w 0x25e409780cb0d12 0x2401085070c6a 0x104c215402d8142 0xb4081405d8b12)) (q (w 0xc7c016c0cb0d12 0x29c3d28688814f 0x205431a86190d9e 0x84004802d0286) (w 0x29e050812e8043 0x9c205cc0a103d1 0x2844b041038142 0x49605082728227))) (q (q (w 0x23f2097c0a10fb9 0x28448341478142 0x60e0508b06829b 0x19c20f4c0a108ed) (w 0x28442042498142 0x600c800084c3 0x23a05ec0190179 0x2841b340198032)) (q (w 0x9c60508502811f 0x1612139c0a10519 0x284253427b8142 0xbe60508b88851b) (w 0x10c2032c0a100c9 0x2841e443018142 0xc4605083c28607 0xd2a175c0a105d5)))))) (q (q (q (q (q (w 0x28411543138142 0xc36050830c8457 0xa2195c0a1093d 0x2d405340298142) (w 0xd2e1b480588143 0xec21a7c12d09a1 0x14541f6435f8766 0xda62cc831686cf)) (q (w 0x72a0ddc1710375 0x116c15e41cb8a2e 0x61623a8184857b 0x168a1b5c5370841) (w 0x5ac0ca438d8fd6 0x10841368830832b 0x168c2e4854484db 0x1f4c0608544875b))) (q (q (w 0xece26086168763 0x1a1c34e8b950ded 0x1fac14643c38df2 0xf2622a85a2878f) (w 0xe24255803b0151 0x2a607980888077 0x10aa07cc0f9014d 0xfb63e483dd8b3a)) (q (w 0x16ca202cbdf0b45 0xa9c2fe4413840a 0x9340d1857a8837 0x15240cb41a38402) (w 0xc55281a3097a 0x148c2908201000a 0x68e0c480770722 0xa6c449849104f9)))) (q (q (q (w 0x145c29082030726 0x68e0c480770346 0x1a9428b824505e5 0x802126c0590bde) (w 0xbce0c480770826 0x247c30182950e09 0x33c12682f30a2e 0x80410281a301ba)) (q (w 0x3760c480770722 0x35c06e874304a9 0x1dc0d180cf003e 0x15ec17381ca81bb) (w 0x20c4078883311be 0x168a078c255006a 0xf842b441cb8a36 0xe0c1c984911226))) (q (q (w 0x3c417f82570702 0xc55280dd0a42 0x35c10082050406 0xe440d180cf003e) (w 0x33e18f818900ee 0x3bc05280230b79 0x2dc01340a581d6 0x147c02c40d78512)) (q (w 0x3ae1b680dd8b92 0x3be1b681370d3d 0xc402980a50bb9 0x16405a80bd07d6) (w 0x196404485c9014e 0xa0c14383090b2a 0xdb413586590dbe 0xb2c16480d70bfa))))) (q (q (q (q (w 0xc634f80ef0946 0x1352029cac114b1 0x132c17f40a5830e 0x7240ca884681df) (w 0x62611a888281e3 0x168a0a6c2cf0299 0x15bc13141958662 0x1842d141a387be)) (q (w 0x80626282fe8393 0x93630f83010c31 0x56a131c0d910bd 0x10a2143c26311da) (w 0x95421083e70aee 0xa1e143834704c6 0x8c164c3d51061 0x56a011c263050e))) (q (q (w 0xd7c197426384c6 0x1405584290aee 0x98c1f380d101d2 0x2c421440ab8046) (w 0xf9c12f80e90156 0x8c002826301a2 0x41402481a28047 0xf9c02387c107ce)) (q (w 0x8c20a8a9d085e 0x1261f380c6808f 0x11c2c440ab885a 0x1fc5e840478156) (w 0x16841f387610ebe 0x5a40b2815300b6 0x1e7454e8023001e 0xddc1ec400f808e)))) (q (q (q (w 0x4e401c8117013e 0x12406380cd0ebe 0x1022007c047001e 0x13b430e404787ce) (w 0x101c2b783a7029e 0x19c1f2805d0856 0xe54023805b085a 0x20ec31d400f801e)) (q (w 0x16e1dc87048093 0xe5412a80970841 0x23b412a405d801e 0x2ae02e842c80ff) (w 0x2aa058c06b0a71 0x3c03f82c907ce 0x87c29c400f80ba 0x1fe296804480bb))) (q (q (w 0x25c1f384090841 0x52c16b40ab82b6 0x1f042d040cd91ca 0x22743cf84731722) (w 0x346011800f0156 0x17942df80470685 0x2274011879f01a2 0x14e2007c00f0156)) (q (w 0x26c09e4023830e 0x144c3f5404780f2 0x2ae10c85388137 0x14e2068c1b70a71) (w 0x7fc29c40e9955a 0x45e203853a820b 0x7ba090c1210a71 0xcac38f415b88fa))))))))) (q (q (q (q (q (q (q (q (w 0x27bc2a041a38512 0x4960bc8124836f 0x18d20bcc9130b45 0x131c37b411f823e) (w 0x8641cc41ef8dde 0x4dc133860a83ff 0x1a1210cc2cf1686 0x186210fc6890986)) (q (w 0x130437c425f8766 0xb3c27b42638dfe 0x96438242878c76 0xce42fa42598d1a) (w 0xb2609685710292 0x962165c5090b19 0x103434042598202 0xc3433d42d7859e))) (q (q (w 0x134c22385b085cf 0x12a41c985091132 0xf6c099818e85e7 0x147c02c839300e2) (w 0x1c617f852105e6 0x262c2f783390c19 0x147c02c83a90872 0x1a8c33d86a509fe)) (q (w 0x1d9a099c52100e2 0x147c02c81010432 0x1c4290813304b2 0xba400a864280e3) (w 0x4ce16a8954802b 0x193a038c0710261 0x63e27f82cf0ab2 0xa2c28f87d100b1)))) (q (q (q (w 0x148434082350da6 0x1c609880710d2a 0x74c21581170bdd 0xb2400780e10292) (w 0x1c4096836b072e 0x3ac34440718262 0x372075c52100e2 0x8542d940dd8202)) (q (w 0x1a3406e86a2822f 0x7f60fe826e81bb 0xc9c02c83a90ec9 0xe5403583810a3e) (w 0x21fc29c81170b9e 0x3ac06e867b060e 0x123c30540dd8a42 0x8d40fe4117842a))) (q (q (w 0xa7c08b85cc83fb 0x40428f80590b92 0x1641d48b1e822f 0x131429c806b0a3e) (w 0x40408b83950b46 0x148400880eb01ba 0x147c4fc888481bb 0x1a5436986810516)) (q (w 0x17f206ec52101ba 0x17ba075c34d03a6 0x221208bc5cf03a6 0x2c7a066c2b1019a) (w 0x14e4066839500d6 0x3ac08b8101096a 0xea429082b10182 0x3840088071025a))))) (q (q (q (q (w 0x37400781490296 0x6ac0e985f480e3 0x4b406e814900e2 0x105c51840718262) (w 0x37610384fa819b 0xef208bc3a70819 0x130437e41ab80ee 0x49c37e42078dee)) (q (w 0xc24145805a8433 0x25c518825480b7 0xa7e0f785a284b3 0x168a16ac39f0519) (w 0x95c2d842e997f2 0xbce28484d30b46 0x1c140388bf3053e 0xa7e0388bf305d2))) (q (q (w 0x162179c07105e5 0x1a3c19c852300ca 0xce4352812d03fa 0x19619c8603052a) (w 0x3b20fec49501d9 0x3dc08e80a30142 0x12ac24a85b1080e 0x81415584e3035a)) (q (w 0xa5430181d3044a 0x1a9430f83930506 0x1a3c0898539019e 0xe9c30f80f7026e) (w 0x1bc42d184cb00ca 0xa7c03882f30d4a 0x51c0808be480cb 0x15ac24a80590aba)))) (q (q (q (w 0x95c1c985b101f6 0x19403885a317c2 0x1960388065080a 0x1854050c2650c45) (w 0x17f406b86888147 0x1cb46008097019e 0x1c3437989130042 0x87a06bc39f0806)) (q (w 0x51c0c480590a46 0x17e2076c9130202 0xb3406b84c30146 0x892051c39f1226) (w 0x130c2fc858b036a 0x87c0678c01005a 0x40407680a3026e 0x1c3420186f30642))) (q (q (w 0x168c1fc839f1226 0x4414f807100ca 0xa62051c12f00cb 0x19448f80d7840a) (w 0x69c15540ed8d46 0x13fc12285b3040a 0x18344b7869481ef 0x19407680f70672)) (q (w 0x47629f818e81ef 0xd4c0ab815909e1 0xf441f8835d039e 0x1224266853f123e) (w 0x19407b82cf09fe 0x53407682930522 0x3de03280ed01ee 0x55e29f8be10b45)))))) (q (q (q (q (q (w 0x3b40ab83930239 0x3b6032807101ee 0x14fc377827b0df9 0x55e29f817881ef) (w 0x17e448f81d30369 0x1fec600802d0986 0xa2c14a821f019e 0xe7c38680f70aa6)) (q (w 0x3dc0ab80a3029a 0xb6038806501da 0x1c8a032c0b30541 0x19400a40a382fa) (w 0x1ddc39a802d082e 0xcb418385b2802b 0x1961ea85cf042a 0x3041e783db0c45))) (q (q (w 0x19402c831f0cf6 0x1a541fe801506da 0x168c1a78777005a 0xc7c11388f2802b) (w 0x168c0168015055a 0x19c2e48058802b 0xc7c059c67b00cb 0xe2c3e3832481db)) (q (w 0xb400a80ec81ef 0x1d4419f827c81db 0x19c4fc414d8952 0x168c2a8831f014e) (w 0x5600a802d01da 0xe4c53f87470535 0x9cc128826e81db 0x64051859482af)))) (q (q (q (w 0x3f40ab80bf017a 0xc7c173401981fe 0x2f8448986a3005a 0x62051c01500e2) (w 0x1a54089824905b2 0xc7c33d86410d2e 0xc1c05986a30d36 0xb405186a5063e)) (q (w 0x95c4b4401980e2 0x192051c01500e2 0x28c190821f0202 0xb400a8019063e) (w 0x1d9c02c406580e2 0x19418f8b6500ce 0x132c13c4059805a 0x2d5c01985e080cb))) (q (q (w 0x180419c81d30c3a 0x1b4c3468101009a 0x4b403282cf0aea 0x1361a888f48067) (w 0x16c430587b700c6 0x1fdc24a828b0672 0x2e841c985530aea 0xec019806705ae)) (q (w 0x1640168489063e 0xce03880150032 0xcc5f28b8101d9 0x5400c80590aa6) (w 0x2e5410f403380e2 0x1c40198bf9063e 0x16400c8015005a 0x7540e98b78802b))))) (q (q (q (q (w 0xe5429a4019825a 0xdaa016c2550bfa 0xd32019c12d03a6 0xce4301403b83a6) (w 0x2f1c2058b9a80b3 0xb419c803a80cb 0x6426184cb0a72 0x4b40a180650b46)) (q (w 0x540a4814b00e2 0x279c0e885aa802b 0x167200ccc1f10ce 0x2872016ca31072a) (w 0xeaa01dc383145a 0x1a12032c39700d6 0x87c2d1406b8916 0x61c02988908147))) (q (q (w 0xfc029c76300f2 0x2962059c76307e6 0x14f205ec1870382 0x29403d803f0b3e) (w 0x117429c403f8ec6 0x296458853880f7 0x9a205fc1ab0b79 0x203c3b140fd97ae)) (q (w 0x1a42ce40ff817a 0x14e2080c3951462 0x6fc29c412d8302 0x1de03b853882af) (w 0x14e20acc18d0a71 0x7ec29c407380e6 0x5f610e853882f3 0x14e20c0c1e1038d)))) (q (q (q (w 0x6f429c41878406 0x6360f0870c8313 0x14e2036c06d0a71 0x1e429c41a783f2) (w 0x6ae0fa853880f3 0x1fe20d6c21b0a71 0x214429c41b583c2 0x6fe4668538837b)) (q (w 0x14e20e3c88b0a71 0x285c29c41cf911a 0x756230853883a3 0x14e20fac8070a71) (w 0x271429c41f99476 0x80e563853883f7 0x14e210acad10a71 0x239c29c421b954a))) (q (q (w 0x87e5508538843b 0x14e2122c3910a71 0x2b3c29c42498ab6 0x9a6514853884a3) (w 0x14e2137caf70a71 0x2fb429c4273856e 0x9ee60e853884f3 0x6213ec7a90a71)) (q (w 0x7840c9401983c2 0xa0e60685388327 0x2072148c8eb0a71 0xe8c29c429383c2) (w 0x6e60dc8538852b 0x14e214fc57b0a71 0x286c29c42a19302 0xade4ff8538855b))))))) (q (q (q (q (q (q (w 0x14e2046c08d0a71 0x58c29c42cd8ec6 0xb3e379853882c7 0x14e216bc5a50a71) (w 0x23bc29c42d98ce6 0xbce435853885cf 0x14e20d0c1a10a71 0x9429c43018796)) (q (w 0x15e0f08056804b 0x14e2109c2130a71 0x78401e42bd857a 0xc261f98538807b) (w 0x14e20d4c1a90a71 0x15b429c42fb85f6 0xcae24d8538864f 0x14e2197c3710a71))) (q (q (w 0x38c29c41d983b2 0x106020853881c7 0x14e219fc3ab0a71 0x7fc29c43439216) (w 0x7060e0853883ff 0x14e213bc2770a71 0x784175434794b2 0xd3623a853885d7)) (q (w 0x14e20c2c1850a71 0x224429c434f89d2 0x12e025853886a7 0x2ed21aecc2f0a71) (w 0x78418d435f83c2 0x9b6136853883c3 0x14e2078c0f10a71 0x33c29c431b8f96)))) (q (q (q (w 0x11e0238538819f 0x14e2032c0650a71 0x2fc29c405380a6 0x2f605e8538817f) (w 0x14e201dc03b0a71 0xfc29c40b38166 0x3fe07f8538807f 0x2e6a070c00f01c1)) (q (w 0x2d4092436d84c2 0x1e4166813d06a6 0x112425585f2824b 0x2bbc24a845309f2) (w 0xe4c3dc842b0eb6 0xdde43f84ea86e3 0xe021c5c14d04d1 0x5361cb8069029a))) (q (q (w 0x47e318830d023d 0x189c08f8b950c75 0x47e00a89cb002a 0x18c21c8c6230285) (w 0x17412a408f811e 0xa6613682990672 0x47c4e5808f0c6a 0x272c245408f802a)) (q (w 0x23e00a8631011e 0x244c08fc3930715 0x6fa1c5c08f0b46 0x7c0de88e10922) (w 0x188c3f1813d022a 0x147430c411580f2 0x130c0048c01022a 0x6f6145826b0382))))) (q (q (q (q (w 0x103208ac1150179 0x9ac0de81150fbe 0x23c1c585a3023e 0x7ac1c98056823f) (w 0x47c2d18257031a 0x4ac1e2833a80af 0x124c1768247127a 0x104425e8351006e)) (q (w 0x61c10d83830e86 0x7c0cb8251005e 0xc8407980d9003a 0x4f401180bd008e) (w 0x1e413581c10276 0x8e08b801d831a 0xe4c03c8413067d 0xf7201bc28b04d6))) (q (q (w 0x8a023c39300f2 0x23c02b85a3006e 0x1ee414e841c8047 0x1bc201bc3930856) (w 0x8c265869b172a 0x452011c0570b46 0x9ac07f405784d6 0xddc02bc08f00ae)) (q (w 0x11340c140d98046 0x12a40088227086e 0x1ddc011826b01b2 0xbc402b40238046) (w 0x111c21b84dc81b3 0x12a400c89a70806 0xdb200cc05701b2 0x3845f7817f081e)))) (q (q (q (w 0x66011801900ae 0x7607f801d0b45 0x1ddc047801904d6 0x15e04780470032) (w 0x36600c877705e2 0x176202bc48b00ad 0x1a408ac58f02a6 0xe4c01b83dd0236)) (q (w 0x64011808f00ae 0x6600c877701b2 0x8e00c847b05d2 0x6400a80470c71) (w 0x64377848b0046 0xf2400cc01908f6 0xbc06082968047 0x15e13580190a2a))) (q (q (w 0x15c2618031004d 0x6428a802f0182 0x130c31a402784d6 0x9c0aa40318c62) (w 0x8e01180310032 0x20c2013c28907c5 0xfdc23f82551206 0x166c00c40578722)) (q (w 0x36606081c4811f 0x6404784550039 0x96200ec02304d6 0x23e13680238abe) (w 0x16b200ec01d0032 0x7418d80ff08fe 0x1154178801904d6 0x245c2c6401d8032)))))) (q (q (q (q (q (w 0xd5413c84e281ff 0x19208bc4ab0712 0xe4c298406580ba 0x47e00c801d022e) (w 0x4ae0ed880f0e31 0x1a6c35284cb025d 0x168c26580fc825f 0x3fc11883a7025e)) (q (w 0x7408f84550806 0x6600c81550032 0x6200ec0df069d 0xb8c27e40df8a3e) (w 0x18b41d4802f012e 0x181207ec26b005e 0x189c07e8bf50866 0x37e06f801900e2))) (q (q (w 0x6406f826b007d 0x162c0278428807f 0xa545e4404f84ca 0x37e0078255074a) (w 0x16602c8c310da9 0x3f630f81510bc5 0xfc351887f0d3d 0x16cc1b7858281ff)) (q (w 0x3fc01f828b0a96 0x3fc2a5803f0432 0x13e050804e81ff 0x28c2050c22b007d) (w 0x13e0278529006a 0x13c26c84f30d9d 0x28411a8319098a 0x3fc070803f0022)))) (q (q (q (w 0x1a8c18986fc809f 0x1d6a01fc03f009e 0x60c2f784ab092a 0xbc0e186a50776) (w 0x64135851f0726 0x4da027c28b007e 0x47402c83a7041e 0xc3428f8393005e)) (q (w 0xfc00c826b009e 0x180419c861c809f 0x1b4c38280271252 0x8d428f81c3005e) (w 0x64135804f0d46 0xf6c3fe4027807e 0xc1c0e1875b0d4a 0x13e01f826b0d46))) (q (q (w 0x28611a80f50c75 0xfb402c806901f9 0xefa02cc0e1099a 0xa2c02c84ff03ee) (w 0x16616580e10142 0x1b4c1ed8407083d 0x1641c9875b0856 0xfc01380e1009e)) (q (w 0x62013c01900e2 0x109a013c0270262 0x144c013403f888e 0x238c18a40198032) (w 0x6da027c019004f 0xbc2fd8bd50176 0x7412f405984d6 0x32c2fe80bf0366))))) (q (q (q (q (w 0x1f4c20780590982 0x9ac03882070a3e 0x640e584b7009e 0x5200ec04f0a26) (w 0x8d409287d300ae 0x6400e81cb096e 0x15e04b85fa803b 0x12dc5d0851300b5)) (q (w 0x6413581cb04c6 0x5200ec01d009e 0xd4a027c7d3011e 0x1e4166813d088a) (w 0x72c25b8235009e 0x168a00ec019003a 0x238c00e804f836a 0x6418a401d8032))) (q (q (w 0x4c202cc0190e6a 0x1cd200ec059003a 0xbec02940598032 0x176c0a8861680b7) (w 0x23e102827080e3 0x7202cc0590b45 0xe2450a40a18386 0x10c07840bb8966)) (q (w 0x1e405283090256 0x2f944808be300b6 0x2845ef8b6304d6 0xe4c5f082350fd6) (w 0x10e00e801900b2 0x16e1d2805d0bad 0x9ac00a80b317c5 0x55400c80590fd6)))) (q (q (q (w 0x13241e140438086 0x54023862680bb 0x9ac14340a5803a 0x29605280150142) (w 0x294023c0470039 0x28402c826b00ba 0xce4136405d8032 0x10c00e804701be)) (q (w 0x74c038404780ba 0x13241c984a51792 0x269402e800f008e 0x7402180a10032) (w 0x66021851300b2 0x5431380310631 0x68403c813c803b 0x11e00c807b0087))) (q (q (w 0x64051401d803a 0x7600e802680b3 0x6431282a503e5 0x1ea013c01d002a) (w 0x7400c8027063e 0x642908624803b 0x1ea013c01d002a 0x7401385210032)) (q (w 0x7422a8058803b 0x74289801d0a2e 0x14c06d827c803b 0x2c644044027801e) (w 0x18c28a804c80a7 0x115433d86810f6e 0x182c213858d0d1e 0x5408b847f0726)))))))) (q (q (q (q (q (q (q (w 0x64133801d0c4a 0x136289801900f6 0x13402cc01507d1 0xabc33d404d8032) (w 0x55400c86850d0e 0x641f4804d002a 0x642898058809b 0x47431d404d809a)) (q (w 0x18e431383930386 0x13428b801d002a 0x61a023c04700b3 0xd6c1f784af04fe) (w 0x11c1c9829b01f6 0x16403c804d003a 0x148c1a0842c808f 0x741c980cf04d2))) (q (q (w 0x11c0768059009a 0x145c02c8079003a 0x1484026831f009a 0xe4c1ee4047809a) (w 0x24bc24a8254809b 0x10c1c9805b0eb6 0xfd40434043801e 0x16c3ad842b04aa)) (q (w 0x7402180270726 0x5400c80470562 0x6402382b10a42 0x6402382b10a2e) (w 0x645d48122803b 0xbc2013c01d031a 0x9e00e8027065a 0x7400c81750c49)))) (q (q (q (w 0x640354015802a 0x645d44043803a 0x11e0f980438086 0xc7c0e1818f0de1) (w 0x132c34d86ef0726 0xcb4013801d008e 0x85c2d140478086 0x70c4e48037162e)) (q (w 0x545e583930eb6 0xcb40078027003a 0x5600c80470562 0x9e12a80cd1061) (w 0x1143194047881e 0x641d7812680b3 0xe0405a8a1880b7 0x1a2202ec06f095e))) (q (q (w 0x742ab805b0eb6 0x148400a81310032 0xd5c2c64015802a 0x764f0837e8033) (w 0x144c00a85170085 0x31419b4015802a 0x4409140438736 0x18e55d8bc880b7)) (q (w 0x52037c23b0029 0x8fc00a4071847a 0x21e16f801480f7 0x52050c2dd0029) (w 0xd8c00a40a382ae 0x2ce0878014814b 0x5205fc2bb0029 0x41c00a40c58216))))) (q (q (q (q (w 0x36e08680148197 0x5206fc1090029 0xb0c00a40f1857e 0x3ee160801481eb) (w 0x5207ec2e50029 0x34400a40ff858a 0x41e0c4801481a3 0x52084c2410029)) (q (w 0xb8400a410b856a 0x43e15c8014821b 0x5208bc7ad0029 0x194c00a411d8f5e) (w 0x48e4888014823f 0x52072c0e50029 0x7ec00a4125947a 0x4be10180148257))) (q (q (w 0x5209bc2450029 0x2a7c00a40e981d2 0x55e2b2801482a3 0x520bacb5b0029) (w 0x2b2c00a417f8a5e 0x6260c980148307 0x520c7c2830029 0x305400a4193980a)) (q (w 0x6ce11b80148343 0x520b0c1610029 0x292400a41b78522 0x6fe35b8014837b) (w 0x520e0c2930029 0x15f400a41c59772 0x7de28680148397 0x520fdc2a10029)))) (q (q (q (w 0xadc00a4203855a 0x85e1298014841f 0x52046c08d0029 0xb5c00a416382c6) (w 0x41608280148433 0x5210dc2f70029 0xbcc00a4227954e 0x8d629580148457)) (q (w 0x5211bc25b0029 0x24400a420d841a 0x1f603e80148123 0x5211dc9730029) (w 0xc9c00a41a98352 0x8fe1958014847b 0x5200dc01b0029 0x76400a4241865e))) (q (q (w 0x38e071801483b3 0x52020c0410029 0x300c00a4245941e 0x9461a18014848f) (w 0x520ffc1ff0029 0x61400a4253869a 0x96e3cf8014830b 0x520e6c1cd0029)) (q (w 0x2f6c00a404b8096 0x9a61ae801484cb 0x52090c1210029 0x6ec00a4007800e) (w 0x563ae80148377 0x3a4135c1cf053d 0x9e6291801a81d3 0x85213ecc0f0629)))))) (q (q (q (q (q (w 0x168a094c26b0252 0x1dc0744215981e 0x39412280ff02be 0x2fc1cf81c881cb) (w 0x139c1c7822681d3 0x29ec07e80f100f6 0x2240288269020a 0x2f04312410581e6)) (q (w 0xdf41e082d0844f 0x8f213fc5a313ca 0x7a43164283887a 0x2cf41208160850f) (w 0x3cc02881208513 0x1e4a148c0a70e3e 0x85c5a6826b06ea 0x28c43384a90432))) (q (q (w 0x7fc0dc8a988433 0xa5651c837a8527 0xa5e06280df02d1 0x6a40fa894700a5) (w 0x2f20fac25300f2 0x1e409e81f50482 0x1cc0368264817b 0xf4a036c121041e)) (q (w 0x1ce2b084270486 0x940dcc1b90555 0x9141ba8073047a 0x83c101849d02c6) (w 0x7d620180a30242 0x13ba120c011062a 0xca4223410b8216 0xe4c284816f12aa)))) (q (q (q (w 0x7d41e9824102df 0x205c11989268537 0x6ac09784e30546 0x3b460c8077034e) (w 0x3440fa82410726 0x5bc1e9412f8536 0x155a14dc1f5034f 0xacc13a85b11782)) (q (w 0xa4c102817d0726 0x104120829b0527 0xc52097c1f5025e 0x1ec0bf42418146) (w 0xbc117887a8537 0x2d6403089e5053b 0x28c12083c106fa 0x1a3c16d82248483))) (q (q (w 0x18e2112c2670c16 0x7b415542a1844e 0xa6c2b3817d03db 0x90403380d10146) (w 0x7b4246417d825e 0x7b40d580ec83db 0x904033817d03db 0x5f609780a301a2)) (q (w 0x5f4072c1a901c9 0x28c16a412f825e 0x6ac111895682fb 0x8cc07683290b62) (w 0xe4c1e9816f1832 0x8b20b7c0a302fa 0x73c1158a7b019a 0x105c0fd40cd84d2))))) (q (q (q (q (w 0x3341ba8073084e 0x8f40ec83d30486 0x1ce2018163093a 0x1cc1c9858907a5) (w 0xa4a039c403076a 0x10403982d5034e 0x5e20b7c16f025e 0x8ea0bec1a5033e)) (q (w 0x3c4088809d082e 0xa3c1c3409d824a 0x4bc04e82c7020a 0x28c02081a902de) (w 0xd5424a80ac820b 0x4c0cb829f04ba 0xec09b81c7033a 0x1441418269039e))) (q (q (w 0x28c07982910112 0x4bc082823d0512 0x12f417740138352 0x4c1c780f08077) (w 0x41411e80a302de 0x4c01883a08027 0x28401b4013820a 0x6e4094807b01e2)) (q (w 0x28c00981ff0432 0x4e0b7812f01e6 0xc600980e9025d 0xc403381c303d9) (w 0xc6009816f01a2 0x4bc079839f04fd 0xedc2d840ad8026 0x48c1fd81df013e)))) (q (q (q (w 0x6e4033812900f6 0x10ec01880ad03fe 0x5bc09780f30026 0x28c03981f48027) (w 0xc405180e48063 0xdc04b82548063 0x196009804700ca 0x1dc0cb841104b1)) (q (w 0x19411e814302c2 0xc4009800f008e 0x25c21286448063 0x19600782590b5a) (w 0x4e00980310286 0xc61ba8561084d 0x272039c1210406 0x12c403980cd0062))) (q (q (w 0x58c11e835908fe 0x4c051849d076a 0xc600883150806 0x4c4a680bb08fd) (w 0x145400940738062 0x8e4057827480f7 0x4c0398393062e 0x10b2039c07b0062)) (q (w 0x4c1c9807306ce 0x4e00981550062 0xc6418808104a9 0xa02009c0bd0025) (w 0x2cf40e5812d043e 0x28c07880fd010e 0x5443db898280e7 0x4440e584270126))))))) (q (q (q (q (q (q (w 0x25c24a81d3167a 0x51c392407b8726 0x3cc05081830696 0xa64291807b006e) (w 0x774039823d04f6 0xb3c132818f01e2 0x100c28b8163076a 0x28c00980cf063e)) (q (w 0xe7c10a8012806f 0x4341164073806e 0x148c009408d811a 0xa8c0d584e4812f) (w 0x9e4083809700a6 0x14e1c98c190026 0x1394055815701fd 0x4c029827b0566))) (q (q (w 0x145c00940978726 0x27601b8073012e 0x14e01b805300e5 0x21c006800b0621) (w 0x303c048800701e2 0x4c01b8214800f 0x37c5118be48017 0x9e40768039182e)) (q (w 0x1c00581ef17be 0x14c13d809d006e 0x1e0098073063e 0x1bc08480250439) (w 0x4c0298073000e 0x1e0098517013a 0x1c009806d04f9 0x2cc06783468017)))) (q (q (q (w 0x9e4139400d81b6 0xc5201bc0b304a6 0x2c18f8011001a 0x1b404b80070026) (w 0xda005c0070026 0x1c009800b001a 0x722003c0130a2e 0x3e412f400b841e)) (q (w 0x15c126400d802a 0x34131898b054e 0xec42a084c10752 0xbc00582070fa6) (w 0x8410780070a3e 0x12c0a284408017 0x36107802100ca 0x2a009c06504d9))) (q (q (w 0x9bc243400b801a 0x1dc1c0846b068a 0x944006c159066a 0x83c00383650016) (w 0x2e07f80070262 0x1ffc0b689c70a01 0x92c0ac833500ee 0x56051800704a2)) (q (w 0x42a01bc0a30519 0x2c00a80710146 0x16e42dd404b81a2 0x195436d81130b2e) (w 0x98c260828b09fe 0x8401b8545040e 0x1c42b381990096 0x8bc003844f002a))))) (q (q (q (q (w 0x28c296800b01a2 0x860738254802b 0x4c400a80a30025 0x10342ab4015800e) (w 0x80c16380e30832 0x1a3c4b78680806f 0xb1c046824d081a 0x8fc20682668097)) (q (w 0x38c058804b02d6 0xdc10182c70242 0x168c2068544806f 0x10407a82c70097) (w 0xde01b852d002a 0x14e106824509cd 0x80c058808d0841 0x15e01b80130242))) (q (q (w 0x6b404a80990041 0x7e410f817d0496 0x1c01b805702da 0x1c09880150016) (w 0x11ac0ea83808017 0x560ac833500ee 0x138c22f82fd06e5 0x72010c3930556)) (q (w 0x840d582a908be 0x159c0bf80fb0726 0x28c1b280070426 0x94403880d10016) (w 0x1c1098567002a 0x28c1b280d10016 0xde02980fe802b 0x91427380250321)))) (q (q (q (w 0x1c00582d9041e 0x5407f4053802a 0x940e88af480af 0xb6401b80f5048a) (w 0xde28f8006804b 0x15c00380150049 0x1c098800b00a6 0x147c1d6802e8017)) (q (w 0x18407984bf002b 0x1c00580a3017e 0x5143e98286804b 0x94406f8047049a) (w 0x28c1b28007001a 0x14ca006c00b004a 0xe4c1ad811907ae 0x159c08781070a12))) (q (q (w 0x28c1b280d10426 0x960058007001a 0x10ac099845f04e9 0x28c00380250726) (w 0x360038131001a 0x5a42aa80fd03ed 0xe0a012c0df018a 0x1f40ba830106f2)) (q (w 0x14e0fd80f1024a 0x81404981fd04e1 0x87c0be8165167a 0x9ac0e5803903f2) (w 0x14c1068835010e 0x2c00382e7004a 0x75c01d4039801a 0x11940c381790162)))))) (q (q (w 0x14c01c803b8ae6 0x2c00382e7004a 0x14b40254039801a 0x89a025c2c70082) (w 0x14b40958015040a 0x3401c804b0082 0x56003800b01e6 0x4a201cc20d0431)) (q (w 0x37c06281b702d2 0x1c17380f30376 0x245403d80628097 0x2eb416c8393057a) (w 0x3400382e7006e 0x2c01c804b0016 0x1bc00d002a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14942074387581001416719),(3,1884206),(4,131952066846832),(5,1116992773750472750),(6,1116992774622920750),(7,1761313),(8,1007731),(9,1117021361051910177),(10,74962256073004390734479392),(12,1139547611097555158),(13,14362796167),(14,9298244509318241714318),(16,9298244509318174449840),(17,136899802144801),(18,594282249964265432504589140083),(19,139098825359393),(20,614090801749889837661069508639),(21,1134990677236408344),(22,1187982),(23,14362787926),(24,136899802103841),(25,132501419073567),(26,139103053217825),(27,74962071605563653638963232),(29,623994324020018686372311433262),(30,626472622171607629907098492975),(31,139102718132424),(32,136350851334190),(33,86871687438366),(34,8188157999),(35,16979836961),(36,1134993977985957921),(38,1974414),(39,131957099806767),(41,71031328643829987346898990),(44,1053929182410956830),(45,7718420527),(46,936836142996324439),(47,132506922918027),(48,15704932475),(51,1761394),(53,1035927978041065519),(60,10671480878),(63,128650578845743),(64,16711393425),(65,1139532212364083233),(66,68726859456559),(67,16980091061),(68,17594266632206),(71,1116992775025524768),(77,136904902041647),(82,98415552807026),(83,17594266632214),(84,85214298890254),(85,132503030833198),(89,10671579275),(92,216198623455920142),(97,138555109105784),(99,85772108693537),(101,10671595675),(104,11611234350),(107,1974321),(108,1121496366464622615),(109,10671579283),(110,122105197400136856654594080),(112,704545),(117,1080950779503976472),(119,7718363183),(120,12617924778),(122,12617859226),(123,968390481808597134),(127,11946770586),(128,1302673),(129,30790016876566),(135,12684976283),(138,8892366550613981667356),(139,10671562899),(142,87421577379930),(143,1053942928790151311),(146,12617859219),(147,8188207151),(148,4888506426395509272677749470003226),(149,103365905563694),(152,1892466),(154,8154438276058642079895),(160,136899802136609),(161,10604478497),(166,76473708761182573486661777),(170,2039922),(173,5030428816701821821678905138069529),(174,94018043199622),(175,98416089710726),(179,95117554827398),(180,99515601338502),(185,1035914783901474846),(187,64987621918987124745617555),(189,8389509211),(192,1053936882281431087),(194,1040426082593824814),(195,93469629595694),(196,57128497300358411217584175),(197,132505580740743),(198,131956831281199),(201,846777345595490438),(202,138548666548248),(205,1116979579208007713),(208,1116980129165262968),(209,33549720847840844401811478),(215,4464575984431777832985),(217,87421577379868),(218,131957099716655),(222,12617769117),(223,1135006074090520730),(224,1053940179675463727),(225,2072817),(226,129207784521867),(227,103915459821614),(230,8523359626942741372974),(233,1253521),(237,13959880839),(240,131949046652975),(244,7718420571),(245,16175038609),(248,463901001343385614),(249,1499246),(251,846776797584769139),(256,7718445103),(260,9298194941127722131495),(262,1139510772894089331),(264,3357555136988910428182),(267,139104060088490),(269,8670789457197181001843),(272,819738701105192983),(274,1135007165279764512),(276,1134975284072947737),(280,2039965),(282,819748601005752435),(283,132506923581613),(290,12148097178),(291,16979845277),(292,810744701494034478),(293,819754100241612915),(297,14429708334),(298,86871620321313),(299,139103657762927),(301,1302667),(304,544983387358937113),(306,100617327558790),(307,12215099446),(312,1116992773346951200),(315,1040424983082360878),(316,1499271),(322,1035911485366591512),(326,15704416366),(330,128107064934568),(331,99516339675270),(332,132501754724385),(334,7896026217094280831007),(336,9150404802556759113758),(341,16175136944),(344,12214255649),(356,132497191215135),(361,16980517037),(364,1085494515199189038),(371,127005002620974),(373,8633724805868461219855),(376,131956831371311),(378,9150404794860983148576),(380,409844610467241998),(383,942190),(385,1080950780175179806),(386,3800421123141765816351),(389,138549136687249),(390,9335137998007966294048),(391,409845160357371918),(398,1802393),(399,1499250),(401,211686776753012753),(402,14228750536),(406,1499259),(408,138548666654744),(412,16174522521),(431,131953677164591),(436,16712081565),(437,1085454381278830623),(440,1085496718316093593),(454,128658296487983),(462,1085497268072161425),(464,138549069201438),(480,1761403),(483,128658296430639),(486,30239724085265),(489,1117019165787865203),(511,7489927596308710514775),(512,4501419935184130924573),(513,15436898419),(516,1769617),(519,2072729),(524,2072792),(525,594257162502757929233836335126),(528,86871888756769),(529,596756616634752614512885751836),(538,711631420736790558),(540,544999332425162777),(542,1859799),(543,995405479415799838),(545,8855148803294063091727),(567,138550679814198),(572,30239791251481),(578,247723820176318481),(581,8188125231),(586,14564294809),(588,508963937866612783),(592,1040431573171953687),(604,1040418383730794526),(615,85771570913305),(617,1139543212648243404),(619,9335137963375833579550),(647,14026154031),(648,30239791243289),(660,1080947483117223969),(662,15704481907),(665,9335137989766931775669),(675,1040431580085157911),(679,100615985512583),(682,9298240006262598221958),(683,119309226369078),(689,1135033560404377661),(697,9298240006267967348906),(700,76170812682994328076509213),(709,16979796113),(710,139104396075212),(711,1085493960878817304),(713,1085497818096386219),(721,999534),(728,16175038680),(729,3758489632),(730,1035908187906162790),(734,1080944184179867760),(740,391843406298734618),(747,16174940336),(756,684627416971264024),(771,1053922586415644778),(803,463901001410535438),(841,132506654679185),(906,129206374768782),(908,87421510402183),(911,17594266599438),(913,66524144877606),(921,10671562887),(925,391843406298734606),(938,1139543212648317130),(941,1974488),(970,118208171556999),(979,136905372278929),(1003,1035891143059628115),(1013,128658296397871),(1019,136351656902713),(1042,9298275992726473170974),(1047,16710942806),(1048,86871888822305),(1057,127007552954503),(1072,129207784136843),(1075,1139543212648317098),(1087,544997681010171936),(1108,131951059410991),(1109,91819892490375),(1127,16174891206),(1135,1802441),(1148,6715263390866586460175),(1162,13959913611),(1175,1058472370632261837),(1193,8855473083357954695207),(1207,563016481593057309),(1221,562999986703556637),(1239,132506923581645),(1249,10671571089),(1259,138553901146214),(1266,128655075270710),(1304,1802385),(1314,132504708784326),(1319,1135011021960085660),(1320,1135011021960126620),(1321,98416425255046),(1338,16174678161),(1373,16913080476),(1375,62126165450784),(1378,69519064343934264601337886),(1387,138549069307934),(1399,16174882969),(1400,1139544862318485692),(1401,138548129783824),(1414,1035926881885814886),(1418,132506721845393),(1419,100615985537171),(1425,100615985512601),(1431,391843957598109727),(1433,132506990280849),(1434,1116991675178483832),(1435,824246153319178382),(1452,136355146326136),(1468,1035914785915191329),(1504,66524144861216),(1505,824252750724522122),(1508,1117010369292337304),(1514,8634040080387332194393),(1535,594257163425198727807384281120)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568015 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xe609580870491 0x49426d891502bd 0x4a4043821701e2 0xb64079820d0072) (w 0x4aa01cc00705ce 0x5401c80370042 0x860058007001a 0x61c1c084630039)) (q (w 0x18ec4b78604803b 0x7402880890c5a 0x2ac09482970726 0xb9c02080390042) (w 0x3400a800b01e6 0x14a00ac037000e 0xb9c01280470076 0x340058013000e))) (q (q (w 0x4c400a8299002a 0x2e0038521000e 0x2a006c3a90801 0x4c2005c0070a26) (w 0x1c0688013830a 0x71c07a40158016 0x5412981cd00f2 0x1c09880070016)) (q (w 0x34413b8166802b 0x2c06d80b3000e 0x2c00380150026 0x2e00882f0800f) (w 0xbc40034013800e 0xc3c05b858e802b 0x1c26586cb0e3e 0x3dc0bb85b4803b)))) (q (q (q (w 0x2d42fc805f0316 0x14442ec822f005e 0x1543918b2f0206 0x7402881e703ca) (w 0x132c4d786ef0516 0x4c20180070b46 0x1c035800702e6 0x1a010c007071a)) (q (w 0x1e9c2ec40258916 0x36438f403780aa 0x1c0128b0d006e 0x100c0098021046e) (w 0x1c1c6800702e6 0x163a010c00700d6 0x9601281450292 0x1c0b980210026))) (q (q (w 0x12419c802a8027 0x4a010c53f0452 0x74c2ec40138022 0x14442fc80b900aa) (w 0x1cec417402b800e 0x18c4003802b03ce 0x5b414a402b8b46 0xe424882448073)) (q (w 0x8141cb8b151666 0xac003820b0bb2 0x912015c0150026 0xae009802b0362) (w 0xae0158bc10ddd 0xac2d181e50039 0x122c3188015000e 0xe34003806b000e))))) (q (q (q (q (w 0x5ca00ec011000e 0x8400e8007004a 0x105c0414021803a 0x9446f8532804b) (w 0x740098021010e 0x7da005c0070016 0x2a400540138ae6 0x158c00080dc803b)) (q (w 0x62c2da82970116 0x1542ec85c9005e 0x100c430824f003a 0x3cc00386d70ca2) (w 0x25bc2c740018016 0x1bbc36580a7016e 0x458680a9006e 0x1c20182370de2))) (q (q (w 0x1c245800b01e6 0x1c035800702e6 0x6008800705e2 0x43c2b483610b19) (w 0x100c43384a90eaa 0x4005800705e2 0x600383c70022 0xbac28881d30bf5)) (q (w 0x1c14684c903ca 0x14b402780068017 0x86250871e803b 0x1c02c80010016) (w 0x1fc343400b8a5a 0x135a005c0070016 0x9600582d3061a 0x1c01282010c69)))) (q (q (q (w 0xae2898000804b 0xa201bc51f0001 0xf2014c011024e 0x1a01cc3930b16) (w 0xa601580250052 0xc94043850b15e1 0x1c54349839d166a 0x15418684a90bc2)) (q (w 0xa4169873b00a2 0x940158037005e 0x96000800b000e 0x151a014c201000d) (w 0xa4344871f0072 0xac312800b000e 0x1a014c0250002 0xe7401f402b824e))) (q (q (w 0xac34484a9072e 0x189401488f90022 0x1c00580250aae 0x12e42d1400b8002) (w 0xa60108000804b 0xbfc262802d0885 0x40108051000e 0xa4028804c8043)) (q (w 0x131401240218042 0x1a014c0070c6a 0xa431d402b8606 0xa601080010016) (w 0x179c577843f0639 0x144c41286390872 0x2c01480370c56 0x1a22010c0210002)))))) (q (q (q (q (q (w 0x1a3c29f8007024e 0x32014c0210016 0x16c43058681080e 0xbc347853f04ce) (w 0x189401485570a3e 0x6000800b0042 0x148c000400b8a42 0x8628b8000801b)) (q (w 0x712014c1f30001 0xd7c000403786b2 0x16c201cc0070052 0x108a01dc25709a6) (w 0x1f5c01d86f11316 0x1bbc35d89af0d96 0x132c010800b0806 0x3401c80070052))) (q (q (w 0x3429087ea801b 0x3600080070052 0xcb4003800b02e5 0x502000c001001a) (w 0x524075400b8046 0x400382ff098a 0xb241ff88ce801b 0x2f240088407067a)) (q (w 0xcc3ad800b0856 0x384007836b072e 0xaa005c00d0002 0x1082006c00b0022) (w 0x179a010c8310086 0xd431d863902b6 0xda419c825503d6 0x4070800d0042)))) (q (q (q (w 0x57411a40018016 0x92c0b881808017 0x2a006c1c1046a 0xf2005c0010436) (w 0x53409f875506ea 0x8628f80d5087a 0x982011c2c705e9 0x168a014c5b303c6)) (q (w 0x57407f402b86be 0x12b4527403384ca 0x3fc0fb84970026 0x842bc4013848a) (w 0x63437786cb0c2a 0x147c28a82ff0996 0xf2010c001000e 0xd61c980070032))) (q (q (w 0x1a142ec84850bf1 0xaaa01cc0070a26 0x7dc0098a5108b2 0x164a009c24501fe) (w 0xe4c15584e308be 0xe41e98013011e 0x132c2628009006a 0x270c003802105fe)) (q (w 0x8a004c00b0002 0x1c00481bd0462 0x100a004c0011386 0xaa009c0370a42) (w 0x34c0c481bf0386 0x9940c98033162e 0x1c004832d0026 0x11430340098002))))) (q (q (q (q (w 0x86004828c8027 0x17ec2ed83cd0d0d 0x2400380210992 0xa32011c0011386) (w 0x2cda015c0070136 0x2f5402e4033823e 0x1af437b86070726 0xcc01084c9036a)) (q (w 0x2401185230056 0x2004c001000e 0xbc2010c0090f2a 0x1c6400881db0726) (w 0x400480070a26 0x1b3c20d86fc8047 0xf4c235846d0932 0xe141c9850f0926))) (q (q (w 0x2d400f81db0706 0x8d403a88ab0e32 0x240028001000e 0x340118021005e) (w 0x240028003000e 0xe00080090a9e 0x2c296825b0025 0x45c59181390192)) (q (w 0xe00080070006 0x2002ca530381 0x133c2fc40099386 0x45c00485130462) (w 0x2f0c15881f102ba 0x96c52980ff0362 0x4ec0288139002e 0x2e00380010006)))) (q (q (q (w 0x137a006c1270a51 0xcf41a48a450922 0x341c9875b1792 0x3fc0ae81170016) (w 0x1c12d801114a6 0x4e409d8017001e 0xe00480010006 0x4e409d80170009)) (q (w 0x1c001800104b6 0x5a417780f08007 0x2cc0af816702ba 0x400180db0196) (w 0x6cc0a785e8800b 0xbc2004c0db0166 0x1c28985150032 0x2ffc0d0400b8022))) (q (q (w 0x2606d80b30012 0x31c454827904e1 0x70c0048075005a 0xc06580070016) (w 0x260e1801d0002 0xe2005c1b500b5 0x31c003851701de 0xc06580090616)) (q (w 0x31c138400d8002 0x9e408088a90196 0x36c05980070aaa 0x3400480010006) (w 0xf4a005c0070016 0x210c1c083330036 0x24000800500ea 0x160058393001a))))))) (q (q (q (q (q (w 0x16d430383710b79 0x7a426584c9098a 0x14399811d02ba 0x400180b301b6) (w 0xe0aa8001800e 0x19a002c001063d 0x409840098002 0x3605b81948017)) (q (w 0x34347817b0441 0x2bcc0408610801b 0x8a40a781530a86 0x29d457940118662) (w 0x1c23c82050416 0xe945e440138b46 0x3e00780c71576 0x17f437e895304c1))) (q (q (w 0x1fdc0178abf0d12 0x418f80070006 0x70c00bc0090016 0x168a00dc0270033) (w 0x10d41d0401d886a 0x1c1048102803f 0x11bc2d18001063e 0xc00587f70036)) (q (w 0x6c0068001063e 0x68a006c001063e 0x132c34285f9016e 0xc7c0058007001a) (w 0x74003400d8002 0x6c0068ad70002 0x2c1828b78801b 0x1fdc15880e1000e)))) (q (q (q (w 0x418f800d0062 0x940d78b78803b 0x7421a85e70c76 0x38415880310336) (w 0xc7c003801b001a 0x6bc061400d8002 0x2401789d70662 0xc7c0058003000e)) (q (w 0x1bba00dc0190002 0x4a00ec0070916 0xbc00b80070052 0x6400d801d0012) (w 0xc7c00580030fee 0x1c00d82850002 0x35c11240138016 0x418f80170026))) (q (q (w 0x4d409e40138032 0x1a44e18a31072a 0x4c1238419018e 0x440094017801a) (w 0x8241304011802e 0x38400380c30662 0x4c000831f0562 0x4600880170016)) (q (w 0x4c118830b018d 0x5200cc017001a 0x452008c0110016 0x1a408d82050c8e) (w 0x3c1c985d700a2 0xac40038011009a 0x340098001063e 0x3600c80170016))))) (q (q (q (q (w 0x1712007c0850d1d 0x4619185d50422 0x1022009c87f0bc1 0x341ca892f092a) (w 0x110a00ac0010262 0x5438f80550026 0xbc0608003000e 0x74c00840138012)) (q (w 0xbc06080130672 0x2600680070012 0x162c2e688f905f1 0x99c3058007001a) (w 0x1a0434284cb001e 0x400381310012 0x82c00182a08013 0x24006858b0b8e))) (q (q (w 0x2421a83a1000e 0x418f8001000e 0x103c0e98af28013 0x7840a585a3001a) (w 0x240a18339000e 0x103c00f800d0002 0x260068001000e 0x182007c9e50b45)) (q (w 0x168c5ac83c1053a 0x2c00480070fd6 0x1c3f5800f0006 0x2b12007c00b0012) (w 0x1c030822f0016 0x10d400485a30c4a 0x3c31c8001000e 0xbba001c0050006)))) (q (w 0x5a407f80f10196 0x96c052815d02ce 0x408b840f0e66 0x3001a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h32 h80 h95 h96 h97 h103 h109 h112 h123 h128 h136
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u206 := (R u136 Z3392 136)
  have u208 := (R u136 Z3393 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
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
  have good : Claims4 f s2568015 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1180 u95 95) u119 119),(R Z2299 u173 173),Z3938⟩,⟨Z395,(R Z1388 u95 95),Z2695,(R Z4040 u109 109)⟩,⟨Z634,(R u63 Z1572 63),Z2992,Z4165⟩,⟨Z948,(R (R (R u103 Z2009 103) u111 111) u119 119),(R (R u63 (R Z3247 u59 59) 63) u191 191),Z948⟩⟩,⟨⟨(R u65 Z130 65),Z1224,(R u63 Z2398 63),Z3962⟩,⟨Z455,(R Z1443 u96 96),Z2755,Z4062⟩,⟨Z704,(R u98 Z1740 98),(R u127 (R u123 Z3062 123) 127),Z704⟩,⟨(R u82 Z1000 82),(R u112 Z2055 112),Z3496,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1273,(R u34 (R u18 Z2551 18) 34),Z3985⟩,⟨Z531,(R (R Z1496 u95 95) u125 125),(R u63 Z2808 63),Z4121⟩,⟨Z778,(R u98 Z1829 98),(R u63 Z3126 63),Z778⟩,⟨Z1065,(R u98 Z2160 98),Z3866,Z1065⟩⟩,⟨⟨Z331,(R u82 Z1329 82),(R u123 Z2629 123),Z4016⟩,⟨Z564,Z1534,(R (R Z2907 u119 119) u128 128),Z4146⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1936 98),Z3223,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1129,Z2253,Z3916,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u32 Z1187 32),Z2335,Z3943⟩,⟨(R Z405 u80 80),(R u32 Z1400 32),Z2700,Z4046⟩,⟨Z650,(R (R u32 Z1629 32) u160 160),Z3004,Z650⟩,⟨Z960,(R u103 Z2040 103),(R u63 Z3269 63),Z960⟩⟩,⟨⟨Z185,(R Z1232 u96 96),(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z3967⟩,⟨Z497,Z1447,Z2781,(R Z4083 u109 109)⟩,⟨(R Z721 u80 80),(R u103 Z1777 103),(R (R Z3092 u59 59) u188 188),(R Z721 u80 80)⟩,⟨(R u82 Z1010 82),Z2076,Z3613,(R u82 Z1010 82)⟩⟩,⟨⟨Z282,Z1283,(R u98 (R u82 Z2583 82) 98),Z3996⟩,⟨Z543,(R u32 Z1501 32),(R u63 Z2821 63),(R Z4126 u109 109)⟩,⟨(R u32 Z783 32),(R u98 Z1839 98),(R u63 Z3136 63),(R u32 Z783 32)⟩,⟨Z1074,Z2170,Z3899,Z1074⟩⟩,⟨⟨(R u103 Z335 103),Z1337,(R u123 Z2640 123),Z4023⟩,⟨(R Z613 u80 80),Z1546,Z2912,Z4153⟩,⟨(R u82 Z903 82),(R u98 Z1943 98),(R (R Z3227 u125 125) u128 128),(R u82 Z903 82)⟩,⟨(R Z1150 u151 151),Z2258,Z3921,(R Z1150 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u32 Z1197 32),(R u112 Z2368 112),(R Z3951 u109 109)⟩,⟨(R u65 Z434 65),(R u32 Z1407 32),Z2736,Z4051⟩,⟨(R Z666 u109 109),(R u34 (R u1 Z1666 1) 34),(R u127 (R u123 Z3045 123) 127),(R Z666 u109 109)⟩,⟨Z965,(R u103 Z2044 103),Z3318,Z965⟩⟩,⟨⟨Z194,Z1239,Z2488,Z3975⟩,⟨(R Z510 u66 66),(R Z1470 u157 157),Z2788,Z4099⟩,⟨(R Z748 u143 143),(R u103 Z1789 103),(R u123 Z3099 123),(R Z748 u143 143)⟩,⟨Z1023,(R (R Z2112 u97 97) u109 109),Z3697,Z1023⟩⟩,⟨⟨Z300,(R u18 Z1293 18),(R (R Z2615 u59 59) u179 179),Z4005⟩,⟨Z547,Z1510,(R Z2881 u184 184),(R Z4130 u109 109)⟩,⟨(R u32 Z791 32),Z1852,(R u63 Z3140 63),(R u32 Z791 32)⟩,⟨(R u82 Z1103 82),(R (R Z2195 u59 59) u171 171),Z3904,(R u82 Z1103 82)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z1366 u59 59) u155 155),Z2664,Z4029⟩,⟨(R Z617 u80 80),(R u63 (R u32 Z1557 32) 63),(R (R Z2934 u59 59) u185 185),Z4157⟩,⟨(R u82 Z910 82),Z1955,(R u63 Z3235 63),(R u82 Z910 82)⟩,⟨(R Z1155 u151 151),Z2265,Z3926,(R Z1155 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1212,Z2374,Z3957⟩,⟨(R u65 Z446 65),Z1428,(R Z2749 u119 119),Z4058⟩,⟨(R Z670 u109 109),(R u98 Z1735 98),(R u127 (R u123 Z3055 123) 127),(R Z670 u109 109)⟩,⟨Z970,(R u112 Z2051 112),Z3488,Z970⟩⟩,⟨⟨(R u65 Z231 65),Z1260,Z2525,Z3979⟩,⟨Z519,Z1481,Z2801,Z4117⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1799,Z3111,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨Z1053,(R u98 Z2148 98),Z3774,Z1053⟩⟩,⟨⟨Z317,(R u82 Z1322 82),(R u123 Z2622 123),Z4009⟩,⟨Z556,(R u32 Z1515 32),Z2898,Z4142⟩,⟨(R u18 (R u1 Z840 1) 18),(R u103 Z1894 103),(R Z3200 u190 190),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1114 82),(R Z2218 u111 111),Z3912,(R u82 Z1114 82)⟩⟩,⟨⟨(R u103 Z346 103),Z1381,Z2680,Z4033⟩,⟨Z622,(R u63 Z1566 63),(R u123 Z2953 123),Z4161⟩,⟨Z917,(R u103 Z1997 103),(R u63 Z3240 63),Z917⟩,⟨Z1167,Z2269,Z3934,Z1167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1181 u95 95) u119 119),(R Z2300 u173 173),Z3939⟩,⟨(R Z401 u80 80),Z1394,Z2696,Z4043⟩,⟨Z645,(R u63 Z1573 63),Z2997,Z4166⟩,⟨Z949,(R (R (R u103 Z2010 103) u111 111) u119 119),(R u63 Z3265 63),Z949⟩⟩,⟨⟨Z172,Z1227,(R u63 Z2401 63),Z3963⟩,⟨Z459,Z1444,Z2767,Z4063⟩,⟨Z706,(R u98 Z1742 98),(R u127 (R u123 Z3063 123) 127),Z706⟩,⟨(R u82 Z1007 82),Z2056,Z3525,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1274,(R u34 (R u18 Z2560 18) 34),Z3986⟩,⟨Z539,(R (R Z1497 u95 95) u125 125),(R u63 Z2811 63),Z4122⟩,⟨Z779,(R u98 Z1836 98),(R u63 Z3127 63),Z779⟩,⟨Z1069,(R u98 Z2161 98),Z3895,Z1069⟩⟩,⟨⟨Z332,(R u82 Z1331 82),Z2630,Z4017⟩,⟨Z565,Z1535,(R (R Z2909 u119 119) u128 128),Z4148⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1937 98),(R (R Z3224 u125 125) u128 128),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1136,(R u112 Z2254 112),Z3917,Z1136⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u32 Z1190 32),Z2337,Z3944⟩,⟨Z406,(R u32 Z1401 32),(R Z2722 u181 181),Z4047⟩,⟨Z652,(R (R u32 Z1630 32) u160 160),Z3010,Z652⟩,⟨Z961,(R u103 Z2041 103),(R u63 (R u32 Z3271 32) 63),Z961⟩⟩,⟨⟨Z187,(R Z1233 u96 96),(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3970⟩,⟨Z498,Z1452,Z2782,Z4091⟩,⟨(R Z723 u80 80),(R u103 Z1778 103),(R (R Z3093 u59 59) u188 188),(R Z723 u80 80)⟩,⟨(R u82 Z1011 82),Z2088,Z3632,(R u82 Z1011 82)⟩⟩,⟨⟨Z288,Z1285,(R u98 (R u82 Z2586 82) 98),(R Z3997 u109 109)⟩,⟨Z544,(R u32 Z1502 32),(R u63 Z2824 63),(R Z4127 u109 109)⟩,⟨(R u32 Z785 32),(R u98 Z1840 98),(R u63 Z3137 63),(R u32 Z785 32)⟩,⟨Z1076,Z2183,Z3900,Z1076⟩⟩,⟨⟨(R u103 Z336 103),Z1341,(R Z2643 u119 119),(R Z4024 u109 109)⟩,⟨(R Z614 u80 80),(R Z1547 u96 96),Z2919,Z4154⟩,⟨(R u82 Z906 82),(R u98 Z1944 98),(R Z3229 u128 128),(R u82 Z906 82)⟩,⟨(R Z1151 u151 151),Z2259,Z3922,(R Z1151 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u32 Z1200 32),(R u112 Z2369 112),Z3954⟩,⟨(R u65 Z437 65),(R u32 Z1412 32),Z2745,Z4054⟩,⟨(R Z667 u109 109),(R u34 (R u1 Z1668 1) 34),(R u127 (R u123 Z3049 123) 127),(R Z667 u109 109)⟩,⟨Z966,(R u112 (R u103 Z2045 103) 112),Z3324,Z966⟩⟩,⟨⟨(R u1 Z200 1),Z1247,Z2499,Z3976⟩,⟨(R Z511 u66 66),(R Z1471 u157 157),Z2793,Z4101⟩,⟨(R Z749 u143 143),(R u103 Z1790 103),(R u123 Z3100 123),(R Z749 u143 143)⟩,⟨Z1038,(R (R Z2115 u97 97) u109 109),Z3756,Z1038⟩⟩,⟨⟨Z302,(R u18 Z1297 18),(R (R Z2616 u59 59) u179 179),Z4006⟩,⟨Z550,(R u32 Z1512 32),(R Z2883 u184 184),(R Z4131 u109 109)⟩,⟨(R u32 Z794 32),(R Z1875 u39 39),Z3177,(R u32 Z794 32)⟩,⟨(R u82 Z1107 82),(R (R Z2196 u59 59) u171 171),Z3907,(R u82 Z1107 82)⟩⟩,⟨⟨Z343,(R (R Z1367 u59 59) u155 155),Z2665,Z4030⟩,⟨Z618,(R u63 (R u32 Z1560 32) 63),(R (R Z2935 u59 59) u185 185),Z4158⟩,⟨(R u82 Z912 82),(R u103 Z1985 103),(R u63 Z3236 63),(R u82 Z912 82)⟩,⟨Z1156,(R u112 Z2266 112),Z3929,Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1214,Z2375,Z3958⟩,⟨(R u65 Z447 65),Z1436,(R (R Z2750 u119 119) u125 125),Z4059⟩,⟨Z671,(R u98 Z1736 98),(R u127 (R u123 Z3056 123) 127),Z671⟩,⟨(R u82 Z997 82),(R u112 Z2052 112),Z3491,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1262,(R Z2537 u97 97),Z3980⟩,⟨Z522,Z1490,Z2802,Z4118⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z1826 98),Z3113,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨Z1058,(R u98 Z2154 98),Z3813,Z1058⟩⟩,⟨⟨Z328,(R u82 Z1323 82),Z2623,Z4010⟩,⟨Z557,(R u32 Z1516 32),Z2901,Z4143⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1903 u97 97) u109 109),(R Z3201 u190 190),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1115 82),Z2223,Z3913,(R u82 Z1115 82)⟩⟩,⟨⟨Z347,(R u123 Z1382 123),Z2690,Z4034⟩,⟨Z628,(R u63 Z1568 63),(R Z2963 u125 125),Z4162⟩,⟨Z922,(R (R (R u103 Z2005 103) u111 111) u119 119),(R u63 Z3244 63),Z922⟩,⟨(R (R Z1177 u95 95) u119 119),Z2273,Z3935,(R (R Z1177 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1182,(R Z2302 u173 173),Z3940⟩,⟨(R Z403 u80 80),(R u32 Z1395 32),Z2697,Z4044⟩,⟨Z646,(R (R u32 Z1627 32) u160 160),Z2998,Z4167⟩,⟨Z950,Z2011,(R u63 Z3266 63),Z950⟩⟩,⟨⟨Z175,(R Z1229 u96 96),(R u112 Z2472 112),Z3964⟩,⟨Z486,(R Z1445 u96 96),Z2768,Z4064⟩,⟨(R Z719 u80 80),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u123 Z3068 123),(R Z719 u80 80)⟩,⟨(R u82 Z1008 82),(R u112 Z2057 112),Z3559,(R u82 Z1008 82)⟩⟩,⟨⟨Z262,Z1280,(R u34 (R u18 Z2561 18) 34),Z3991⟩,⟨Z541,(R (R Z1499 u95 95) u125 125),(R u63 Z2815 63),Z4123⟩,⟨(R u32 Z780 32),(R u98 Z1837 98),(R u63 Z3128 63),(R u32 Z780 32)⟩,⟨Z1070,(R u98 Z2163 98),Z3896,Z1070⟩⟩,⟨⟨(R u103 Z333 103),(R u82 Z1332 82),(R u123 Z2635 123),Z4018⟩,⟨Z600,Z1536,(R (R Z2910 u119 119) u128 128),Z4150⟩,⟨(R u82 Z901 82),(R u98 Z1938 98),(R (R Z3225 u125 125) u128 128),(R u82 Z901 82)⟩,⟨Z1139,(R u112 Z2255 112),Z3918,Z1139⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1191 32),Z2339,Z3945⟩,⟨(R u1 Z420 1),Z1403,(R Z2726 u181 181),Z4048⟩,⟨Z656,(R (R u32 Z1631 32) u160 160),Z3013,Z656⟩,⟨Z962,(R u112 (R u103 Z2042 103) 112),(R u63 (R u32 Z3273 32) 63),Z962⟩⟩,⟨⟨(R Z190 u66 66),(R Z1234 u96 96),(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),(R Z3971 u109 109)⟩,⟨Z501,Z1457,Z2783,Z4093⟩,⟨Z724,(R u103 Z1779 103),(R (R Z3094 u59 59) u188 188),Z724⟩,⟨(R u82 Z1012 82),Z2094,Z3641,(R u82 Z1012 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1286,(R u98 (R u82 Z2587 82) 98),(R Z3998 u109 109)⟩,⟨Z545,(R u32 Z1503 32),Z2859,(R Z4128 u109 109)⟩,⟨Z788,(R u98 Z1841 98),(R u63 Z3138 63),Z788⟩,⟨(R u18 Z1082 18),(R (R Z2191 u59 59) u171 171),Z3901,(R u18 Z1082 18)⟩⟩,⟨⟨Z340,(R (R Z1363 u59 59) u155 155),Z2647,Z4027⟩,⟨Z615,(R Z1548 u96 96),Z2930,Z4155⟩,⟨(R u82 Z907 82),(R u98 Z1948 98),(R u63 Z3232 63),(R u82 Z907 82)⟩,⟨(R Z1153 u151 151),(R u112 Z2261 112),Z3923,(R Z1153 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u32 Z1202 32),(R u112 Z2370 112),Z3955⟩,⟨(R u65 Z440 65),(R u32 Z1413 32),(R (R Z2747 u119 119) u125 125),(R Z4055 u109 109)⟩,⟨(R Z668 u109 109),(R u34 (R u1 Z1669 1) 34),(R u127 (R u123 Z3050 123) 127),(R Z668 u109 109)⟩,⟨Z967,(R u112 (R u103 Z2046 103) 112),Z3325,Z967⟩⟩,⟨⟨(R u65 Z225 65),Z1248,Z2511,Z3977⟩,⟨Z512,Z1478,Z2794,(R Z4114 u109 109)⟩,⟨Z761,(R u103 Z1791 103),(R u123 Z3105 123),Z761⟩,⟨Z1046,Z2117,Z3765,Z1046⟩⟩,⟨⟨Z308,(R u82 Z1316 82),(R (R Z2619 u59 59) u179 179),Z4007⟩,⟨Z551,(R u32 Z1513 32),(R Z2884 u184 184),(R Z4132 u109 109)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u103 Z1881 103),(R Z3198 u190 190),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1109 82),Z2200,(R Z3908 u109 109),(R u82 Z1109 82)⟩⟩,⟨⟨(R u103 Z344 103),(R u123 Z1371 123),Z2678,Z4031⟩,⟨Z619,(R u63 (R u32 Z1562 32) 63),(R (R Z2938 u59 59) u185 185),Z4159⟩,⟨(R u82 Z914 82),(R u103 Z1988 103),(R u63 Z3238 63),(R u82 Z914 82)⟩,⟨Z1158,(R u112 Z2267 112),(R Z3930 u109 109),Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1215,(R Z2380 u109 109),Z3959⟩,⟨(R u65 Z449 65),Z1440,(R (R Z2752 u119 119) u125 125),Z4060⟩,⟨(R Z694 u142 142),(R u98 Z1737 98),(R u127 (R u123 Z3057 123) 127),(R Z694 u142 142)⟩,⟨(R u82 Z998 82),Z2053,Z3493,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1267,(R Z2538 u97 97),Z3982⟩,⟨Z524,(R Z1494 u95 95),Z2804,Z4119⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z1827 98),(R Z3123 u128 128),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨Z1063,(R u98 Z2157 98),Z3823,Z1063⟩⟩,⟨⟨Z329,(R u82 Z1325 82),Z2624,Z4012⟩,⟨Z558,Z1532,Z2904,Z4144⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1922 34),Z3220,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1120 82),Z2233,Z3914,(R u82 Z1120 82)⟩⟩,⟨⟨Z353,(R u123 Z1383 123),Z2691,Z4036⟩,⟨Z631,(R u63 Z1569 63),Z2965,Z4163⟩,⟨Z926,(R (R u103 Z2006 103) u111 111),(R u63 Z3245 63),Z926⟩,⟨(R Z1178 u119 119),Z2295,Z3936,(R Z1178 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u32 Z1184 32),Z2329,Z3942⟩,⟨(R Z404 u80 80),(R u32 Z1399 32),Z2699,Z4045⟩,⟨Z647,(R (R u32 Z1628 32) u160 160),Z3003,Z647⟩,⟨Z951,(R u112 (R u103 Z2039 103) 112),(R u63 (R u32 Z3268 32) 63),Z951⟩⟩,⟨⟨Z184,(R Z1230 u96 96),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3965⟩,⟨Z489,(R Z1446 u96 96),Z2776,Z4081⟩,⟨(R Z720 u80 80),Z1746,Z3071,(R Z720 u80 80)⟩,⟨(R u82 Z1009 82),Z2064,Z3560,(R u82 Z1009 82)⟩⟩,⟨⟨Z275,Z1282,(R u98 (R u82 Z2577 82) 98),Z3995⟩,⟨Z542,Z1500,(R u63 Z2817 63),(R Z4125 u109 109)⟩,⟨Z782,(R u98 Z1838 98),(R u63 Z3135 63),Z782⟩,⟨Z1072,Z2166,Z3897,Z1072⟩⟩,⟨⟨Z334,(R u82 Z1334 82),Z2636,Z4020⟩,⟨(R Z612 u80 80),Z1545,(R Z2911 u128 128),Z4152⟩,⟨(R u82 Z902 82),(R u98 Z1942 98),(R (R Z3226 u125 125) u128 128),(R u82 Z902 82)⟩,⟨Z1148,(R u112 Z2256 112),Z3919,Z1148⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1192,(R u112 Z2367 112),Z3950⟩,⟨(R u1 Z423 1),Z1404,Z2732,Z4049⟩,⟨Z658,(R u34 (R u1 Z1663 1) 34),Z3015,Z658⟩,⟨Z964,(R u103 Z2043 103),Z3317,Z964⟩⟩,⟨⟨(R Z191 u66 66),Z1235,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3974⟩,⟨(R Z509 u66 66),(R Z1469 u157 157),Z2787,Z4095⟩,⟨(R Z747 u143 143),Z1781,(R (R Z3096 u59 59) u188 188),(R Z747 u143 143)⟩,⟨Z1021,(R (R Z2111 u97 97) u109 109),Z3670,Z1021⟩⟩,⟨⟨(R Z298 u66 66),Z1288,Z2594,Z4004⟩,⟨Z546,(R u32 Z1504 32),(R Z2880 u184 184),(R Z4129 u109 109)⟩,⟨(R u32 Z789 32),Z1850,(R u63 Z3139 63),(R u32 Z789 32)⟩,⟨(R u18 Z1089 18),(R (R Z2193 u59 59) u171 171),Z3902,(R u18 Z1089 18)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z1364 u59 59) u155 155),Z2652,Z4028⟩,⟨(R Z616 u80 80),(R Z1552 u96 96),(R (R Z2933 u59 59) u185 185),Z4156⟩,⟨(R u82 Z909 82),(R u98 Z1949 98),(R u63 Z3234 63),(R u82 Z909 82)⟩,⟨(R Z1154 u151 151),(R u112 Z2262 112),Z3924,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1211,(R u112 Z2371 112),Z3956⟩,⟨(R u65 Z443 65),Z1423,(R (R Z2748 u119 119) u125 125),Z4057⟩,⟨(R Z669 u109 109),(R u34 (R Z1729 u2 2) 34),(R u127 (R u123 Z3051 123) 127),(R Z669 u109 109)⟩,⟨Z969,(R u103 Z2047 103),Z3328,Z969⟩⟩,⟨⟨(R u65 Z227 65),Z1251,Z2513,Z3978⟩,⟨Z518,Z1479,Z2799,Z4116⟩,⟨(R (R Z772 u80 80) u111 111),(R Z1796 u97 97),(R u123 Z3107 123),(R (R Z772 u80 80) u111 111)⟩,⟨Z1051,(R u98 Z2145 98),Z3771,Z1051⟩⟩,⟨⟨Z314,(R u82 Z1319 82),(R (R Z2620 u59 59) u179 179),Z4008⟩,⟨Z555,(R u32 Z1514 32),Z2897,Z4141⟩,⟨(R u18 (R u1 Z838 1) 18),(R u103 Z1882 103),(R Z3199 u190 190),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1113 82),(R u123 Z2204 123),Z3911,(R u82 Z1113 82)⟩⟩,⟨⟨(R u103 Z345 103),(R u123 Z1376 123),Z2679,Z4032⟩,⟨Z621,(R u63 (R u32 Z1563 32) 63),(R u123 Z2942 123),Z4160⟩,⟨(R u82 (R Z916 u66 66) 82),(R u103 Z1991 103),(R u63 Z3239 63),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1161,(R u112 Z2268 112),Z3933,Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1218,(R u63 Z2394 63),Z3960⟩,⟨(R u65 Z450 65),(R Z1442 u96 96),Z2753,Z4061⟩,⟨(R Z695 u142 142),(R u98 Z1739 98),(R u127 (R u123 Z3061 123) 127),(R Z695 u142 142)⟩,⟨(R u82 Z999 82),(R u112 Z2054 112),Z3495,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1268,(R Z2539 u97 97),Z3984⟩,⟨Z529,(R (R Z1495 u95 95) u125 125),Z2805,Z4120⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1828 98),(R u63 Z3125 63),(R (R Z776 u95 95) u111 111)⟩,⟨Z1064,(R u98 Z2158 98),Z3854,Z1064⟩⟩,⟨⟨(R u103 Z330 103),(R u82 Z1328 82),(R u123 Z2628 123),Z4014⟩,⟨Z562,Z1533,(R (R Z2906 u119 119) u128 128),Z4145⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1932 98),Z3221,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1121 82),(R u112 Z2250 112),Z3915,(R u82 Z1121 82)⟩⟩,⟨⟨Z386,(R u123 Z1387 123),Z2692,Z4039⟩,⟨Z633,(R u63 Z1571 63),Z2966,Z4164⟩,⟨Z935,(R (R (R u103 Z2008 103) u111 111) u119 119),(R u63 Z3246 63),Z935⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2297 u173 173),Z3937,(R (R Z1179 u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
