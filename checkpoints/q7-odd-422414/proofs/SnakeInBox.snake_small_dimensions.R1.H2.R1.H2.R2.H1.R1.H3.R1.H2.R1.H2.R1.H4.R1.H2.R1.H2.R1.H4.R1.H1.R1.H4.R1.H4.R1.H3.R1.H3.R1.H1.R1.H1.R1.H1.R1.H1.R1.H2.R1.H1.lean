import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2521792 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 3288719401) (lf 999917878962176198) (lf 3187075)) (node (lf 783705509597364358) (lf 136351522816152) (lf 436900847076180000) (lf 128655343566906)) (node (lf 10805780629) (lf 127008023044231) (lf 138004481728683) (lf 10805780629)) (node (lf 100617059360903) (lf 53331750412305) (lf 8121131061) (lf 100617059360903))) (node (node (lf 7305658333200028598407) (lf 1080961228892078224) (lf 123709622509721) (lf 113259898847256)) (node (lf 7674638256168252850316) (lf 1126003273486450858) (lf 1859683) (lf 126458870415456)) (node (lf 102264984453258) (lf 15638012041) (lf 130307833036972) (lf 102264984453258)) (node (lf 1908905) (lf 123709085524113) (lf 7986798647) (lf 1908905))) (node (node (lf 13624254603) (lf 1089973376486105234) (lf 51683221192730) (lf 131951865233436)) (node (lf 99516339626131) (lf 103916332482716) (lf 127008828350631) (lf 99516339626131)) (node (lf 8117414157133615890572) (lf 14832738507) (lf 62129722499121) (lf 8117414157133615890572)) (node (lf 1053944579064430763) (lf 133055269994707) (lf 7785513052) (lf 1053944579064430763))) (node (node (lf 112711552868493) (lf 12282388647) (lf 123160135041180) (lf 126455514972206)) (node (lf 118207768879239) (lf 1745101) (lf 132506789159081) (lf 118207768879239)) (node (lf 123156108116120) (lf 114912858300615) (lf 138005152948451) (lf 123156108116120)) (node (lf 4058562945784431853606) (lf 9003002018649834406036) (lf 3350935) (lf 4058562945784431853606)))) (node (node (node (lf 9799024774) (lf 7583703057) (lf 999917878962077846) (lf 95667175669776)) (node (lf 927837190347636870) (lf 279256166205636634) (lf 123710025212113) (lf 123159127523406)) (node (lf 14563877001) (lf 1035945575462789254) (lf 1126029664987136170) (lf 14563877001)) (node (lf 819750800968704134) (lf 132505178595533) (lf 134706483601589) (lf 819750800968704134))) (node (node (lf 110511187370119) (lf 11289920813158069854226) (lf 136904298930389) (lf 128653061865496)) (node (lf 10403094675) (lf 1126002723126591642) (lf 133606435250403) (lf 128658296356966)) (node (lf 103914386186381) (lf 7181295691) (lf 7584211023) (lf 103914386186381)) (node (lf 10994520702001000833034) (lf 8265082710607389065360) (lf 66528373276776) (lf 10994520702001000833034))) (node (node (lf 11476885643) (lf 16443154611) (lf 6510321749) (lf 1523770)) (node (lf 117108525703317) (lf 516143) (lf 1044962122311188646) (lf 117108525703317)) (node (lf 53328528777241) (lf 15906513101) (lf 132506789224625) (lf 53328528777241)) (node (lf 11879686315) (lf 6241820755) (lf 974959) (lf 11879686315))) (node (node (lf 918828892453707914) (lf 100617260679318) (lf 6510338135) (lf 113261912113206)) (node (lf 819738705199775878) (lf 56630687948871) (lf 1117020816129196200) (lf 819738705199775878)) (node (lf 1417385) (lf 122609573945487) (lf 134706483585203) (lf 1417385)) (node (lf 97318524510375) (lf 4353854988144777773078) (lf 3326251) (lf 97318524510375)))) (node (node (node (lf 11208302727) (lf 132503030849705) (lf 53332287348761) (lf 123154966773776)) (node (lf 97316510998665) (lf 138001394393267) (lf 123709890961617) (lf 133054732320846)) (node (lf 3959644179) (lf 14027399367) (lf 1941613) (lf 3959644179)) (node (lf 1384489) (lf 114912858284177) (lf 8121147507) (lf 1384489))) (node (node (lf 110512261177481) (lf 133603213615283) (lf 123709622395033) (lf 1277980)) (node (lf 12013723795) (lf 4094124061) (lf 1892455) (lf 131957099724906)) (node (lf 121506572181645) (lf 129206375243915) (lf 7449960495) (lf 121506572181645)) (node (lf 102815948431499) (lf 8855446076609772716176) (lf 16712114409) (lf 102815948431499))) (node (node (lf 86321394720907) (lf 12685058197) (lf 761941) (lf 1884262)) (node (lf 954862087519248530) (lf 4161241136) (lf 66528037642343) (lf 954862087519248530)) (node (lf 53328528744465) (lf 15906480269) (lf 132506990543024) (lf 53328528744465)) (node (lf 12685025453) (lf 16443416787) (lf 909375) (lf 12685025453))) (node (node (lf 43433863553039) (lf 16711606441) (lf 6376054863) (lf 128655075131446)) (node (lf 963870385950048390) (lf 127007486189767) (lf 495455339820105802) (lf 963870385950048390)) (node (lf 1368103) (lf 999913480378728646) (lf 1126034063570518226) (lf 1368103)) (node (lf 792729753094504590) (lf 119311441748167) (lf 3293509) (lf 792729753094504590)))) (node (node (node (lf 13355835527) (lf 797232803100295312) (lf 136903762043093) (lf 136349106503696)) (node (lf 114910844690577) (lf 138001260109995) (lf 1013431976714764448) (lf 128657222615126)) (node (lf 102814874558603) (lf 14564335817) (lf 130307900154029) (lf 102814874558603)) (node (lf 1450153) (lf 132506252353741) (lf 7986896999) (lf 1450153))) (node (node (lf 2885902347) (lf 133602945163411) (lf 9150562459341049888920) (lf 117658213859356)) (node (lf 14161436819) (lf 103916399665309) (lf 4353927053985891008550) (lf 136355548954736)) (node (lf 8117288054694580748428) (lf 128656552321162) (lf 1974385) (lf 8117288054694580748428)) (node (lf 129205167055019) (lf 133605092925651) (lf 16846315755) (lf 129205167055019))) (node (node (lf 112710479093899) (lf 531458844581576742) (lf 123709890928797) (lf 2031736)) (node (lf 47832447000599) (lf 4026925088) (lf 136904835915977) (lf 47832447000599)) (node (lf 123705863938201) (lf 4058707078566841499718) (lf 531488535422451794) (lf 123705863938201)) (node (lf 15906349229) (lf 14564368533) (lf 2048222) (lf 15906349229))) (node (node (lf 113809185431687) (lf 100067639099544) (lf 123160269340878) (lf 113262180548666)) (node (lf 119307280507029) (lf 127007083520135) (lf 130307900334251) (lf 119307280507029)) (node (lf 127005338443943) (lf 999913480378695822) (lf 1126033512673722546) (lf 127005338443943)) (node (lf 96768768655502) (lf 122609976631495) (lf 3309923) (lf 96768768655502))))) (node (node (node (node (lf 1138823) (lf 3288719377) (lf 8191327264458147414166) (lf 83572547584016)) (node (lf 927820697673220230) (lf 1531963) (lf 436900847076114464) (lf 131953878499386)) (node (lf 119307280490633) (lf 1035945575865450695) (lf 129207851638955) (lf 119307280490633)) (node (lf 127005875364007) (lf 62127843434513) (lf 13724918087124272185396) (lf 127005875364007))) (node (node (lf 84122371432583) (lf 1466419) (lf 136903762043081) (lf 117657945423896)) (node (lf 7674638256168252850312) (lf 1126003273486450842) (lf 63229100089443) (lf 128657893703776)) (node (lf 3394471143134332141588) (lf 8560262142083443769480) (lf 131957301805228) (lf 3394471143134332141588)) (node (lf 15637749897) (lf 132505178546321) (lf 7986667575) (lf 15637749897))) (node (node (lf 10403045515) (lf 1482931) (lf 51683221127194) (lf 136349911810076)) (node (lf 117108525670547) (lf 103915929829532) (lf 127558852821190) (lf 117108525670547)) (node (lf 1318945) (lf 15906480331) (lf 132507057856721) (lf 1318945)) (node (lf 1053937981860438154) (lf 117661972979858) (lf 7785513020) (lf 1053937981860438154))) (node (node (lf 112711552966797) (lf 12282388631) (lf 121510263619740) (lf 128654538260526)) (node (lf 118209782161559) (lf 14228750536) (lf 136904835670185) (lf 118209782161559)) (node (lf 123156108116112) (lf 114912858300559) (lf 138005152948435) (lf 123156108116112)) (node (lf 4058562945784431853582) (lf 1761367) (lf 3244315) (lf 4058562945784431853582)))) (node (node (node (lf 4764917767) (lf 97318524526737) (lf 999917328870719638) (lf 100065222246416)) (node (lf 114908697059469) (lf 279256166205571098) (lf 123710025212065) (lf 126457662455886)) (node (lf 7969714099905612644488) (lf 1035945575865442438) (lf 1062978719843958954) (lf 7969714099905612644488)) (node (lf 1035927981531660455) (lf 114912858316945) (lf 136905641074869) (lf 1035927981531660455))) (node (node (lf 110512261111943) (lf 102816619602099) (lf 123709622493337) (lf 131951596797976)) (node (lf 12013707411) (lf 1548349) (lf 15705358563) (lf 131956831289446)) (node (lf 121508719730843) (lf 5302214667) (lf 7584210991) (lf 121508719730843)) (node (lf 102816082665643) (lf 8855378520966094717072) (lf 66528373276760) (lf 102816082665643))) (node (node (lf 13624369291) (lf 1548469) (lf 6510321741) (lf 1687630)) (node (lf 117110136348821) (lf 4228341815) (lf 127558852591782) (lf 117110136348821)) (node (lf 2214830097) (lf 14027432077) (lf 132506990739664) (lf 2214830097)) (node (lf 12684992683) (lf 7852433429) (lf 974943) (lf 12684992683))) (node (node (lf 1171471) (lf 12282405017) (lf 6510338127) (lf 117659958689846)) (node (lf 963853893275631750) (lf 47834057990151) (lf 1117024664621220008) (lf 963853893275631750)) (node (lf 1482921) (lf 113813078204559) (lf 138005018599635) (lf 1482921)) (node (lf 97318524510351) (lf 4353854988144777674774) (lf 3162419) (lf 97318524510351)))) (node (node (node (lf 13355786375) (lf 132503030849681) (lf 66526426882073) (lf 126453501706256)) (node (lf 114908697043081) (lf 103916399583387) (lf 123709890961569) (lf 136353267253326)) (node (lf 3959644171) (lf 14564270279) (lf 7584194667) (lf 3959644171)) (node (lf 11879653543) (lf 132506252353743) (lf 8121147495) (lf 11879653543))) (node (node (lf 756688309946753158) (lf 133602810945683) (lf 136904298930329) (lf 100066027552796)) (node (lf 14161207443) (lf 499765) (lf 4353927054535982596166) (lf 133056611369066)) (node (lf 121508719730837) (lf 129206509461643) (lf 7449927759) (lf 121508719730837)) (node (lf 129205167038635) (lf 1728595) (lf 16712114393) (lf 129205167038635))) (node (node (lf 95117487743115) (lf 16443220149) (lf 761933) (lf 1917034)) (node (lf 1237015) (lf 4161241120) (lf 136905372803303) (lf 1237015)) (node (lf 6509830169) (lf 8707854109071898132620) (lf 132506722107568) (lf 6509830169)) (node (lf 11879686285) (lf 14295916693) (lf 778303) (lf 11879686285))) (node (node (lf 96216999387275) (lf 16711606425) (lf 15101321431) (lf 131953610063926)) (node (lf 1253401) (lf 113812943986823) (lf 495455339820105770) (lf 1253401)) (node (lf 56628540203047) (lf 8191291231262545068174) (lf 1126034063570518194) (lf 56628540203047)) (node (lf 96768768688294) (lf 119311441748119) (lf 3162439) (lf 96768768688294)))) (node (node (node (lf 11208417415) (lf 1080961229026328744) (lf 119311441764505) (lf 1245208)) (node (lf 6493974569610265067656) (lf 138001260109979) (lf 1013431976714698912) (lf 131955757547606)) (node (lf 85772310036618) (lf 15638077641) (lf 132507057627309) (lf 85772310036618)) (node (lf 11879653513) (lf 123709085556881) (lf 7986896983) (lf 11879653513))) (node (node (lf 9597722763) (lf 133603213598867) (lf 9150593986187708924056) (lf 123155772080156)) (node (lf 7748434236364146507923) (lf 103916399599773) (lf 128108608643271) (lf 136355683172466)) (node (lf 8117414157133615939732) (lf 128656686538890) (lf 62129856946257) (lf 8117414157133615939732)) (node (lf 129204361715851) (lf 118211795902611) (lf 16846315707) (lf 129204361715851))) (node (node (lf 112711552835723) (lf 531458844581576726) (lf 123709890863261) (lf 100067235512366)) (node (lf 100615582834835) (lf 178126521466952) (lf 136904835915945) (lf 100615582834835)) (node (lf 123705863938193) (lf 4058707078566841499662) (lf 531488535422451762) (lf 123705863938193)) (node (lf 15906218125) (lf 16443482325) (lf 3162371) (lf 15906218125))) (node (node (lf 113811198713999) (lf 136351657132200) (lf 1843297) (lf 117660227125306)) (node (lf 10805780631) (lf 127008023109831) (lf 138004616011947) (lf 10805780631)) (node (lf 100616656707719) (lf 999912930287337614) (lf 2007157) (lf 100616656707719)) (node (lf 96218677297294) (lf 122609976631447) (lf 3342691) (lf 96218677297294))))) (node (node (node (node (lf 1204359) (lf 7583703087) (lf 999917878962176150) (lf 85771570872336)) (node (lf 927837190414786698) (lf 32439015923739) (lf 436900846807679008) (lf 133053390143546)) (node (lf 14563877013) (lf 963883583378350214) (lf 138004481532075) (lf 14563877013)) (node (lf 127005338427527) (lf 62128917192721) (lf 136905641320661) (lf 127005338427527))) (node (node (lf 92918464454791) (lf 63225878470707) (lf 119311441666201) (lf 123155503644696)) (node (lf 7674638256168252833928) (lf 1126003273486385306) (lf 194620672491619) (lf 131956428636256)) (node (lf 103914654638235) (lf 1663051) (lf 7584211051) (lf 103914654638235)) (node (lf 1400875) (lf 132506252353681) (lf 2039929) (lf 1400875))) (node (node (lf 11476787339) (lf 12685058227) (lf 51682550038554) (lf 1425454)) (node (lf 117110136283283) (lf 516155) (lf 127558852821158) (lf 117110136283283)) (node (lf 18143888220177) (lf 13758980237) (lf 132507057856689) (lf 18143888220177)) (node (lf 1053944578930204810) (lf 133055135768722) (lf 7785381948) (lf 1053944578930204810))) (node (node (lf 918820095555379338) (lf 12282290327) (lf 1826911) (lf 131953073193006)) (node (lf 118209782145171) (lf 1630279) (lf 1117024664621465768) (lf 118209782145171)) (node (lf 123156108083344) (lf 122609573945543) (lf 134706483716307) (lf 123156108083344)) (node (lf 4058562945784431820814) (lf 65426915254355) (lf 3178789) (lf 4058562945784431820814)))) (node (node (node (lf 9597689991) (lf 132503030849709) (lf 1777753) (lf 102264245534736)) (node (lf 114908697059465) (lf 103916399648939) (lf 123710025179345) (lf 128656685744206)) (node (lf 1269787) (lf 5436416071) (lf 1126029664986939562) (lf 1269787)) (node (lf 1035923583082487942) (lf 123709085573321) (lf 134706416484532) (lf 1035923583082487942))) (node (node (lf 92919001391241) (lf 133602945179827) (lf 136903762026649) (lf 133051108442136)) (node (lf 14161191059) (lf 4094124061) (lf 16242229475) (lf 133056342933606)) (node (lf 121506840682637) (lf 129206509478091) (lf 7449960551) (lf 121506840682637)) (node (lf 96218878664843) (lf 8855446076609906966672) (lf 66528373178456) (lf 96218878664843))) (node (node (lf 13624500363) (lf 1482901) (lf 794717) (lf 1753174)) (node (lf 810733705035423890) (lf 4228341807) (lf 127008761233574) (lf 810733705035423890)) (node (lf 6509830173) (lf 15906611405) (lf 132506990739632) (lf 6509830173)) (node (lf 11611234445) (lf 14564368595) (lf 974911) (lf 11611234445))) (node (node (lf 43431850270731) (lf 16711606453) (lf 778327) (lf 123157516910646)) (node (lf 963870386017198226) (lf 12027736546106405347334) (lf 1925227) (lf 963870386017198226)) (node (lf 1482925) (lf 122609439694991) (lf 138005018468531) (lf 1482925)) (node (lf 97318524477583) (lf 4353854987594686316566) (lf 3350935) (lf 97318524477583)))) (node (node (node (lf 10134610055) (lf 132503030833297) (lf 66526963769369) (lf 128652524994576)) (node (lf 114910844559501) (lf 138001394393259) (lf 123709890896033) (lf 123159664394326)) (node (lf 10404224881745549475850) (lf 15638012103) (lf 132507057873101) (lf 10404224881745549475850)) (node (lf 1384615) (lf 123709085573265) (lf 8121147479) (lf 1384615))) (node (node (lf 900812294115631238) (lf 102816619585683) (lf 136903761928345) (lf 102265050841116)) (node (lf 12013756563) (lf 499757) (lf 4353927054535982596134) (lf 136355146301546)) (node (lf 121508719730829) (lf 128656686547147) (lf 7449927727) (lf 121508719730829)) (node (lf 129204227498123) (lf 7718232147) (lf 16712016089) (lf 129204227498123))) (node (node (lf 112709673787531) (lf 1499191) (lf 761885) (lf 1966192)) (node (lf 47830433718291) (lf 34088887386144) (lf 132506789404873) (lf 47830433718291)) (node (lf 6509830161) (lf 1695823) (lf 1990771) (lf 6509830161)) (node (lf 15906250925) (lf 14832836821) (lf 64878568783934) (lf 15906250925))) (node (node (lf 113809185431691) (lf 16711590041) (lf 15101321423) (lf 133053121708086)) (node (lf 84122774184073) (lf 127008023060679) (lf 495455339819909162) (lf 84122774184073)) (node (lf 100617059377319) (lf 936862535504150670) (lf 1126034063570387122) (lf 100617059377319)) (node (lf 792729753094504590) (lf 122610110881991) (lf 3293523) (lf 792729753094504590)))) (node (node (node (lf 13355901063) (lf 1080961229026328720) (lf 123709622509769) (lf 100065759117336)) (node (lf 7674566190327676371080) (lf 138001260044443) (lf 1013431976446263456) (lf 133055269191766)) (node (lf 102265051635858) (lf 14027399305) (lf 131957302051020) (lf 102265051635858)) (node (lf 15637815465) (lf 132505178579089) (lf 7986896951) (lf 15637815465))) (node (node (lf 10403029131) (lf 837769598330101906) (lf 6241804315) (lf 126454307012636)) (node (lf 86321931657363) (lf 103916332548268) (lf 128108608643239) (lf 86321931657363)) (node (lf 8117414157133615939724) (lf 7315529805) (lf 62129856946225) (lf 8117414157133615939724)) (node (lf 129205167022219) (lf 133604958691475) (lf 16846250171) (lf 129205167022219))) (node (node (lf 95118293082253) (lf 531458844581478422) (lf 123160135106764) (lf 102266258800686)) (node (lf 118207768879251) (lf 1679561) (lf 136905372803273) (lf 118207768879251)) (node (lf 123705863905425) (lf 4058707078566841466894) (lf 531488535422320690) (lf 123705863905425)) (node (lf 8707709976289488486540) (lf 14832803989) (lf 3227907) (lf 8707709976289488486540))) (node (node (lf 113811198697611) (lf 136351657132184) (lf 53332555735073) (lf 123157785346106)) (node (lf 10268893321) (lf 118211393151111) (lf 130307900137643) (lf 10268893321)) (node (lf 127005875314855) (lf 1712209) (lf 8121131123) (lf 127005875314855)) (node (lf 1450033) (lf 118211661586583) (lf 3309941) (lf 1450033))))) (node (node (node (node (lf 1204363) (lf 62125695688721) (lf 972895731106496662) (lf 1179664)) (node (lf 927837190414786694) (lf 279256166205636650) (lf 123710025212121) (lf 136351925076026)) (node (lf 14563942553) (lf 1035941177416278150) (lf 1126029664987136202) (lf 14563942553)) (node (lf 127005875298439) (lf 123709085573325) (lf 136905641320629) (lf 127005875298439))) (node (node (lf 110510650499207) (lf 63225610002451) (lf 136903762043033) (lf 126454038577176)) (node (lf 1204243) (lf 9224218816401005428890) (lf 194621209362531) (lf 136354475212896)) (node (lf 121506840682651) (lf 5302231115) (lf 7584211047) (lf 121506840682651)) (node (lf 58827831894059) (lf 8855446076609906966728) (lf 545000433883349080) (lf 58827831894059))) (node (node (lf 13624270987) (lf 12148170901) (lf 1810525) (lf 1490998)) (node (lf 99516339658901) (lf 516151) (lf 1044962122311188646) (lf 99516339658901)) (node (lf 2214830105) (lf 14832771277) (lf 132507057660081) (lf 2214830105)) (node (lf 1053944579064422538) (lf 133055269986450) (lf 7248511036) (lf 1053944579064422538))) (node (node (lf 918828891648401546) (lf 100617327796375) (lf 794719) (lf 102266795671606)) (node (lf 118209782145159) (lf 47834058006599) (lf 1080992019110232232) (lf 118209782145159)) (node (lf 160532187676712) (lf 114912858267791) (lf 134706483716275) (lf 160532187676712)) (node (lf 4058562945234340462606) (lf 4353854988144777773126) (lf 3326245) (lf 4058562945234340462606)))) (node (node (node (lf 10134560903) (lf 97318524493969) (lf 66526963769431) (lf 113259361976336)) (node (lf 97317584773263) (lf 103916399648923) (lf 123710025113761) (lf 131955220676686)) (node (lf 3959660571) (lf 5973352521) (lf 1126029114627145898) (lf 3959660571)) (node (lf 1035927981128999046) (lf 132505178595529) (lf 136355885252788) (lf 1035927981128999046))) (node (node (lf 110511187435657) (lf 102816485367955) (lf 136904298930377) (lf 136349643374616)) (node (lf 10403111059) (lf 499771) (lf 16242262243) (lf 136354877866086)) (node (lf 121508719763613) (lf 113813212455051) (lf 7449960527) (lf 121508719763613)) (node (lf 129204361732267) (lf 8855446076609906933904) (lf 136905641238745) (lf 129204361732267))) (node (node (lf 7453250302387237781643) (lf 2007221) (lf 6510321693) (lf 1835104)) (node (lf 954862087250813074) (lf 4228309039) (lf 1908841) (lf 954862087250813074)) (node (lf 2214797329) (lf 14832738445) (lf 1085497268139327664) (lf 2214797329)) (node (lf 15906218155) (lf 14832804051) (lf 909407) (lf 15906218155))) (node (node (lf 43431850270727) (lf 12282306713) (lf 778319) (lf 126456051843126)) (node (lf 963870386017198214) (lf 118211393167559) (lf 59930565173323) (lf 963870386017198214)) (node (lf 12081004712) (lf 122609439662223) (lf 133605898215603) (lf 12081004712)) (node (lf 96218744414351) (lf 122610110882003) (lf 3178821) (lf 96218744414351)))) (node (node (node (lf 11208351879) (lf 132503030800529) (lf 123709622509781) (lf 131951059927056)) (node (lf 114910844559497) (lf 102816351084699) (lf 1013431976714764496) (lf 126458199326806)) (node (lf 102814874558611) (lf 13490512009) (lf 132507057873069) (lf 102814874558611)) (node (lf 15637749927) (lf 132505178595473) (lf 8121147447) (lf 15637749927))) (node (node (lf 900812294652502150) (lf 133603213631667) (lf 8265118743802991411352) (lf 113260167282716)) (node (lf 14161240211) (lf 499741) (lf 4353927054535982366758) (lf 133057014022256)) (node (lf 6936696433977169445004) (lf 113263389532298) (lf 7449731119) (lf 6936696433977169445004)) (node (lf 102816082649227) (lf 12470512451469814947858) (lf 136905574121688) (lf 102816082649227))) (node (node (lf 95118293049483) (lf 65424633258023) (lf 6510321693) (lf 1982578)) (node (lf 47830433718279) (lf 4161142816) (lf 132506789404841) (lf 47830433718279)) (node (lf 88521223381137) (lf 61028331806795) (lf 63228563054643) (lf 88521223381137)) (node (lf 12684992653) (lf 16443449557) (lf 2056415) (lf 12684992653))) (node (node (lf 96216999387271) (lf 16711491737) (lf 14967038159) (lf 136351656640566)) (node (lf 10268893333) (lf 118210990497927) (lf 495454789460115498) (lf 10268893333)) (node (lf 96218610196615) (lf 999913480378728590) (lf 1099011914909499570) (lf 96218610196615)) (node (lf 96768768688270) (lf 119311441649815) (lf 3318163) (lf 96768768688270)))) (node (node (node (lf 13356032135) (lf 1080961229026295952) (lf 136904298930391) (lf 102264782405656)) (node (lf 7674638247921714299016) (lf 846779546229620890) (lf 1013430876934635680) (lf 136353804124246)) (node (lf 102265051635850) (lf 15638143177) (lf 131957302050988) (lf 102265051635850)) (node (lf 1384585) (lf 132506252353737) (lf 7986798679) (lf 1384585))) (node (node (lf 11476770955) (lf 1089971177462849682) (lf 51683221192778) (lf 128653330300956)) (node (lf 117108257235091) (lf 103916332548252) (lf 128108608413863) (lf 117108257235091)) (node (lf 8117414155484147122316) (lf 14027432139) (lf 62129856716849) (lf 8117414155484147122316)) (node (lf 837765199746654346) (lf 133605092909203) (lf 138004951548090) (lf 837765199746654346))) (node (node (lf 112710479126669) (lf 4353710854812276670486) (lf 123160135106716) (lf 113261375242286)) (node (lf 100615582834823) (lf 1745097) (lf 136905372803241) (lf 100615582834823)) (node (lf 88521156264080) (lf 4058707078016750108686) (lf 531487984525656114) (lf 88521156264080)) (node (lf 1433647) (lf 16443416725) (lf 3293443) (lf 1433647))) (node (node (lf 113811198697607) (lf 136351657033880) (lf 436900847076180048) (lf 126456320278586)) (node (lf 119307280507017) (lf 127007486173319) (lf 138004481728715) (lf 119307280507017)) (node (lf 127004935774343) (lf 62128917192783) (lf 7852679253) (lf 127004935774343)) (node (lf 3288719405) (lf 122609976533143) (lf 3252619) (lf 3288719405))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x182610482050c11 0xdfc294846b06b1 0x149c294868a8d7b 0x1b0618c82e28d7f) (w 0x1b0e1bd831106ed 0x1982362c5930965 0x1992363c6ab0a56 0x1b1e36385270a6a)) (q (w 0x12e2364c20305ad 0x105431546cb82e6 0x202366c6b90d4a 0xe2c1bb46cf808a) (w 0x130a369c07b0da3 0x109417146d58952 0xb24163865a8daf 0x1b6611c80088cb7))) (q (q (w 0x164c36dc5270ba9 0x1b7e16382588dbb 0xde2370c19709d5 0xcfc36046e3802a) (w 0xb8a373c3790dcb 0xb8a1c8c38b0722 0xcbc17146e986a6 0x1bb60dc81fa8dd7)) (q (w 0x782377c17303c1 0x81416b46f1834a 0x19140dc86488de7 0x1bde07084088deb) (w 0x1be62c985950d2d 0x1bee292852d0d55 0x1be4357859f0d3d 0x16542d186768df3)))) (q (q (q (w 0x1a7c2cb866a8dfb 0x1b9c1bd46ff8dfa 0x164c2cb866e8dcf 0x19dc2d086ae8e03) (w 0x119c32747018e02 0x1c160d381e28e07 0x197616482c50cb9 0xde2383c23b0011)) (q (w 0x18042f54709872a 0x8a60b382290bca 0x179618a84bf09d1 0xb422f5c32f06e1) (w 0x93c2c7470b855e 0x1c3e10281e08e1b 0x1c462a983490a99 0x1c4e18883190811))) (q (q (w 0x17aa38ac4d1096d 0x13442d645eb8bae 0xc1c1c482e28e2f 0x11c28647198622) (w 0x90c11e471b83ee 0x1c7e15782d28e3b 0x134c390c1830989 0x1c961c9849c8e47)) (q (w 0x1272393c2c505a9 0xb2c3244729873e 0x45c08c80088597 0x1cb617d83708e57) (w 0x7ca36bc41b0dad 0x1c08e472f8306 0xe1c171411d823e 0x1cc6237864a823f))))) (q (q (q (q (w 0x1cce34985970cd1 0x193239ac0af01e1 0x9a239bc6470b46 0x17bc16d47398306) (w 0x19ec2ca86868e77 0x19342ca86588e7b 0x1d062cb86588e7f 0x14a432547438c8e)) (q (w 0x17842f347458caa 0x1f40fd416782ce 0x10c0fd45e1836e 0x2d413080090bcf) (w 0x1d1e0d582a50542 0x17623a4c2c70c8d 0x124150474b88e6 0x6dc004474d8546))) (q (q (w 0x1d460dc81f28e9f 0x1d4e2de81b90a19 0x1d5633685970d4d 0x17623abc4a90a11) (w 0xed4220475988ea 0x1d761da86568eb7 0x1d7e0bc84d70995 0x198633084d30cc9)) (q (w 0xde41b880470101 0xd0408e804e8ec3 0x1d96236864c8ec7 0x1d9e32a85250ca5) (w 0x7ea3b4c1830995 0xc24026876b8306 0x1db603e837906ee 0x1dbe32885330c95)))) (q (q (q (w 0x1dc6325852f0ca5 0x178632485e10011 0x18fa3aec5bb0eb9 0xb243224773856e) (w 0x15440e781f28eeb 0x1d123bbc393041a 0xa923bcc76f09a6 0x1dee2eb81b70bce)) (q (w 0x1df632b84a30ca5 0x7da3bfc24701a1 0x1c642a94781836e 0x1e1610687108f07) (w 0x106c3c3c3bb0809 0x153418d84e88f13 0x149c358478b8aa2 0x166434e478d8a5a))) (q (q (w 0xc7c2a9478f8b3e 0xcfc1d847918632 0x1e4e1bc837b0632 0x1e5635885310cc9) (w 0x1e5429585250cc5 0x12c28684ae8cc7 0x18ee22a863a8f2b 0x1e5e0e581d90a19)) (q (w 0xec23ccc3490a45 0x16aa3cdc2df05c2 0xbfc1bc479d8afa 0x1e8615b82d28f3f) (w 0xa2e15881a70515 0x9f613f816b04f9 0xa2213fc4130b55 0x11404d47a3844a)))))) (q (q (q (q (q (w 0x144c27947a5807e 0x1ea61a485208f4f 0x6843d5c5530a9a 0x5a40b6827a8f5b) (w 0x62e0ca818a8f5f 0xc8a3d8c5130b81 0x144c27a47b38342 0x90c12582a28f6b)) (q (w 0x1ee615885c68f6f 0x176a3ddc1a703cd 0x133c2d445db8c02 0x1efe2be86588f7b) (w 0x171a3e0c3110611 0x741bc47c38a26 0x1f1e2be855c8f8b 0x1f061bd87c106ed))) (q (q (w 0xb4a3e4c1c90389 0xb523e5c2ab0286 0x174c38f47cd83fa 0x1f4615582d28f9f) (w 0xb8a3e9c1fd05ad 0x5cc0f347d5871e 0x124025850e8faf 0x1f6e28885c68fb3)) (q (w 0x1f7602280470a1d 0x7da3efc17303c9 0x89412c47e18372 0x72c0e881f68fc7) (w 0x1f9e0c981f68fcb 0x125a3f4c22304b1 0x133c2d647eb8726 0x199410186168b5b)))) (q (q (q (w 0x1fb60ef82050ccb 0x1c5a332c6090cc9 0x105c17147ef8b96 0x1fc6205840505de) (w 0x1fce20e82ef0811 0xdea3fac1950319 0xbbc17147f785f6 0x1fee26885a88ff3)) (q (w 0x10143fec3d505c5 0xdc23ffc3470e26 0x7c204480185de 0x15440ce84e89007) (w 0x107417148058a96 0xbf42054807882e 0x202e21782e29013 0xa02406c22304d1))) (q (q (w 0x14442e0480f82d2 0x204e1e782e29023 0x20562db824f0b19 0x87610f81690439) (w 0x9e210fc1730969 0x68427348178486 0x172c25b48198b6e 0xe3408f481b8b9e)) (q (w 0x20761c98370823f 0x9a240fc5bd0a0d 0x176c2f748218fea 0x163a2edc2db0002) (w 0xf3c24c45ef84a6 0xe7c1714823880a 0x209611b8268873f 0x209e24e83470931))))) (q (q (q (q (w 0xaa2414c20703c9 0x15ec2e2482b846e 0x126c18c8498905b 0x20c622a85c6905f) (w 0xc12018c03105c5 0xb8423048338626 0x1b5c37b445f88be 0x1bde1ed857088c3)) (q (w 0x2241ac1a10b6d 0x15e241bc0e501ce 0x175241cc5bb046e 0x119c2ea483b8b22) (w 0xc9c19585da907b 0xc6c18884ca864f 0x12640ad83aa907f 0x210617082df092e))) (q (q (w 0x157a421c34d0a41 0x13c2142c4f7050a 0x2072422c5250a26 0xc5c01b481d88ea) (w 0x154a423c19f0026 0x10ac171484989a6 0x10a4405484b8862 0xe7e1cc839e9017)) (q (w 0x154c2a581d51085 0x213e19484f6909b 0x24428c1ad02dd 0xb8a429c18502f2) (w 0x21563c8854d0a36 0xa8242bc5b90789 0x176242cc24904a6 0x3401b485b8b76)))) (q (q (q (w 0x102a42ec0a50142 0x110a42fc47705f6 0x1f9c0fd4861889a 0xde400b87608fcf) (w 0x12c021837690c7 0x219e29b85d490cb 0x15ca434c5930ba9 0x9242c7486b846e)) (q (w 0xfaa436c5710af2 0x145c0b7486f8826 0x21ce028804e90e3 0x21d62dc81bd1055) (w 0x5f443bc4d70989 0x21ee20a848090f3 0x12ca43ec44d0901 0xe0424244b3899e))) (q (q (w 0x22060e781be90ff 0x21da441c307080d 0x21de0b7852302fe 0x1b12442c5b90bb1) (w 0x54c16946c589a2 0x120a444c2af110f 0x150c2db488b86fa 0x223e226847e911b)) (q (w 0x6fa448c1bd0e0d 0x43c1444893800e 0x7420248958562 0x641b848978802) (w 0x741bd489986ee 0x22761c988989137 0x227e44b83070801 0xc22450c57b0b81))))))) (q (q (q (q (q (q (w 0x6fa451c3711132 0x107c40c48a59122 0x22a620f8496914f 0xf9a455c2af050d) (w 0x119c21f48ad85d2 0xd341a48496915f 0x22ce138816e9163 0x22d626d81950989)) (q (w 0x22de26d817d0989 0x22e6262801f0609 0xbfc26648bb8986 0x130c37084cc917b) (w 0x22fe26985b68dc3 0x1102457c44d115d 0xcb445148c1821a 0x2316171811f1187))) (q (q (w 0xb6a463c0cf0271 0x164c2d342db8be2 0xe742a845f189a2 0x232e25985b69193) (w 0xf82466c10f0885 0x13419b48cf8192 0x1272468c5090a0e 0x6fa469c49b07aa)) (q (w 0x1faa46ac28d0396 0xbec20047eb88ea 0x2366269854a91af 0x1434154804b066d) (w 0x1dfe055877e91b7 0x1d5a396c4770e59 0xf6c2f747578b72 0x22a623988a88bdf)))) (q (q (q (w 0x20223c4c0dd0f11 0x11cc3f9480988ee 0x227623a889c8fe7 0x1c2a430c46710c1) (w 0x1164420470b858a 0x1d8e22d87629083 0x175246ec46710f9 0xb1444448df8b46)) (q (w 0x177e2ef800091c3 0x17ca000c5dd0001 0x17fc00045dd8c02 0x17ce2fb85f48003) (w 0xb6a2efc5f70bbd 0x17b42f442db8bee 0x17960cb85e48bd3 0xa2a2f6c5970dbd))) (q (q (w 0xd3c3b1428b859a 0x17d6001876c859b 0x1fc22fbc0490f29 0xd0424b45ff88e6) (w 0x1d8e17283708c03 0xf0a3b6c1870479 0x1e5605c80090602 0x154a3f8c52d0ba9)) (q (w 0x14840ea816909d2 0x98c38e48e3900a 0x239e194843e91cb 0x2082474c34d0aa1) (w 0x70a475c0050166 0x23b615482a30396 0xfa2477c2af0e4d 0xf3c37b48f181b2))))) (q (q (q (q (w 0x15cc1e885788def 0x23d6194884491e7 0xce247bc52f0ba9 0xde41b888f9808e) (w 0x154c0ea852091f7 0xad40b348fd8a96 0x20c6158883082cf 0x176a47fc585117d)) (q (w 0xf0a175c2eb05ce 0x2e41e145db8166 0x240e2c785749203 0x126a482c4a10af1) (w 0x116c1cd890782b6 0x242e02281c29213 0x243622a82b70b8d 0x15d2487c7d30aa1))) (q (q (w 0xecc48249118766 0x134c42649058446 0x134c3e685529227 0x245e1df840a922b) (w 0x23fa48cc3010815 0x2044402491b8852 0x247e2508558923b 0x1702490c4650bb1)) (q (w 0x13be21f855909de 0xde2491c10f0881 0xce402380030612 0x249e15b85c4924b) (w 0x24a628781cf0a45 0x22495c5290ba9 0x16443ce492d802e 0x22b61da88ac925f)))) (q (q (q (w 0x17c2498c0470011 0xca41ac49338afa 0xed42ac49358a5e 0x24e62cd85d4926f) (w 0x101249dc4d31175 0x2e4475493d8766 0x4f405480ce91d7 0x64205493f8282)) (q (w 0x250e2be85c09283 0x10024a2c3f90dc1 0x251e21f82e50766 0x2cc1e246bd8d7a) (w 0x130a4a4c4090802 0x253617a894b89aa 0x130a4a7c4a10ab5 0xb74468495185ea))) (q (q (w 0xc54188854a92a7 0x154418d854c92ab 0xedc2f985f892af 0x12a443643b7894e) (w 0x12a428345f38b72 0x256e071840892b3 0x10024aec0e71231 0x15f43d8495f85ea)) (q (w 0x133418a84c492c3 0x25960b4818892c7 0x12a44ac834111a1 0x25a6180840892cf) (w 0xaa41528245047d 0x25b617b82e292d7 0x6f44b7c1190549 0x25ce1cf849a92e3)))))) (q (q (q (q (q (w 0x25d619b80070785 0x148a4bbc5bd0bb1 0x207e287881f0366 0x11cc4b984170931) (w 0xb7c188894892f3 0xb7c17a894892f7 0xb7426a88fc92fb 0x1296252855892ff)) (q (w 0x120a4c0c32906b5 0x222c48a498388ae 0x24561bf84829117 0x1314261801f0311) (w 0x9a41218240930b 0x262626e82e2930f 0x262e211841905c5 0x25424c6c4d90985))) (q (q (w 0x39c4b4495189b2 0x130c18988ba931f 0x10d421682e29323 0x264e1ed8814886b) (w 0x1b024cac4d3117e 0x2052360c3d5068e 0x152a4cbc2df09ba 0x1a404f49998a2a)) (q (w 0xa9405a823e80d3 0x20524cec2a11337 0x9a24cfc2df0636 0x72410c49a1846a) (w 0x269622388c09347 0x198629985290cc1 0x269e19f83411151 0x26a6273816b0b19)))) (q (q (q (w 0x22b24d5c22b02dd 0xe7c4cc48ad8b32 0x26b645a89849333 0x22824d7c2af1115) (w 0x8dc15149b18a26 0x161c11885749367 0x26de02e809a936b 0x15ca4dcc1d10541)) (q (w 0x2542480c5711202 0xc943b149bb8952 0x130a3b1c3e7087e 0xed41f349bd85f6) (w 0xdc418988a2937f 0x270e19682e29383 0x1b8e17e86e30811 0x224e2c07506f5))) (q (q (w 0x272603c89c780ea 0x272e26f84d30319 0x273628b82150aa1 0xde2478c41111e1) (w 0xbec39686e31262 0x273e05882a29263 0xfa41f3800b05d9 0xbb61da87628017)) (q (w 0xbec49880b30811 0xbbc4a4476391ae 0x1141bb493185be 0x274e199850f13a3) (w 0x17124eac0bf0175 0x14ec2e049d78afa 0xb8a29dc57d08fe 0x17f42c145c1877a))))) (q (q (q (q (w 0x161c0b742db85b6 0x17f61a087fc8b07 0x10124ecc33306ed 0x15c24edc3bf01ca) (w 0x277e1dc89dd8b0a 0x152a368c32d0da1 0x134c39689e18686 0xcb41b849e38712)) (q (w 0x1f561c487d493cb 0x279e1c784dd11f9 0x230a400c38f1001 0x2c438e48c385ba) (w 0x27a620285770b76 0xde24f5c1990aa5 0x23e617d872d11f2 0x27b616e82ef11f5))) (q (q (w 0xaa24f0c9e111f9 0x1c342ba49ef8476 0x8cc2ba49f1846e 0x204e1a0881293e7) (w 0x22f24fac4d31379 0xbfc26549f7830e 0xf341e249f9830e 0x102405988d693f7)) (q (w 0x217a4fec2fb08ee 0x1b8242fc0b7015e 0x26324ffc4c3063e 0x64c0c4498d85e2) (w 0x280e17983789403 0x1002502c3b507d1 0xa8a503c2ef077e 0xed421f4a098e0e)))) (q (q (q (w 0xb8c1a6854a9417 0x283e26984c2941b 0x13aa508c3871015 0x1b82509c31f033a) (w 0x2cc0044a158952 0xbf42044a178036 0x286e0d281e29433 0x237250ec1b90551)) (q (w 0x12a42874a1f882a 0x10241e686e69443 0xdda511c80905fa 0xacc1694a2580fa) (w 0x116c22c82e2944f 0x1b4a515c4971453 0x91415446d3865a 0x7b45004a2d854a))) (q (q (w 0xd0c47d4a01802e 0xd0c1ba4a2f8aa2 0xf5c1e685709463 0x28d603b81f89467) (w 0x7da447c5cf111d 0x6e41524a378426 0x28ee2a381f69473 0x7da51ec4a91465)) (q (w 0x1f41bd4a3f841a 0x290e1e683c29483 0x1f9e3f3818f03f5 0x1762522c17902dd) (w 0x7c0fd4a4788ee 0x7e43e481fa9493 0x292e11985768f93 0x1482526c1c503e5)))))))) (q (q (q (q (q (q (q (w 0x26644054a4f839e 0x84c0fc49998852 0x294e0bc84c494a3 0xce22edc3cd0bb5) (w 0xd0c19b4a55867e 0x126a52bc50f0a12 0x8ec1514a59872a 0x30408b813a94b7)) (q (w 0x4f4054814094bb 0x68c190885c94bf 0x65c0c74a61814a 0x2564254892894c7) (w 0x8c42c385729253 0x299e0bc81f294cb 0x29a615280b50541 0x2812535c34d1009))) (q (q (w 0x75c0334a058b36 0x110a536c1390276 0x1e41b94a6f8652 0x264c2db437385fa) (w 0x20544d488189327 0x100450b84089353 0x29ce00a800894e3 0x29d60b4820d0f15)) (q (w 0xb0a53bc33f0751 0x102253cc1d1048a 0x2c40044a7b93f6 0x15c4124823c94fb) (w 0x29541bc4a7f8af2 0x2a06189830694ab 0x25aa541c40b080a 0x824477496b836e)))) (q (q (q (w 0x1a60b68068950b 0x1f9a543c1cf0a99 0xde41bb82fb009a 0x13340cb81889513) (w 0xf342044a8b8986 0x972546c2fd1012 0x148a12ec5cb0ba6 0x22042834a8f869a)) (q (w 0xbec26648818a1e 0x2a4e17284b89523 0x2a2a54ac17304b9 0x29ec2054a9785f6) (w 0x2a6e23288849533 0x183254ec2050e4d 0xc542044a9f840e 0x7f44774aa1863e))) (q (q (w 0x2a960d382869547 0x102c20280191501 0x2a9e0ec85229503 0x1332554c045038d) (w 0x782555c0170032 0x5cc3504aad82e2 0x2ac626984c4955f 0xce2559c459023d)) (q (w 0x284424d4ab589fe 0x284638184650932 0xce2406c1711019 0xc541844ab78682) (w 0x2aee2e982d69573 0x2af62e584a30ab5 0x143a55fc4dd0a95 0x2402560c5090686))))) (q (q (q (q (w 0x28cc2b885d907de 0x192c03886069587 0x2b1e1818020958b 0x2402557caaf0cd9) (w 0x50408d4ac99466 0x23c62d188f09597 0x193a566c5170a11 0x12c19b875910c2)) (q (w 0x143c19282a5021a 0x6cc560850903b2 0x1c7441a824302de 0x15c456185730172) (w 0x2b0e2d0883c8e3b 0x125c24e812708c5 0x2b463d08630959f 0xa92569c14d0c61))) (q (q (w 0x2a9e5608509154e 0x191a56ac5bb0e39 0x10c49642cb8596 0x8fa496c1f703e6) (w 0x2b5e152829f0b76 0x2b661528a691259 0x2b760b78adb8356 0x157216cc14b05b1)) (q (w 0xf3c1e24adf876a 0x2b8e0d5816e95c3 0x1fec3284ae5854a 0x2b9e2e68aab0ff7) (w 0x192c574c3831301 0x7ec0358ae70bc2 0xa7c303865504c2 0x5bc0e4820b041a)))) (q (q (q (w 0x12bc32985d30ba2 0x16ec32b857d0b7a 0xa7a2f0c64915ca 0x17840b782350392) (w 0x11543e145e18c92 0x7ea575c2b715cb 0x464004818115ce 0x195c2be8aeb0c62)) (q (w 0x16f42dd8653095e 0x15f44a78ae695db 0x8dc0fd86570b9a 0x1d1c15081810446) (w 0x2bac31847478cb2 0x16f45768653022e 0x178432a8747129f 0x19240e481d1041a))) (q (q (w 0xa7a2f0c16f0cb2 0x5bc0d58add129e 0xaec16c86308e8f 0x19640b787470556) (w 0x1d7421f42d98412 0x2a0422a83290c9a 0x45c05b86530c62 0x2b7414f85d70b7a)) (q (w 0x5bc0d581f70ba6 0x1df425a47478c96 0x17342de84b58b76 0xb844f8494f8ba2) (w 0x194c28488db095a 0xaa405b84550f86 0xaec0ec8631129e 0x1cc00487470556)))))) (q (q (q (q (q (w 0x134416c860700f6 0x6040b881f70cb2 0x6ac0f981830ca2 0xadc2e142d982de) (w 0x195c31887bf0e8f 0xa7c2dd892d022e 0x1e2c28881d915ba 0x99413082d90caa)) (q (w 0x6ac2f081f30306 0x1dd4162864902de 0x1d24137827304d6 0x1786106892c85b3) (w 0x236e0c080df04d1 0x253e2e985d115d1 0x27c62b988f30e19 0x7ca540c4551059))) (q (q (w 0xd40854ae7852a 0xaa40e582a295d3 0x2186086886095db 0x654121826104f5) (w 0x2bc61c0848295df 0xc12579c2ff0041 0x12a42664af592c6 0x2be625484c495ef)) (q (w 0x7ca57dc24b0541 0xf0a57ec199032a 0x2c062ba8aff879e 0x1f22014c0290215) (w 0xa92581c1fb035e 0x2bea582c1ab0fca 0xe143474afb8486 0x2a8427443858702)))) (q (q (q (w 0x2c1e1cf85529543 0x9a2584c3bf1505 0x16f452b4b0b8302 0x2c3e2da89bc961b) (w 0x16aa52dc5bb14b5 0x10342d54b118b9a 0x2a662dd8a989627 0x2b5a58ac23f0551)) (q (w 0x7ea58bc29f0162 0x2c3258cc5d9053a 0x6e42874b0d8372 0x24462bd89109637) (w 0x5ba58ec32909e9 0xb7c2314b1f95fa 0x113431d4b2185ba 0x20be590882e8c77))) (q (q (w 0x2bf2588c7bf1621 0x2dc2ba4b238372 0x194a592ca5b0b76 0x6e43d54b278a26) (w 0x11cc1e14b2983e6 0x2cb6239864e9657 0x2cbe202889701d1 0x2aac598c18503f1)) (q (w 0x2cd60bb8a349667 0x6ac0db800902de 0x2ce60398008966f 0x2cdc0fb8b3b80ee) (w 0x16ec25784c4966f 0xe841714b3d8b7a 0x6c0fc4b3f8736 0x8340b74b41802a))))) (q (q (q (q (w 0x12b25a2c2111687 0x2d1e286850b0b72 0x5a40b685bd15b9 0x15d25a4c1d903aa) (w 0x24b405b86311502 0xaa415581d10576 0x1942540c2370542 0x14c429686450306)) (q (w 0x2d360d78acc9697 0xeba5a7c44d0b89 0xea21d6c3ad05ba 0x9cc32343af85c2) (w 0x193439f85a316a3 0x7e402281c496a7 0x6540b48afd16ab 0x85c0b74b578332))) (q (q (w 0xbc0854b59842a 0xb7c1cf897e96b7 0x2d76269854c92ff 0x26025afc4bd03e5) (w 0xe7c24b4b6188de 0x156e3be855a96c7 0x157a5b2c7f10ca5 0xe8c1714b67876a)) (q (w 0x2dae269865096d3 0x25da5b6c39f1351 0x6bc3224b6f88ea 0x2524002830696e3) (w 0x1c0c43e4b73878a 0x2dde4c58a4296eb 0x16d40d0831f09d5 0xc7c18986d496f3)))) (q (q (q (w 0x8f40038880863f 0x5bc5bdc17d02f2 0x15c42bc85871122 0x290a5bec4a90b72) (w 0x1d941f34b7f8172 0x5bc0be86470b46 0xecc5bf85730b0e 0x12a4560840d16fa)) (q (w 0xcb44ac85190c9a 0x2dfe2dc8a3d05c6 0x1312564c5b91591 0x12a456485af16fe) (w 0xbc417f82fb05ca 0x2dfe45a816e9593 0x24025c0c4a90b0e 0x24a42dc84a905c2))) (q (q (w 0x22fc05c80090666 0x16e45648b810ae6 0x2b2617f82fb0952 0x2564004832d0b81) (w 0x16e456481cf036a 0x222e0c2f105fe 0x2b0419982e3077a 0x12a42dc85c10a1e)) (q (w 0x13122e0c2f105fe 0x2df40b78ac989b6 0x2b0419689590a32 0x15c42c2858705c6) (w 0xbfc25485b90b82 0x1d1c31845c185e2 0x163c12980b7027e 0xf0c05689010af6))))))) (q (q (q (q (q (q (w 0x14441a6835110da 0x16e4170832d12b2 0x103c1f347478952 0x16e449487eb0c9e) (w 0xef43b280090666 0x28f437b864d0766 0x13125bec4a90b72 0x22440b784d716f6)) (q (w 0x25642878929039e 0x18c25bdc4a90b72 0x23540e6813f112a 0xb2c3248223037e) (w 0x5bc26b854e9703 0x13f45c08b4d168a 0x2e0440885089703 0xccc3f5864f089a))) (q (q (w 0x76409f86309023 0x1444291883103b6 0x2e0627589849063 0x7e25c1c169035e) (w 0x6fc0bc84c5033a 0x20c43ab8b8302de 0x8e405a86491022 0xd8419980090e0e)) (q (w 0x16241ef8b7b06d6 0x23cc5be85710af6 0x1d1c17186f7147a 0xbc42e086590e7e) (w 0x12a42dc82fb05fe 0x1e5443645c185ca 0x1342dc833705c2 0xf0a3a3c4a90b82)))) (q (q (q (w 0x223cac305000a 0x1e52408c301077e 0x15e4479881112a6 0x16e427e804d0e8e) (w 0x21b23a3c5c10952 0x170416f82f512ea 0x12a42dc87471582 0x2d2411b898492a7)) (q (w 0x2b3427588310c92 0x23cc37b850902de 0x12a42dc8ac105c6 0x191432d886696fb) (w 0x13140be81790e86 0x2df40b4852309ae 0xee42b8858907be 0x11bc001804b060a))) (q (q (w 0x2b044a982e3066e 0x12a42dc87470a12 0x2dea3a3c5c10c96 0x23cc1dc85710b12) (w 0x254e25485b905c2 0x13ac4c2822d13e1 0x6842624b7b82d6 0x8f45c1c17d16fb)) (q (w 0x2dec2c7816f0ae6 0xc144a982e30a2a 0xc00381bb037a 0x143c4ac81cf0b82) (w 0x2dee25485b90e8e 0xc04408895310d9 0x254e2dc87470952 0x12a42dc879510d9))))) (q (q (q (q (w 0x8c40fc81be970b 0x73c49488770a8a 0xb84555850f12b2 0x2e1425485b911e6) (w 0x254c45d8305097e 0x1d1c2e084a916f6 0xbd438689008e8f 0x12a42dc874705be)) (q (w 0x143c0e78b7e8e8f 0x16e416e897512b2 0x161c2c285c10952 0x170440887950e8e) (w 0x22924a9c7470b0a 0x136c262801f02f2 0x22963a384a902de 0x13144c2801f0db1))) (q (q (w 0x5a40d785b116f7 0x16141718ac1114a 0x16e42bc87470b0e 0x1d142ea48a58952) (w 0x16e40b48b7b169a 0x168c5bf85c10952 0x1c1c11c86470596 0xbe432687310012)) (q (w 0x15e445284d905ea 0x12a42dc858712a6 0x1c72452c7470b82 0x12a44a9c573045a) (w 0xb8419b4b7b8b72 0x15c458188810f2a 0x2b525c2c4a90b72 0x2dec0b78b85046e)))) (q (q (q (w 0x2aac00f88bb09b6 0x204405c800905f2 0x16e445285710ae6 0x20463a385c10952) (w 0x16dc1fc84d90609 0xc2b88b770bb2 0x20440da8ac1000e 0x170425485b90e8e)) (q (w 0x2b561308962914b 0x22942c28b7785c6 0x22dc0b781b51582 0x16e43a38811045a) (w 0x2d240b748a58952 0xb8c26c88b5135a 0x8f444885091582 0x12a42dc85850b0e))) (q (q (w 0x1d1c40880070006 0x16e4452871d114a 0x25d2448c7470952 0x143c56082e305ea) (w 0x224447985790b82 0x2dfa2e0c4a90b72 0x15cc2c385c1036a 0x16e43a388111122)) (q (w 0x135417145c18952 0xb7449447478a2a 0x23cc2c3874709d6 0x2a2c0b7822d0ae6) (w 0x1340dd81b512b2 0x13340cb85b90006 0x20462e086d50952 0x8c40048185037d)))))) (q (q (q (q (q (w 0x93c2b885730172 0x170425484cd02da 0x163a448c5b91022 0x1b5444883d10b62) (w 0x1db400448a58b82 0x15ca45bc0b90edb 0x16e440888b7114a 0x65c448816f0366)) (q (w 0x170436a84a9099a 0x1411c8a8a914b 0x15e23b6c4cd0eda 0x6bc0d9876d114a) (w 0x16e4408889102de 0x1b5425484cd032e 0x2d2411e48118b82 0x20a2448c16d0306))) (q (q (w 0xccc04f8607158a 0x5c43b6865d0fba 0x204428785c1099a 0x191429585b90952) (w 0x1d0c32d82589053 0x224441482370c8e 0xc842c785730446 0x5c427582df0636)) (q (w 0x170436a84cd032e 0x76c0ea816d0caa 0x20442848ac10a46 0x1c72414c5b90952) (w 0x1b5426c82e30b0a 0x16e44088ac10b82 0x12c41848a58952 0x229411b86490eda)))) (q (q (q (w 0x23cc2b8889107a6 0x136417185850dee 0x1b54291816d1052 0x2b0428485c1099a) (w 0x12a42dc88110a1e 0x5bc12188f28edb 0x65c3b68acd0e8e 0x14242e086d5099a)) (q (w 0x1db62dc84a91022 0x1d1c0b7823311e5 0x1b542668197159a 0x12a440885090b82) (w 0x2852414c76d0b72 0xb8a418c2df0b0a 0x20c4436889189b2 0x170436a80b90ae2))) (q (q (w 0x12a42dc88111582 0x148a3b6c8290eda 0xb8c26c858f02da 0x20a43b6857311e6) (w 0x1b5440885091582 0x17062dc84a90b82 0xdda3b6c04b0241 0x204623a839500f6)) (q (w 0xafe15f816d0581 0x228c184834111f5 0x54c16b42c18bae 0x20c618d84ea9053) (w 0x229620784130c49 0x229431784110d4d 0x1a5420a86228c5f 0x1a5620a861a8c47))))) (q (q (q (q (w 0x9242b480b90481 0xb7c17083aa8483 0x18bc311869e914b 0x18be07280088c47) (w 0x22de2a881d902dd 0x2a224bac04503e5 0x6ec38d49ad80fa 0x25d64ba81f88e37)) (q (w 0x2a2616e884b0e51 0x191c3a185a116d5 0xe4c1d28ac496d7 0x2dfe2e0865696f7) (w 0x164c2c88b858ca2 0x1c762dc871c970f 0x7e25c4c2c50e3d 0x1b0a5c5c19d032e))) (q (q (w 0x1eaa361c2dd0672 0x29142554b8d89be 0x181c0aa864e971f 0x2e4e1a4850c9723) (w 0x1c125cac8070939 0xb8421b47058a62 0xfcc2ed443785ba 0x25662dc89588bb7)) (q (w 0x28f2330c5370cc1 0x11dc3fb4a3d8b72 0x235e23b88d68fef 0x27ba4b8c5bd12e1) (w 0x11dc40049ef8b76 0x297615c8a5c9003 0x29921b9c47706e5 0xe3c55f4a658b76)))) (q (q (q (w 0x2a3623b8a8c871f 0x28fa5cbc46d1409 0x39c5854b99835e 0x25ee18c897a9617) (w 0x1b8a456c46f1159 0x11dc49846e388ee 0x26fe2cd89be9263 0x23e254cc5d71531)) (q (w 0xc4d648f988ee 0x207e2de881e935b 0x1bca494c5b91251 0x5a45c64b9b858e) (w 0x231623a88c4971b 0x11124b3c5b912cd 0x119c2414b9d88da 0x2e8616481e2973f))) (q (q (w 0x2d82455c2c51155 0x14942ea4ba38a5e 0x20a61638828974b 0x14ea5d3c2c90de5) (w 0xb144d7453b8b9e 0x2ea62338480935f 0x2160428003010d 0x21e076800501dd)) (q (w 0x26fa076c46911e1 0x11dc50340ef88da 0x23c6211893088d3 0x2c9248ac46b1229) (w 0x11dc4d649bf8476 0x25ae003896a935b 0x24aa503c52f109d 0x11bc47b446b88d6))))))))) (q (q (q (q (q (q (q (q (w 0x24ae23b8a2291ef 0x282a3f8c5990fe1 0x11b41764a0b88da 0x23cc2c7857285db) (w 0x250600a89409447 0x1b12592c181130d 0x12a445c46c58a4e 0x12fc53148b98daa)) (q (w 0xe0431b4bab803e 0x73c0e24bad8c0a 0x14825d7c1f312ea 0x14140fb4bb185ba) (w 0x2ed619f83369767 0x10225dbc3670999 0x2ec42744bb9860e 0x2eee05b85789763))) (q (q (w 0x12ba5dec0491259 0x258c27545018a02 0x1bdc4804bbf898a 0xf3c1d584969783) (w 0x6fa5e1c2df05c2 0x2f162848507009a 0x275a5e3c3df019d 0x6040044bc9888e)) (q (w 0x2e761da8b9c9797 0x1fc5e6c07d0011 0x2f465cb864c979f 0x2f4e2848ac10a45) (w 0x1f0257acaf50999 0x15da5eac0030666 0x15ec2bb4bd78b12 0x2f6e511865697b3)))) (q (q (q (w 0x2f762de81b915b1 0x7ca5efc0af0235 0xc8401b4be1835e 0xb7419c837497c7) (w 0x2f9e27c854c97cb 0xa825f4c45513ad 0x8dc4f84beb8b76 0x2fbe20685f097db)) (q (w 0x2fc628e806503b9 0xb025f9c0050235 0x2fd623a8497080a 0x16325fbc183177d) (w 0x128c2af4bf987a2 0xa94025811a97f7 0x162c0b74bfd94d2 0x30061ed89a897ff))) (q (q (w 0x19c2601c569165d 0x301628885130ea6 0x1f0a603c1850959 0x1f0c32a4c09889a) (w 0x303615b87c29817 0x1952547ca8f0a19 0xaec4d54c0f922a 0x7ea608c2a9054a)) (q (w 0x8dc5f54c1380ee 0x3056136816e97d7 0xc942668753095d 0x1ac1ae835b05ca) (w 0x6ac0f981fb03aa 0x7ca60bc5d30ba2 0x9c460a820b0356 0x30660c183830c0e))))) (q (q (q (q (w 0x134c2a9826d1689 0xdf43ba8c190caa 0x2fac60b82c50c92 0x6ac0c181f303a2) (w 0xa7a60bc2c50c92 0x2f3c11a89a1015e 0x74460b864b1833 0x6ac0c1876b03e6)) (q (w 0x1924138826d02de 0x74460c4c17858a 0x30660d581f303f6 0x2c64329806b129d) (w 0xa8414f85d70b7a 0x253e4a786529633 0x192c303829b0a12 0x16f44a7429b80d6))) (q (q (w 0x7ec035829b054a 0x306432586071632 0x2d143ba429b8356 0x2c6603b8008929f) (w 0x5405780430011 0x306e2de85089833 0x5bc138827f0cb1 0x19342ba87b70af6)) (q (w 0x2407280b3015e 0x8dc2dd88251682 0x6dc0d587490b9a 0x186c16286490eea) (w 0x21bc3264c1d85b2 0x2684072865901a6 0x2df400482e5182a 0x174c2e68aab099a)))) (q (q (q (w 0xb6430d82c50c92 0x2df62098b9690df 0x268407280d30c9a 0x1d2432b82d90c36) (w 0x196460e82c50c92 0x3086456864a983f 0x102c239887f0c9d 0x53c2af85d30766)) (q (w 0x6403b864b0c0e 0x2c2c0fc8223179e 0x17340048b410302 0x1dd41628649036e) (w 0x21fe3a482d90c36 0x15ca588cb110cb1 0x60c0b784ab049e 0x8dc2dd8c1d02ea))) (q (q (w 0x1dd40d581b90e92 0x2c4260ec2c50c92 0x6ac0ba816f04da 0x1dd416286490e92) (w 0x11cc54984089847 0x308c20684150c9e 0x1944136877d0cb2 0x5d40c1826502de)) (q (w 0x6ac2e885cd02e2 0x1dd416286490372 0x1d242aa82d90c36 0x105459684089847) (w 0x21fc5a08019081a 0x186c32c8c1f0012 0x21bc328877d05b2 0x6dc61184af03f2)))))) (q (q (q (q (q (w 0x19240dc87490356 0x21fe2aa8775058a 0x21fc611c2711829 0x19243ba81ab0e92) (w 0x2f3c610487f858a 0x308c32c8c1f0826 0x1d240fc886f0ca2 0xb6430d81b70356)) (q (w 0x19240dc8555095e 0x21fc3268775058a 0x19642098b1090df 0x21bc0ba816f04da) (w 0xb1432481ab0e92 0x193416c861b0eea 0x1c5c32a486f90fe 0x102c18987fc8e2f))) (q (q (w 0x9fc32647fd880a 0xaec572863084ff 0x21fe16286490556 0x16f42848a810959) (w 0x7440f9818303b2 0x2a0616286490356 0x2dc1d2840708f1 0xda40048083060e)) (q (w 0x192415485d90086 0x133c2da84b5058a 0x19542a68957116e 0x1944540865310fe) (w 0x5c40c1826104ca 0x7643f281f3002e 0x5bc14081ab03a2 0x19242e885cd0496)))) (q (q (q (w 0x12d63ba82d9058a 0xa7c004811700c9 0x98401d808b0696 0x15440fb81dd0302) (w 0x6ac0b68b4503e6 0x18c2032c2c50c92 0x98414f8aeb0e56 0x1dd40d584b50302)) (q (w 0xb1432485bd0ca6 0x7cc105829a90ff 0x12bc032865510fe 0x1dd40d58beb0b7a) (w 0x1961628649096a 0x2408b890d0c61 0x604130829f0086 0x14440ea81f303ee))) (q (q (w 0x12d43ba81ab00ca 0x1952032c2c50c92 0x75410582610536 0x19456e82a1129e) (w 0xa045f58c17095a 0xb14324816d0356 0x19625a877505b2 0x2bc0048b0b04fd)) (q (w 0x21bc3df81e904d2 0x17342558bed0cae 0x6dc32c82d90c36 0x1dd416286490372) (w 0x1da420985ac84ff 0x24585801d0c9a 0x9fc0c18269015e 0x173415082a3036e))))) (q (q (q (q (w 0xb6430d82c50c92 0x131213fc6590eea 0xa6e2e681830f7a 0x240db85e7053d) (w 0xb14324826501ca 0x5c454942d99616 0x193416c82690816 0x17342ac83b30eba)) (q (w 0x1df432b85d70ba2 0xb1432485bb0b7a 0x12bc3df829b0ca2 0x9fc2de85bb0cae) (w 0x26ac0b7826d0cb2 0xb1432484b500ca 0x21bc32b40658eea 0x6640ca81f3183a))) (q (q (w 0x18ba032c0650eea 0xc04265427f9616 0x1943a4429b8956 0xb662ad865080cb) (w 0x1f92179c2f306e9 0x12d615082a90086 0x19622acc1d112e9 0x275c32b455b93ae)) (q (w 0x17463ee86ec8b5b 0x14222f3c0e30c35 0x1eaa317cbd303aa 0x104c49747699762) (w 0x110448885c48f7b 0x21fe03285d490df 0x194245bc9330ca9 0xba4325490d8a4e)))) (q (q (q (w 0x24be20784809223 0x194a499cb6b0ba9 0x255e32b894f8b82 0x2c7a540c7c30ca5) (w 0x15f44934a9395f6 0x2c460d58a6895d7 0x2ec634581730cd1 0x2fb629a85310d51)) (q (w 0x261260bc2c50e09 0xb145524c1d89a6 0x69c29884f4954b 0x5cc2d084b6983f) (w 0x8942ce825a9843 0x19f443d861e984b 0xf4033487b8e06 0x1f8a613c1410276))) (q (q (w 0x43c31847e3858a 0x19c44c08668821f 0x30a61cb85529303 0xa22615c2c50ba9) (w 0x29f42024289858a 0x30be10282d0985b 0x1c32618c1b317d5 0xd442914c3387ae)) (q (w 0x30de0708008986b 0x30e618e808d0069 0xd6c17483290d51 0x14c43464c3b86ba) (w 0x66410d4c3d8a6e 0x3106003823c987f 0x28404e819b0435 0x9d413b816e9887))))))) (q (q (q (q (q (q (w 0x311e11b8574988b 0xd72624c0b10809 0x203a625c2e90a66 0x754050480f82da) (w 0x111c09e4c4d83b6 0x31460bb81f8989f 0x5ba0b3c2b302cd 0x22f2159c20b041e)) (q (w 0x8bc15148bd830a 0x13145c58bbe98a7 0x12d60db84b498ab 0x1e7a62bc1170011) (w 0x6ec0fb4c5980f2 0x31762928c2a98b7 0x7da3c0c0730f01 0x2aac57a4c5f80fa))) (q (q (w 0x2ab60d28aac98c3 0x1c2a631c07f0f91 0x5e45644c6583fa 0x1542633c4a91593) (w 0x73c3d54c698e8e 0xe942a84c6b96ba 0x1e9e2e487a698db 0x31be23a83950939)) (q (w 0x127424c8459167d 0x13c2638c9091096 0x23cc1e14c738652 0x246c1cf4c758af2) (w 0x2d565aa8a6698ef 0xcf418783cb05b5 0x171c24181230b8a 0x7ca091c4570902)))) (q (q (q (w 0xc442a942db82e2 0xcf60b885ec861f 0xb8a1e5cb3f0939 0xe741d1843511fe) (w 0xe1c42544579092 0x48e51381228bdb 0x289e190831d0aa5 0x125a63cc01714c5)) (q (w 0x14b434b4c7b823e 0xb6e16d87e298fb 0x1f8e4b984290931 0x1e8a1ecc3d90281) (w 0x10ac59f47a3858a 0xa1a63fc4990936 0x1d6212bc1e104ae 0xb1412b4c818b72))) (q (q (w 0xd341714257855e 0x1e462a887911907 0xa1a510c5b91441 0x24244054c85858a) (w 0x1c92643c47518de 0x202c24e472588ea 0x116422d811f1913 0x127422d880a9917)) (q (w 0x2e411e4c8d8936 0x241e1d28906991f 0x125a3c8c3d50f21 0xe4c2a94c91881a) (w 0x325615587a29927 0x2bd264bc44d13ad 0xabc64b4c998952 0x326e0d7850c992f))))) (q (q (q (q (w 0x32760e481d50a19 0x262254ec2af1539 0x26262a885530a36 0x26245b4c39d16d1) (w 0x328602e80a0993f 0x1a72526c9751499 0x36c004469d8b22 0x13541d185529947)) (q (w 0x329e0d0854c994b 0x31fa654c80b0931 0x1c45d04c7f82ba 0x11641cf8c8c9957) (w 0x32be59f8c8c995b 0x1bee37d878d0d51 0x1e362ca859b0d75 0x5ba658c40f0cb1))) (q (q (w 0x2372659c2b90576 0x32de0a18cb59962 0x175c4b7c1b712dd 0x32ee08c8c109973) (w 0x4fa65ec40f10f9 0x103c46e4cbf839a 0x330e26b8c289983 0xa8c15481cb0585)) (q (w 0x7640e782a48587 0x32de65b864e998b 0x154a663c2031741 0x1fc5984cc989be) (w 0x332e49686449663 0x2432666c1fd0406 0x24363b386550b82 0x1914667c5310ca5)))) (q (q (q (w 0xb5a668c1ab0366 0x45c2ea8cd1199a 0x32fc1524ccd80ca 0x181c0b782bb199a) (w 0x50c13a82770202 0x4060ab8cb70bae 0x191a0bfc17f0995 0x4060808cbf8b46)) (q (w 0x402669c03f027d 0x1432080ccb704e6 0xadc31b45198a32 0x1b2e17486ca99ab) (w 0x16942aa82b70245 0x1d6c32b412380ca 0x1dba091c4550246 0x48a3adc7710b82))) (q (q (w 0x32dc0a18631021a 0x6e460941238202 0x15a42b7871c9827 0x1944445865499af) (w 0x1de266cc5350a56 0x19142db8b0500f6 0x17542e28cd90af6 0x58c318816f056e)) (q (w 0xb1c2d185d70286 0x32dc13a8277020e 0x113432381230202 0x7640e88b5c8203) (w 0x2c161078b348247 0x327a59ac59b0cad 0x6cc28c4cdb842a 0x32dc139810099bb)))))) (q (q (q (q (q (w 0x32de03f81fa8203 0x1a22080c1010c9d 0x14943474cdf8a6e 0x14ec32b4ce18a5e) (w 0x185a29dc655121a 0xe161c2860f06fe 0x338e29b85350d15 0x132a3a6c5d70e99)) (q (w 0x24bc32c4ce589b6 0x4bc09382a2925f 0x33a622f8ce78bae 0x24ba668ccd110fd) (w 0xa94668816f04ee 0x175c0a1812f024e 0x2b441f18b53088e 0x50c3a48ce90486))) (q (q (w 0x50c49782730202 0x4063278101088e 0x24be2d1859f0cdd 0x654668c19903f1) (w 0x137c10b855299d3 0x82c0fb4ceb872e 0x186a677c1ab19db 0x5d40fc4cf181b2)) (q (w 0x5d46684cf3841e 0x1f7e29a87de99a3 0x40623b81010c99 0x3ba67ac3330a19) (w 0x9ac0b74cf785ca 0x33d267dc26f19f3 0x266a67ac5d7037a 0x266e2eb816d039e)))) (q (q (q (w 0x175c150874d0385 0x137c10b854c99fb 0x32ae1018caa99ff 0x340629b852b0d1d) (w 0x194a681c4e10aa5 0x11345cf4d0591ee 0x1dfa684c64f1a0f 0x175c6624d0b87be)) (q (w 0x190615b8640998b 0x222c2e08a810ca9 0x16842ce86510cae 0x191c31882b70baa) (w 0x1134578488b8a6e 0x50c327864b0c0e 0x50c56841018202 0x40608081570eea))) (q (q (w 0x192a568ccd90ba9 0x172456f4cd98a6e 0x194422689ae95bf 0x343629585350caa) (w 0x19444d78a9d0ca9 0x343422685d50b3e 0x34360ce8218953b 0x343e31985970c85)) (q (w 0x1924322820311dd 0x344608081430c0e 0x55c31882ad05a5 0x19740a186491a22) (w 0x6945d041018202 0x197610a8ca0855b 0x2bca650c1b10549 0x8c06f8079030e))))) (q (q (q (q (w 0x2fce0018bf295e7 0x190616986f30c81 0xaec15281cd026d 0xaec65046f38bae) (w 0x9240b74ca18bae 0xc00281209a23 0x34561cb865c9a27 0x4e268bc2ab03b9)) (q (w 0x297c3b64d1980be 0x34342a54d1b86a6 0x32409c4d0d8aa2 0x347e26b85529a3b) (w 0x2ab65f58aad1049 0x330a690c5910d21 0x14404e4cc3842e 0x2e8e1be8ba29a47))) (q (q (w 0x1432692c2bb19f5 0x346c09e4d27866e 0xf7c66686f29a37 0x205413a863102de) (w 0x103415b8277117e 0x2e4430388dd15a2 0x191c2d1844d0592 0x1704295865509a6)) (q (w 0x14d432885310ca6 0x2d62080c1010c8a 0x404568cc2904ea 0x14d432a865109a6) (w 0xb2446f86450a56 0x195a080c6470c8a 0x194432985c10f3a 0x175420785350a62)))) (q (q (q (w 0x11e42d181010cb2 0xb2432686490c8e 0x178c08a41018c8a 0xb2447b40018002) (w 0x178e2eb8a56822b 0x18160a681550c09 0x175252bc2370cad 0x34a639f8ccd8592)) (q (w 0x34ae13986530a62 0x14ec1cb89cd19f5 0x113446e8d291722 0x193432c840f08f2) (w 0x1a7a29dc2731a56 0x328a34ec78d0d3a 0x61c004469f81be 0x40429d86448f1b))) (q (q (w 0x328e3d886548a77 0x11dc325832910c1 0x2d743da865490c3 0xa9466281a50392) (w 0x5bc43085370bae 0x192c194827704ea 0x191c2d0865108ee 0x192c32481150e86)) (q (w 0x192a3dac65308ee 0xb24430c47710ce 0x16842ce8b8490cf 0x191c3da8867170b) (w 0x11dc08a864a8f6b 0x16445568656822b 0xb2408a82730cb2 0x192c07185370c92)))))))) (q (q (q (q (q (q (q (w 0x175208ac65308ee 0xb241398659170e 0x45423b864b0a6e 0x456322853b0f6a) (w 0xa823dac5151191 0x15343d581cf1336 0x30f42ea48c98bae 0x1b2e2d186ca9337)) (q (w 0x327a556c27502dd 0x1eac464865111fe 0x1d0c5b585a1084e 0x232632381fd0baa) (w 0xb244648b850ba9 0x80c30382050caa 0x191c23b864b0a6e 0x27c425e854c9193))) (q (q (w 0x2fac11b8825039e 0x16442c986570ca2 0x9cc2ea86590bae 0x14dc46480e319f6) (w 0x11dc32486550c96 0x4540fe82050a76 0x5ba08ac6450592 0x144c347453b8572)) (q (w 0x168433548c98d1a 0x1912335c92f0d2e 0x113c445486790ce 0x9dc6598631029a) (w 0x192432588670e86 0x1914164810108ee 0x34943184101822a 0x192415582d3029a)))) (q (q (q (w 0x40408a86450592 0x1a5c2cd86ac8203 0x164c32841158f1e 0x3240a0414d8cb2) (w 0x134c5688b908f1f 0x192c32a8651153a 0xb2429b852b0a6a 0x222e28a88d890cf)) (q (w 0x28254ec22516cd 0x3332568c1fd00d6 0x404326864510ce 0x11342e085ac90cf) (w 0x14d429886510ca6 0x196416482af0baa 0x16b6080864510ce 0x219e15e81d70271))) (q (q (w 0x2f125b3c1fd05a1 0x2f162eb85090396 0x175c2b88c8f0ae5 0xb2443085ac991f) (w 0x21865a985ad8c8a 0x80c32a84570c0d 0x69c12b81fd040a 0x167432986510cae)) (q (w 0x191c3a18b850b42 0x16042e242058b92 0x7fc10082870452 0xabc0d382550592) (w 0xabc221811105a2 0x16443298329089a 0x8141398659170e 0x16b443084770c96))))) (q (q (q (q (w 0x40632282c90202 0x1422088c59b17f5 0x40432741ff83b2 0x80616e8a148203) (w 0x33da102c53510d1 0x222a114c4c3081a 0x95e21684350faa 0x674143c1c902dd)) (q (w 0x16062ce864688af 0x166433745ad8cae 0x1c042ea48618b3a 0x2fee3f681e49117) (w 0x175c12282530ae5 0x25c0488352993f 0x1a0c0d386b08123 0x1c163828648999b))) (q (q (w 0x1aa254fca9f0d05 0x2e143234cf78b32 0x2f4c2b382a8970b 0x18c4087828a9a4b) (w 0x1952145c6530c92 0x1d3408d4d298a56 0x54c30d474d8546 0x19cc2cb86b89a57)) (q (w 0x186c0a486309a5b 0x188420a86928293 0x34c620a86869a5f 0xe0430c84150c05) (w 0x186624084831a5e 0x1862698cd310c3d 0xce41794619889a 0x34ce4a7865085e7)))) (q (q (q (w 0x1b3269ac41111b9 0x12042418d2f06fe 0x54430d46cd88f6 0x23242e34d2f8c0e) (w 0x4f41ee80ce9a6f 0x544124d39826e 0x34f61a0804e9a77 0x34fe13283fd0999)) (q (w 0x1a1a6a0c34708b9 0x27a6a1c67f0b26 0x164c3564d4580a6 0x166435d4d478b22) (w 0x271619989c49a93 0xbec4ff897d0dc1 0x351c6a486ae92fb 0x1a4a6a3c5d50d5f))) (q (q (w 0x16643484d219a42 0xbec20446918d16 0x352e0de850e9a93 0x1eaa373c2fb0dcd) (w 0x28bc3964d4d89ae 0x216c32b4a2f85f6 0x2ff65fe850e9a9f 0x19326a8ccc10c99)) (q (w 0x167c34d4d538b36 0x167c31c4d558d56 0x104433d46398c7a 0xd24626463d8c3e) (w 0x1a1a28ec51f0a3a 0xc7401b487b90f6 0x2f8a01bc09b0142 0x11d432541a38346)))))) (q (q (q (q (q (w 0x30e60068c3897c7 0x40261ac1db1869 0x16ec623410188ca 0x328608c8ca0988f) (w 0x21aa44ac2c51129 0x16ec4da486b8b76 0x17462de85d0936b 0x24d2238c4711895)) (q (w 0x16f466e493588de 0x1b2616486c89897 0x1b9a365c5330d95 0xf345e146e788ee) (w 0x31c60ab8c709787 0x32aa3efc2cf0fbd 0x16f45534cab8a6e 0x337629b81e2954f))) (q (q (w 0xb5a236c46d1875 0x11d464542c7858e 0x119e2338a049877 0xd7a176c59b05d9) (w 0x194382435f88de 0x281603282d28e0b 0x25f2645c06517f5 0x16e42b8497d88ee)) (q (w 0xb146124d578952 0x11be2378a6e984b 0x2a724cfc319133d 0x17341694a6f8b46) (w 0xebe16f83ae8b9b 0x29ee4a0801914f5 0x187a54ec1cf02dd 0x70a0a8c60d02a2)))) (q (q (q (w 0x25dc3244d598392 0x3576209861a9ab7 0x1942488c9110ca1 0x2cd43264d5f8a6a) (w 0x333410386149ac3 0x234c21c4207834e 0xac45f44ccd893a 0x126421589728563)) (q (w 0xe0e1c1847092e7 0x5ba5f4c1d917a5 0x35960e88d638496 0x223a8c1750ea1) (w 0x103c33e4d67846a 0x14cc347467b8cf6 0x175435fc6bf0d56 0x1acc29686ac9ad3))) (q (q (w 0x1ace63e86988d5b 0x1ab62ea879d0d59 0x1a223b4c7690f15 0x1f023cec6a10a66) (w 0xd263ec1f709fa 0x18143274a27944e 0x35ae0e5816e8c0b 0x35b6340852d0cfd)) (q (w 0xdda645cac51915 0x1c126b7cb4703d6 0x19126b8c6530fda 0x201c4114d738516) (w 0xb8a411c39b167e 0x103449e495f92be 0x2a441c98862927b 0x1bdc436486385f6))))) (q (q (q (q (w 0x305e0fe8c169aeb 0x181a345c52f0d15 0x51630d8631028a 0x35de34185270cfd) (w 0x12e233dc67b0d0d 0xecc172855f101a 0x25d225cc4050812 0x1cc62d455f82ea)) (q (w 0x2d3e1578b4e901b 0x209262dc1530c3d 0x39441047f58fea 0x1e626bdc2351af3) (w 0x7dc5a3837703aa 0x35f60dd833300fa 0x261a6bfc3db0ae9 0x17526c0c2690172))) (q (q (w 0x19426c1c2af0b9a 0x1b7632a80650dba 0xa8a156c2ad0551 0x1d44ec4d859ace) (w 0x103c202864c93b3 0x55c09b4d87881a 0x6e411a82a89b13 0x121429f82d69b17)) (q (w 0x315c569453f8baa 0x363e017809c9b1b 0x1b5c17189db1261 0x1b7432c4d918f12) (w 0x20ae2dd882a8dbb 0x1106240893d0881 0x5d412681050501 0xefc4ed82690176)))) (q (q (q (w 0x15da49ec0e50472 0x32f43264c339866 0xb7c1e68bb8997b 0x179c25c4bb9878a) (w 0x14b4240840d082a 0x25dc32b86530efa 0x32f42268651029a 0x12e443a8b648973)) (q (w 0x12e6032814d0ca2 0x27425b2c1630215 0x1cc51b49d1809a 0x35ee6bd80089b27) (w 0x1a5a6cac7751a8d 0x35ec6ca85351982 0x2234bc4b90c8a 0x1752660c5bd1b16))) (q (q (w 0x1abc46e840f0d66 0x1a5c25c8cc100ca 0xb5c0fe87828d67 0x103420284090776) (w 0x5d455080e50d5a 0x1acc00480e51342 0x1abc34b8cc100ca 0x12e642d84b90dba)) (q (w 0x351a34bcbb91505 0x1ab603286451abe 0x194432987f10cad 0x28ec28546b380ca) (w 0x6ec199807d06ee 0x105464b862c9477 0x1a5c071887d1a62 0x1ab43598cbd1476))))))) (q (q (q (q (q (q (w 0x1c25c86dd095a 0x1ace15785cc8c5b 0x35b443ec0651079 0x2a86162883c9477) (w 0x2ee6329852d0ca1 0x350a51dca3b1542 0x28ee25c8a3b0d66 0x28ea2afc2110abd)) (q (w 0x3542316c62d110a 0x1ab400482391af2 0xd0c40246ad8c5a 0x28ee47d837105ba) (w 0x5bc10685170a9d 0x1c643f8826b0d02 0x19fc3428d3100ca 0x1c6615785c48d0b))) (q (q (w 0x5d42f28b890d09 0x361c20483bb1b02 0x2407288dd081a 0x1ab431684b9197a) (w 0x24f400444b98dba 0x18b435684b9197a 0x8440ba81f28973 0x1a1628b8a748c5b)) (q (w 0x1ab633f85330cf1 0xc8a345c68b0d51 0xdc2354c4e10062 0x2dc00447f18faa) (w 0x14b4299868c927b 0x1134220468b8d16 0x43446e84150bce 0x2eea220cd510972)))) (q (q (q (w 0xd8c19b44b9816a 0x194c237864a86c7 0x11ec5ac8b9094eb 0x2eee29a883c9543) (w 0x325e56981191b19 0x2762102c2050ca1 0x8143224cbd872e 0x1bdc22e42058eea)) (q (w 0xbc27487aa9983 0x364c40687a5035a 0x84c69581430abe 0x153a698c47b1722) (w 0xde46c88c7d1572 0x153e03d83970da2 0x2ae6328859310f9 0x2ae45dc854f0edd))) (q (q (w 0x11ec5c882131a56 0x1b741028d310012 0x2ef400442058882 0x153e15f8bf08883) (w 0x2ae632a8a850c0d 0xbf43984bf18c92 0x1d94073841f0812 0x318a63ec70308ca)) (q (w 0x172c38b4d318302 0x7ec0cc8ae28e2f 0x70c57d4d4783f2 0x10241dc896c9adb) (w 0x1c0c2328807112e 0x1c5e38b865892db 0x1024206865118fa 0x1d94073846505fa))))) (q (q (q (q (w 0xf144044d798e62 0x29ea6c3c005151a 0x361c3984a7b800a 0x1cc417e8a3a9b17) (w 0x31f4232896d0732 0x1c0c6bc876501ce 0x2a6c3b280e71b16 0x25b63b280e71b16)) (q (w 0x176263ecb790995 0x105c1e284cd0ad6 0x61c4ae898f0602 0x1194002876512da) (w 0x1c2c324495d8e06 0x263e08f837092db 0x1c0c232841707ee 0x362e02383789af3))) (q (q (w 0x11941dc83fd131d 0x2a6c255498f8e06 0x11946c5898e9b1b 0x28ac0af498f87fa) (w 0xee408f898e9b23 0x17ac403498f8e06 0x1d40af43f787ee 0x7ec6b945eb8e62)) (q (w 0x118c1ed857704ce 0xbbc51585eb059a 0xfdc2008497093a 0x38c381846513a2) (w 0x244c785b90b76 0xfde398895d01ca 0x229a2f5c22d17ad 0x5d44284bd78b0a)))) (q (q (q (w 0x7f4304897503ee 0x15da304c1431576 0x182424c83db04c6 0x201c20083670bd6) (w 0xfdc1ca8387023e 0x24842dc84ab131e 0x39439880090caa 0x1d944ae870308ca)) (q (w 0x15ec2f8865887ef 0x15d42f5c40d083e 0x119411c83bf13b6 0x35c432245f18e06) (w 0x216c035807d00ea 0xee4171832f06ee 0x194432a85f10012 0xfdc38187f312ba))) (q (q (w 0x1012304c76508ca 0x15c438184650bd6 0x2423289d30c12 0xfdc32886550be2) (w 0x17fa2f5c95d0eca 0x17c61c3811f0772 0xfdc2f88d8d0bd5 0x1c322f5c7030eca)) (q (w 0x276c2bb841f082e 0x1c0c2328239077e 0x20841978a248c13 0x21461dc856d05c6) (w 0x1014206841f0e2d 0x12ac304800910a2 0x19442f885eb0b72 0xfdc3f9846512ba)))))) (q (q (q (q (q (w 0x15e21fbc7650e06 0x1cc22f5c239077e 0x22dc32b43f787ee 0x107449846098ca2) (w 0x21462e585a88e2f 0x19544c7c65109a2 0xfdc32b89d38afa 0x36040f78b46944b)) (q (w 0xb8c07288eb1162 0x204c1e7885706ee 0x215e2de870308ca 0x35f4475cba70c89) (w 0x28440a186550b7e 0x1014072800907b6 0x1c5c45389a907a2 0x196420f83f70e62))) (q (q (w 0x24842328703144a 0x13a55dc95d0eca 0x57c0d880570232 0x2455d827102de) (w 0x394071836106ce 0x28442028401072a 0xf6c1e8858b1152 0x196420f88a71352)) (q (w 0x1d943988717144a 0xfdc4ae870308ca 0x28460d38ba087ef 0xbbc402834d11c5) (w 0x23c3674a259476 0x4fc0af4a3b8aa2 0xaf4067886500ea 0x216c11c822d0012)))) (q (q (q (w 0x1c0c232849b12ba 0x195c2be8abc9577 0x1da255dc2231576 0x2084134817503da) (w 0x194c1bb8d791576 0x146c1a6834306a2 0x201c32c88050a2a 0x107c2108417083a)) (q (w 0xfdc381839308ca 0x2aee4ae86510eca 0x1d40b782151a89 0x211c136815f0012) (w 0xf3c20280e501c6 0x137c39288fb08c6 0x1fac42684dd1456 0x1c0c1c9846512ba))) (q (q (w 0x23c139815e908f 0x269c45883770aa2 0x213426e8a2b108e 0x1d941c98465144a) (w 0xfdc55d87eb0e4a 0x32f40af48478e06 0x101407280e30012 0x16e438b8a2b10ae)) (q (w 0x2aec39287eb108e 0x257423287651242 0x1cc41fb87030726 0x211e18a830687ef) (w 0x245a42bc9fd0011 0x245e2578009106e 0x60c517808f10c5 0x245c37089791522))))) (q (q (q (q (w 0x107440385fd13ca 0xde40238857083e 0x1c0c232872d05f6 0x1cc43b283f712ba) (w 0x1c0c1c9873090c7 0x50c477491790c6 0x28be69f88d692f3 0x191455dc7ed05ad)) (q (w 0x12bc27f8a41157b 0x12642048143145e 0x119417d880710ae 0xfdc48b895d0ba6) (w 0x218c3988387072a 0x247a48bc7650e06 0x245c2ec495d8766 0x2b8446b491788ca))) (q (q (w 0x1c0c24883f713fa 0x245c398876510c6 0x201c1dc88d6922f 0x1cc41c383f7023e) (w 0x1d9448b870310c6 0x1f1e11287c687ef 0x1faa431c3f70c8d 0x1cc438185cb1626)) (q (w 0x245e32b86590afa 0x245c4be8c910c11 0x1cc43b2870308ca 0x1fea304c4af0cb2) (w 0x18241c9865512fa 0x1d9438185cb095e 0x195c32c857d0e62 0x245e19688068c13)))) (q (q (q (w 0x1cb44028515100d 0x28be3f5841d122e 0xccc48b86e310ad 0x125a48bc7030e5a) (w 0x195448b865117de 0x1d943818465145e 0x195c32c857d0e62 0x201c38146098c12)) (q (w 0x257446b4a2f8eca 0x195c3b285cb12fa 0xe1c4c78a2f0e62 0x195432c86570afa) (w 0x1cc438186090726 0x6c07d80e88c13 0xbec4fe8a910812 0x107c39883f708ca))) (q (q (w 0x19124aec7650e06 0x5c40b9897d9a8e 0x9742ec85bf10c6 0x17fc20080d306ce) (w 0x194440c83d10b16 0x267c43184af12ba 0x1d9420f811f070e 0x976398870308ca)) (q (w 0x543fb84ff0eb1 0x257420480fb01d2 0xfdc23282fb13fa 0x1cc43b28703083e) (w 0x206e0b9881a89ff 0x25763288a9510c5 0x1f9c0d78ce902dd 0xd9c1fb895d0c8a)))))))))) (q (q (q (q (q (w 0x17fc200889701a6 0x13fc40c83d10b16 0x1fac1c3811f04ba 0x107c454899f0932) (w 0x1d9438184650c12 0x33c4326425d8e62 0x126c0a187ce89ff 0x16ec324870308ca)) (q (w 0x1fbc32845ff84ba 0x17fe2ff89208c13 0x1cb447c832f10ad 0x16a41118bd88f9f) (w 0x13442e585d304b6 0x19442558bd70cb2 0x201c1dc80d311ae 0xe1c08f85f10caa))) (q (q (w 0x1c0c2ff8393071a 0x9743b288630e62 0x182639686088bff 0x1b8c396833310ad) (w 0x97454d85fe8fdf 0x1cb41a088f884bb 0x1c0c2328393144a 0x17fe398876504ba)) (q (w 0x194c2ff89610ca9 0x97432b8659088e 0xd34396880491f3 0x1fbc48e49218682) (w 0x111c1c98921100e 0x1c0c12e857d0eca 0x274a48ec7310cb2 0x23e448e8659122e)))) (q (q (q (w 0x1c0c3b287310e2e 0x235c3fd49178cae 0x245c248811f079e 0x15f447c891d0caa) (w 0x97438185cb0e2e 0x195c32c87310eca 0x10342fe86088e2f 0x19543b286590e62)) (q (w 0x23aa304c25d0bfe 0x29f42bb47fb8286 0x26b400483bf17ea 0x15ec25583f70ff6) (w 0x1f3c32884d110a2 0x19543b287310e2e 0x176432c87030bfe 0x1d9439886090dc6))) (q (q (w 0x1194304849d08ca 0x1d9423289ed0e06 0x88c12d44d18e62 0x34c46b84ab0aee) (w 0x47c2f883b907b6 0x172c2e984d10922 0x218c398825d0e06 0x87a12dc7650e2e)) (q (w 0x87e43185cb0b9e 0x96e12d8a9b0e2d 0x5bc109827502bd 0x12743bb88430aa2) (w 0x1cc42328a2b04ba 0x1d94381825b083e 0x137c10f84918c8a 0x194c32886570946))))) (q (q (q (q (w 0x9744c98a63099e 0x1c0c20f86e30f9e 0xfdc3b2873104b6 0x13466008818843f) (w 0x1b8c3e7825d043e 0x1cc412d8703083e 0x206c248421f8eca 0x218c1a0881d05ca)) (q (w 0x298c26784df0ca2 0x1b8c3e7825d109a 0x1cc412d8703083e 0x1bda248c3f70eca) (w 0x11941dc83db13d2 0x96c20f825d07ee 0x20622e5c7650e06 0x12442e9c6551362))) (q (q (w 0x12ac10f85cb05c6 0x1cc422386e30f9e 0x9743b2825b083e 0x142a10fc6530e06) (w 0xd041a683771476 0x10041728c208923 0x191424882e3079e 0x1b8c24e88630b9e)) (q (w 0x87c3f784ad0ca2 0x264c26784650e62 0x9743b2825b083e 0x35bc2a844918e06) (w 0x1a22e5c341069a 0x57c13c807b0426 0x3ec07481a3000e 0x172c17183cf080a)))) (q (w 0xfdc4c984df0922 0x1fbc515825d093a 0x1cc410f86e308ca 0x1d94381825b083e) (w 0x1a6232821f110a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2139948428184489377798),(5,6612357715470792692375182931247176),(20,65289410570967669760229511),(24,954875282531164297),(27,435805674616520401644369838214),(50,63),(52,132505111429215),(66,113261375783055),(67,117659959230615),(72,71334740848004539675189385),(118,436896998114123801),(119,63227824889926),(128,123160269013145),(135,10469466139),(136,4243233078744013488178),(138,133056343752823),(142,12483526811),(143,123709286916303),(145,1121528813870096557),(162,85772108693537),(164,85772108308513),(166,16644882551),(168,6862873421734660751393),(179,27448025128),(191,1044962120431902855),(197,126456052433063),(209,128103306305670),(255,9224430507024706805930),(256,74962367014719950362878150),(258,614087780911355058661760966750),(259,594281947880267333963476230187),(270,131953275027600),(271,128656820731999),(276,8560329705974532038743),(288,134704335896755),(299,75264524660127114718732441),(301,2031711),(302,1802335),(318,16644489368),(319,7932924208295196156042),(322,2393609092689340831520927024373787),(323,98967926169768),(324,32989308665882),(325,128655343976495),(333,8634121186418619629703),(342,619026543492491626423056195598),(344,66528171483165),(345,98967926202513),(351,12685099164),(352,5091464235976343886985853390094470),(353,9224214308953087246490),(355,3691380768),(357,12483739711),(358,68010231737543660301041803),(364,73148646198804354406703154),(365,53199193189146297587163191),(373,26297235985448724523532298),(374,67103057766454933328691287),(377,579418810166048820720061988999),(391,1085495067035623600),(399,1094503917571219657),(403,3099408829990284967942),(414,91817341542450),(431,495439394686681102),(433,941364485930737802),(441,7933036814230610911367),(449,4169428079254035374094),(450,1080977169931051089),(455,1121528814205788361),(456,116562259992721),(463,132506252378321),(470,1080987069898670224),(471,1008923428546789520),(475,34458149440711615975153682),(485,8302034751048058667153),(492,66498926925102680015872140),(507,1499231),(538,136903761952921),(539,1008925627905581208),(544,792729752087707782),(555,128105185681579),(559,15034196124),(560,8191322754810400415879),(563,517967289367846934),(564,8966090515553747280019),(565,531486884946894910),(566,70730646445173506249973774),(567,58830046748698),(568,463918595744325646),(594,106994288989976863223627858),(601,8596714223584733315142),(602,9224214307853374431371),(604,1126033512673271955),(616,75264561576132710787383496),(631,35667591841229448598487122),(639,117657945169943),(640,138004951490731),(652,9224430495480707129514),(654,8855504637145870639246),(669,851283145454321821),(671,35667481079693065820028960),(679,39881586462530488251073778030933573770),(684,851276548451647627),(685,136347160117308),(687,1085468127255666827),(704,12214788211),(705,1121531013698519208),(726,16241836151),(736,16309379303),(742,7986446368),(744,8670987630975357599883),(745,75264487744112721683898460),(749,14564352151),(750,3187015),(751,222652312666118),(752,8892118868581959295122),(753,8670987650768647307402),(754,136355079839911),(755,118209782145048),(756,3350827),(757,9224466535823470682259),(758,1013429227197423769),(759,136355885326525),(761,9150679564477508780242),(762,549710062648836114465542234251),(763,9224462037722206527627),(766,121510599155912),(768,8302034751047790600395),(770,123155772473377),(780,74961001559291691874893856),(785,1117015867252736089),(790,1085468127255675049),(791,9224453029973129044138),(796,1035945572509343772),(797,15033663581),(798,7896044216647773003834),(800,1080949676637020192),(813,12215238719),(814,72845455256526777952116878),(816,1121524411997741135),(817,131957100232815),(818,131953073455153),(821,126458199982199),(829,9150593984536695742522),(834,9150670557278186627245),(837,128658297176175),(840,1089997567486255182),(842,83571004678233),(843,599232500440074650135412490374),(846,136355683942519),(847,100615582834826),(852,4888595568657767060404891605606545),(854,1035941176476033082),(855,136355684073591),(857,7986438176),(862,4503229787091574323742869782388810),(863,131956832059503),(864,14832836817),(865,8634076139426289926282),(866,544997684231815238),(867,131956831797359),(868,3154378769),(869,3800470679781707800623),(870,614090802635468652944766500896),(871,783720353071489158),(872,8670969627573977489550),(873,8670969627573977735313),(874,1094503917638443206),(875,119311441690777),(876,1094475326778589318),(877,531486885349670974),(878,136355549855838),(879,64874877435942),(880,9150666051479267770566),(881,972895730972352647),(882,119311240405195),(883,8523373161384681005198),(884,71334740879533037279838348),(885,954876934080757899),(886,1058448728514674830),(887,33249260347934903160397866),(888,6309281903255759478822),(889,67404514305009850864844948),(890,129204092354606),(891,1126033512673812693),(892,136354878636151),(893,131957100691567),(894,136351656632407),(895,136353804632183),(896,136354878374007),(897,1835103),(898,837728357784608782),(899,1094477525801844870),(900,8302034746099316695182),(901,483376),(902,16645005524),(903,4169459590705384341542),(904,132506722082992),(905,999917328803635350),(906,36574359983911165934223398),(908,7785381947),(909,9224435015571264102539),(910,9187577560622870315190),(911,4161232928),(912,1044962122311065775),(913,9187564043226314105007),(914,1085491219751624864),(915,32989308649504),(916,8892344075504450085024),(917,102814874558598),(918,1040449725382910154),(919,1040432131049119914),(920,1687647),(921,1117005969500332110),(922,963870386218524806),(923,14362787959),(924,1040432131183337622),(925,213310893555784),(926,1117010367815278650),(927,16644751479),(928,16643973175),(929,16644489335),(930,16107815023),(931,8892398125847945208020),(932,1491007),(933,16779059415),(934,75566091820550744108662930),(935,842269349062525062),(936,8670811988390934077609),(937,1062978718233223343),(938,1117015865104982112),(939,1094504467595583658),(940,16779059407),(941,16309141615),(942,138001259356243),(943,1085494517078286505),(944,67103057766500568564629638),(945,8523395679932775006415),(946,1753183),(947,16108044399),(948,74962293200719305290121384),(949,1040432130981970062),(950,111612913737874),(951,15436726383),(952,15705161839),(953,128653330300989),(954,1425471),(956,136904835711087),(957,8228094636420488282251),(958,133056611278947),(959,116560246309013),(960,842269899086766219),(961,72846340956976084891861126),(962,1085495067303862445),(963,8191327264458348347539),(964,999917329071677587),(965,9150670557827942449320),(966,1040432130444902538),(967,66498779238544706291048588),(968,1085489020795486384),(969,594278926894212714844285698190),(970,7896161342680993431751),(971,1126029113016426669),(972,131957301846188),(973,1080987070167130256),(974,1035951073422860384),(975,8523395675534191083655),(976,4161011741),(977,517946946456313882),(978,6494024117452704669832),(979,535990485245509674),(980,130307833077932),(981,1085496168627437740),(982,1085496164869308585),(983,16644489389),(984,63779258589276),(985,7969930299079226892424),(986,1085496716571312273),(987,137451504312474),(988,59379802398749),(989,33249407921889691792883726),(990,66528171712537),(991,16643956851),(992,69521425946094037854437510),(993,62129588371516),(994,8191291231259122057351),(995,4464643553821163216951),(996,8633913992245169733770),(997,12684894270),(998,97310940299296),(1000,12684083232),(1001,11878776864),(1002,132505379938511),(1003,33249260347934903093248014),(1004,1126029114626760843),(1005,15905554492),(1006,1126029114626662539),(1007,463901001410535438),(1008,1058448728581857422),(1009,9187564039927511089312),(1010,103915594293390),(1011,8486322025257252274310),(1012,806209208646557734),(1013,1085491220020134095),(1014,131951059410991),(1015,8671010164919097753807),(1016,8892330559207405863110),(1017,1013428127551529110),(1018,73450729886136376067539078),(1019,1040449725315760270),(1020,968390482010407111),(1022,8191349782456284315798),(1023,8191349782456284356758),(1024,1085485721589465289),(1025,8191327264455261339783),(1026,9150670557827942711496),(1027,123709622509772),(1028,968389382498336903),(1029,136904298930380),(1030,1058442681200550027),(1031,16644415640),(1032,1013423729169260689),(1033,121510196502728),(1034,1121529363693240532),(1035,100067571990680),(1036,9187577558973267247304),(1038,1085491219147604166),(1039,8855495625551522644155),(1040,8486326530506415587462),(1041,68010268676080447706546321),(1042,1094477526070509718),(1043,1013431976446238880),(1044,53330005327897),(1045,1094477526070542490),(1046,16442425404),(1047,1013431975439237276),(1048,1117024664621293736),(1049,977398780709625990),(1050,136905573990569),(1051,118209782145162),(1052,1094498968359362743),(1053,544998784213172286),(1054,64878568808510),(1055,127007620407462),(1056,72543851211628798608523421),(1057,130307833176236),(1058,62129588420682),(1059,1049465170840576134),(1060,1121528813870252208),(1061,123709622419609),(1062,1085496168627806416),(1063,495454789460156458),(1065,8523206506205483950226),(1066,8892375597952793968813),(1067,8523368657784717525126),(1068,1126034609567867050),(1069,16309272763),(1070,515043509127709532471063355532),(1071,1040449725315375251),(1072,126456051982451),(1074,999913480378343563),(1075,544750745893543643508466991252),(1076,544996034964340798),(1077,1099011914909311159),(1078,9224489063168194805970),(1079,75566829645226563154182170),(1080,1085497818096238760),(1081,61057026490673648194666635),(1082,8966176068551893532811),(1083,71637378225854510466957447),(1084,1085494518957400233),(1085,74961665795205130460020768),(1086,7919747169),(1087,7919747166),(1088,75566534713553545852207242),(1089,569517707998579937309006938246),(1090,16309379294),(1091,53330475188249),(1092,53330475180057),(1093,9150620988537173688382),(1094,9187577559523492823249),(1095,61029405622352),(1096,1121524415823773900),(1097,837765199746654355),(1098,3959832605),(1099,999917878962176135),(1100,999913480378728583),(1101,8191286724910715617415),(1102,1085491219147604103),(1103,69521425955105635693084872),(1104,16442556508),(1105,69521425946094587946287304),(1106,1080981022584717456),(1107,75264635363109005894017224),(1108,1121520017039089872),(1109,3959832618),(1110,517970587902730319),(1111,6510231626),(1112,1067476821644869837),(1113,136901480054956),(1114,136904701657257),(1115,1080930438740762712),(1116,73450914556265487358607560),(1117,8560329705974331457736),(1118,1040455772629491847),(1119,1121530463808970968),(1120,85218460139602),(1121,71032878404550149388493005),(1122,71032878418060948539039944),(1123,4462655053787590042416666524139660),(1124,1080992567254687822),(1125,616567892008640794358029500486),(1126,423388947474243613),(1127,73752592536779443454320793),(1128,9224435015574619799756),(1129,1013431976244936864),(1130,851278747542053002),(1131,1040450275608510671),(1132,1121528814205984976),(1133,824256600088977543),(1134,6510280736),(1135,495447641896239159),(1136,6510043161),(1137,74962293200719307437867208),(1138,102266595106962),(1139,481936843349835855),(1140,1085489020191482032),(1141,11677868064),(1142,75566497644411818020651146),(1143,3959816224),(1144,1121529362552316105),(1145,1126033512673747122),(1146,62129588420687),(1147,64878367334462),(1149,8634076139976448901318),(1150,1085496168627699916),(1151,9187573055923462799573),(1152,9224471048769685340372),(1153,75567014405466155134648498),(1154,1126033504149856307),(1155,8892344075504718160017),(1156,1013431975707648145),(1157,1053937981860438159),(1158,16309420143),(1159,1085497266527518752),(1160,126457662332999),(1161,9187564044875917402320),(1162,508960090381475872),(1164,8523395679382683172999),(1165,9187573055923462873301),(1167,1022381994384711762),(1169,423388948011114525),(1170,4746653366775841286068112920764616),(1171,7785381917),(1172,8966198612941531087050),(1173,968387729405624455),(1174,792729753094414482),(1175,126456051982423),(1176,1089989871509561545),(1177,8892380082304122077246),(1178,58829241442374),(1179,531488535422451799),(1180,517974436596080702),(1181,75264524642109967228846280),(1182,116008879734918),(1183,544757697290793403921059741836),(1184,999917328870269063),(1185,66528171884636),(1186,614090803558139192280023195848),(1187,67103352950377364828274759),(1188,8929224049554385174726),(1189,1085494518957547718),(1190,1085494518957662409),(1191,16309346410),(1192,1121523315976626377),(1193,75567051303474946289451189),(1194,132506990485703),(1195,15503081578),(1196,1094504467595583690),(1197,8191327264457341984921),(1199,69823657410009293121011916),(1201,127008761258150),(1202,819750801304248454),(1203,8966180598543021744334),(1204,8523395679932774531207),(1205,75566792792319196463841419),(1206,1523760),(1207,9224218816400803995787),(1208,1058449279075721355),(1209,8892344075504718184601),(1210,96768768655499),(1211,15772401851),(1212,10805010480),(1213,1089993170044461257),(1214,842272097506017326),(1215,1085496168560730313),(1216,579418204780378412526990704654),(1217,436900846270414877),(1218,8560329705972183711912),(1219,8929061901822569136274),(1220,9187564032779745624237),(1221,136903762043084),(1222,1121523315976560841),(1224,8560329705974532849870),(1225,1121529363693281496),(1226,9187568552323835470040),(1227,1121529364297220297),(1228,9187564045425740357849),(1229,8634004032896803258415),(1230,75566792796825545340256426),(1231,136905439715529),(1232,842273746773524627),(1233,797232803033186448),(1234,121506437513298),(1235,1121520016703463627),(1236,75264561576132710451806408),(1237,842273747646120104),(1239,616566985867583821208428699680),(1240,134697758580828),(1241,9224466514930870706330),(1242,1121529911972421813),(1243,53199119357155448965939336),(1244,9224214307853508649130),(1245,9187573052624927908041),(1246,1044962122311327951),(1247,1099011912359174291),(1248,69521425959608685430431946),(1249,1058462474557808840),(1250,8670969627573507727499),(1251,932325396946477190),(1252,113809252556943),(1253,9187564044322335940742),(1254,1085496716772614289),(1255,9224218816399394660499),(1256,999913480378474635),(1258,64383048328715367900954771),(1259,66528171753532),(1260,8670969628123867521163),(1261,8966117537701804040339),(1262,9224493566767822184658),(1263,9224493566767822201045),(1264,1085496168627699915),(1265,9187564043225576104141),(1266,8670969628123868012742),(1267,9187564044874306650313),(1269,132506722107561),(1271,1094477525197996179),(1272,1126036262593773746),(1273,9224471048768611328147),(1274,9187564043226314367183),(1275,1040455772629557383),(1276,1044962121035997319),(1277,133055471313042),(1279,9150666051479267909830),(1280,100067437764751),(1281,8191291231262477500551),(1282,491552),(1283,58830449401898),(1284,75566829690313690879967366),(1285,63228093325386),(1286,8892375600151817486536),(1287,1121528813870399686),(1288,4058765613815044628494),(1289,1117024664621359281),(1290,74962367014719950362837190),(1291,116009685147786),(1292,8191327264457945694343),(1293,6309281903255759478798),(1294,9224430485583491883162),(1295,66526963302425),(1296,1094503917571096746),(1297,9224489063168194543794),(1299,8892123369431062618246),(1300,123709890822301),(1301,8302034751047790559389),(1302,1126002723327918234),(1304,8744693553474032943246),(1305,1126033512673779925),(1306,792729752825897095),(1307,1085463728873414798),(1308,9224430486133851676826),(1310,1094503917571219669),(1311,1085463729074946190),(1312,8191286724913870004363),(1313,119311374639250),(1314,1040430481714544807),(1315,16778977487),(1316,896312544523829383),(1317,9003105606938620502163),(1318,8633913992795529773222),(1319,130307833036971),(1320,1085463728604979342),(1321,1044962122311000233),(1322,70730351734181270345859210),(1323,102816619585650),(1324,8302034753246746378385),(1325,1094478076094660755),(1326,8117409665079062012051),(1327,8117414157133615882380),(1328,70427603630808318149271692),(1329,1049465169229701254),(1330,1121529913046163637),(1331,1040428282691272873),(1332,1126003273486385299),(1333,74962293182699961126068424),(1334,544755278406032920444406988938),(1335,517967839056322615),(1336,8191327264457341853834),(1337,83022926962826),(1338,128656685629466),(1339,8265082710607321956496),(1340,103915862761628),(1341,8929224049000266719367),(1343,75566829861463123251609746),(1344,128650444505148),(1345,69521425950599287017750662),(1346,62126366654481),(1347,1085495065357689003),(1348,8892344075503443116185),(1349,8523413684433464967302),(1350,968391031765778567),(1351,75566719221537126028247210),(1352,1040455773166624934),(1353,1126002722925281450),(1355,69823804979453883109982342),(1356,9261233907786281304210),(1358,130304208887976),(1359,8855274904080005603375),(1360,1085466478121852961),(1361,11878752288),(1362,481918149437308975),(1363,8855495625550381531290),(1364,1053944579064422543),(1365,127008760782983),(1366,136900741759129),(1367,8486511180284925698087),(1368,1121528813870399654),(1369,1013431426220679325),(1370,1130528314731618442),(1371,128657693171850),(1372,131951059492896),(1373,1080943079567253536),(1374,1080959577744719904),(1375,1121528814205796553),(1376,1126029114627170474),(1377,495452590369652791),(1378,113259361722383),(1379,4665484109443757495728421985124487),(1380,1121523315976298665),(1381,544750442702745451429784289418),(1382,9224457533572756381866),(1383,68010268680585699823026331),(1384,7674566190327541407759),(1385,10469777441),(1386,1040455772226904243),(1387,56826413423925238221193362),(1388,9224218816400871252138),(1389,9224218816400871252141),(1390,75564800543958136387920040),(1391,522480786143371314),(1393,842272098110234792),(1394,62129588109341),(1395,9261116808147917725862),(1396,4381495701185263034733794614706310),(1397,66528171753501),(1398,1126002723126616218),(1399,16644464807),(1400,3579091739247462580241),(1401,8523328107792261324935),(1402,8523413693231168536710),(1403,1094503917571063974),(1404,1094503917638443174),(1405,137451504312490),(1406,11745444009),(1407,121510397894802),(1408,75566866831518513528979602),(1409,6862977020473640075402),(1410,96218610016391),(1411,1085495068646342832),(1412,601708380518645410685210747014),(1413,968374537145409671),(1414,8670987641421523443850),(1415,9187519004480657613007),(1416,9224218816400804126867),(1418,619043166554678860181641838738),(1419,56826413423925238221193367),(1420,788210208870621322),(1421,9224430507025579335855),(1422,495455339819950122),(1423,98967791960234),(1424,14832705692),(1425,129205167055017),(1426,73146875099735434166681735),(1427,15704399981),(1428,72846340763301508094984358),(1429,1013432525933666450),(1430,14967038048),(1431,67103352950441142543122578),(1432,1040445325188653191),(1433,1040455770549117063),(1434,16241320023),(1435,6899893028269067485329),(1436,788210208870621318),(1437,96217066512527),(1438,1130531065322496166),(1439,123709286916241),(1440,96768768532615),(1441,1085466478122492072),(1442,132503232192687),(1443,1062978720112394410),(1444,1067482316853862573),(1445,100616522031211),(1446,9224457533572756398253),(1447,7785422907),(1448,16711360566),(1449,14362550391),(1450,579425760714622238660811366566),(1451,128655344132265),(1452,132503232192657),(1453,65289410570967669760229521),(1454,1121528814205984944),(1455,8597223194668955984042),(1456,495454788252196878),(1457,8892344075504718643412),(1458,554662425350182837343914950792),(1459,11878776892),(1460,132505379938449),(1461,132506789003383),(1462,616567288062721764548870283464),(1463,129207717454011),(1464,129204227498030),(1465,4908912643605128467963932409708744),(1466,123151812591648),(1467,8523413692131522830515),(1468,16108036313),(1469,1085491219280551951),(1470,544998782669103126),(1471,15772475506),(1472,614090803558139179633424580776),(1473,127008761110697),(1474,15772074103),(1475,15771574391),(1476,483360),(1477,128104850071694),(1478,1121528814071316649),(1479,8634098642579275219111),(1480,15033565217),(1481,9224430497679931949226),(1482,8302034750498034778272),(1483,63227824889878),(1484,1085496714558021774),(1485,62126098341920),(1486,63227757674522),(1487,53332488618016),(1488,495422350444281870),(1489,114906146398222),(1490,531486885618106430),(1491,7583686688),(1492,53332488683552),(1493,128106460790951),(1494,7600761199081552486428),(1495,8744810635517526139046),(1496,8486430115490425069607),(1497,9261323982526869790862),(1498,114912791191690),(1499,8523413690482456576143),(1500,15705358447),(1501,531481387388616751),(1502,792729752087707787),(1503,9150666051479267508390),(1504,9224471048769685397718),(1505,72543851211627149206864016),(1506,71335294344913888814252206),(1507,1103480874954039442),(1508,121504155983932),(1509,824254950284607626),(1510,932341339932188806),(1511,113811198722191),(1512,117655462412310),(1513,9224453029973129003178),(1514,71032878404550149320851595),(1515,616567590663134072626495529160),(1517,9224489053819258683506),(1518,1058449279075877039),(1519,85772310077578),(1520,1058442681200779430),(1521,15101321294),(1522,70729835225346106966786186),(1523,8892389116999019921579),(1524,75566719230552023475134634),(1525,1094478076094898346),(1526,128658296397871),(1528,131953878761504),(1529,10470252679),(1531,74962256293718160435437736),(1532,134706416476340),(1533,72540862334601025858879502),(1534,75566534713545849337888924),(1535,1121531011685253288),(1537,4969792058857104899106426718453906),(1538,61057653792573687728021558),(1539,1089995916138832007),(1540,62129588412476),(1541,131948576735292),(1542,62129588371485),(1543,1080917243057528864),(1544,75564763632450092364177562),(1545,8670811983992216232071),(1546,136901479989416),(1547,797195961876471822),(1548,10403111055),(1549,1062978719843836074),(1550,75264524642109965081100456),(1551,486447588594638895),(1553,16711606444),(1554,63225878470678),(1555,544755279439118145865691332752),(1556,1085495067438088337),(1557,64878568783931),(1558,67103352950441142341681286),(1559,62126568210479),(1560,8966176069101918019757),(1561,9150679559528766914738),(1562,16108069005),(1563,968358042658816138),(1564,114910240563337),(1565,9187491980133442781341),(1566,128656685785135),(1567,131953275027628),(1568,837769598330101899),(1569,594274089419844137426158207116),(1570,16711516313),(1571,1099011913835569335),(1572,8191327264458147258515),(1573,1058458625931436205),(1574,8744693534779314937998),(1575,6936696433977169379421),(1576,792729753027199111),(1577,9224218816401206624403),(1578,74962256293718159898493070),(1579,842259452384067718),(1580,8523395675534191108231),(1581,837753100084658209),(1582,531486885618106427),(1583,932341891634380939),(1584,8523413693231168536719),(1585,70729798237268071574225031),(1586,1450043),(1587,9187573052624927580329),(1588,72846451650961772264423600),(1589,75264524655624065786445995),(1590,1085497267669303441),(1591,1013428677307007121),(1592,1013431972486389905),(1593,495455339820105807),(1594,9224466535823403532434),(1595,9187573055923462873297),(1596,1049465169229701263),(1597,8302034753247350784207),(1598,1080990918726172838),(1599,1013431976714248337),(1600,133606435201231),(1601,130306960687304),(1602,32989308665898),(1603,9187491972433707245713),(1604,9187491980683266064544),(1605,8855364976076042657830),(1606,9187491980683265704093),(1607,73753441132048326315131060),(1609,1085495068646301872),(1610,851243555451494426),(1611,842258351462817825),(1612,73450914551752541345202310),(1613,9224435015573008933037),(1614,1126029113016328365),(1615,1094498969231794357),(1616,1004405532851937419),(1617,131949180837980),(1618,1085494517279621265),(1619,132506990280873),(1620,9187491980684071370912),(1621,43433863757841),(1622,75264524615086170910752925),(1623,75263934305759511671185553),(1624,136345952133207),(1625,103916399558813),(1626,136345952116768),(1627,932341341542989959),(1628,8228094636420488208523),(1629,75564763632450092364177547),(1630,8892389111500119351435),(1631,12214788183),(1632,9224466535824074973388),(1633,1085494517682217105),(1634,1067475719784079514),(1635,495421800352718862),(1636,1121528812326486185),(1637,792727003308638254),(1638,614086269754220192650973413528),(1639,15704383535),(1640,100617059377294),(1641,66497856824778177679360139),(1642,113260167282749),(1643,9187573052623585460403),(1644,13825335343),(1645,1121528812594897041),(1646,2914864813214439653390),(1647,1008919573678522415),(1648,131955220668523),(1649,126457662529583),(1650,1121523314097201318),(1651,8228243255208392794269),(1653,1121528812259319953),(1654,788225053955334286),(1655,842269349196734606),(1656,83568722632727),(1657,824254950418817166),(1658,8707921671312779993227),(1659,1053968764628787306),(1660,100616858042521),(1661,12282331289),(1662,70730388542092227409985708),(1663,1121528814205477009),(1664,131955220668463),(1665,1085481872895901865),(1666,128650779942974),(1667,6510215200),(1668,15033040928),(1669,134702188167317),(1670,8892393607400950956176),(1671,1116992773615968284),(1672,134702188298408),(1673,12483518599),(1674,72845418363038630533013646),(1675,8707655931444491026493),(1676,66498483964537087903039633),(1677,4787193422950786419182440184782988),(1678,66498779112442267255906444),(1679,1085494517749383337),(1680,1117025762320244814),(1681,62870046285209169762017416),(1682,5071209064983266479514344653930650),(1683,75566571647576290148827274),(1684,16107036719),(1685,10201341985),(1686,1117024661198004336),(1687,83572548182049),(1688,70729798237272470224715911),(1689,16308322406),(1690,53332152680473),(1691,8855491110949261787196),(1692,465519862336850895076083253388),(1693,8965959893569615552647),(1694,66800715464475091397607563),(1696,123160135106769),(1697,1117019163908300858),(1699,842272098110193806),(1700,8523395679932774998166),(1701,9224430507025579335819),(1702,8892384612846214152361),(1703,14899699826),(1704,117655865139232),(1705,14362271859),(1706,1080990368768385136),(1707,1099011915513651410),(1708,1053939631262097546),(1709,15772401722),(1710,83571004612695),(1711,15435948079),(1712,16242098295),(1713,12684984488),(1714,12685025448),(1715,842273747645841542),(1716,8855473096552497266750),(1717,103915929821352),(1718,75566497644413467288240266),(1719,4787230567801684267853193982386351),(1722,9224489063168194879698),(1723,1080990366889271354),(1725,69521167570066619963097222),(1726,72544220182542367950495883),(1727,9224466533074557616306),(1729,495447640218492960),(1730,75564800543959784178663558),(1731,1089989321216409735),(1732,56825306493165181198278796),(1733,8191291231262612177035),(1735,62871558931738411075223692),(1736,557140121031340034150790004880)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521792,get4 s2521792 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521792 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20641ed88851351 0x97410f87ef00d2 0x96c3b2841f0e62 0x2c82034c70308ca) (w 0x1b8c074421f82b2 0x24c423487f3043e 0xfdc232849d00d2 0x96c20f873104ba)) (q (w 0x2062034c7650e06 0x47c1e783db11ae 0x107c0348393071a 0x9743b2873104b6) (w 0xbdc20140698e06 0xc8c0cd8032843f 0x20b42db40338aa6 0x20d440b85728337))) (q (q (w 0x976269899084b7 0x13141fbc1931719 0x9e2201cc1d09a6 0x119645f88b50b16) (w 0x11a61e783db0aed 0xf3c1ed88d7114d 0x6dc3f34491883e 0x36606c8c248b97)) (q (w 0x173e085824d01a1 0x17522f8c5970ce1 0x158c20045ff80d2 0x175c18d83110b6e) (w 0xcd61a083348ac7 0x182667085290d61 0x1542381c1a719b9 0x542044717975e)))) (q (q (q (w 0x179413447318032 0x175c20284090ada 0x1d96087846e8adb 0x16e432587778ca6) (w 0x1f3e2dd8649088e 0x192c3f7c9350ca5 0x50c5c447fb8b72 0x205c1cf849c902f)) (q (w 0x205e3e784590bae 0x1f3c0a1815b1571 0x34143254817902e 0x15ac26187011037) (w 0xc6c18885630802 0x16ec16585b90bae 0x175c40b849d1452 0xb2e2dd86490f9e))) (q (q (w 0x137426a814d1035 0xb1424a884d1452 0x158e22c839f093a 0x2ae4428c14f0c35) (w 0x2cfc389860701c6 0x127422c85d71452 0x1f3c2b182cb102e 0x16ec32485d70b72)) (q (w 0x158e03488e68597 0x10fa3e7c3af1a81 0x251c49a481780d2 0x218e03483290bae) (w 0x15b607182730ad9 0x186a453cb911711 0x2226162864f1112 0x194a473cd2f0c9d))))) (q (q (q (q (w 0xb943fd48f98ac6 0xd1c22e83cf0802 0x1d6c49947fb86fa 0x213448bc069058a) (w 0xb2c2eb87fb0b72 0x21342b688888ff7 0x15b63fd82cb0b72 0xf3c20280e31111)) (q (w 0x1fec2b6834708ba 0x120a2b6c2cb0bae 0x1fee03486a3070a 0x218c48ec37f0ca9) (w 0x111c327864b0ca6 0x1924165856d0b72 0x51c31b42cb8b76 0x108420e8a290c42))) (q (q (w 0x28a43bb456d8d12 0x15b43278447083a 0x107616585b91712 0x30aa2b6c0691199) (w 0x9ac48b477780d2 0x10345d48d2b1542 0x16e4223884d0f22 0xf5423d845d068e)) (q (w 0x302a165c41d0596 0xb2c20ec653055e 0x1ad2165c5b9088e 0xb2c32445f18be2) (w 0x218e3a582cb8b76 0x1172466c2cb0bb1 0x10fa48bc2dd05be 0x69c55284f7120a)))) (q (q (q (w 0x2bc221fc0690652 0x161c45f44f780d2 0x24865518550920b 0x360a498c863114d) (w 0x206a4a3c069058a 0x257632886470b42 0x24ce03489331099 0x117447f87430eed)) (q (w 0x24ce1628933068e 0x1b6613480770db1 0x38c0c181f912ea 0x24ce43182131266) (w 0x34ac499843f0c89 0xb2c223864f0ca6 0x218c4a3864b1262 0x4042ec443f855e))) (q (q (w 0xd342a882131267 0x12ac37b845d068e 0xb2c327843f1a56 0x1d6c43189471262) (w 0x12a41a68cc0887f 0x1dc5cc493192ce 0x20d411c800902de 0x11741e783db0aea)) (q (w 0x9b410987b5101a 0x154426f88708f6b 0x5343bb48718aa6 0x1ed45c2883c92c3) (w 0x34ac4b089330c9e 0x10fc49882c50c9e 0x218c4a38b910596 0x23a61a388e88f6b)))))) (q (q (q (q (q (w 0x10fc498876f0f69 0x206a21fc8630596 0x12846ba47b58e86 0x244c47f8d40928f) (w 0x1a2423786a2931f 0x26b61a38a6a9323 0x274e00280b11105 0x27a667086090d19)) (q (w 0x27b621f84470839 0x27f64f684731109 0x27b44fe89311ad1 0x1a4162843f0596) (w 0xb2c4fe8931029a 0x22442db49ed93da 0x1072448c45908b6 0xb2c22388631262))) (q (q (w 0x2c44724a25887e 0x20b6223882c91cb 0x2062517cd2b1229 0x245c51289ed105a) (w 0x10fe157843f13fa 0x20b62db84bb0ae1 0x193a4f6cb270ca9 0x1af24fec655122a)) (q (w 0x201435f46bd80d2 0x266e399899a944b 0x229a51dcd2b0901 0x111c20e87910426) (w 0x245c21d81010d82 0x10fc1ea88cd090e 0x24c45128960914f 0x245c16586c1114e)))) (q (q (q (w 0x2334243845d069a 0x193a453c43f07aa 0x103422389619476 0x233424388a7084e) (w 0x127221fc069087e 0x28961d088a782ba 0x1b32535c2f708c1 0x2b4c32746cd80d2)) (q (w 0x1a2429786a294fb 0x2a6e1098ca4952b 0x2a8605e80dd0215 0x1b5248ec91d0c95) (w 0x16843364aa58622 0x20b641684069573 0x117a362c6c50ca1 0x18c222fc2cb0e96))) (q (q (w 0x216a0a3c61b028e 0x303432a4ae188e6 0x1a0447a868295e3 0x200c3fa4b138cf2) (w 0x1c046b44803904a 0x116c4bf82e2964f 0x13dc33e4bd988b2 0x10ea5f7c6790c1a)) (q (w 0x2fd648b83d51226 0xa94600c23115c5 0x49c09785d919ce 0x213426b86491817) (w 0x31245974c1d8f9e 0x30960b48d4c9843 0x84c6128c0b10f5 0x50c2238c1d02ae))))) (q (q (q (q (w 0x25bc5044c1d97b2 0x10fc1658c1c9413 0x1d7c0b74c1d88be 0x28240d582310602) (w 0x3072615c2a50546 0x307622f8bd9131e 0x268c4748a4f0aa1 0x293e07089689347)) (q (w 0x268c153804f0e0e 0x2fbc080884d09ae 0x111c3e78165010a 0x50c19a843f0596) (w 0x2f640968127025e 0x50c3e9412d88be 0xb8c1e78d7e866b 0x193a19ac33511d2))) (q (q (w 0x120e1be80690906 0xf3c6108cc50aa2 0x23a461282e302de 0x111c19a823116b2) (w 0x1dd45ec81270286 0x55c43d89b302ae 0x10fc1658447025a 0x245c093812f0286)) (q (w 0x307422f8bd9131e 0xb2c6158648825b 0x117c093812f087e 0x80c46e8610866b) (w 0x2fbc15281a503c6 0x191461e840d088e 0xcd43ba8645158a 0x11741a38bf502ae)))) (q (q (q (w 0x10fc165812d07aa 0x2f64093812f0286 0x10fc324412788be 0x1a8c3aa88f6825b) (w 0x181a3aac689066b 0x1d5432589a389ee 0x1a430c47558e92 0xa9460082a28c33)) (q (w 0x1d2c22387549803 0x6dc5494c1d8596 0x3940718009101e 0x8dc0c18b0b04d2) (w 0xb2c0968c1d1843 0xb2c3a587cf1226 0x28d60c28a34983b 0xa3400483bf0ae9))) (q (q (w 0x30ae0bc8a6712ea 0xaec15c85ef02de 0x210c5ae872b1412 0x28d43958a090576) (w 0x4b460e8c498426 0x2e4260ec2cb08be 0x1d2c0968c1d1892 0x2fba60ec2cb08be)) (q (w 0x2faa5f7c44717b2 0x173410182ab1436 0x30f44d18ac50c1e 0x30f432787550bfe) (w 0x1f3c48987750c8a 0x10fc2238bef15c2 0x21ea2e6cc1d08be 0x307416584471266))))))) (q (q (q (q (q (q (w 0x21ee21f845f17b2 0x21ec48986c1131d 0x23b243dc45f17b2 0x266c32249338e0e) (w 0x1ed24cdc0690eea 0x20923dacc1d0eea 0x315a50dc18701ce 0x2fbe5f589b30092)) (q (w 0x242c10b819f0135 0x4d415d82a902de 0x286c5f7812b0572 0x117c16587b5046e) (w 0x21ec2e68c1d024e 0x11741a38bf48b9b 0x242e4c783d5084e 0x173643d8ae10b9a))) (q (q (w 0x6645c8819f0f49 0xaec47682a902de 0x286c5f7812b0572 0xb2c32487b5046e) (w 0x30745ec85cd024e 0x2f64485843f08be 0x26b422e412788be 0xb2c37b874b122e)) (q (w 0x13da2e6c1270956 0x23a4109860d02aa 0x19e43a5845d0cfa 0x12ac37b843f088e) (w 0x23a227bc2cb024e 0x2994239845d168a 0x12ac37b84f70bb2 0x13de2e682cb024e)))) (q (q (q (w 0x26cc52d8c030545 0x2b3c2db812f02b2 0x28a41cf84dd0e52 0x1836239845b083e) (w 0x1752308c6c90c21 0x20f22eac0690d16 0x21343278b6b0d16 0x4b4306845d068e)) (q (w 0x12ac37b845f0b9a 0x13dc3ba82cb024e 0x21ac2d8884c89ef 0x183422e834709ee) (w 0x1bdc22f85cd025a 0x49e16581270956 0x1a8227bc4210939 0x251c47a45cd9572))) (q (q (w 0x1a0434185630766 0xa8a306c4470cf2 0x2e2c27547299182 0x614203829b002a) (w 0x315c50447b58602 0x281c3fd487b92de 0xa8403b81a51722 0xa6c2b784eb1716)) (q (w 0x128443d81850f6a 0x1d565c887548f6b 0x1d541078a351855 0xae415d85ef02de) (w 0x192c61084470f6a 0x284c51a47b58c1a 0x30aa3fdc1850536 0xaec2f7816f041e))))) (q (q (q (q (w 0x1ed43fd887b0572 0x111c3068c210eaa 0x1bdc4a2886c8eab 0x17fa3aac5d90eaa) (w 0xcd469589151a5a 0x1dd408089e91336 0x1ed61fd8824866b 0x17bc0b78c4702fa)) (q (w 0x286c5f782b90576 0x1d5422388cd066a 0x49c306874b122e 0xcd6165843f08be) (w 0x257c2b289511451 0x116422d841f1122 0xe423745ef88e6 0x129c2fd85e90352))) (q (q (w 0x144c15a884509ea 0x1a0434183290f86 0x77c25889e90cf2 0x1a8c47a86a48073) (w 0x136c57181fa8353 0x61420384cb002a 0x2ec00442b58602 0x159c57e83ff036e)) (q (w 0x5e426d88350996 0x4ac09982bb02de 0x4ce4da82b510f6 0x27a434688c909e5) (w 0x32cc0348728856b 0xecc2b78565106a 0xb5a099c4470266 0x77410581fd1722)))) (q (q (q (w 0xa6c26d816f0356 0xa6e3a4887b030a 0xa6a237c17919c9 0x5bc15d81ab17d6) (w 0xd341a789b508de 0x4cc4c583ef07ea 0x15542f780390bb2 0x6142664133888e)) (q (w 0x2b240b7429b8602 0x299414d887b0576 0x155422380390266 0x117c19a8127087e) (w 0x69415a40398596 0x54c5cd4133854a 0x1a2434786690c42 0x50c24081a8856b))) (q (q (w 0x128400481191a72 0x2692240c069081a 0x5b413c44f380d2 0x120415a44f5906a) (w 0x15bc2b3803f105a 0xa9400480e90462 0x2fbc3958a5b0546 0x132c26d82788903)) (q (w 0xc044da84070036 0x10fc2508b131436 0x13d467e45e98202 0x4042f4856f0aca) (w 0x10fc2508b131436 0xad451d81a889eb 0x120450d84f5081a 0x2c4c46681010c8a)))))) (q (q (q (q (q (w 0xcd42f780390942 0x10fc09382cb08be 0x2e82240c069088e 0xab227ac7ed158a) (w 0xaa43d287ed158a 0x159c61f819f11da 0x19144f482cb106a 0xab621f84a11626)) (q (w 0xad40d480691475 0x4ac156840d084e 0x5bc6118645025e 0x2c4c24082bb0572) (w 0x49c22f85ef0942 0xe419a8447087e 0x5fe180817e8353 0x316c08084270d79))) (q (q (w 0x1a0c33e8329122a 0x59a156c6790d02 0x6c42fd816f0322 0xa940998009094e) (w 0x12c42aa872b14b6 0x299415a87c3149e 0x4ce32f868f0d1a 0x4cc0b3ca1b17dd)) (q (w 0x4cc1558d368267 0x96a099c5ef088e 0x9dc59781918ad2 0x1c1c0d8816f056b) (w 0x1cac52d82a3054a 0x111c2f782ad14ca 0x13cc0c882a28903 0x225c4b483b301c2)))) (q (q (q (w 0x111c2f782ad0902 0x111c2f782ad02ce 0x185c3e1861482cf 0x6940228cab1886) (w 0x1c15a82a88323 0x2994499816f0322 0x22cc15d82ab0c8a 0x13220c8c2bb14ca)) (q (w 0xc040b78a7109b6 0xaec09781910006 0xd1c09981670256 0x17bc1568a65069e) (w 0x32840b7412f888e 0x59e39589328267 0x15a40c8c4f311d9 0x96c00d84070766))) (q (q (w 0xab41808a1b099a 0x22d40998167088e 0xab4532812f0202 0x2582097c4470bde) (w 0x17bc2238069081a 0x1bdc22e812f084e 0xcd42f780390352 0x49c22f843f0596)) (q (w 0x49e1c28b9e8073 0x4be01c874912b9 0x2fbc095874f0551 0x6420b3c2371616) (w 0x216c1fd87f50006 0x17ac41c83b302ce 0x117c324812f046e 0xb2c01c84ab087e))))) (q (q (q (q (w 0x1ab46a1887e8073 0xe4165874b1262 0x1d4a097c069087e 0x154a0b3c34d0682) (w 0x2453180730f9e 0x8440f981f702ee 0x2c9a0bbc68502de 0x8ec0bb80690e92)) (q (w 0xf6c62385750462 0x24c40b3845d079e 0xe416581b910c6 0x338c4454177825e) (w 0xf5444f419180d2 0x64432241a9879e 0x218c49881770cb6 0x33e20c8c2cb0072))) (q (q (w 0x200c412843b02f6 0x14340de8d7b106e 0x11741a683411896 0xe449889170352) (w 0xf6c623417b8596 0x310c645425b879e 0x1fd44128171002e 0x338c4d68c4b07f6)) (q (w 0x117c0bd8ce70c8a 0xd041a78347122e 0x96c3868c4708ba 0x8dc16580391262) (w 0x4bc0bb88630322 0x14340fe86f0825f 0x5de1a0834d11d2 0x338c3478bb10e1d)))) (q (q (q (w 0x199c561867c82f7 0x6463a486ad0cfe 0x302c0b785e10de5 0x26d42ba88350476) (w 0x262c1e783dd07b6 0xab60dc816708ba 0x7f40b988290c4d 0x9e20bbc8e902ee)) (q (w 0xf3c1ed89b5106a 0x11740bb8646856b 0x338c3a4864f056a 0x343467f816e82ef) (w 0xfbc625834d136a 0x5dc2fe898b0d82 0x117c15681010c8a 0x24c44668191122e))) (q (q (w 0xe409788630596 0xf6c40c4177887e 0xab648b845d1316 0x5ec3278a2f0ca9) (w 0x2d1c0808645034a 0xab41a6834102ce 0x10fc223819102ee 0xb2c01c8931025e)) (q (w 0x59e466874910c6 0x11741a08c4b1845 0x218c097812d04b6 0x1c1a01cc1670072) (w 0x52c303412d92ea 0x1245f5412f8c62 0xe94097414b9366 0x2dca0b3c143093a)))))))) (q (q (q (q (q (q (q (w 0x5de01c889f0352 0x5ee2cb859d0d75 0x5ec33a85910ced 0x1a4c29786b482f7) (w 0x6a613f82688323 0x121212dc06907cd 0x1a4221427f80d2 0xad6034847e855b)) (q (w 0xfb2165c06907d5 0x1a41f4433580d2 0xf9e0348444869f 0xd721adc06906b5) (w 0x1a41ac435d80d2 0xfa6034883a86b3 0x26ba1f5c06911bd 0x1a44c143ed80d2))) (q (q (w 0x2e034800a8877 0x2e9221fc0691245 0x1a449c444380d2 0x117e0348980888b) (w 0x21ba23fc06918b9 0x1a4434448180d2 0x129e03486da890b 0x812277c06909dd)) (q (w 0x1a436e420580d2 0x1a6034853e89e7 0x175c29fcafb02dd 0x15643bd45e195fa) (w 0x17a608683e68ab3 0x154445183431249 0x7dc32245ef8726 0xd7e194835e8bf7)))) (q (q (q (w 0x15b227fc4ff0c8d 0x13fc165456d88aa 0x15b6194856c8c1b 0x5ba30ac5831201) (w 0x244449a465b920a 0x197e32686530c96 0xb044518003156d 0x6400683228583)) (q (w 0x194c3b286488ceb 0x5c0c746778c96 0x1a2623886508d0b 0x7e2346c2e90595) (w 0x1a4e0c789750106 0x1ab61cc854311a1 0x1aee0f98c7903ed 0x11b6194846d0d31))) (q (q (w 0x192c32688ad0ca1 0x1b6e0dc8bfc8d7b 0x215a36ec01514f5 0x1272378c4770e62) (w 0x93c5fc46f388e6 0x14409c4729917e 0x1d9627c8afc8eab 0x2cf23bdc24f04f1)) (q (w 0xfde26985bd07ee 0x7cc57a81af095d 0xf123e7c20b146a 0x12bc26647f587a2) (w 0x1fee0c382ff12ee 0x1272401c07506f1 0x3943c348298f22 0x27c02e81608f0f))))) (q (q (q (q (w 0x11dc0738a18905b 0x274c23b84049077 0xc00380ea908b 0x21a60ec813c90c7) (w 0x2122416c82d0145 0x2d72437c8d903aa 0x11dc6a4487f8a2e 0xad620782b49117)) (q (w 0x224608586c10149 0x126a04ac0950281 0x1d4691489f8f22 0x230629485fe9147) (w 0x292464c0071779 0x233602f81390206 0xd8a46fc2c90bfd 0x14ac46f4363867e))) (q (q (w 0x23b60c086ec91bf 0x33ba485c0830fc9 0x32dc5e6491580e6 0x8d405782a8922f) (w 0x24961da83349247 0x1564498c2610969 0xed42f449398bae 0x251652a837a8bd3)) (q (w 0xb9419a494783de 0x257e2de8a1c92bb 0x1b6a4b0c1830999 0x11d42eb8b0d1972) (w 0x154425686ac8db7 0x11d42eb8b5d0a9a 0x137c0cc854c8d5b 0x7440eb80a49303)))) (q (q (q (w 0x263e19483e69307 0x266e2698999117d 0x352a4d2c341066d 0x2e640b749ad8b7a) (w 0x8345438a3e935f 0x28261be893493a7 0x284e12588351ad5 0x1f5417188d91185)) (q (w 0x2bec4ce438f871e 0x287626f89ea9433 0x28be003804d1629 0x17fa51dcb730781) (w 0x14b43514a4f97da 0x141c19f88d094ab 0x298e1068ada94b7 0x29ee45d83110985))) (q (q (w 0xbc0848a29093d 0x31d2543c05d014a 0x327c5224ab7822e 0x1b6c02385d10fca) (w 0x11d42548a210bc6 0x1e6452d45d18372 0x29160d78cec8db7 0x17fa55cc5d715d9)) (q (w 0x12e463a4ac380ca 0x11b6236835a959f 0x7fa343cb7d0d0d 0x301a0ffc5d7035e) (w 0x1542570cc130462 0x16ec4d94ae3872e 0x2c4e37f85fe95db 0x28a58ac54916bd)))))) (q (q (q (q (q (w 0x3462593c0770046 0x28a44b94b2f88b6 0x1ec23c49739512 0x17c1ce80a496bf) (w 0x2dce05e8138873b 0x19c2068c3dd01a1 0x26d21eec6990b46 0x641824699927a)) (q (w 0x1dee3bd85b6927b 0x17fa5bec12314c5 0x2b243224b998a56 0x327c56782a29737) (w 0x7ca567c5bb0462 0x2892342c1f70d0a 0x61465b4a258862 0x154c1b384c69743))) (q (q (w 0xd942a94ba583f2 0xc4449e45e58bca 0x5e468f81f9098e 0x5644b94bb189ae) (w 0x2ef622a85c492e7 0x17fa500ca0106f1 0x8c45804bd98a62 0x12aa4dfc9bf0b76)) (q (w 0x1bba580c2a10372 0x20fc49e46ef8a6a 0x5bc5c7875f03f2 0x79c1038a9e927b) (w 0x66414341e783ca 0x2a7e15785c6840f 0xddc1bc83130bf9 0x2fd625485e28627)))) (q (q (q (w 0x11cc454841f02ed 0x300e2eb8c7097fb 0x1daa603c9e90bfd 0x115431f4c0b9556) (w 0x307616386468c7f 0x308603287670bfd 0x1dda4acc9590cad 0xbe42634c2b8b3a)) (q (w 0x131e1088a6685f3 0xe3a624c5990cad 0x624265438f8a2a 0x273e05789ce98af) (w 0x2d6a62dc3d3027d 0x21041d34b5b82ae 0x7dc0c986ec9083 0x11c1b14c5d8372))) (q (q (w 0x31c608b813686c7 0xdd204ac0990129 0xa1c5ae409989fa 0x1e46360879098f3) (w 0x17fa645c1150bfd 0x1943288c919892 0x18b45a181f2993f 0xa640fd4ca58456)) (q (w 0x1b1c2ff4cab8bb2 0x1b6e2eb86da9983 0x193a0edc1db0a19 0x35842ff4cc59a56) (w 0x338659a85fe99bb 0x28a4484815b1951 0x27c0e681c29953 0x2e4e19f8b92813f))))) (q (q (q (q (w 0x2b32652c1b71949 0x2e5c34d4ce58b7a 0x33a60d881dc99cf 0x1432676c9fd0c95) (w 0x29f46764cfd8662 0x11346764cff8c76 0x193a682c64f19db 0x4643aa4d0d889a)) (q (w 0x348e0a18a7d1722 0x34be0a1809b1721 0x12ba69bcd0d173d 0x34fe54887f70666) (w 0x3506080847701d5 0x27216cc2d90cad 0x29f431d81610906 0x136c0b7813300a6))) (q (q (w 0xc23a81010346 0x6f43ec8aa68347 0x1b1c64544838bae 0x11dc11580650346) (w 0x19455e41a3846e 0x11d408088e7157b 0x350c03a81a29a87 0x198c2628c8a8347)) (q (w 0x7541528cf50bee 0x6c423b85d703a2 0xde02980368cc7 0x19455d40538006) (w 0xda55dc47514fa 0x5843318abb00ea 0x1940b781330c8a 0x4040d1827104c2)))) (q (q (q (w 0x11d4001822b046e 0x1f413081fa806f 0x5ba01bc037036e 0x1f42af81a3947e) (w 0x293a331c22b036e 0x6c4256811519ca 0x132c1b2886e949f 0x5bc1308a4f09a6)) (q (w 0x191423b822b046e 0xdc331827100ca 0xd960a382d2806f 0x9c403282730266) (w 0x10c15282ab0456 0x327a331c5d7008a 0x1f642628a4f987a 0x7542a482a50bee))) (q (q (w 0x2aee0d885d703a2 0x132c28b811505b1 0xf842bd85b10a9a 0x11cc2448305078e) (w 0xc1cc839f1016 0x13c1478ce885b3 0xea453b851b00b6 0x2aec16c816100a6)) (q (w 0x6c43318223133e 0x191409980cd02de 0x9cc11a803704c2 0x16e115823704e2) (w 0x21bc2568ce5149d 0x19140b7805b0362 0x8dc1158271006e 0xdc1308ca4806f))))))) (q (q (q (q (q (q (w 0x6dc49c85e0806f 0x33611588b280b7 0x191403281470c81 0x3346508273051f) (w 0x306a01bc03700b6 0x291c01c405b8372 0x175c5e040cd8bae 0xea60c18be085b3)) (q (w 0x17861be85511239 0x442331c593094d 0x56c6574111876a 0x1dd63ba85fe923b) (w 0x1a641388a9d18f1 0x2bb45f5814b17e6 0xaac15786350b76 0x1e820a5c64105a6))) (q (q (w 0x2e9c32a464180ca 0xa1c3228b5d0d33 0xaec5f581ab153a 0x24e659a816902da) (w 0x293e39c84b517bd 0xb0c527814b0c89 0x16ec32080651272 0x52e59a823702da)) (q (w 0x30c44d984ab156d 0x16ec1f186390576 0x2092161cb35046e 0x2fbc0c3828101be) (w 0xb0c0a586430576 0x2cd42dd86410b2a 0x9e20a5c16902da 0x5b466d88ff085a)))) (q (q (q (w 0x31dc43742c382d2 0x168c0a58646885b 0x18e60ad80a28297 0x190e2ca8c230cb1) (w 0x24e60ca87b702dd 0x19240a58643197d 0xc5558b028297 0x1942321c18315ea)) (q (w 0x18ec5cf49b38b3e 0x47c50188c494ef 0x5bc0ba8a4c9407 0xdec19f8378949b) (w 0xefc072840a956f 0x5c69d40e585f6 0x248c0e589ce9577 0x253c39f84429247))) (q (q (w 0x20ac0e589389783 0x8dc1348aed0b76 0x2bb620785aa9273 0x18223b0c8030ec1) (w 0x16f451c460986aa 0x2c6e2de8b1a9473 0xb6260dc1b319c9 0xb3c37742d9819a)) (q (w 0x2cbe0ad8b2e8ddf 0x21ea38ac5270e29 0x16ec5f7487b8b76 0x30062dd8c0097df) (w 0x29aa248c2df0921 0x2d2402d4a6b85ba 0x2d2623a8d4080b7 0x2f5a029c16900a5))))) (q (q (q (q (w 0x14d43eb4bd785be 0xb1616287028faf 0x2112381c04b145d 0x11cc5ca48458172) (w 0x1a362cf868c945f 0x1d825cacd0109e9 0x11cc41147618006 0xb26164870e9047)) (q (w 0x206a354c2df0d51 0x14bc3bb470f80ca 0x24ce2dd893298f3 0x2ec2466c1571199) (w 0xb7c4204bb18422 0x153425e850a9083 0x145c51f8047168e 0x327e10681af03e6))) (q (q (w 0x81238ac5930e29 0xb3c3eb42058b4a 0x16960588844859f 0xb22242c52b0909) (w 0xe8c35442c98a56 0x1aa617088408747 0x5da3ebc2fb18f9 0x11d4501484188e6)) (q (w 0x280e0ab8a86908b 0x1ea22f7c4750bdd 0x1ea65ae88490586 0x42a543c07f18a1) (w 0x1002628c05f0dae 0x159446b4c7d8aca 0x32be39f8ac2994b 0x28fc3224cbf88e6)))) (q (q (q (w 0x205c0868c4e99cb 0x14042664c4f87ce 0x1a36346865099d3 0x1932572cae50ca5) (w 0x192267ac6510b3e 0x12c5da4d3b8512 0x350e02180529a83 0x29b2393c2030e4d)) (q (w 0x357c2ff4d4582ca 0x11dc31d86769a93 0x287c32c467788e6 0x352e46e864e943f) (w 0x193c31881490c81 0x1f7462e414988e6 0x7dc3a3862e9a9b 0x240dd87dd0eae))) (q (q (w 0xfe41dc829b0daa 0x175c6ab84a9077e 0x35366a68b0c8e8f 0x2d340b784d714a5) (w 0x31045114d698bae 0x2fdc0d7805b17ea 0x12a46b485d702de 0x1d963b2854c9883)) (q (w 0x8342a88bb50a19 0x327e28b81af193e 0x2c326b4c2111849 0x148c4684d6b8906) (w 0x1f7431781f69ae3 0x154422b854a9ae7 0x115e560851514b6 0x5222a5c4770eb5)))))) (q (q (q (q (q (w 0x23843244d758202 0x51a6bcc61b0c9e 0x193a6bdc1430276 0x35fe30d8a1f943e) (w 0x175c2f187d915ad 0x1940a685fe9b03 0x360e2eb89df0a96 0x9bc4ba8b43177d)) (q (w 0x277c2f581830012 0x11cc080829b0bae 0x68413d4b439b06 0x23cc5a18aef098a) (w 0x2d0e6c185d713be 0x48408e803d0281 0x476433813a807b 0x34ac23989df1afd))) (q (q (w 0x11cc32785d71686 0x1d263a4883c90cf 0x5e44efc1330291 0x1c1c1fc84cd1516) (w 0x8dc43385d710da 0x294c0ce812c9687 0x16bc203412d82f2 0x277c3834d838ae2)) (q (w 0x2d924efcb43116a 0x342c48a8b43806a 0x130c38383ff0266 0x109c4a884730202) (w 0x15c42d888b502de 0x2d0a1ffc5d713be 0x1c1c09989150efe 0x109c0b783ff07f6)))) (q (q (q (w 0x40443388b512a2 0x15621ffc47313be 0x5bc239810115de 0x4b41ff89df0e0e) (w 0x4b623989df0202 0x360c1d98d0d102d 0x191c19482590e86 0x5c400d864b129e)) (q (w 0xc0403284c3099a 0x175c1118237025a 0x253a096c47308ee 0x2ae4086864b131e) (w 0x11dc2eb85790766 0x130c266819702de 0x175c096857907f2 0xffe4778648825b))) (q (q (w 0x3434651477f9722 0x15cc2bd84d3129e 0x175c2bc83f90986 0x263e2eb8a2308e6) (w 0x50c4738d430239 0x8f413084cc93bf 0x4b44c783f9077e 0x2d0e2d884c495df)) (q (w 0x2d0a5b2cd830985 0x163c2eb857104c2 0x2bbc2b8898f10ce 0x175c5b24d0b8bae) (w 0x350e09f814896cb 0x47409f81571215 0x11dc13c8cff00c6 0x242e0c480cd08e6))))) (q (q (q (q (w 0x242a5fac1af17e9 0x1e160c484bf0f0a 0x2d0a485c1431a09 0x5bc1718b650f0a) (w 0x2c443688b512a2 0x1400384b90156 0x2bbc2b88d0b14fe 0x219c2eb812d131e)) (q (w 0x17c61a88d0825b 0x254623b864a8f0b 0x11cc4a88d0d13f9 0x5bc0d78684931f) (w 0x11cc662898e93fb 0xd441a2850695df 0x2e444c74b438bae 0x18bc143820f16cb))) (q (q (w 0x15e2685c5d708e6 0x2bba6c1c3bf0b4a 0x4b468589fd04ee 0x11cc66286989a17) (w 0x342c32284730202 0x4fc31d86cc9a17 0x193c6b88d2b1686 0x4040d98297019e)) (q (w 0x120c6b585e311aa 0x163c4368c8f077e 0x11dc2eb8d0b1446 0x1b362398867019a) (w 0x178c38681b31165 0x2e52241c48310d6 0x1f7409f81611886 0x6fc15e8b430fb2)))) (q (q (q (w 0x191406686db1ae2 0x120c2398101019e 0x219c36685d70bd6 0x2e52459c1a508ee) (w 0x23440b082dd10ba 0x73c090813f14b6 0x7240e581b5039a 0x3340d288b302d2)) (q (w 0x11cc08080cf0c8a 0x1b342eb85eb0906 0x350a0b0c47710ce 0x14243ec804103b2) (w 0x5845e985e30a1e 0x33423b8101019e 0x175c2f5847310ce 0x1f6409041618d9a))) (q (q (w 0x7fe0ff82bc8907 0x4740b28785027d 0x33423980cf0292 0x175c2f5848310ce) (w 0x58423b8d6b03fe 0x35cc2f147858d9a 0x1e14137816f035e 0x11dc2eb86cd02c2)) (q (w 0x21ac138858e82c3 0x23546138a768d9b 0xdf401083fb0af2 0x62c695808502ca) (w 0xbdc32783a30646 0x33c171898b0056 0x40409680cd000a 0x178c0df86cd08e6))))))))) (q (q (q (q (q (q (q (q (w 0x145c0b784df10ce 0x5842eb845711a2 0x8ec2bc402b88ee 0x34ac30c418b877e) (w 0xbdc1f7864f0746 0x2401582e310da 0x219c2f181bf0316 0x115c468851702de)) (q (w 0x11cc08084770bae 0xaf46a1402b82c2 0x3340de803f037f 0x40400380cf0fb2) (w 0x145c433802b08e6 0x11dc2eb845711a2 0x21d40df46cd82c2 0x1c06787d9019a))) (q (q (w 0x145c43384730202 0x58423b845711a2 0x175c366850f0082 0xd6c4a841bf8056) (w 0xdf423b8ac50a96 0xfbc1fc83a30066 0x138423981010c8a 0x145c0b7886705c6)) (q (w 0x58423b845711a2 0x175c366850f064a 0x1e0a019c02b0006 0x21b44c584070332) (w 0x13840df80e90066 0xac001800705c6 0x4b443384730202 0x115c468851702de)))) (q (q (q (w 0xae23b81610bae 0x146898d3914ed 0x7e4041806702ca 0xdf45b4864f0376) (w 0x33140ff8afd032a 0x323c2c782771992 0x3534108886708e6 0x234428b816f0056)) (q (w 0x175c23b816108ae 0x239c30c864e8067 0x9c4004826f00ee 0x7e42af85eb08e6) (w 0xac108803302ea 0x115c468851702de 0xae0b084770bae 0xce0b481990f59))) (q (q (w 0x9bc3278d2b1a09 0x50c01e8d7a82c3 0x7fe3da8838837f 0x175c1fd82630af1) (w 0x11dc019816088af 0x3412019c02b08e6 0x1386004816193be 0x344c30cc90b0239)) (q (w 0x11cc066847709c2 0x175c2f58867019e 0x21b40b7827319fe 0x175c433847308ee) (w 0x19da270c1ff0066 0x2409080771a8a 0x334239897503f2 0x2943e5813e8d9b))))) (q (q (q (q (w 0x84042867700ba 0x19406684771a26 0x240b086768f07 0x33c0b786cd0f06) (w 0x9cc19082dd0636 0x33423b85b71032 0x11cc015812d10ce 0xfbc01985d70bd6)) (q (w 0x7fc270824107f2 0xc8c374416184d2 0x73400683ad0483 0xcec0048077038a) (w 0x25d40fc81f3175e 0x58414084e50202 0x11dc27083ef07f2 0x4b443380cd08e6))) (q (q (w 0xcc2eb85eb0056 0x2ebc080416183fe 0x19da190c2810f16 0x3342398165023a) (w 0x4743e8803c875b 0x336c5c881650cee 0x5bc1908273019e 0x4b443380cd02c2)) (q (w 0x175c2f584730056 0x5860ff803300ca 0x6fc190c06505ad 0x7440fe80cd019e) (w 0xfe60218120837f 0x404270c20b0efd 0x5840fe816f037e 0x175c2f5886708e6)))) (q (q (q (w 0x29b20b0c1ff0066 0x15c03181650242 0x115c0b0406380ba 0x1f240d681fa82c3) (w 0x99c1fd8578837f 0x9cc2c741ff8bae 0x15ca272c86708af 0x524272826184c2)) (q (w 0x982272c1610bae 0x219c22b81610bae 0x4741fc87e484c3 0x6b409044578282) (w 0x82c3f281f7027e 0x115c0b28b3900c6 0x186222bc0630302 0x63468983ad19b6))) (q (q (w 0x33423b816f08ae 0xcc239802b025a 0x98406784e502c2 0xae2eb85eb10ce) (w 0x7440ec878b1a09 0x115c0c68d13027e 0x193c695816f00c6 0x139413080cf0056)) (q (w 0x219c066847308ee 0xcc2eb85eb025a 0x1534682402b82c2 0x73c0e481cd1a5e) (w 0x245f58abb0022 0x18e0b781330576 0x46c5f984b50319 0x163c0b785b100c6)))))) (q (q (q (q (q (w 0xac43582371272 0x17ac019816103fe 0x219c23984770bae 0xe1469b402b825a) (w 0x1400380828067 0x29d20b0c0cf00c7 0x152c3a4418d9a1a 0x9862d0865083ff)) (q (w 0x4b401581ff0c8e 0x29f2015c4730c9e 0x1d32096c143027a 0x23d42f841ff8bae) (w 0xca1c2cd2d0e66 0xce105864f1722 0x11dc56d8a6302de 0xeb62eb816f08e6))) (q (q (w 0x11cc080823704f1 0xe142ff43ad875a 0x2454093864e870b 0x1f940f980170012) (w 0x8ec23b81490202 0x29f431d8a79051a 0x11cc0b783ad0576 0x153458a8d7488af)) (q (w 0xa3425584570aa2 0xeb415d81d914f2 0x115e239802b02de 0x115c25489fd1ae9) (w 0x8dc1d682bb14f2 0xeb6015816f08e6 0x163c20384270291 0xb741708575060e)))) (q (q (q (w 0x2419b8bdf077e 0xaec3cb8bf30096 0x175c0d984a90542 0x5bc1d68ab908ee) (w 0x21543bd44578056 0xa841d78101050e 0x134c43782c316fa 0x11dc4c785d70246)) (q (w 0x12ac0b783ad08e6 0x33ba161c02b08ae 0x34ac5c8810100ee 0x163a272cab9192e) (w 0x13042ba840707ae 0x46c5ef81f3077e 0x12d415082bb03a2 0x2ae401585d70356))) (q (q (w 0xf5c0808d7e87af 0xeb423984e50586 0xac22b84ab02de 0x35d2161c4730c9e) (w 0xb0c50d872b149e 0xeb455c84730bae 0xac22b84ab02de 0xfbc20d89028587)) (q (w 0x34344d143ad8bae 0x12a44fe43d78c96 0x199c2d0867e88af 0x139644a8630896b) (w 0x193a270c1fd09c1 0x110409e43d787ae 0x11060ab805d14be 0x11042f5c6410c61))))) (q (q (q (q (w 0x138425583d7146a 0x29f451a84408be3 0x12ac06685f11722 0x5bc161810109c2) (w 0x110623b84730056 0x4721c2c0650709 0x37407d80f7125a 0x109c2db8565080e)) (q (w 0x404161802b019a 0x13042a6838508e6 0x76415f81f3097a 0x12ac27084410396) (w 0x5bc250854b08ee 0x11cc08082c30056 0x115c64f803281ef 0x11dc2eb810101ee))) (q (q (w 0xce015816f08e6 0xb0c07bc4731af1 0x14442f040338066 0x23bc54f8b9f03fa) (w 0xf5a15fcd0d0c92 0x7340e58077025a 0x13844ba81f30012 0x1ce40df823907f2)) (q (w 0x33423b84a90306 0x6fe07184730202 0x163c1d682df1105 0xefc11c857504e6) (w 0x6fc07184770bae 0x5bc161803301ee 0x82c40643858056 0x19541048606875b)))) (q (q (q (w 0x327c5c88bf08413 0x3dc08081bf0956 0x5bc23982c30066 0x11062eb84770056) (w 0x82c1d68bcb03e5 0x12ac0d782390882 0x3dc2398101037e 0xb0c015803302de)) (q (w 0x241d6844088af 0x40422b8b0b070a 0x3dc0df84ab08e6 0xac0b782c30066) (w 0x33cc41b86d88067 0x2a8207bc03302ea 0x152c2ff41758dae 0x2e142ff41bf80ca))) (q (q (w 0x152c107880d01ee 0x2d9207bc0650066 0x1d4207bc0f708e6 0x13e465342c38332) (w 0x6fa1c2c2110c5a 0x3dc1c284a90e02 0x1d920dfc02b0066 0xcc108802b09be)) (q (w 0x342207bc0f7037e 0x3dc2398101198a 0x331426f8d7e837f 0xcc23980f70202) (w 0xeb66628d7e870b 0x6fc1be838513d5 0x40457741bf8066 0x6fc23980f7070b))))))) (q (q (q (q (q (q (w 0x192c427894e81ef 0x11dc57e81bf834a 0x12ac01984a10a96 0x11cc1c2802b01ee) (w 0x343410b89a2870b 0x404662864f184a 0xac25583851ad2 0x192c239803301ee)) (q (w 0x2e3c5aa402b88ee 0x3142019c1690956 0xae443d81410046 0x31c2398101019a) (w 0xaa07bc1570056 0x1ddc3244385849e 0x7f453e83fe8883 0x92c0ff445788e6))) (q (q (w 0x8c41c28575077e 0x7fe01585d708ae 0x49a05dc0dd0175 0xac0b58477144e) (w 0x340fc4127965a 0xfec08581270022 0x90c126857507de 0xac2eb863b049e)) (q (w 0x58c0ff810114fa 0x6fc0fb412788e6 0x12ac51a800900e6 0x13e43c58cec837f) (w 0x5ac23b87470d0a 0x40453e8b2d0056 0x27ca1c2c47303fe 0xfbe01585d7077e)))) (q (q (q (w 0x152c23b8385037d 0x49c0ff84730202 0x90c2b9412787de 0x175c0158127037f) (w 0x49c25081be824f 0xac13a85d70056 0x18d2093c02b049e 0x5220dfc2af056e)) (q (w 0xfe409f4127824e 0xf409d403b8076 0xf40a182be807b 0x8c412382450466) (w 0x49c596847308ee 0x194a0a4c0cd0056 0x128450385ff170a 0x6e453a41ff94ca))) (q (q (w 0x6940ff8d7f0202 0xae415182a1021a 0x175c3258d0d057e 0x152c239847700ca) (w 0x5240158127165a 0x524127857483ff 0xf20a4c5d70056 0xfec1df80f70496)) (q (w 0x2e4466280c70292 0x11cc09381ff0286 0xeb2066c02b019a 0x334136847304d6) (w 0x245c0fd402b8056 0x141c54e850e819b 0xf543608a0c81ef 0x5260df82d2824f))))) (q (q (q (q (w 0x3da0ffc37f0d05 0x3322122c4a9116a 0x161c4a942bf8422 0x1aaa1c2c0f706ff) (w 0x20021d6c68f08e2 0xfbe17787d51b16 0x2ca461086f503e5 0x9bc0ca81a10e86)) (q (w 0xa0c0b481df04ee 0x110c32a43fb8566 0x137e606863088af 0x111c4eb82770cb1) (w 0xce4408881a89c3 0x361405585ad165e 0x45c00380650546 0x152e002814710f6))) (q (q (w 0x24742b2c3e90cb1 0x30c09d458780ca 0x20443b8858708b2 0x152c2eb89090672) (w 0x51c08b887b0cae 0x30e0a18005000e 0x1cac0b887e912bd 0x2e1403b81f30c8e)) (q (w 0x77c3f086f50ea2 0x32ca2a5c28300ca 0x9c439b4587832a 0x1dc4561874b0e7e) (w 0x161c57381f900f6 0xae465982b30a96 0x32a22a5ccc5028e 0x281a2c3cc8d0742)))) (q (q (q (w 0x11d456c864b034a 0x2cdc532877d0b0e 0x17c625586510ca6 0x28c1d286630ca9) (w 0x1dc03281430022 0x1dc2f8865903f2 0x19440a180c30012 0x46662854b12de)) (q (w 0x2ee400885bb1921 0x3312008c0650ca2 0x28d43c080090186 0x30a008c54b0022) (w 0x4da061ccc50a96 0x6dc028829f048e 0x16b42ff45f18232 0x1d9c032822b0462))) (q (q (w 0x186600882b30426 0x17fc2d68b0b1ac1 0x308c39f462d80ca 0x11cc5f188f70e6e) (w 0x1864316885b00ca 0x331406185f10012 0x84c10582b30ece 0x152c0a186530022)) (q (w 0x16b40b882588023 0x8ac1188c130c8e 0x45c15080090446 0x28e42de89710566) (w 0x77c00886f517ba 0x51c2a5828300ca 0x26943cb8a808023 0x260c084849f08aa)))))) (q (q (q (q (q (w 0x2c415440c38556 0x42c34f80dd0e6a 0x2cfc046842b017e 0x1ec63686550186) (w 0x1e0459b8cef000a 0x2360b781d90356 0x10cc1e587890c99 0x275c2b186590eba)) (q (w 0x31fc32b8653088e 0x175c2dd85bd0c96 0x2cdc677808d00f6 0x4453e863102de) (w 0x156a046c2ab0286 0x17f205fc657088e 0x20446378c7f144a 0x92c04640c388ea))) (q (q (w 0x19543ed8c6c811b 0x194c15b84550f86 0x29f4318808d17ba 0x440b583fa811b) (w 0xadc572865484b3 0x1bd42de8afa8797 0x84c14181df0796 0x964318808d0566)) (q (w 0x24570862e811b 0x29a410982b30542 0x1bd45ee85bd12e2 0x110a1e5c28303be) (w 0x19411582310b5a 0x32cc1e58c2087f7 0x1d0a215c08d04b2 0x2421588db188a)))) (q (q (q (w 0x19541fd82a3022e 0x32cc4b783cb0ca6 0x44046816d04b2 0xe941cb818c87f7) (w 0x84c086872b164e 0x440a183fb0f6e 0x9640468cb30796 0x298c58c851c831b)) (q (w 0x6ac02e81dd1622 0x25bc0c682b302de 0x96465983cb0286 0x2f4638418d811a) (w 0x5bc59b805d07f7 0x328a215ccb30566 0x9d438787bf15c6 0x297413588430b5a))) (q (q (w 0x34342dd86570ca6 0x4ea28ec16d1806 0x7dc085829d0d82 0x1dc0118b271682) (w 0x31c1e5851d0012 0x9d432c451d8be2 0x147410989ed1286 0x300c32b8d0d0856)) (q (w 0x441e5818d0b76 0x9640468cb30286 0x1dc01189b68023 0x2cfc1d286a8811b) (w 0x24245178807072a 0x191c2d08ac2831b 0x13fc5e842598ca2 0xf2e2068433083e))))) (q (q (q (q (w 0x35bc215cbb90bfd 0x7f403587df0c8a 0x22c41a088e906ee 0x16842eb8065092e) (w 0xf2e32383cb0ca2 0x195c12c85b91771 0x10aa1e5c3cb04b3 0x89444a442b80ca)) (q (w 0x18c421585bd0c92 0x9642aa89971456 0x191c2d083cb1016 0x21c212cc6510bae) (w 0x166456143cb968a 0xb022a5c6510a3b 0x175c392849b083e 0x18665dc854a8be3))) (q (q (w 0x50c03287cd0aa1 0x16ec32482af0be2 0x1ff2316c6190cae 0x26241e7846911ca) (w 0x17bc0b788a90a36 0x19243168aa3171a 0x186432b85bb04da 0x12ac2eb85f10286)) (q (w 0xb744f3425984b2 0xfdc0f6821888d3 0x134c5518649167a 0x126c1bb8143011e) (w 0x2364437884313c2 0x11a412c884909a6 0x16ec1ff408f8bae 0x126c12e8143095e)))) (q (q (q (w 0x7f442184971152 0x175c42488d910de 0x33d42ff41ed811e 0x11a603288a904b3) (w 0x1dc403281ed04b1 0x213426e8bfd011e 0x23c3b881ed08d2 0x8e42d98576811f)) (q (w 0x331a0f6c5d713b6 0x27243228607034e 0x30ca234c06b179e 0x394255857903da) (w 0xac4ed8239077e 0x1914298846883db 0x179c3f94469979e 0x181c097814f1452))) (q (q (w 0x274455181f68bdf 0x181c2f787270c8a 0x194c0f684690056 0x39423486e68bdf) (w 0x107c20b814d129e 0x396015885b0c92 0xf3c08f8d8b0e59 0x17ba20bc2fb11ae)) (q (w 0xb8c0df834d168e 0x19243b082ef1452 0x1b3c08f841710b6 0x2402389c9179e) (w 0x17be01589db1076 0xddc1bc83410ff1 0x1fb22f8c11f0056 0x1f7c2dd818b1392)))))))) (q (q (q (q (q (q (q (w 0x62e03585390516 0x19542a881fd0fbd 0x12ac328806b0316 0x195404788048317) (w 0x360c2bb857b0f62 0x19145e783bf0b4a 0x62e32984ab0316 0x53420f84910bdd)) (q (w 0x1922145c5c1170a 0xac42d81ed08d2 0x105c37844698ca6 0x1d0c2d0841f0ca2) (w 0xa2e14584690c8e 0x235a20bc4910be1 0xde41c686c11026 0x105c0a682fb0fee))) (q (q (w 0xe4015828b0056 0x18c40a387a08517 0x26c42db441780ca 0x12464a7844709b2) (w 0x137e2238a2909bd 0x253c26f842f0921 0x19541458cf50e7e 0x18c42238af08517)) (q (w 0x49c4ca44919452 0x9cc1b244df89a6 0x18c415b836580ca 0x2bac31845399452) (w 0x38c44545a58cb2 0x39639f803901ca 0x216c38b826b1689 0x14c423a83930c8a)))) (q (q (q (w 0x3942ff875b1696 0x253c24885c100ca 0x28a429c85a50cae 0x3965148417088e) (w 0x16dc01c8ca513e9 0x2dac39b8743024e 0x12445b388e8824f 0x1945148631056e)) (q (w 0xf540b387a0882f 0x19423a841705c6 0x253c2488a290c62 0x19424881271036) (w 0x49e2e0894f01ca 0x105e486828b0bfd 0x39409385ad1841 0x47c39683c08923))) (q (q (w 0x235a1e0c3cf1026 0x10cc6374539883e 0x16960a1812f028e 0x2dbc1da843f0c91) (w 0x10fe31885390c9a 0x10fc32c82b11ab5 0x18c422384750782 0xf0609386571452)) (q (w 0xf0421fc7450bfd 0x49c2d680650922 0x137c05f40e581ca 0x18c415b80e5024e) (w 0x249c31840bf9452 0x195c3df8a29088e 0x22b44e0864a81cb 0x107c36085fd0c9a))))) (q (q (q (q (w 0x2fc328840d090e 0x392093c0e50cae 0x28a431882b706ca 0x194253865486cb) (w 0x2fc3288c490783 0x43e08787a28923 0x129e20f87251081 0x1c9429cc76f0bfd)) (q (w 0x194462480650b83 0x49e2488127017e 0x191437a8afb0795 0x1942de85ff0a6a) (w 0x39405f86511892 0xa0c09384950922 0x43e087864881cb 0xadc2ff8bb901ca))) (q (q (w 0x195c62483650c8e 0x1944514863100ca 0x122c44280e5817e 0xd962bd8926824f) (w 0x17c4234818b0c8d 0xd341b289010072 0x12ac04786f705c6 0x111c24a8493024e)) (q (w 0x39405f8a290c62 0x12ac0478900824f 0x23c4628538811f 0x33d4072806505c2) (w 0x23e05f8127094e 0x194047880b0b81 0x2fc09384a719ea 0x23c1c98538811f)))) (q (q (q (w 0x49c2538cf506ca 0x28a4318844700ca 0x19429c408f817e 0x23c0c5c14d024f) (w 0x320c4024365817e 0xd9423a839311a6 0x356a1b2c08f017e 0x28a431884470f72)) (q (w 0xd3447185110916 0x125405f808f100a 0x39420b808f86ca 0x11c430740bf80ca) (w 0x16b422040e58c26 0xb14329436593d2 0xf2e126810a858b 0x294c108893d0aa5))) (q (q (w 0x30f4345864509ae 0x29ba20bc16902d6 0x105c4f444918942 0x124e0238352882f) (w 0x34ca1c1c3830ca1 0x132a238cb6108e2 0x244449244958342 0x195a253cb350cae)) (q (w 0x125229ccb35126e 0x2444362449582fa 0x29a42b38d808b5b 0x44435545c18542) (w 0x44634d86b70d62 0x17be0e9809d0439 0x215a2f8cd5d0cb1 0x1b8c3968379008e)))))) (q (q (q (q (q (w 0x75c0e68bea8c1f 0x140158b0883af 0x9fc2278bac8c27 0x15544cb444f9752) (w 0x2d741a488488c5b 0xe3e170838e8c6b 0x190625485b90971 0xac1dc841b0809)) (q (w 0x23cc5198c2c8cef 0x1bba33fc3b90056 0x103c1a7468f834e 0x1ac6383895e8d57) (w 0x117a362c02b1109 0x69428685ff0b46 0xccc52041e383c6 0x15f41128ade88bf))) (q (q (w 0x28f418f82e28d9b 0xad622682b4863f 0x33c128c2510279 0x1912367c00700a2) (w 0x1fc47646d994a2 0x1945ec86448dc7 0x67c11582808dcf 0x1ba601082690046)) (q (w 0x27a1e6c3cd0215 0x1fec08a409f9ab2 0x216c3fd46ef90b6 0x154428d83388e03) (w 0xbca28dc0031132 0xbce00182dd0636 0x143c15283250bd1 0x25dc5f645e98b7a)))) (q (q (q (w 0x1bbc32280650bfe 0x32ac13447018e02 0x6043718945003a 0x1b8e001870100fe) (w 0x1c0630386c90c89 0x5ba393c6fb0bfd 0xbfc24a880f1ada 0x11d408085d70006)) (q (w 0x11d45c887008e67 0x1f4c0fc47018dc6 0x194380807f0302 0x1b8e37184751722) (w 0x1c0613481a11355 0x352239acd290bfd 0x191437c874780ca 0xe5c24a88308e93))) (q (q (w 0x1b8c3a482ff13f2 0x1d2e67386b6892b 0x1d2c66189cd0a7d 0x188c57b869d11be) (w 0x175c23a87330a06 0x34c24a879f06ea 0xbfc57989f70dd2 0x1e43228749030e)) (q (w 0xbcc27544958dc6 0x27e437c872685e7 0x304c6798a5105e6 0x1b8c03c84950302) (w 0x125613982f380ca 0x17a2281c4751059 0x1adc34d82ab0366 0x88c5d382d30222))))) (q (q (q (q (w 0x44611b8065095a 0x50c6628c87028d 0x44608886448a7f 0xce4281801306e9) (w 0x306c5ac82e10a36 0x12b4088839719b6 0x14fc03c8003046e 0x9b40b786e3092a)) (q (w 0x146a009c2f304e2 0x76428b82a10bae 0xe5c10a8ae3039e 0x12ac63a8c8a8223) (w 0x46c15d82a10366 0x1403285d71572 0x1bbc2ff45038006 0x4c08886c70a06))) (q (q (w 0x194138826d02de 0x1912009c6e305e6 0x4c4fc84d30d32 0x125417986e30a7e) (w 0x7e413682b28027 0x1e417980130302 0x2c0c0b740138dc6 0x1fc0c080030026)) (q (w 0x1fc0c081f90332 0xd0444c411184da 0x44466042f3868e 0x134c4fc449580ca) (w 0x20dc3eb89688a07 0x146e0c3800308ee 0x14fe2818b7913f1 0x9cc662811111d5)))) (q (q (q (w 0x140c32a85030a36 0x125c17988fa8bd3 0x50c16b42f388ea 0x19942a784590932) (w 0xdec03f8aa9043a 0xe5408f83870672 0x11d4136816f05e6 0x19457b853f0bd2)) (q (w 0x27e426d82ff030e 0x140c28d80130006 0x19439a864485e7 0x32dc0d78c148a7f) (w 0x12bc4fc84db030e 0x2cd429f89f705e6 0x140c28d864d05e6 0x1e433a8d9085e7))) (q (q (w 0xb0226dc475093a 0x3302160c0030d86 0xb042ec45039366 0x16c424b84db108a) (w 0xbcc2c2811f0b66 0x140a26dc27308ea 0x16d43e4851b93c2 0xde444c8497003e)) (q (w 0x211425585710582 0xc23a82f300ca 0x141e184db0c9a 0x16d428d42c1823e) (w 0xbcc21788c51132 0x1fc08f864d08ea 0x140a28dc0650582 0x125c0af8a2909ba))))))) (q (q (q (w 0x1fc28d85b7093a 0x19408f82c100f2 0x1934139847505e6 0x320419c42c189b6) (w 0xb842148819113a 0xbcc00182c105be 0x1459242c189b6 0x1f24282889a89b7)) (q (w 0x60465b875909b6 0x137623a800300fe 0xb0417981151585 0x146e17986508a07) (w 0x191428d85350a05 0x20ea160c2c109ba 0x4c16084dd883e 0x543e242c189ba))) (q (w 0xbcc67a874689bb 0x27ea281c1110c8a 0x24ac4c589e508d2 0x20ec07382fd1012) (w 0x11a6002850308ee 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2139948428184489377798),(5,807172572689278726433099333704),(8,102816082436129),(9,963884132261617799),(20,65289410570967669760229511),(21,16309280983),(24,954875282531164297),(25,70730536107033769406750889),(27,9187482954240879911051),(28,133605495595214),(29,544750443661985150461935739019),(30,66497856892333821558685842),(41,53199119357152700186869899),(45,1058470169796796589),(49,113259563843727),(50,63),(52,4353940561485567082528),(66,113261375783055),(67,117659959230615),(70,435807790716356108556700885127),(71,132506252452040),(72,71334740848004539675189385),(74,66498631664601462463430801),(76,71637525718743957326094478),(79,579418808948415062281202778248),(93,64987511238522682488291475),(95,15101305032),(97,8301967174510170022033),(102,932341341542989970),(104,995394484165582994),(108,517961789863288857),(114,69520835334965726346870798),(118,436896998114123801),(119,63227824889926),(123,9224430507025579278504),(128,123160269013145),(135,837755300315889719),(136,9187442432839349821575),(138,133056343752823),(142,66497783078335928956305556),(143,123709286916303),(145,1121528813870096557),(147,15436726390),(150,8265132240304329556001),(151,10470162465),(153,8228090128972100378763),(162,85772108693537),(163,10470228001),(164,102265050873888),(165,65426780799008),(166,16644882551),(168,6862873421734660751393),(176,64080669308865220405493903),(179,8892344075504449716257),(186,64987289796530653948436616),(187,69521425977624183921295560),(189,136355683680375),(191,1044962121572753543),(197,16644882638),(198,8302034750494813167761),(200,1117021364273741935),(205,1121523865060343868),(209,8892141387679607881870),(212,7932924208295196278922),(223,12483526717),(235,1094477526070567053),(237,9224430493829493506189),(241,2787914410602419647446418544420743173737144334),(243,4868357717035150229519525099126798),(246,8966171580347039801491),(255,8855274878243026100282),(256,74962367014719950362878150),(258,8486502173637977514081),(259,12081045675),(260,16107307057),(270,131953275027600),(271,67103352950441143818174599),(276,8560329705974532038743),(288,39216931939441972540383522010923368584),(290,75567051298966948346937524),(296,66497598520821549844570252),(299,75264524660127114718732441),(300,126458199392318),(301,531473140380483654),(302,75264524642109967430238414),(304,15436013623),(318,16644489368),(319,53332220182560),(322,2393609092689340831520927024373787),(323,98967926169768),(324,32989308665882),(325,1094506665947668599),(327,131953073553560),(333,1040455773166362759),(342,6174621722),(344,66528171483165),(345,98967926202513),(346,66526963753040),(351,1121528812326477993),(352,1121520016166412423),(353,1058448729051619497),(354,8633432043305447055374),(355,3691380768),(356,62125561430054),(357,531473140380385302),(358,68010231737543660301041803),(359,463901001343385614),(364,1099011914909606109),(365,53199193189146297587163191),(373,26297235985448724523532298),(374,67103057766454933328691287),(377,1121523314701295751),(380,8560329705973458714759),(391,1085495067035623600),(393,8191349783555661750414),(399,1094503917571219660),(400,393248),(403,3099408829990284967942),(410,531472590289027094),(414,91817341542450),(423,531473140380483606),(428,495439944778072134),(429,495439944778072078),(430,495439944778039310),(431,495454788185014286),(433,14027415695),(434,8929305124242678300854),(441,7933036814230610911367),(447,9224493566768426270901),(449,8486011228498344157198),(450,75567051298966948011393192),(455,75264524660122166715080909),(456,116562259992721),(462,72845344589573134576918664),(463,132506252378321),(465,72845750544066088493457553),(468,8671010146774538379437),(470,72544035606954758604718094),(471,1008923428546789520),(475,34458149440711615975153682),(480,16107094119),(485,7969808679346279465096),(486,64383085141138172070232200),(491,123159127916576),(492,66498926925102680015872140),(494,1053959972763656298),(499,5503533082),(500,66528171900990),(501,60478978506807),(502,75264524642039040540368928),(503,72845971954540616827347083),(507,9261387053816064991401),(508,102264984453263),(509,56826413324833400894414988),(511,12482641952),(513,75264524655623515695136942),(523,1053959974374678639),(526,131957099561019),(533,15705358454),(534,9187573055923462873261),(538,136903761952921),(539,1008925627905581208),(541,53331682918429),(543,131955220725822),(544,12483215470),(545,64878770217022),(546,63229301284926),(551,7600761199081552543776),(555,131949315055678),(559,8670969627573507973259),(560,8191322754810400415879),(562,616566985868164852638689968280),(563,517967289367846934),(564,1121510670317576327),(565,531486884946894910),(566,70730646913560511880224782),(567,1121523314097250473),(568,8965613063615978004494),(575,64878770217019),(576,9224466509426936217626),(577,9224430507024505331858),(578,544997684231520303),(584,1022380343170654263),(585,71334740861516985543000203),(586,616566683599762412688632766582),(594,106994288989976863223627858),(595,1089997567485992982),(601,8596714223584733315142),(602,1035930181091385402),(604,1126033512673271955),(611,1085494515534741673),(616,75264561576132710787383496),(621,8929061901823173116039),(622,999913480378310791),(623,9187568552323835470024),(624,995388436650025020),(626,10469466162),(631,4353954082181329158226),(633,16644964582),(634,8855364976076042657834),(635,8302034750498034417817),(639,117659959230487),(640,138004951490731),(652,9224430495480707129514),(654,7718420583),(668,133048692392023),(669,851283145454321821),(671,16107552886),(677,15435980910),(684,8228090126223656927371),(685,136347160117308),(687,1085468127255666827),(689,58830046773327),(690,136347160264766),(694,58829174169629),(704,12214788211),(705,1121531013698519208),(707,9187491980680044454033),(722,1121520016166191137),(726,8486430081957669650519),(736,340323079457516809423017677124865271169194),(741,69520134529876093897367686),(742,1035951071812313184),(743,534854175943384603354314457224),(744,73450914551758589800177839),(745,75264487744112721683898460),(746,1053968770467283006),(749,14564352151),(750,3187015),(751,222652312666118),(752,1062962773569052753),(753,8670987650768647307402),(754,74962293151167066548863143),(755,118209782145048),(757,1277984),(758,1013429227197423769),(759,594274089530533616215502471304),(760,136349643120727),(761,9150679564477508780242),(762,549710062648836114465542234251),(763,9224462037722206527627),(765,96768432914478),(766,121510599155912),(767,7919747134),(768,8302034751047790600395),(770,123155772473377),(772,131957099716687),(774,64684246648837511576215622),(775,69823657410009292852551878),(776,1008885487811026976),(777,8966153565948462940307),(778,619045284241096699116288049320),(780,15705358451),(790,1121528812863561843),(791,9224453029973129044138),(794,1121528813870227632),(796,68009751991577410062631048),(797,15033663581),(798,7896044216647773003834),(799,128653330301021),(800,1094503917570711699),(801,571996610354788220889556443309),(813,75264598474125007253766312),(814,72845455256526777952116878),(815,1053968771004874832),(816,1121524411997741135),(817,66528037625918),(818,131953073455153),(821,126458199982199),(827,1094492921246458006),(829,9150593984536695742522),(831,75566829861465873842258054),(834,8486322025807343861928),(835,74960263522864218580918294),(836,1035875748420378638),(837,128658297176175),(838,1035876298645954582),(839,3948067134974747607087),(840,1089997567486255182),(841,569514684466392652439331405958),(842,83571004678233),(843,599232500440074650135412490374),(844,16106512416),(846,136355683942519),(847,100615582834826),(852,72543740504141109051113629),(853,4464643543925894299670),(854,616567288468599684212614488240),(855,136355684073591),(856,73450914353572713774268550),(857,7986438176),(861,8597218666330316988586),(862,1035945575864754264),(863,131956832059503),(864,14832836817),(865,8634076139426289926282),(866,16309379287),(868,3154378769),(869,3800470679781707800623),(870,4464630040823593394231),(871,4462655047742850250367179798225035),(872,8670969627573977489550),(873,8670969627573977735313),(874,1094503917638443206),(875,119311441690777),(876,1085458779393343534),(877,72544220164528519331299500),(878,1089993170043920519),(879,64874877435942),(880,9150666051479267770566),(882,119311240405195),(883,11677909099),(885,954876934080757899),(886,1058448728514674830),(888,8523368657784717566090),(889,1013428677844271264),(890,129204092354606),(891,1126033512673812693),(892,136354878636151),(893,131957100691567),(894,136351656632407),(895,136353804632183),(896,8597025012095827361942),(897,75566792864379539750813835),(898,837728357784608782),(899,1094477525801844870),(900,8302034746099316695182),(901,483376),(902,16645005524),(903,15705161846),(904,132506722082992),(905,999917328803635350),(906,544997684231585830),(907,72846414644858892733243558),(908,7785381947),(909,9224435015571264102539),(910,9187577560622870315190),(911,4161232928),(912,1044962122311065775),(913,9187564043226314105007),(914,1085491219751624864),(916,9187568552323835429075),(917,102814874558598),(918,1040449725382910154),(919,1040432131049119914),(920,999917878961627271),(922,131949314687023),(923,14362787959),(924,1040432131183337622),(925,213310893555784),(926,1117010367815278650),(927,16644751479),(928,16643973175),(929,16644489335),(930,16107815023),(931,15436005423),(935,842269349062525062),(937,1062978718233223343),(938,66496823744058005491163275),(939,1094504467595583658),(940,16779059407),(941,16309141615),(942,138001259356243),(943,1085494517078286505),(944,8191291231262276436107),(945,8523395679932775006415),(947,16108044399),(948,74962293200719305290121384),(949,1040432130981970062),(950,111612913737874),(951,15436726383),(952,15705161839),(953,128653330300989),(954,11677909102),(955,7919747131),(956,136904835711087),(957,9187523502580377649304),(960,842269899086766219),(963,8191327264458348617875),(964,999917329071677587),(966,1040432130444902538),(967,66498779238544706291048588),(968,132505983983792),(969,594278926894212714844285698190),(970,7896161342680993431751),(971,1126029113016426669),(972,131957301846188),(973,1080987070167130256),(974,1035951073422860384),(977,517946946456313882),(978,6494024117452704669832),(979,535990485245509674),(980,616567590700045578468744102033),(981,1085496168627437740),(983,16644489389),(984,63779258589276),(985,7969930299079226892424),(989,33249407921889691792883726),(990,66528171712537),(991,16643956851),(992,69521425946094037854437510),(993,62129588371516),(995,4464643553821163216951),(996,8633913992245169733770),(999,599232802376341099175820443793),(1002,132505379938511),(1004,1126029114626760843),(1006,1126029114626662539),(1007,463901001410535438),(1009,9187564039927511089312),(1010,103915594293390),(1011,8486322025257252274310),(1013,1085491220020134095),(1014,131951059410991),(1015,128648229806150),(1016,8892330559207405863110),(1017,1013428127551529110),(1018,134706416476306),(1019,1040449725315760270),(1020,968390482010407111),(1022,8191349782456284315798),(1023,8191349782456284356758),(1025,8191291231262276198539),(1026,9150670557827942711496),(1027,123709622509772),(1029,136904298930380),(1030,1058442681200550027),(1031,16644415640),(1033,121510196502728),(1034,1121529363693240532),(1035,6174687306),(1036,9187577558973267247304),(1037,128656685842494),(1038,1085491219147604166),(1039,8855495625551522644155),(1040,8486326530506415587462),(1041,8302003221998886633617),(1042,1094477526070509718),(1043,1013431976446238880),(1044,72846082666535204345479328),(1045,1094477526070542490),(1047,1013431975439237276),(1048,1117024664621293736),(1049,977398780709625990),(1050,136905573990569),(1052,1094498968359362743),(1053,972895730905047175),(1054,64878568808510),(1055,127007620407462),(1057,130307833176236),(1059,1049465170840576134),(1060,1121528813870252208),(1061,123709622419609),(1063,495454789460156458),(1064,10200817681),(1065,8523206506205483950226),(1068,1126034609567867050),(1069,16309272763),(1070,515043509127709532471063355532),(1071,1040449725315375251),(1072,126456051982451),(1073,117657945956491),(1074,999913480378343563),(1076,71636972158769917806723212),(1077,1099011914909311159),(1078,9224489063168194805970),(1079,1121528813870252205),(1081,61057026490673648194666635),(1082,8966176068551893532811),(1083,71637378225854510466957447),(1084,1085494518957400233),(1085,8965964399368870273158),(1086,7919747169),(1087,9187564045425672847533),(1088,75566534713553545852207242),(1090,16309379294),(1091,53330475188249),(1092,15033630779),(1093,1040450275608486038),(1094,9187577559523492823249),(1095,61029405622352),(1096,4482848325663525781442146834940040),(1097,837765199746654355),(1099,999917878962176135),(1100,999913480378728583),(1103,72846082666533005322223776),(1104,16442556508),(1105,62871780292669494613074056),(1106,1080981022584717456),(1107,8302034751047790174353),(1108,1121520017039089872),(1109,3959832618),(1111,6510231626),(1114,136904701657257),(1115,1080930438740762712),(1116,73450914556265487358607560),(1117,8560329705974331457736),(1118,1040455772629491847),(1119,1121530463808970968),(1120,64878769987646),(1121,71032878404550149388493005),(1123,4462655053787590042416666524139660),(1124,96768768565387),(1125,616567892008640794358029500486),(1126,4462667441652123926058495919726737),(1127,73752592536779443454320793),(1128,9224435015574619799756),(1131,1040450275608510671),(1132,1121528814205984976),(1134,6510280736),(1135,7919771695),(1136,6510043161),(1139,123155504037921),(1140,132505983885488),(1143,3959816224),(1144,1121529362552316105),(1145,1126033512673747122),(1146,62129588420687),(1147,64878367334462),(1148,128649035137103),(1150,1085496168627699916),(1151,9187573055923462799573),(1152,9224471048769685340372),(1154,9187573055923462799541),(1155,8892344075504718160017),(1158,16309420143),(1159,1085497266527518752),(1160,126457662332999),(1161,9187564044875917402320),(1162,842269349196734603),(1164,8523395679382683172999),(1165,9187573055923462873301),(1167,1022381994384711762),(1168,1085497266527494176),(1169,9224214310602019102867),(1172,8966198612941531087050),(1174,792729753094414482),(1175,126456051982423),(1176,75564763632452841478873227),(1177,73450877460084016599351430),(1178,58829241442374),(1180,1094477526070411414),(1181,75264524642109967228846280),(1183,544757697290793403921059741836),(1184,999917328870269063),(1185,66528171884636),(1186,8634076139426088599690),(1187,579423041406390436032704471178),(1188,8929224049554385174726),(1189,1085494518957547718),(1190,1085494518957662409),(1191,16309346410),(1194,132506990485703),(1195,15503081578),(1196,1062978720179503218),(1197,8191327264457341984921),(1198,896281202871910422),(1199,1058448728716075162),(1200,1040455772025577647),(1201,127008761258150),(1202,819750801304248454),(1203,8966180598543021744334),(1204,8523395679932774531207),(1205,75566792792319196463841419),(1206,1523760),(1208,1058449279075721355),(1209,1085491220153868441),(1210,96768768655499),(1211,15772401851),(1212,10805010480),(1213,1089993170044461257),(1214,842272097506017326),(1215,1085496168560730313),(1216,136905372827817),(1217,7674696810111240904840),(1218,8560329705972183711912),(1219,8929061901822569136274),(1220,9187564032779745624237),(1221,136903762043084),(1222,1121523315976560841),(1224,8634085146068742012954),(1225,1121529363693281496),(1226,9187568552323835470040),(1228,9187564045425740357849),(1229,9187577559523358728417),(1230,75566792796825545340256426),(1231,136905439715529),(1232,842273746773524627),(1234,121509860958346),(1235,1121520016703463627),(1236,75264561576132710451806408),(1237,842273747646120104),(1238,1058470170803527819),(1239,8892389088408227872910),(1240,134697758580828),(1241,15436013655),(1242,1121529911972421813),(1243,53199119357155448965939336),(1244,9224214307853508649130),(1245,9187573052624927908041),(1246,1044962122311327951),(1247,73753441109525380510212277),(1249,1058462474557808840),(1250,8670969627573507727499),(1251,932325396946477190),(1252,113809252556943),(1253,9187564044322335940742),(1255,1126003273486229651),(1256,999913480378474635),(1257,1085495065290580110),(1258,64383048328715367900954771),(1259,66528171753532),(1260,8670969628123867521163),(1262,9224493566767822184658),(1264,1085496168627699915),(1265,9187564043225576104141),(1266,8670969628123868012742),(1268,131957100494959),(1271,1094477525197996179),(1272,1126036262593773746),(1277,133055471313042),(1278,71032878224387470448255144),(1279,9150666051479267909830),(1280,67103057766500569101770919),(1281,68009751991586206961049745),(1282,491552),(1284,114906146398278),(1285,63228093325386),(1287,1121528813870399686),(1288,4058765613815044628494),(1289,1121530462130905259),(1290,74962367014719950362837190),(1291,116009685147786),(1292,9224462011331243327658),(1293,8966158069546815512711),(1294,136905372598441),(1295,136354474491929),(1296,1094503917571096746),(1298,1013431975439179921),(1300,123709890822301),(1301,8302034751047790559389),(1302,1126002723327918234),(1303,1013428127618662560),(1304,8744693553474032943246),(1305,1126033512673779925),(1306,1040428282691068039),(1307,1085463728873414798),(1308,1058449279075868826),(1309,599232500440079157037668876488),(1311,1085463729074946190),(1312,8191286724913870004363),(1313,119311374639250),(1314,1058442131310518414),(1315,16778977487),(1316,896312544523829383),(1317,9003105606938620502163),(1318,70729023460508926341406892),(1320,1085463728604979342),(1321,1044962122311000233),(1322,1053965465556934752),(1323,102816619585650),(1324,8302034753246746378385),(1325,9224435015574619824334),(1327,8117414157133615882380),(1328,70427603630808318149271692),(1331,1040428282691272873),(1333,999917328266371207),(1334,544755278406032920444406988938),(1335,517967839056322615),(1336,8191327264457341853834),(1337,83022926962826),(1340,103915862761628),(1341,8560329705974331482318),(1342,15033663521),(1343,75566829861463123251609746),(1345,69521425950599287017750662),(1346,62126366654481),(1347,932341891634372743),(1348,8892344075503443116185),(1349,8523413684433464967302),(1350,968391031765778567),(1351,75566719221537126028247210),(1352,1040455773166624934),(1353,1126002722925281450),(1354,1053965471932342368),(1355,69823804979453883109982342),(1356,9261233907786281304210),(1357,1085494517279613073),(1358,130304208887976),(1359,7248511035),(1360,65289927079803932852248712),(1361,11878752288),(1362,8966176093294126833865),(1363,8855495625550381531290),(1365,127008760782983),(1366,136900741759129),(1367,8486511180284925698087),(1368,1121528813870399654),(1369,1013431426220679325),(1370,1130528314731618442),(1371,999912930488664206),(1372,1004405533187612826),(1373,1094477526070321287),(1374,131953073455136),(1375,1121528814205796553),(1376,1126029114627170474),(1377,966766),(1378,113259361722383),(1379,4665484109443757495728421985124487),(1380,1121523315976298665),(1381,544750442702745451429784289418),(1382,9224457533572756381866),(1383,8966135555948537143477),(1384,7674566190327541407759),(1385,10469777441),(1386,1040455772226904243),(1387,56826413423925238221193362),(1389,9224218816400871252141),(1390,75564800543958136387920040),(1393,1085497266461343889),(1396,4381495701185263034733794614706310),(1398,545000433883291735),(1402,8523413693231168536710),(1403,1094503917571063974),(1404,1094503917638443174),(1405,137451504312490),(1406,11745444009),(1407,121510397894802),(1408,75566350250608711869808815),(1409,6862977020473640075402),(1410,96218610016391),(1411,1085495068646342832),(1414,8670987641421523443850),(1415,9187519004480657613007),(1416,9224218816400804126867),(1417,1117010367546769470),(1419,56826413423925238221193367),(1421,1058470170803527855),(1422,495455339819950122),(1423,98967791960234),(1424,14832705692),(1425,129205167055017),(1427,62870636662092568835793031),(1428,72846340763301508094984358),(1429,1013432525933666450),(1430,14967038048),(1431,8301958157414907936913),(1432,1040445325188653191),(1433,1040455770549117063),(1434,16241320023),(1437,96217066512527),(1438,1130531065322496166),(1439,123709286916241),(1440,96768768532615),(1441,1058470172212961421),(1442,132503232192687),(1444,8228180197664971964550),(1446,9224457533572756398253),(1447,7785422907),(1448,16711360566),(1449,14362550391),(1451,128655344132265),(1453,65289410557456870878118033),(1454,1121528814205984944),(1455,8265145765398272155791),(1456,495454788252196878),(1457,8892344075504718643412),(1460,132505379938449),(1462,616567288062721764548870283464),(1464,129204227498030),(1465,66496823744058005826723980),(1466,123151812591648),(1467,8523413692131522830515),(1469,1085491219280551951),(1471,15772475506),(1472,614090803558139179633424580776),(1473,127008761110697),(1475,15771574391),(1476,483360),(1477,128104850071694),(1478,1121528814071316649),(1480,15033565217),(1481,1126029113486319786),(1482,1080977169930641450),(1483,63227824889878),(1484,64878769848367),(1485,1121523315976249390),(1486,63227757674522),(1487,53332488618016),(1488,1040445325121503367),(1489,114906146398222),(1490,596757225156504630374375481510),(1491,7583686688),(1492,53332488683552),(1493,128106460790951),(1495,8744810635517526139046),(1496,72846304045474638944657577),(1497,9261323982526869790862),(1498,114912791191690),(1499,8523413690482456576143),(1500,15705358447),(1501,531481387388616751),(1502,7785119773),(1503,9150666051479267508390),(1504,9150679562277343862846),(1505,72543851211627149206864016),(1506,71335294344913888814252206),(1507,1103480874954039442),(1508,121504155983932),(1510,932341339932188806),(1511,113811198722191),(1513,9224453029973129003178),(1514,71032878404550149320851595),(1515,75264598469620858474914005),(1516,64878367195183),(1517,9224489053819258683506),(1518,1058449279075877039),(1520,1058442681200779430),(1521,15101321294),(1522,70729835225346106966786186),(1523,8892389116999019921579),(1524,75566719230552023475134634),(1525,1094478076094898346),(1527,8965964399369407144070),(1528,131953878761504),(1529,10470252679),(1530,601709892007997351097147957386),(1531,74962256293718160435437736),(1532,134706416476340),(1533,72540862334601025858879502),(1535,1121531011685253288),(1536,8965964399368870363290),(1538,61057653792573687728021558),(1539,1080992567254761534),(1540,62129588412476),(1541,8523413676186657964167),(1543,1080917243057528864),(1544,75564763632450092364177562),(1546,136901479989416),(1547,797195961876471822),(1548,10403111055),(1549,1085496717980688557),(1550,12214206496),(1551,486447588594638895),(1552,16108044406),(1553,16711606444),(1554,1085496168560328873),(1555,544755279439118145865691332752),(1556,1085495067438088337),(1557,63229301055543),(1559,62126568210479),(1560,8966176069101918019757),(1562,16108069005),(1563,968358042658816138),(1564,114910240563337),(1565,9187491980133442781341),(1566,128656685785135),(1567,131953275027628),(1568,5030639291597622262490015802450088),(1570,16711516313),(1571,1099011913835569335),(1573,1058458625931436205),(1574,8744693534779314937998),(1575,6936696433976229380170),(1577,9224218816401206624403),(1578,74962256293718159898493070),(1579,70126220825223339401609350),(1580,8523395675534191108231),(1581,66498779342142890883367052),(1582,1058448728514699406),(1583,932341891634380939),(1584,8523413693231168536719),(1585,70729798237268071574225031),(1586,1450043),(1587,9187573052624927580329),(1588,72846451650961772264423600),(1589,75264524655624065786445995),(1591,1013428677307007121),(1592,56826413324833400558870668),(1593,495455339820105807),(1594,9224466535823403532434),(1595,9187573055923462873297),(1596,64878367334459),(1597,8302034753247350784207),(1598,74055672591455035493900486),(1599,1013431976714248337),(1602,32989308665898),(1604,9187491980683266064544),(1607,73753441132048326315131060),(1609,1085495068646301872),(1610,851243555451494426),(1611,842258351462817825),(1612,73450914551752541345202310),(1613,9224435015573008933037),(1614,1126029113016328365),(1615,9224457533571414220973),(1616,1004405532851937419),(1622,75264524615086170910752925),(1623,16644751470),(1624,136345952133207),(1625,103916399558813),(1626,136345952116768),(1627,932341341542989959),(1628,8228094636420488208523),(1629,75564763632450092364177547),(1630,8892389111500119351435),(1631,136354543165550),(1632,1080990366084022334),(1634,15033630753),(1637,792727003308638254),(1638,614086269754220192650973413528),(1639,15704383535),(1640,100617059377294),(1641,66497856824778177679360139),(1642,113260167282749),(1643,9187573052623585460403),(1644,13825335343),(1645,1121528812594897041),(1646,133055269158974),(1647,1008919573678522415),(1648,133048289648702),(1649,126457662529583),(1650,1085462629361762350),(1652,9261355523118900535462),(1653,1121528812259319953),(1655,842269349196734606),(1656,83568722632727),(1657,824254950418817166),(1658,15436791927),(1659,1053968764628787306),(1660,100616858042521),(1661,12282331289),(1662,9224435015573210218635),(1664,131955220668463),(1665,1085481872895901865),(1667,6510215200),(1670,1835101),(1671,1116992773615968284),(1672,134702188298408),(1673,12483518599),(1674,72845418363038630533013646),(1675,8707655931444491026493),(1676,66498483964537087903039633),(1677,4787193422950786419182440184782988),(1678,66498779112442267255906444),(1679,1085494517749383337),(1680,1117025762320244814),(1681,8265132239754171080737),(1682,5071209064983266479514344653930650),(1683,75566571647576290148827274),(1684,16107036719),(1685,10201341985),(1687,8264934056631018258465),(1688,70729798237272470224715911),(1690,53332152680473),(1692,465519862336850895076083253388),(1693,102258608324634),(1694,66800715464475091397607563),(1695,73148535450834849361936523),(1696,114912791191707),(1699,842272098110193806),(1700,126451756548143),(1701,15033106464),(1702,75566534713555744942579881),(1703,14899699826),(1704,117655865139232),(1705,14362271859),(1706,1080990368768385136),(1707,1099011915513651410),(1711,15435948079),(1712,16242098295),(1713,12684984488),(1714,12685025448),(1715,842273747645841542),(1719,4787230567801684267853193982386351),(1720,75566719221539875076014252),(1723,1080990366889271354),(1726,72544220182542367950495883),(1730,75564800543959784178663558),(1731,1089989321216409735),(1732,56825306493165181198278796),(1735,62871558931738411075223692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521792 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11a41c4898b1075 0x104436486028a07 0xe5c1be861104fe 0x444322864d08d2) (w 0xb042818273198a 0x140e0ef8abd08d3 0x125228dc0e71b0d 0xbcc234851b022a)) (q (w 0x12545d38d548a37 0x2212179c2f308d2 0x7f468b449588ee 0xdcc1a182d705a6) (w 0x5bc4c5839100c2 0x2a3442d8495038e 0xbcc23b883b01ce 0x19413682710a36))) (q (q (w 0x18628181df0006 0x1e4c010809706f1 0x11dc41d80e705fa 0x1fc0c081f90222) (w 0x19f204bc4690582 0x18432241119712 0x9cc6624061812e 0x1861608061012f)) (q (w 0x32408583d50129 0x1740e8809d0722 0x9bc0b74095936e 0x29f413580950583) (w 0x50c5c880790046 0x1c14329409581be 0xdce1e983cc85e7 0x33121e6c0031a61)))) (q (q (q (w 0x2cc49c4095812a 0x8dc41c8c75016e 0xc03e85ca846f 0x125603285d488d3) (w 0x6040d5820d03e5 0x6cc2fb8d268a07 0x146e28b85bd0daa 0x4bc0a188230939)) (q (w 0x29f40a3842108e6 0x172e0a380e30a9f 0xcbc02a89d1009d 0x2a7a02ac07510ca) (w 0x15064778b9f0a82 0x136a2eac39709b9 0x2fa428445e981be 0x6e402d8bd28a13))) (q (q (w 0x126c2f684988bef 0x14f629e85c68bdb 0x1262301ca850ca9 0x54446e46238072) (w 0xc4463e894c82a3 0x26ec01588fd05c6 0x262c47f88bf05c6 0x176233ac4d30c6a)) (q (w 0x5bc10684030ac2 0x22fc4828199110a 0x109c20f88888ac3 0x195c01586750ac2) (w 0x9542d1864d0b3a 0x2a442a48a008ac3 0xb8a33ac2fb137a 0x158432c469b956e))))) (q (q (q (q (w 0x107c24e45618b2e 0x15862b082608d6f 0x5ba363c3bf1495 0xbec34d46e3943a) (w 0x1ba6126813e8d37 0x744c3829904d1 0x14046748af5000a 0x17e42bf84a48a03)) (q (w 0xcac19485df064e 0xcae1168c74864f 0x13ba252c6870c3d 0x194c3ae86570f7e) (w 0xbec4a344ef8b76 0x56c0c6457f9522 0x177e2de85f6831b 0x1c920a9c1530d91))) (q (q (w 0x20a424d45f7913e 0x1a620a80688bf3 0x135c0bc82111749 0x1b260f487aa8d0f) (w 0x1bbe00d80150dd9 0x2672393c5050bb1 0x16f442c47338b7a 0xc4c24e47498372)) (q (w 0x135c5f3474b88ea 0x1d361088bb1098e 0x25123a8c2430e71 0x1b0a3aec37b009a) (w 0x1b0e18487c1009a 0x26823b2c4d318d5 0x60c102477d8306 0x2eac1bc477f8302)))) (q (q (q (w 0x130a3c1c55303f2 0x1e1642484d306ce 0x134c4248c9314f5 0x2406d880e8f17) (w 0x1e9c23f4793838a 0x1e8609182bc8f3f 0xfba3d3c5910885 0x188c32b43ef85be)) (q (w 0x1e8c21e855c8c47 0x165c2be822513ae 0x1eb657b8656887b 0x11f61ac847d0559) (w 0x1126224844b0e75 0x195a225cd2b0c49 0x69c3334625910a 0x69e32685a307ba))) (q (q (w 0xd5430b80710759 0xeb62dd865680e3 0x16ee23a83930bed 0x195a2fbc4730d6d) (w 0x12842ab85798af2 0x12a427345578766 0x185e4b3865689cf 0x7da35bc6c50cad)) (q (w 0x27bc32b46c580c6 0x184e30986568e77 0x28b442c80b707c1 0xe463f40c5818a) (w 0x2d4c239842118de 0x29f40a3812f0286 0x196e437865a8f6b 0x1ed4032890d0bfd)))))) (q (q (q (q (q (w 0x2a2405f8c7e8f6f 0x1f163ad85fe8f73 0x50c03287b908ea 0x1edc3da8147025e) (w 0x17ae2f587b594fa 0x7da3dbc95f0c89 0x1f7437088d10a8a 0x2416f82e10376)) (q (w 0x310412482331202 0x2eac0bc84a90bae 0x35c2370c02b1932 0x80625485d70402) (w 0x2b3c60d84d702dd 0x19123e5c4a90056 0x445c847cd857e 0x33123e9c47b0fa3))) (q (q (w 0x1f4c3ebc47b0202 0x19cc10987a88fa7 0x199c30582af1812 0x168c3e983dd125e) (w 0xac3eb81550c9a 0x34aa305cd2b04e6 0x11ec5c847db84e6 0x192423f86548fbb)) (q (w 0x182c3e982130ca6 0x115a23fc7d70fba 0x182e32980650c16 0x23cc2b98cdb0b05) (w 0x1a140d288ab0446 0x182c3d48b8d0956 0x1f4c2eb87db0c92 0x11fe23f87d70fba)))) (q (q (q (w 0x2cfa2c1cb5f0201 0x175c12288190b0a 0x3472122c3a1074a 0xcdc0208b3f0096) (w 0x1e7c333439b8736 0x168c1ee81a70ce6 0x27a43228ac30c9a 0x12842558c770fca)) (q (w 0x32840648c8f007a 0x9cc41a816f0bd6 0x11cc23a858504ea 0x1c247848d0912) (w 0x1942398cdc834f 0xf7623a83a513d2 0x11d41be84730cbd 0x5413980f08c17))) (q (q (w 0x197e0318c390216 0x11cc257893b0c15 0x1e7e23a88a505be 0x246c139866b0929) (w 0x11d445284730f3e 0x2f8c238864c8f3f 0x1ab45ae8ac519c6 0x5bc64f85170c8a)) (q (w 0xdf423985d70f3e 0x11d4452827704ea 0x12b452d84948f3f 0x315a3d4c4750bae) (w 0x327419b8003060a 0x8643d4893b095e 0x15242a384750bae 0x68c239864d166a))))) (q (q (q (q (w 0x16dc2c283df0cbe 0x1e7c2a4828704e6 0xb8413a88a504ee 0x123c239847505be) (w 0x1cdc56141a3891a 0x11cc23a89e90433 0x197c6a08c9c8cbf 0x5bc0e981d1027a)) (q (w 0x205413a85eb04ee 0x122423a85d704e6 0x68c1cf848d091e 0x19cc6028c728cbf) (w 0x128411e83eb0ce2 0x1942eb89010aea 0x27a4239864d17c6 0x2b0a3cfcb2b08ea))) (q (q (w 0x11cc326879f166a 0x2ba23e9c47513d2 0x1f4c00280af0152 0x175c286848f091a) (w 0xc6c1d58349067e 0x17ac1b240a988ea 0x744054813d054a 0xa1c10e82210a1a)) (q (w 0x12242eb82750b62 0xcfc1a4819d091e 0x197c18d83ab0696 0x9cc23a81a3073e) (w 0x2b143f681e28153 0x87633085fe83c7 0x2ccc0c28be1095d 0x2a4032816f043a)))) (q (q (q (w 0x2f8c59a827704ea 0x11cc326848d102a 0x33f4603421d8346 0x19423a85d7035a) (w 0x886239864d166a 0x20c0fb81af180d 0x19423a816f0442 0x886239864d166a)) (q (w 0x884322866103c5 0xeac1a4833f043a 0x267c40a839f17c6 0xdf403284750bae) (w 0x193405481a3091a 0x9dc13a847304e6 0x11d42eb81e2843b 0x78e239864d00ca))) (q (q (w 0x19143cf806303f1 0x12a425e89e903c6 0xeac4808349067e 0x11d42eb831b0b62) (w 0x78e216837d08e6 0x11cc326806b08e1 0xd9652f88528443 0x132c11081f70fca)) (q (w 0xdf416e834b060a 0x5bc2f5848f0912 0xd9232fc47308ea 0x8840fb87e5039a) (w 0xdf432f82e3107e 0x5bc2f5848f0912 0x132c41f83048443 0x11cc23a82210312))))))) (q (q (q (q (q (q (w 0x1914562835c8443 0x132c172801903f2 0x2fea1aecbe308ea 0x5c40c28645158a) (w 0x12a44f4822106ba 0x10b45f181e314f6 0x19423a821d02de 0x9cc05481a306fa)) (q (w 0x78e13b827508e6 0x140d58b2b14fd 0x2b1432286930d0a 0x11cc2eb84ab08da) (w 0x87623a86bf17c6 0x2b14072838300e1 0x2f8c10e89fd0c8a 0xe7c239864d08ea))) (q (q (w 0x2db2038c37d02de 0x9dc0f18071133e 0x68c054827304ea 0x3dc2364071891a) (w 0x11cc2eb806b06c6 0x1d1467040a986fa 0x1c41d2806508ea 0x482072c4730c9a)) (q (w 0xef415d83f9034e 0x3241f081390282 0x1741228b3f0b0a 0x9dc0b785eb0736) (w 0x11d403880e504ea 0x1c6246848f0912 0x396246883504f2 0x1cbc3228c2f0ca9)))) (q (q (q (w 0x19415581d11426 0x7f44b641a3891a 0x4f41fc812100a6 0x123c24481a314be) (w 0xe941d0881900e2 0x68e2f5805d091a 0xaec62383d30281 0x3942f5805d0346)) (q (w 0x12242c2883502de 0x39659f848d091e 0x2b1432684710c95 0x6d409041a399c6) (w 0x69e52f81dd027a 0x246c64f81a30c89 0x3941be8475114a 0x175c239883502de))) (q (q (w 0xe7c27341a3891a 0x20d418d81a31202 0x123423985d70b6e 0x1e5c0d385ea8347) (w 0xcfc1a58c4b193a 0x123c24485d70692 0x1914562835a834f 0x2ed4025813c836b)) (q (w 0x11d42eb8c9d03a6 0x4f20f1c48f0912 0x15e5da804b00ae 0x15c49f81cd03b5) (w 0x122423a85d70bd6 0x1c6c0da4057891e 0x1e5c0ec8325176a 0xdf42eb805703a2))))) (q (q (q (q (w 0x15e23a86bf17c6 0x17020dac2bb0bd5 0x175c0d981b51862 0x2a9402b41cd88ea) (w 0x11d40d3839f0756 0x33a02bc58500e2 0xd2c6138067000e 0x2b1434441a7927e)) (q (w 0x18c3768be30c8a 0x65457c837d08ea 0x1e620edc4730c9a 0x29b4149850d073e) (w 0x122423a85d7176a 0x2c1c692421d891e 0x8862eb81bd0232 0x8840ed80cf0439))) (q (q (w 0x122403881a7057a 0x5bc0cc848f0bd6 0x16142d880e500ae 0x2e5432240cf8346) (w 0xd242868753034a 0x8845da80cf0732 0x6642f581a7057a 0x16142d8805702de)) (q (w 0x122423a85d70346 0x15e0728071091e 0xa4c0fc81610271 0x123c0d384750386) (w 0xd7456340cf8912 0x24ca0b0c47308ea 0x2140b08009022e 0xdf423a80cf15fa)))) (q (q (q (w 0x6842f5819f032a 0xb7423980870332 0x46446340cf8696 0x12241a580cf000e) (w 0x25f2067c5eb091e 0x20fc236806b158a 0x16145f180cf0756 0x66441a82710f56)) (q (w 0x5bc0d08195082e 0x12341be847308ea 0x33e02b80e500e2 0x12ac63b88a5127d) (w 0x17ac13c823703ae 0x122423984750bae 0x15c0728071091e 0x33e06781b502d2))) (q (q (w 0xf408682ab1a75 0x88c11c83d3023a 0x246c25588f30ae2 0x11d42eb88a50b0a) (w 0x15c072848f0912 0x5a413c85eb019e 0x53c301405780e2 0x47630d86070c92)) (q (w 0x3940388057073e 0x16140d34057819e 0x5bc41a85eb057a 0x122407280cf00ae) (w 0x15e038848d091e 0x194c3228ac516c1 0x175c52d864313d2 0x2f8c239837d08ea)))))) (q (q (q (q (q (w 0x14640d7853e819f 0xcfc0b780cf095e 0x206413c83ab0692 0x20542c681a1073e) (w 0x1c424684750bae 0x11cc3268b35133e 0x1ab430540cf80ae 0x16dc45f888d0a92)) (q (w 0x33c4528057091a 0x2dec32240e588ea 0x192c054846d13a6 0x11cc1be84750d16) (w 0x2a602b84ad02d2 0x12b4054851714b5 0x2a602b84750bae 0x327c3228cd919c1))) (q (q (w 0x16c40548a7b095e 0x15c03285d701ca 0x33c45284730c9a 0x1940a440a988ea) (w 0xf7c613814501cb 0x2a415e816f106a 0x123c24480cf05c2 0x14e2054c071091a)) (q (w 0x1c0c4d640cf8942 0x119418180210012 0x15ec23a85d7019e 0x11cc043864d106a) (w 0xc1426584a68293 0x2e340428149000a 0x193427f88a51652 0x6640cf8271102a)))) (q (q (q (w 0x11d40b481a1032a 0x267c038848d08e6 0x12ba0a4c0a900ae 0x20844e58a7b0a36) (w 0x248c1828ab91342 0x11d42eb8005046a 0x53e1cc899f08e6 0x24ec5ae8517095d)) (q (w 0x12b460d849482c3 0x24fa0b0c161022a 0x51416b41a38576 0xeac3f6834b0346) (w 0x123c2448475114a 0x194322899f00e2 0xdc1ef8aca828b 0x152415282a10b6e))) (q (q (w 0xe7c14381d303a2 0x175c0a2814f02c2 0x123c244847308ea 0x20a0a2c99f091a) (w 0x83451f81f31262 0x6ac23a85d70a06 0x1dac2578c60829f 0x26a419f8c4b0306)) (q (w 0x6ac0a788a50756 0x267c246847308ea 0x52413c816f028a 0x2a602b80710152) (w 0x14e5da836300a5 0x51602b83dd0151 0x82c0e881e3051d 0x1dd20a4c3a500e2))))) (q (q (q (q (w 0x11cc32285371ac2 0x12b41d4805717c6 0x5140a4805301ee 0x11d42eb816904f2) (w 0x2a402b8071091e 0x33c45a84a680a7 0x9c42bd864d09fe 0x15c029816f106a)) (q (w 0x1c4246847308ea 0x2dc010800880a7 0x12ec028808b0126 0x15d40a0813b097a) (w 0x12242eb85eb0ae6 0x230432a4057891e 0x15c049cb350117 0x1941d28be31032))) (q (q (w 0x1934125824d0486 0x1c4239826d010e 0x14c12785b70636 0x17ac0494057891a) (w 0x2f8c1d5834b0282 0x123c244806508ea 0x11cc326824b049a 0x14c12785b70636)) (q (w 0x1ea2038c057091a 0x2234613866b0bd6 0x15c0388399117e 0x93c126824b04da) (w 0x1224239805302da 0x1952029c48f091a 0x74449f40578a52 0x194045407183a6)))) (q (q (q (w 0x16b2049cbe30117 0x2a603286591782 0x14a402984731625 0x2302067c06517c6) (w 0x33c32a414580ca 0x69c1cf816f04de 0x17ac2478489057a 0x5041a58c26819f)) (q (w 0x181a0a4c24d0496 0x524067414f90a2 0x33e2f5848f0912 0x240425080a90ca9) (w 0x33c0b6858f073e 0x193402984750bae 0x1a7404940a988e6 0x2a41cf805308e6))) (q (q (w 0x11cc0298cae8153 0x5bc0a48630819f 0x19143a68c9f0562 0x14dc3b787710cae) (w 0x192c32480cf0eb6 0x123c24485d70cb2 0x2a4452847300a6 0x35043a940a988ea)) (q (w 0x314516892d0a8e 0x123424484750bae 0xe7c64f8b1f0372 0x3160dc84750bae) (w 0x5b43cb81b30e65 0x24441ac40cf8bae 0x20a4c75b129e 0x205c037806d08aa)))))))) (q (q (q (q (q (q (q (w 0x1574113835b173a 0x3143224001876a 0x4036c7450a6e 0x11d40a486570f7e) (w 0x13b4029828306fa 0x1b623a806c8003 0x29ec5bd82cf0ca1 0x1b6c2a18645034a)) (q (w 0x128452d8b1b0a1e 0x195c06787bf0a72 0x11cc32684750bae 0xc943e2864700a6) (w 0x2a403284750002 0x14c23986ff0c9a 0x11d440d86470c0e 0x14c23986ff00ca))) (q (q (w 0x1dc2000c4750c96 0x2a45f1847500da 0x14c239873f1586 0x11d439f843e80db) (w 0x14c037c06508e6 0x355a029c06d074a 0x21ca036c5f30b12 0x1d5c32b40a980e6)) (q (w 0x16e4254837e818b 0x58634a86588293 0x195a0d1c22d0cad 0x8cc32b41a78462) (w 0x76e2b8865683af 0x195a0f1c5750cad 0x16e432b421d8aee 0x89e25486568443)))) (q (q (q (w 0x195a116c5550b19 0x155425742318e0e 0x8d62b386568467 0x195a122c56f0cad) (w 0x155411f428f8ad6 0xa4e2aa83c4847f 0x195a158c3b90cad 0x15541e342cf877a)) (q (w 0xd661df86568607 0x16fa1adc5690cad 0x161432b435d8aaa 0x8ee11d865686c7) (w 0x12b211cc2390cad 0x155440a43658aaa 0xe0e436865686ff 0x195a1cdc8750cad))) (q (q (w 0x17cc32b43a1904a 0xee62aa89488753 0x195a1dec8ff0cad 0x1b5432b43bf9236) (w 0xf1e37b8656878b 0x26521eec8f30cad 0x15544cf443f8aaa 0x11c62aa897a88db)) (q (w 0x195a244c9010cad 0x28cc32b448d942a 0x12a62aa88f0891f 0x195a256c555130d) (w 0x24a432b44af8e3a 0x13b62aa89a889cf 0x264a281c55512d5 0x22e432b450d8aaa))))) (q (q (q (q (w 0x146e43586568a33 0x195a29ccbeb0cad 0x29fc32b453f936a 0x151e63a86568a87) (w 0x195a240c4810cad 0x27c432b455d9442 0x15a663386568acf 0x195a2b5c75b0cad)) (q (w 0x155434e456f921a 0x4562aa81148ae3 0x1a422b9c5550d5d 0x155469045758aaa) (w 0x16165eb86568aef 0x1a5a2c4c5550db9 0x12e432b458d8aaa 0x5ee2aa817a8973))) (q (q (w 0x195a01cc0390cad 0x21ec32b45ad9436 0x16fe5f786568b73 0x195a2e0cc010cad) (w 0x155426845f3920a 0x180e66b865689a3 0x195a305c5550e51 0x155450c46439056)) (q (w 0x1a262aa899c8cbf 0x195a348c5551475 0x15543e746158c2a 0x1a562aa8bf88d27) (w 0x195a34bcacf0cad 0x2be432b45d18ba2 0x1ab64df86568d3b 0x195a16cc2d90cad)))) (q (q (q (w 0x15544fd442d885a 0x1b562aa8d3e8d5f 0x1fd236dcabb0cad 0x277432b46dd8aaa) (w 0xa2e14586568def 0x195a381cbf50cad 0x7b432b402b8056 0x129e2aa84a683db)) (q (w 0x137a1c2c3850cad 0x1b1c32b44df8aaa 0xcae19586568d8f 0x195a320c6410cad) (w 0x155426d431f863e 0x17a62aa85e889b7 0x195a358c6b10cad 0x19dc32b467f8cfe))) (q (q (w 0x8de11b86568cef 0x195a280c5550a01 0x1ed432b465b8cb6 0x17ae2f586568e0f) (w 0x195a370c6e10cad 0x1f2c32b42018402 0x11fe23f86568e37 0x195a0dac1b50cad)) (q (w 0x155406741cd839a 0x1b60368656819f 0x127a0a4c1490cad 0x1be2000c4990002) (w 0x79a2aac5730056 0x167c2ff41e7958a 0x1c762cc85fe8caf 0x17fa394cbc30525)))))) (q (q (q (q (q (w 0x16842ff47338d7e 0x1d5e2ce85fe8ea7 0x101c1838847061d 0x27a4269868a861f) (w 0x10141dd837e8eb7 0x1e661be8b9e8eeb 0x1e7e33c852f0d01 0x334a3d4c17b0bfd)) (q (w 0x60c28047b58092 0x12562ba84948a03 0x1a2c0d285111639 0x2b0a24ac4fb092a) (w 0x13ec24a868b19ee 0x15d627d8652892b 0x14060c181a90a01 0x1d92060c0c1027d))) (q (q (w 0x13123e2cab103d2 0x13ec1ae46c98d92 0x32e065813e8f97 0x17fa3e7c8f70cf1) (w 0x5ec0328645187a 0x6dc24a82330806 0x73c27d87cb0a3e 0x1f4e29886448807)) (q (w 0x1f4c3738b1d0aed 0x100c43c8a9d04da 0x14443e581b70a3e 0x13ec11981cf034a) (w 0x1ea2201c575092a 0x70c14c85010f8a 0x71428f84950466 0x15d60e784fb0806)))) (q (q (q (w 0x15d40c8857d0b51 0xa6428087c502f6 0x8cc0e186c9099e 0x100c0e2851f092a) (w 0x64603281cf09f6 0x1a0433c879f1639 0x60c6328bae8807 0x7f438388ee892b)) (q (w 0x100c28f84950ed2 0x92c421824d0f6a 0x7140e08b57153a 0x13ec0c883ad039e) (w 0x23da201c511034a 0x115431f86371a1e 0x1ed420181bf0b8e 0x2a741258843049a))) (q (q (w 0x7140e0806516ae 0x13ec0c883ad039e 0x1f3c340424d8a22 0x1ba2201c0650e16) (w 0x19a42b686330496 0x12442185610ce2 0x2a7413681c5007e 0xd241d681c1057e)) (q (w 0x73c28f824d0a42 0x19f224ac4fb0322 0x31140a8864d1152 0x1d942d1840d0426) (w 0x125425a86670be6 0xafc54e826d1086 0x14841a483ad0382 0x6440e7851f049a))))) (q (q (q (q (w 0x7f4201415189f6 0x9340a887650807 0x6441d681cf0a3e 0x100c5d7449589f6) (w 0xc0a88495031e 0xafc54e826d038a 0x14841a483ad0382 0x6440e7851f049a)) (q (w 0x2184215415189f6 0xc2414c81ef0352 0x70c1bb82dd1132 0xe244e881c5075a) (w 0x175c17083430fe2 0x13ec0a881cf0a42 0x193422a84ee8323 0x3041d685710c62))) (q (q (w 0x15fc3e28c25153a 0xeb414a82330322 0x70c0f58009053a 0x27441bb8899038a) (w 0x14841c4834306a2 0x73c27d85d71086 0x13ec0e7851f02a2 0x297c090813c82a3)) (q (w 0x7062068ba88323 0x272126c5110b85 0x6646b142998206 0xc260e882bc857f) (w 0x2caa1a1c24b04f5 0x19ac2ff4403816e 0x10c62188a2888ab 0x177a24ac5df1309)))) (q (q (q (w 0x28c429044b5844e 0xe5c6148ae31756 0x252a277c07b03f2 0x6b462f44fb92aa) (w 0x5a40d58684835b 0x4042c18a508a03 0x85402e80a48ac3 0x15c603287568adb)) (q (w 0x2a056c0ad0af1 0x144004400b876a 0x15de59380a10aeb 0x2e2c0b7457f8426) (w 0x205c1ab888e8b53 0xdf46834357876a 0x1d341198bb08b8f 0x6e41198c608be7))) (q (q (w 0x1842319c1f303f2 0x93c0b7461191ce 0x18de108820d117e 0x18b231fc44d0d4d) (w 0x176212ec93b04ba 0xf3410246698056 0x1a0603282588ce3 0x1c72353c9c71721)) (q (w 0x1fc45f846c98a6a 0xff43648d4f0562 0x1943228009008e 0x2d24328860702aa) (w 0x1a0400a80b3179e 0x2f3c32286510a6a 0x284432441558166 0x2b0c6a98d4f12ae))))))) (q (q (q (q (q (q (w 0x255a364c6070406 0x1ac36487d30606 0x179a364c6450166 0x1b24322860702a6) (w 0x2f3c0aa80151692 0x14d434041538166 0x19440598bcf0c8a 0x1a7c03085f082ab)) (q (w 0xe4c22b46c98012 0xb94329806506f2 0xecc3268bd5066a 0x115e34f8cf501a6) (w 0x193c10282730cb1 0x55422b46e781be 0x1b241a741558dce 0xecc069815510c6))) (q (q (w 0x55667a864d0166 0x1b24030873f069d 0xecc069886301d6 0x1aaa075c0b30c9a) (w 0x115e32686590e7e 0x11d407582730c9e 0x115a364c3b301a6 0x193c1d980d304e6)) (q (w 0x1d841c9873488af 0xdea373c0650c8a 0x2f3c3b5804d12ba 0xcd417286e68dd3) (w 0x554075869f0dd2 0xecc059864d0d92 0x2d4c075845701a6 0xfbc14540eb81d6)))) (q (q (q (w 0x11dc0a688a9017e 0x115e2b785fe82ab 0x11dc1f7808f16c5 0x1940aa84568d93) (w 0x1b2423b811f0ec6 0xfcc059883b0012 0x1954293871d01d6 0x47c3b186510d92)) (q (w 0x20ec004847700ca 0x55605980eb07e6 0xb5a364c477092d 0x1b241ca814f0412) (w 0x1940aa83cf0fd6 0x55607583f301c6 0x1d416bc2650da9 0x19643b188bf0762))) (q (q (w 0x11dc2cc85910ca2 0xb5e16b88188763 0x1a432c46c980ea 0x1b240a982d680d3) (w 0x179c032865500d2 0xec40718cc50c9e 0xb7c17082b107a2 0x2cc41d800902aa)) (q (w 0x18c2034c0eb07e6 0x12c1be81390876 0x5941bd83790082 0x241fe847702a6) (w 0x193c05983f31076 0xf4c0718155198a 0x200a16bc0eb079e 0xff423b82d7072e))))) (q (q (q (q (w 0x3ac1f9883b0012 0x1fc2034c0690166 0xb5e23b83ef0dd6 0x47423b83911005) (w 0x13402582930c86 0x2403482d701c6 0xff405983f31076 0x54c1bd411d81d6)) (q (w 0x11dc08e81550c9e 0xdd20a9c0eb07fa 0x54c0aac0750722 0xff40048069023a) (w 0x2cc07583f31076 0x3ae52a86a080d3 0x4e208ec49d1989 0x1d520a9c0410096))) (q (q (w 0x57424f415782ae 0x29b430242d7872a 0xdec23a879a8763 0x19ac22b43d186ea) (w 0xce400d87ad07df 0x5400183d105c2 0xc0c1e180f1003a 0x10ee03280690166)) (q (w 0xec222bc6ab0cb1 0x12ac34b43b18286 0x8442a482870996 0x4045a08cb718c6) (w 0xc19c837b06ea 0x179e00a801d0036 0x1aae0328bbb0c89 0x2d0226ec79909b9)))) (q (q (q (w 0x48432483b11546 0x194432786ab0dde 0x1fac2f387ad0cd6 0x6c00180870876) (w 0x290c03480f1003a 0xf4c170830315fe 0x17521d8c0b30786 0x20f221dc01b0ac2)) (q (w 0x1eb4335864f0ade 0xc032837b0672 0xc0c00a801d0036 0xb5c21d83c305c2) (w 0x21c1d88a4315fe 0xc0e03480b301e2 0x404159827508ad 0x9d437f864f05ae))) (q (q (w 0xc0c0808b410566 0x290c57f83b105ae 0x34c078864d010e 0x21e03480b30766) (w 0x113426e42d78d6e 0x1a407488e70c9e 0xc0e04384770166 0x2419985c706e1)) (q (w 0x3845c884770c9e 0x21c1fe80b30606 0x21c0598c368607 0x894457867c86e3) (w 0x1914328817304be 0x2ad42828cb71522 0xc942ce80650b7a 0x3a400a837b0bb2)))))) (q (q (q (q (q (w 0x1a432380b306e2 0xff41dc82e1142e 0x21c16b847707e6 0xc0c4e280d30766) (w 0xb5e04383fd08ee 0x1a432387530ca1 0xc0e03282d71772 0x285c378883f0d35)) (q (w 0x11dc1fe83f30c1e 0x2e441548bf086e3 0xc6c4de828f048a 0x1fdc34d804d0096) (w 0xac41c887d508ee 0x1f0c15582a68637 0xa3c122844d0e0a 0x1143228a970fda))) (q (q (w 0xc6c0358043179e 0xe4432a83710006 0x1a405982b10faa 0x183c32782d70ca6) (w 0x11dc18183fd07e6 0x19d462f4245810e 0x2a5c5e7875d1842 0x16045488a710036)) (q (w 0x2cc18182450466 0xff41f9847700d2 0x29f2122c2d7010e 0xb8a0a9c14302a6) (w 0x55419780411b1e 0x2f3a0aac39100ea 0xff423b89450166 0x180419c428f810e)))) (q (q (q (w 0xce41e842a786ea 0xe5408f8393070e 0x229a153c477054e 0x540748081072a) (w 0x1a4059828f054e 0x21c1fe83f308ee 0x2cc5394081848a 0x11dc39381fa851f)) (q (w 0x291a153c47706f6 0x330216bca91156a 0xac415382d710c2 0xdec55b811f0726) (w 0x285c040828f06f2 0xff423b806900ca 0x1d82040c245010e 0x21c23b808107fa))) (q (q (w 0x607d8000851f 0xa3c1ca811f079e 0x3a4122808707e6 0x2cc03480810006) (w 0xe544098000851f 0x1f45208379071a 0x20400180e9051e 0x11dc1f983fd048a)) (q (w 0x60598069010e 0x872034c2e10785 0xe2040c2210956 0x34f409e40878526) (w 0xb84043405980b2 0x3a606381368167 0x2b0a10ec4430d49 0xfac32642458a4a))))) (q (q (q (q (w 0x874351428f80ca 0xa9e6598adc843b 0x222a040c08103c5 0x262c16bc8d70002) (w 0x294a18dc9e30607 0xcbe26b8a6717ce 0x326a1b8c41f05ad 0x8440fc43798a2e)) (q (w 0xe361d68668870f 0x12221d8c0530bb1 0x1b0439643d1891e 0x25c46c243eb85ae) (w 0x25641a4881e87e7 0x73411e443b844e 0x220211ec2491a22 0xb8424683370e36))) (q (q (w 0x151c11e848905be 0x8843ac85d90056 0x61c1e28197044e 0xc00287ad030a) (w 0x125c11e854688af 0xb8c19f89a70682 0x13641c283630b5e 0x89c1108457095e)) (q (w 0x61c00283c5032e 0x180c370423d8f5a 0x88411385430a8e 0xf746348200867f) (w 0x5bc0f481d70292 0xcfc00387030bc6 0x189402984750ba2 0x89c1108a8b0d6e)))) (q (q (q (w 0x8f43d683c5032e 0x12e4056813e8293 0x245a18bc50472 0x178c19b89a509fa) (w 0x88401582371102 0x2cac57f8c5a815b 0x4fc0ac8bc683af 0x13642c74201827a)) (q (w 0x76c10083c71452 0x134566850903ae 0xcac07b816f0082 0x17ac05680070fb2) (w 0x89c110802b08ea 0x60c11e83c5032e 0x10631287ad0292 0x89c1108ac116ed))) (q (q (w 0x22d432d8494815b 0xf0c05685430752 0xbd419b80070a8e 0xb8c1788311062a) (w 0x89c560831f0aba 0x17aa056c0410442 0x146c61a8483027e 0x1424167860307a6)) (q (w 0x3141df86f706c6 0x88405683c707ba 0xccc28c40f7844e 0x2efc275801f0012) (w 0x526113852302d2 0x1fac19b80030609 0x31416782b10292 0x104560831f0aba))))))))) (q (q (q (q (q (q (q (q (w 0x88405683c705be 0x150a0cbc0f7044e 0x21dc43c8305071a 0x31456687eb1a22) (w 0xb7c0208ac1063e 0x76c05683dd078e 0x65c0368221044e 0x12542a1406d81ee)) (q (w 0x10145df84eb04ce 0x148c0a481690056 0xc7c2ae80c500da 0xf7416f80411582) (w 0x3dc1138221015a 0x5a45c0406d832e 0x1fac291862f03ee 0x1c11c833706d6))) (q (q (w 0xc7c2ae80c500da 0xf7416f80411582 0x89c11080ad078e 0x47c52d406d81ee) (w 0x3161f88794815b 0xaf207bc2f11385 0x14620a4c2530396 0x76c1d488a90b5e)) (q (w 0x1041138221018a 0x12242d88518818b 0x65e11382211152 0x1e5418083590011) (w 0x185c16e81970752 0x88405680f711a2 0x25640268041044e 0xd8424b404d80da)))) (q (q (q (w 0x123c1e388d108ea 0x8844ac804d05c2 0x2202026c041044e 0x7c2a2871b03f2) (w 0xc1428c80031556 0xb7c02084970056 0x13f417084e70fd6 0x123c1e3806d009a)) (q (w 0x8841d882270442 0x1e540158496815b 0xd2406281970752 0x13402082e3069a) (w 0x8dc44940c5815a 0x7a468889850a8e 0x139c58384890326 0xb744b1831505ea))) (q (q (w 0x13f402082270442 0x2b4036804d039e 0x31423a86248083 0x8dc4b240418082) (w 0x622026c1c70386 0x9cc69c406d916a 0x5242f582010916 0x214c2ec806d046e)) (q (w 0x151c1e182490706 0xc0038049007e 0x60c0e340ad8912 0x28a42f540c5846e) (w 0x5a42d8898481ef 0x10406284890386 0x5240bc85c08293 0xe0c2a18297051a))))) (q (q (q (q (w 0x2b406285470786 0x2ae40b741498082 0x64e25c86970476 0x118a0cbc5b11175) (w 0x17fa0e1c48b026e 0x163c46c89e90e6e 0x64c0e2816d039e 0x524002804d02f2)) (q (w 0x17640298065018a 0x12240208759015a 0x2b626c877a809b 0x150a062c23905c6) (w 0x74c36241498f1a 0x11d405e81c316b6 0x1dec22d82e3090e 0x8e40c482e309b2))) (q (q (w 0x34440a480050162 0x121c2bc8383116a 0x1c3a0a4c2a508b6 0x1c320c4c6470b46) (w 0x11d40158b21032e 0x28c0f3419385b2 0x185426183170bde 0x159c32280890b62)) (q (w 0x27a40c4818302fa 0x1cec0c98a2912fe 0x1c57a8171009a 0xf0c1ad8403000a) (w 0x122c23a8053078e 0xb64032802b0c9a 0x2d6c041417d8082 0x28a40a480c50fca)))) (q (q (q (w 0x1b40c9804d08b6 0x2ac058823915ea 0xac00280070972 0x15e4124816f08ea) (w 0x5f41c188b505b2 0x65a036c487078e 0xac56b804d12c6 0x1360b781b508ea)) (q (w 0x258c57a8a2917e5 0x11d401581968107 0x7c11840ab85b2 0x2c8426c81330986) (w 0x11d401580830156 0x13445a82d90492 0xb642bc82490a86 0xf1c0be8383116a))) (q (q (w 0x2b5407b401f80da 0x7e0be8579003e 0xfe024803f1b11 0x8ca026c2b918a5) (w 0xe1a036c3ad0b7a 0x14ec2e0408382f2 0x21740e8821a8157 0x316239818c8163)) (q (w 0xb4a07bc02b08f1 0x6640cf809b029e 0x1cac36d816f04de 0x49409482b90576) (w 0x49603285390556 0x184a094c791061d 0x5261ac840b05de 0x33140a3818d029d)))))) (q (q (q (q (q (w 0x6261dd89d482fb 0x63622e83cf0ff9 0x2220c9c4151751 0x28c052801900a2) (w 0x28a401884e30646 0x20d424f836308b6 0x2cba0cbc47500a6 0x9404480430d9e)) (q (w 0x202c02f80a50142 0x6640cb84870852 0x14c23a85eb029e 0x1a32012ccc50286) (w 0x20cc237827109fe 0x11d40a7864b160a 0xac326840d198a 0x16e40194197804a))) (q (q (w 0xc2c09a85691592 0xc42718323014a 0x53c22d8a29160a 0x11d42f5849f0332) (w 0x5ac0a1802b00a6 0x65c662883506c6 0x1152012c277004a 0x1bec12c403180ca)) (q (w 0x105c2ff403380ca 0x168c015806508ea 0xac13886470c9a 0x1044d98ac2826b) (w 0x1f3435f4197826a 0x65c32641c399c6 0xac09a80410386 0x17fa09ac05308ea)))) (q (q (q (w 0xfba0cbc0651aee 0x10dc18f80650056 0x70e0158277026a 0x13e40f98d490c89) (w 0xc7c33581c30a9a 0x9dc09a8437095e 0x6540d080650056 0xf420e1c5b30332)) (q (w 0x19320e3c02b0bae 0x23840a541cf8c1a 0x73c2d1866d0c3a 0x70c25584cb05ca) (w 0x103409a8277004a 0x6540d0802b0c9a 0x70e13885b3038e 0x73e50e83491301))) (q (q (w 0x23740ebc71f0cf9 0xb5429e883c83b7 0x104430e82af0b46 0x75c326844d0c7a) (w 0x1a0a0ebc02b03b6 0x75e0eb86a5169e 0x28741be8d070221 0x44641a857b03ae)) (q (w 0x75e0158d350c99 0x14ac31384b50c89 0x18a441e862b0a4e 0x187431585a30f62) (w 0x193441a857b03ae 0x28720ebc44d0056 0x19408881d70b8e 0x9dc09a81c304e2))))) (q (q (q (q (w 0x184432241d7804a 0x26045b485211646 0x73e0b48a1d039e 0x2e643228b230439) (w 0x19b42d181cf0d4a 0x1934032811103ae 0x70c41a836304e2 0xac0128277026a)) (q (w 0x1ad422186b8804b 0x70e0158d508223 0x73e01580651625 0x5bc62e836d1a99) (w 0xac34b8b1b00b6 0xd6433f83a880b7 0x75e1138221000e 0x195a0edc5bd07e5))) (q (q (w 0x12ca0f3c0650a66 0x32cc2df42018942 0xde41b68a3e8437 0x6be0d785d7193e) (w 0x175c58687d90a05 0x8f61c889d8843b 0x2a82124c2fb13fd 0x67e2108159033e)) (q (w 0x1574113804b154d 0x14d4561404b837a 0x182429b87b684b3 0xa5e032873284cf) (w 0xb4e35f804113d1 0x1262178c4310bd9 0xbc4185c49d1566 0xc7451742f182b2)))) (q (q (q (w 0x2a840cf803505ba 0xc3e23a8a58833f 0x79205dc3590175 0x1940f041e580ca) (w 0xb5603282d483c3 0x97a168c06505a1 0x1941f4425f80ca 0xc7e032846a862b)) (q (w 0x243a191c06511ed 0x194443432b80ca 0xd6e0328444867f 0x12121b0c0650cc5) (w 0x1945ec436b80ca 0xe1603287a68707 0x15921c3c0650f75 0x194088438d80ca))) (q (q (w 0x446092864280cb 0x2a4a015c02b0d2d 0xeb411b412580da 0x21e0438afe846f) (w 0x31ea1d4c59515d9 0x5b403843b188ea 0x7360b681cc80e3 0x16a1e1ccad0fc5)) (q (w 0x14bc278405b8bae 0xee003803a878b 0x12b21e3c7431841 0x30c0a343cf830e) (w 0x30e0a18a7d025e 0x194a1e8c5710c8d 0x14dc56143838706 0xf761558a0487a7))))))) (q (q (q (q (q (q (w 0xfa60c1807b14a1 0x11cc23a82d3195d 0x1400a8017095a 0x214106871685a7) (w 0xa040ac82d30ada 0x90c006847500a6 0x5c25685eb04d2 0xb4e0b48005002a)) (q (w 0x7cc1f7c1fd0641 0x214329884f034a 0x28a424f814302b6 0x1d6c2da84d917c6) (w 0x128425584cb05a6 0x17ac00c847500a6 0x1400a8017095a 0x56c4c18d3885a7))) (q (q (w 0x11cc34043f380ba 0xb4c26684750d16 0x3272169c0170032 0x280c4c1813d134a) (w 0x14c2eb800300ba 0xa5a0acc15908ea 0x15540ac8085035e 0x3468984750502)) (q (w 0x5a42f582690486 0x5c25682d30082 0xa5a0acc005002a 0xfcc04281af19ea) (w 0xb4c020815904e6 0x344c239847500a6 0x17ac1348243001a 0x1400a8017095a)))) (q (q (q (w 0x154c2aa8296801b 0x6640d081350996 0x12b4121800d02de 0x5c00c801504d2) (w 0x3623a8053000a 0x2812042c7451585 0x191434f8a51029e 0x15ac1578537079e)) (q (w 0x140018cbf0c96 0x61c037800d08ea 0x17a406984a480df 0x14dc0208645079e) (w 0x11cc32680050f3e 0x2b0c03784750cf2 0x1be239806f0e7a 0x49a0accce31585))) (q (q (w 0x1bc2aa81a188ea 0x1912140c27300df 0x5ba0acc47502b2 0x334426d82690346) (w 0xc0c081a39606 0x10461e8ac2852f 0xa5c3228159079e 0x5660068475000a)) (q (w 0x132c5f186611585 0x1bc0ac801b003a 0x2c0c13685a8852f 0x3400184cb052e) (w 0x56400d801d00de 0x566136806e8037 0x34e200dc01b0341 0xfcc02e80270162))))) (q (q (q (q (w 0x9e0b6800502b6 0x9c3328ac505e5 0x11d40298041085a 0x942f582811a26) (w 0x11cc326801b0b36 0xc581864500de 0x5640b7400d801a 0x9467a8187001a)) (q (w 0x11cc326801b0b36 0xf4c5f1400d80de 0x133200dc4731aa6 0x61c00e86ef0466) (w 0x8ac5a28092804f 0x18cc6a9802704d2 0x11cc23a801b0c8a 0xc8200dc187001a))) (q (q (w 0x1ab42ed849f0286 0x7f4125824f03c6 0x14c2eb8b411a8e 0x61c1d086db14ae) (w 0x9e00d800d08e6 0x53c561814b0c99 0x9c322809f187a 0x104088800f01be)) (q (w 0x6c1d086db0bd6 0x11d40298003030e 0x6e006828308e6 0x8dc013c4a70c99) (w 0x34c013406f8956 0xb7c5958080804f 0x6641438805049e 0x13d2049c053187e)))) (q (q (q (w 0x308c04985510c72 0x4440d281b309f2 0x9c52b82370bd6 0x34c007801500de) (w 0x342398053000a 0x11d400d8ce303be 0xb242a88654801f 0x69427c81e103fa)) (q (w 0x17ac08881710956 0x11cc02983a1046e 0x11d400d8ce3001a 0x454561400f801e) (w 0x11d4671800f004f 0x8da007c01b08e6 0x11cc00684ab004e 0x1be00d84750d16))) (q (q (w 0x1b6a03bc07714a1 0x1bc58686ed06ca 0x6c00786450302 0x360018475001a) (w 0x189400a84db12ee 0x34312400f801a 0x1bb400181a2802b 0xffa00dc181001e)) (q (w 0x3c37681f903fa 0x1c24042406f8302 0x34037814f14a2 0x19342cd80df003a) (w 0x604007801b01ce 0x34344eb400f802a 0x3cc69540158cb2 0x128453782268037)))))) (q (q (q (q (q (w 0x216113854280df 0x32f41cb8c590011 0x193424884cc8127 0x614323802101c2) (w 0x112c04a82ff0046 0x19245bf847b0036 0x195429586450022 0x2914291401b8fba)) (q (w 0x1934323806f0a16 0x6ec19982fb0ed6 0x192400d800908be 0x195429586450022) (w 0x27243ee86d10126 0x2034004401b8fba 0x14a432a82130127 0x192c29b86450fba))) (q (q (w 0x19541098a350036 0x192c29b85290c8a 0xd5a00dc7dd0036 0x2c6207809f889a) (w 0x1e8c06fcb510cb1 0x88c24040e793ae 0x194c07382210512 0x19242268d2b0f86)) (q (w 0x7ca073c649055e 0x15da079c50f0982 0x2cec5698d2b0286 0x2ffa0acc47b1722) (w 0x250a0adc8bf04ee 0xeec12783e1088e 0x14440dd800903ae 0x324283850f0536)))) (q (q (q (w 0x34ac20d815b0cb2 0x61e1bc816f15a6 0x101c25d8be701e5 0x3ce20d80dd0776) (w 0x92c004803f03ed 0x106c064810b0046 0xfc0708092807f 0x5bc0c380f31676)) (q (w 0x2b4c1bc82130286 0xfe23d8b911a56 0x2cec00481bb03e9 0x5e426b817502fe) (w 0x34ac0a1803f005a 0x2e4410982e115a6 0x27c325403f88f6 0x103c18a808300f6))) (q (q (w 0x5e426b864d0d3a 0x2e4413b8659007e 0x2b0a01fc47b1a56 0x34ac13b86590b26) (w 0x2e4403d864b0a66 0xfe01f865108f6 0x1964051837d0569 0x11ec5c8802d04ee)) (q (w 0x24e10881431a56 0xfc11080b10629 0x1ec039864b066e 0xe7413b86590c9a) (w 0x2e441088ad3005a 0x24c23d81431a56 0x15d404d403f8c9a 0x5d40858b3b01c2))))) (q (q (q (q (w 0xe74064803f0836 0x8445698d2b005a 0xfe0a1847b1722 0xfc5b48d0305c5) (w 0x34ac569802d073a 0x11ec0a182111722 0x24e299851c807f 0x191204fc1a90c8d)) (q (w 0x1dc43a28537193e 0x90c0d440b18c96 0x1cbc0c181bb01e7 0x2a7c586864882ff) (w 0x17843038511101a 0x5fc1b28d070702 0x113423b864b01ee 0x5fe1f784730c9e))) (q (q (w 0x3ca0c3c5990645 0x61c328818312ea 0x192c07b817f0ca6 0x3ce23983ef08ee) (w 0x1efc0b085910b55 0x3dc138826f0cb2 0x586239864f08ee 0x164432887230cb1)) (q (w 0x6bc1198ac30b32 0x5ba0bfc5d70162 0x3dc0b0817f01e6 0x2282079c47308ee) (w 0x19445ae88bf0a22 0x336c20c83d30b32 0x64c32c8271182a 0x404101861b0c0e)))) (q (q (q (w 0x192c07b80f30c8a 0x193c22683ef08ee 0x11dc3258c0f08e6 0x3ce239864f089a) (w 0x58631a898b117d 0x19240b087bf0e31 0xfbc125824f17ba 0x11dc07b864f089a)) (q (w 0x2c4197816f08e6 0xf443b787710e8a 0x11dc07b85d70c8a 0xf4c079847307de) (w 0x192c07b80f30b02 0x3ce190847308ee 0xa920bfc24f02c1 0x61e2eb81c903a2))) (q (q (w 0x347a0c9c10d1571 0xacc0fc41a1842e 0x6be1058b908347 0x175c1178c970545) (w 0x17c0ba41b3800a 0x2e4401680bd18e2 0x2c440d9816f14fa 0x2cb407981430bae)) (q (w 0x5ba0d9c4730202 0x241598b05011a 0x4040a18a7d1722 0x17c0f48d2e811b) (w 0x197c1fa86d70042 0x384011826b0796 0x2e4459d8a7d0012 0x11dc07b85d7011a)))))))) (q (q (q (q (q (q (w 0x11cc08080f30286 0x32e453e40218366 0x11cc08080f30042 0x38401183ca8043) (w 0x3dc13583d08367 0x84c32a85290566 0x11dc080864b1722 0xb8a0e4c0f308e6)) (q (w 0x1b5c5ad824f119e 0xc7c32a41d7816e 0x4a40b0855a83c3 0x241dd83db01ba) (w 0x23a40d9845d055e 0x2e440a180f70f22 0x3cc0e480210c92 0x78423b844708e6))) (q (q (w 0x9ac2c08b2d0c96 0x4a6239847701ee 0x4ec02f80dd03ad 0x31c0948191007a) (w 0x2e4453e80210286 0x5d2094c0f308e6 0x17402f816f005a 0x2345c88a7d0286)) (q (w 0x4ee23980f30252 0x195439c843f0f5d 0x1b5c20380e7060e 0x434002847701ee) (w 0x5bc6c480b5016e 0x374448802f005a 0x6445c880bd0392 0x2340a180210276)))) (q (q (q (w 0x2cb40808a7d0252 0x27a073c47301e6 0x19540f785291856 0xd1c47481dd0142) (w 0xb40b780e7069a 0x36240c88891016a 0x23406e80bd0276 0x192c0a180f70252)) (q (w 0x19245c88a7d08ee 0x3cc01084730202 0x32417140218392 0x4dc0968347005e) (w 0x1cc46481591a5e 0x724010800700a2 0x3cc0a18a7d1722 0x862398101165a))) (q (q (w 0x5ba046c7a30c8d 0x1954329803f193e 0xc5432585290a5e 0x40407b80210496) (w 0x11dc23980f3165a 0x72c16d409f8bae 0x32cc0b7859d0c92 0x196413982770c8e)) (q (w 0x29f40e4824b013e 0x11dc07b81010042 0x3cc66280f308e6 0x90c0f1402188e6) (w 0x1d04561409f849e 0x1734557825e81cf 0x4a66808ac281e7 0x4ee51484710071))))) (q (q (q (q (w 0x2403981290c89 0x26c052838b0b12 0x8436b805f073a 0x1ec5224129805a) (w 0x15bc56141598c8a 0x109407080288393 0x75e01085888053 0x26a0eec2611585)) (q (w 0x1912051c0a30696 0x94459741e18f92 0xbdc3d941f580be 0x17c02e82e302de) (w 0x8c398809c8407 0x2e42115c1430042 0x50c010822b093a 0x8ae0a18021023a))) (q (q (w 0x4760a180210239 0x127c51481310051 0x42c06482028053 0xa45c880230366) (w 0x50c115811d01c2 0xa424e8a7c8053 0x502014c1430042 0x5bc063826b0686)) (q (w 0x294213856d042e 0x1b5c02f81430046 0xa42108b9114fa 0xd4c0ea851e823b) (w 0x2cc08e86b70676 0xc01089410b12 0x27403c80a5000a 0x1b5c02f81430046)))) (q (q (q (w 0xa42108b9114fa 0x51c062814e8053 0xa408eccc500f3 0x108451484988053) (w 0x840a78b91025e 0x4c6014831d0286 0x80e66280c5028d 0x7ea011c1310046)) (q (w 0x87a098c1f9040e 0x47c24c8a29010e 0xa400280210192 0x1e421080e10216) (w 0x1262043c0230286 0xf2c085808701a2 0x8403c80e10842 0x1e601180050286))) (q (q (w 0x21e14983ad0321 0x9141b585a101bd 0x2e4c32940d1998a 0x14001808701a2) (w 0xd2c44b89690ca2 0x6bc32281d1050e 0x28c0d9819902de 0x19543988a6b05c6)) (q (w 0x38408580c916d2 0xa453e8cc50046 0x1e40a18b910042 0x29ac44b82e30166) (w 0x3241c880050042 0x8c0a180e10216 0x1e45c88a7d198a 0x74415f40878052)))))) (q (q (q (q (w 0x8c0a180190146 0x2e4466280870dae 0x38420540b380f2 0x3460108079198a) (w 0x195421383610cb1 0x3314043841b16d2 0x37e01480791722 0x132425083290789)) (q (w 0x28c0b4801709d6 0x31c2898309057a 0x48435b81390ca6 0x29f401181430526) (w 0x192c1a584270632 0x106c5b486550722 0x37c32880031722 0x34400280290d82))) (q (q (w 0x331404386d70166 0x165c122401780f2 0x10ec2d686530c8e 0x109c32c83610ca2) (w 0x1b945c88b690caa 0x331401480870836 0x246200bc079002e 0xd8400b86510d5e)) (q (w 0x109c32c80e1000a 0x21c20d8b690caa 0xa403c8b91198a 0xca462740178042) (w 0xecc149843b0ca6 0xd8432883010816 0x109c32c80e1000a 0x845b486550dca)))) (q (q (q (w 0x2e4420d83910c96 0x1b5c1a58143002e 0x33140438a7d0052 0xd2c00b819100f2) (w 0x29f404386c10dae 0xc0148079198a 0x31c18440038286 0x160288157027a)) (q (w 0x201c185813b0931 0xabc21e40178042 0xa60a186f28047 0x6fc2e5810f0c8d) (w 0xeaa03cc0c50e0e 0x15c43114087904e 0x195429484210286 0x840a7812f12e6))) (w 0x51c0790c96 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14161666199),(1,14429511713),(2,4462590679998852837931399955751051),(5,807172573168957123294422220872),(6,123710024900743),(7,1058469619772547207),(8,102816082436129),(9,963884132261617799),(10,136354475171900),(11,8302003222001839505565),(13,71032915298000906901790753),(15,75566387139613603042926706),(16,1827031),(17,66528171483191),(18,136904164319346),(19,126458199433326),(20,1013428677844271137),(21,1017936123883069554),(24,126458199982190),(25,131957100691670),(27,9187482954240879911051),(28,121510464962674),(29,66497856892332171687223435),(30,66497856892333821558685842),(31,8892389085659045568545),(32,129208120254578),(37,8855495628299160346738),(38,9224214309501433757843),(41,15101321425),(42,8191291231262745960587),(43,16107036751),(44,507612241893141447603477659787),(45,8670987650767372279922),(48,136903090692231),(49,113259563843727),(50,1117024664687673462),(52,117661905821842),(54,16846184635),(55,8671010170957820551223),(56,66498742295524109997809816),(59,1085463728604979335),(60,1013428126141784097),(64,1099004767009914994),(65,1085494515534733454),(66,619041052557934117155933143154),(67,4868335444997432246288391878213776),(69,16107094095),(70,819718358127042586),(71,132506252452040),(72,71334740848004539675189385),(73,7718363215),(74,1008920128266493985),(75,136904231542817),(76,71637525718743957326094478),(79,137453047816306),(81,8302003220351363244065),(84,61057211016662830317445259),(85,56523739202121217682391154),(86,75264155639660752584114328),(88,137452779315311),(93,64986330538815023928729714),(95,15101305032),(96,66497856869814173953056908),(97,113811198804001),(101,66498779238556251163148428),(102,932341341542989970),(103,71032620060046279755276403),(108,517961789863288857),(114,12483526688),(115,16643899447),(116,56826191963904516446953612),(117,1053968771675185248),(118,436896998114123801),(119,63227824889926),(121,569520124632220564321810636822),(123,123160269275250),(128,123160269013145),(136,842273747042017394),(138,126458199466099),(142,14429650977),(143,123709286916303),(145,1121528813870096557),(146,1022419931495760042),(147,15436726390),(148,295400821059883868239091653568480827850867),(150,8265132240304329556001),(151,10470162465),(152,98967791911054),(153,8228090128972100378763),(154,1121520017240039538),(162,7919771727),(163,10470228001),(164,69521425950594335457304690),(165,65426780799008),(166,16644882551),(167,10201727009),(168,16846266539),(169,8265132248550264102945),(170,64080706283422559432220811),(171,66496713050082214595928203),(172,1058459723496562734),(173,75264524642104469603319961),(176,9187577559523090161840),(179,8892344075504449716257),(186,64987289796530653948436616),(187,69521425977624183921295560),(189,136351656632435),(190,122060220334113),(191,9187564043225575891120),(195,1004405533120503962),(196,64987621918987124745617555),(197,16644882638),(198,8265141265649620320406),(200,66497856892333821558620298),(201,1004405533187612699),(203,1080990366889328698),(205,1121523865060343868),(207,4564077015904263599206057160867974),(208,1085494517749325969),(209,810744151335379086),(211,102816485367922),(212,7932924208295196278922),(214,932341891634405515),(215,1008903635055517729),(218,103916399599730),(224,119303521927200),(225,1004369245008306208),(227,1099002568859394162),(228,16107094130),(230,74055377434543204695646322),(231,1117015315349127278),(235,118207097659507),(237,71031328720404924974973062),(238,15435939895),(240,8633913987295756763182),(241,1126034061355532402),(242,495422350444249102),(243,6912925775),(246,8634044614227690414194),(250,557139516162480238034152538257),(255,8855274878243026100282),(256,8597205120342633013318),(257,118207701721121),(258,8486502173637977514081),(260,16107307057),(268,14362787950),(269,6899906534668695027826),(270,581900131001112656965210071155),(272,16846250098),(275,129208120270962),(276,8560329705974532038743),(278,134704402956403),(280,842271545871089778),(281,15705333875),(282,134705409581170),(283,1017931176080760946),(284,100617327632498),(285,102816350888050),(286,8670969630322890776715),(287,819754100241612915),(288,39216931939441972540383522010923368584),(290,7919771755),(292,74962256293718162717466831),(294,15905751100),(299,75264524660127114718732441),(300,7919689775),(301,531473140380483654),(302,75264524642109967228846195),(303,531454995955236886),(304,15436013623),(307,8855279426377773604943),(318,16644489368),(319,53332220182560),(322,2393609092689340831520927024373787),(323,98967926169768),(325,1080987620459077746),(327,14362198071),(329,116562393710707),(332,537328847096122236276697055372),(339,75564763618942592486801565),(342,6174621722),(344,118211795902578),(345,98967926202513),(352,100617394946201),(353,1058448729051619497),(354,8633432043305447055374),(355,3691380768),(357,531473140380385302),(358,68010231737543660301041803),(359,117112149532786),(360,491568),(362,4026925088),(363,127008090284239),(364,1099002568859426930),(373,26297235985448724523532298),(374,67103057766454933328691287),(376,1013431975841865881),(380,8560329705973458714759),(385,1121523315238363340),(388,103916332548273),(391,1013430876330262673),(393,8191349783555661750414),(394,8121114734),(397,1121528813870309583),(400,393248),(401,7919722575),(403,2393609090270566769515741852090374),(405,132506990542880),(407,8892389116445841547433),(410,531472590289027094),(414,91817341542450),(415,6510051353),(423,531473140380483606),(428,118211661160562),(429,7718420567),(430,138004414283891),(431,495454788185014286),(432,8121098343),(433,136905641074802),(434,15436898419),(440,1121523315909517519),(441,7859263322892843270280),(447,1121523865061326963),(449,15704440879),(450,66528171925611),(451,4058765613814977445902),(454,16643940462),(455,75264524660122166715080909),(456,116562259992721),(461,8670811988389457387634),(462,72845344589573134576918664),(463,132506252378321),(464,842273746773524594),(465,72845750544066088493457553),(468,66528238903383),(470,16845856882),(471,1008923428546789520),(472,1013430876934668495),(475,34458149440711615975153682),(476,8191327264458281631859),(478,9187564043225643262066),(479,9187564043226247241842),(480,16107094119),(481,9187564039927510597789),(483,136355549888694),(486,8634008573885799587975),(488,12214755438),(491,123159127916576),(492,66498926925102680015872140),(494,1548320),(499,5503533082),(500,8892371088853662294161),(501,1040453024387555530),(502,75264524642039040540368928),(503,1450016),(507,9261387053816064991401),(508,102264984453263),(509,56826413324833400894414988),(526,131957099561019),(533,15705358454),(534,9187564043226246914162),(538,136903761952921),(542,544998780857442359),(543,9187564043225978830963),(544,12483215470),(548,213311766110280),(551,7600761199081552543776),(560,8191322754810400415879),(562,616566985868164852638689968280),(563,517967289367846934),(564,8486434621845811880075),(566,136903225057395),(567,1121523314097250473),(574,33249039063577659147821082),(575,9187532513623359103009),(580,9224471039423031181426),(585,71334740861516985543000203),(596,1121514518608420979),(602,8855495628299160641650),(604,1126024162059640946),(611,1085494515534741673),(616,75264487744115471537471603),(623,9187564043225978699891),(624,995388436650025020),(626,10469466162),(630,75264487744112722489966707),(631,596757828733772546724802691217),(633,16644964582),(635,8302034750498034417817),(637,1085497268072366281),(639,117659959230487),(640,8486344547104082747565),(646,1121523865396904051),(668,846779546565165170),(670,508967786962714673),(671,1121511768487010418),(672,508960090381312032),(677,15435980910),(679,118207970197537),(683,1125997770021953587),(684,8228090126223656927371),(686,1058472919582457970),(687,1085468127255666827),(688,72846045777546805444288657),(689,58830046773327),(693,13825359983),(695,16107061359),(696,7718420535),(697,136354877857907),(703,4888575750432803563758522981294222),(705,8265145765396795760783),(706,75264487744117670493724786),(707,9187491980680044454033),(710,569519521387291314064309928051),(722,1121520016166191137),(732,6936818041062914310258),(733,1085491219147391136),(736,6936818041063652671602),(741,118209782186017),(743,534854175943384603354314457224),(745,75264487744112721683898460),(750,3187015),(751,1080993118353318063),(754,74962293151167066548863143),(757,1278066),(760,136349643120727),(761,72846303991427043289276531),(762,549710062648836114465542234251),(763,1121520016703488160),(764,8892344075503913009312),(765,96768432914478),(766,121510599155912),(770,123155772473377),(773,9187564043225643245683),(780,15705358451),(786,15772401778),(790,1121528812863561843),(794,1121528813870227632),(795,9187564043225642967215),(797,15033663581),(799,136354475212893),(800,1058472916428152946),(801,842273747041992818),(813,75264524642104469267742834),(814,72845455256526777952116878),(824,4746653366775582932558693098528865),(827,968391028141899890),(829,9150593984536695742522),(832,15436791918),(834,8486322025807343861928),(835,8892371099300633370793),(836,75564800543959236167942259),(837,128658297176175),(838,1035876298645954582),(839,3948067134974747607087),(840,569519521424211857348624973939),(841,571992983282041853086264336499),(842,134704335847539),(844,16106512416),(845,69823657405504043890573454),(851,8265073670418691309601),(852,72543740504141109051113629),(856,71031291772857637833588850),(857,7986438176),(859,15772344434),(861,8597218666330316988586),(862,1035945575864754264),(864,14832836817),(865,4746653366775841281560113031790726),(867,9003029039695694815346),(869,3800470679781707800623),(870,4464630040823593394231),(872,8670969627573977489550),(873,8670969627573977735313),(875,119311441690777),(876,1085458779393343534),(878,134704335569011),(879,64874877435942),(881,1121528812326518956),(890,129204092354606),(891,9224493557421100908658),(892,136354878636151),(893,131957100691567),(894,136351656632407),(896,8597025012095827361942),(899,10469916705),(904,132506722082992),(905,999917328803635350),(906,544997684231585830),(912,1044962122311065775),(914,1085491219751624864),(916,594279229125640596350569676915),(917,102814874558598),(923,14362787959),(924,1040432131183337622),(925,842266599142613106),(927,16644751479),(930,16107815023),(931,15436005423),(932,1103511113872875695),(933,8302030243050049241230),(934,72846451641945226757922985),(935,842269349062525062),(936,1040432131384664214),(940,16779059407),(941,1121524965713756271),(942,8634076139426088837262),(943,1085494517078286505),(947,16108044399),(949,1040432130981970062),(950,111612913737874),(951,15436726383),(952,15705161839),(953,128653330300989),(954,616564265452984289846017286259),(955,7919747131),(956,136904835711087),(958,8523238035801190350995),(959,8191178623677325320289),(960,842269899086766219),(961,596754201993319784273983955086),(962,75264524642109966758838415),(963,8191327264458348617875),(964,999917329071677587),(965,75264524642109967967109296),(967,66498779238544706291048588),(969,614088988509009120326826672262),(971,1126029113016426669),(974,1035951073422860384),(975,1053955574985515066),(976,9187564043223831101620),(978,6494024117452704669832),(981,1085496168627437740),(987,1058448728715903022),(988,8892344075500691595409),(990,66528171712537),(991,16643956851),(992,69521425946094037854437510),(994,75264524655623515695079595),(995,4464643553821163216951),(996,8633913992245169733770),(998,1121528812326428718),(1000,123157853102113),(1001,11677851755),(1002,132505379938511),(1006,9664471073),(1007,463901001410535438),(1009,9187564039927511089312),(1010,103915594293390),(1011,8486322025257252274310),(1015,128648229806150),(1017,1013428127551529110),(1020,968390482010407111),(1023,8191349782456284356758),(1029,136904298930380),(1035,6174687306),(1038,1085491219147604166),(1039,8855495625551522644155),(1043,1013431976446238880),(1047,1013431975439237276),(1048,1117024664621293736),(1050,136905573990569),(1060,1121528813870252208),(1061,123709622419609),(1070,515043509127709532471063355532),(1071,1040449725315375251),(1072,126456051982451),(1073,117657945956491),(1076,71636972158769917806723212),(1079,1121528813870252205),(1084,1085494518957400233),(1086,7919747169),(1087,9187564045425672847533),(1092,15033630779),(1096,4482848325663525781442146834940040),(1105,62871780292669494613074056),(1115,1080930438740762712),(1117,8560329705974331457736),(1118,1040455772629491847),(1119,1121530463808970968),(1121,71032878404550149388493005),(1125,616567892008640794358029500486),(1126,4462667441652123926058495919726737),(1134,6510280736),(1135,7919771695),(1139,123155504037921),(1143,3959816224),(1146,62129588420687),(1148,128649035137103),(1155,8892344075504718160017),(1160,126457662332999),(1161,9187564044875917402320),(1162,842269349196734603),(1167,1022381994384711762),(1168,1085497266527494176),(1178,58829241442374),(1181,75264524642109967228846280),(1186,8634076139426088599690),(1195,15503081578),(1197,8191327264457341984921),(1199,1058448728716075162),(1200,1040455772025577647),(1201,127008761258150),(1206,1523760),(1209,1085491220153868441),(1210,96768768655499),(1211,15772401851),(1212,10805010480),(1215,1085496168560730313),(1220,9187564032779745624237),(1221,136903762043084),(1222,1121523315976560841),(1224,8634085146068742012954),(1228,9187564045425740357849),(1229,9187577559523358728417),(1234,121509860958346),(1237,842273747646120104),(1239,8892389088408227872910),(1240,134697758580828),(1244,9224214307853508649130),(1255,1126003273486229651),(1256,999913480378474635),(1257,1085495065290580110),(1259,66528171753532),(1260,8670969628123867521163),(1264,1085496168627699915),(1266,8670969628123868012742),(1268,131957100494959),(1282,491552),(1284,114906146398278),(1285,63228093325386),(1287,1121528813870399686),(1295,136354474491929),(1298,1013431975439179921),(1300,123709890822301),(1301,8302034751047790559389),(1306,1040428282691068039),(1307,1085463728873414798),(1308,1058449279075868826),(1314,1058442131310518414),(1316,896312544523829383),(1318,70729023460508926341406892),(1323,102816619585650),(1328,70427603630808318149271692),(1335,517967839056322615),(1340,103915862761628),(1342,15033663521),(1345,69521425950599287017750662),(1347,932341891634372743),(1351,75566719221537126028247210),(1352,1040455773166624934),(1354,1053965471932342368),(1356,9261233907786281304210),(1357,1085494517279613073),(1360,65289927079803932852248712),(1361,11878752288),(1366,136900741759129),(1368,1121528813870399654),(1372,1004405533187612826),(1375,1121528814205796553),(1377,966766),(1378,113259361722383),(1380,1121523315976298665),(1384,7674566190327541407759),(1387,56826413423925238221193362),(1389,9224218816400871252141),(1393,1085497266461343889),(1402,8523413693231168536710),(1405,137451504312490),(1408,75566350250608711869808815),(1411,1085495068646342832),(1415,9187519004480657613007),(1416,9224218816400804126867),(1419,56826413423925238221193367),(1427,62870636662092568835793031),(1432,1040445325188653191),(1438,1130531065322496166),(1442,132503232192687),(1446,9224457533572756398253),(1448,16711360566),(1453,65289410557456870878118033),(1454,1121528814205984944),(1457,8892344075504718643412),(1460,132505379938449),(1464,129204227498030),(1465,66496823744058005826723980),(1466,123151812591648),(1471,15772475506),(1473,127008761110697),(1475,15771574391),(1476,483360),(1477,128104850071694),(1480,15033565217),(1483,63227824889878),(1485,1121523315976249390),(1486,63227757674522),(1488,1040445325121503367),(1489,114906146398222),(1492,53332488683552),(1497,9261323982526869790862),(1499,8523413690482456576143),(1500,15705358447),(1502,7785119773),(1508,121504155983932),(1510,932341339932188806),(1511,113811198722191),(1517,9224489053819258683506),(1522,70729835225346106966786186),(1528,131953878761504),(1531,74962256293718160435437736),(1541,8523413676186657964167),(1544,75564763632450092364177562),(1546,136901479989416),(1547,797195961876471822),(1548,10403111055),(1550,12214206496),(1551,486447588594638895),(1552,16108044406),(1553,16711606444),(1554,1085496168560328873),(1557,63229301055543),(1565,9187491980133442781341),(1566,128656685785135),(1570,16711516313),(1574,8744693534779314937998),(1578,74962256293718159898493070),(1582,1058448728514699406),(1591,1013428677307007121),(1596,64878367334459),(1599,1013431976714248337),(1602,32989308665898),(1604,9187491980683266064544),(1610,851243555451494426),(1623,16644751470),(1624,136345952133207),(1625,103916399558813),(1626,136345952116768),(1628,8228094636420488208523),(1629,75564763632450092364177547),(1630,8892389111500119351435),(1634,15033630753),(1637,792727003308638254),(1638,614086269754220192650973413528),(1639,15704383535),(1642,113260167282749),(1644,13825335343),(1645,1121528812594897041),(1647,1008919573678522415),(1650,1085462629361762350),(1653,1121528812259319953),(1655,842269349196734606),(1656,83568722632727),(1657,824254950418817166),(1658,15436791927),(1660,100616858042521),(1661,12282331289),(1662,9224435015573210218635),(1667,6510215200),(1670,1835101),(1674,72845418363038630533013646),(1676,66498483964537087903039633),(1677,4787193422950786419182440184782988),(1681,8265132239754171080737),(1684,16107036719),(1687,8264934056631018258465),(1692,465519862336850895076083253388),(1701,15033106464),(1703,14899699826),(1705,14362271859),(1711,15435948079),(1714,12685025448),(1715,842273747645841542),(1719,4787230567801684267853193982386351),(1726,72544220182542367950495883)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521792 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x191c0718713010d 0x4bc21089730146 0x50c0108079029e 0xd2c5b9829280f3) (w 0x22043c2e1068e 0x6343c380c902ae 0x50c010808705c6 0x38c5c88a7d0006)) (q (w 0x182c00a40a3998a 0x2dc14982e1074e 0x24d432986b70146 0x192c324837d055e) (w 0xc44001830705ca 0x192a00ac3f100f2 0x22a051c2e51412 0x28c32986b70b22))) (q (q (w 0x106c2138b690cb2 0x840718015080a 0x1e43258b91198a 0x194c21e86b6802b) (w 0xdf42138659126a 0x28e172864b198a 0x101435b83b30f8d 0x212059c5970042)) (q (w 0xff401180858442 0x192466280b301ba 0x145c0ad40b38c8e 0x3161a482e3074e) (w 0x93c01e830916b9 0x14342db80c90d52 0x33140a1802106fe 0x22a068c07914fa)))) (q (q (q (w 0x2142ce80d109a6 0x31432580dd07fa 0xabc05180b30cb2 0xc1c32480150c8e) (w 0x1e466283110006 0x21c05b8292810b 0x182c1d382e1010f 0x196404284050d6e)) (q (w 0x33140a180210166 0xc44001830714fa 0x5432382af0146 0xdf43f780790c92) (w 0x102a00ac2e50c96 0x109c07340858042 0xacc4ba408b998a 0x307c32287510306))) (q (q (w 0x194c00483290a26 0x2e4400186b706b2 0xd84328808b0c8e 0x331421386590caa) (w 0x29f40a18085010e 0x1b5c20d8b9116d2 0x7f46974085998a 0x4e415583f905a2)) (q (w 0x3fc06e80f9007a 0x192453e8143010a 0xd2c36080150c96 0x15c03c8cc50dae) (w 0x106c3258b9116d2 0x193a02bc079198a 0x14bc32886530036 0x1e432580210a66))))) (q (q (q (q (w 0x841588400810b 0x22e010895a810f 0x1912043c571010d 0x21456140a383e2) (w 0x34342b189568167 0x192c1dc80b304c2 0xecc662808b0c8e 0x8403c80570802)) (q (w 0x191c0428087002a 0x331400a80570116 0x374204408580f2 0x8400a8057010a) (w 0x21f200ac079198a 0x38c33b40578a4e 0x1e62d085990c8e 0x194403c80570ca9))) (q (q (w 0x20202bccc505ae 0x149c561408186c6 0x194403c80570d4a 0xe5c1c886d705ae) (w 0x546628b910716 0x53c178812e80af 0x8400a8057072a 0xbbc0008400802b)) (q (w 0x13dc5c840018fe6 0x15e0a18021029e 0xa2000c0210001 0x1ec3224029802a) (w 0x154c5c584e880f3 0x1954322821300f6 0x15c56185270a6a 0x194432c8593002a)))) (q (q (q (w 0x21e1ac8404810b 0xbc45181750011 0xa453e808505ba 0x5402b80030286) (w 0x84102864e810b 0x21421086590006 0x133c38886548117 0x1f7c38a84b703fa)) (q (w 0x1b444f2806b05ca 0x2ce0b985930a6a 0x194c3478ad1070d 0x22c32381730166) (w 0x50c01086450a6a 0xb8c02f86510c92 0x5402b84250836 0x214210865914fa))) (q (q (w 0x94c45b86c68117 0x84c0d7819102de 0x28418984ab005a 0x22c03d86d3013a) (w 0x50c01080550012 0x1964328840d0006 0x109420d82e300be 0x108453e801500ae)) (q (w 0x5402b8203010a 0x15f415785c280af 0x192c0498650810b 0x15e02b818a8117) (w 0xacc03587df0c89 0x3d4052809d03fa 0x174a049c051018e 0xb4017816f1a2a)))))) (q (q (q (q (q (w 0x1d44ec88a30ca6 0x2e4453e8cc50286 0x3740434075888e 0xe413a80750012) (w 0x331421380030042 0x2ab2043c1430bee 0x2ce010878919b6 0x2cc004827500e9)) (q (w 0x8425484d119d6 0x33142138b910006 0x1d604381430bee 0x2ce2c680e307a1) (w 0x14cc16e802f02ea 0x21c03a864b02ee 0x2e4453e80030042 0x17dc66284270ca2))) (q (q (w 0x8405940758286 0x2d6c34840878006 0x37405e87891506 0x843258533010e) (w 0x19445c88a7d0006 0x3462043ccc5084e 0x1e2420282e3016e 0x2ce01080dd017a)) (q (w 0x102436e82e51195 0x3f42cc8021080a 0x228c329852d0946 0x12a4059800913b2) (w 0x29f40018021010e 0x331421386511722 0x15c0a185f700ea 0x2441714087802a)))) (q (q (q (w 0x5043b681d50192 0xbc184800502de 0x14445180a1005a 0x33140a180090d4e) (w 0x2ca048cb9114fa 0x31601080dd0292 0x55c18483f90141 0x191a068c051007a)) (q (w 0x24e0a180e30126 0x29404e83f90009 0x24c2048307062e 0x24048805101a2) (w 0x1d40438275018a 0x2e4453e80030042 0x17dc66284270ca2 0x15e02b8143002a))) (q (q (w 0x194c28584bb0ee9 0x191c13d859d0646 0x72c05080890e72 0x4dc125816f0612) (w 0x102401680b70172 0x50c0108aa1080a 0x1c02b80150006 0x1d632580bd01ba)) (q (w 0x14a404482130ca9 0x42456180a5013a 0x19642c8864b0286 0xfac01c8075084e) (w 0xb8c02f834d0682 0x1e2400380150006 0x2d6a03ac02100ae 0xf241db4087884a))))) (q (q (q (q (w 0x144415683e709e2 0xcec297832906a6 0x1c25886410ca6 0x226325810d014e) (w 0x193a042c5110109 0x232048c53708fa 0xc9404886450e72 0xb94044808506a6)) (q (w 0x192432c840b0c96 0x2dc05a885f0556 0x5042108427021a 0x1d402f80b30272) (w 0x50c1f1808705c6 0x15c3c480dd002a 0x67a03ac0bd0042 0x50c03a8b910842))) (q (q (w 0x1d606e854f0006 0x21f200dc01b0ee1 0x275c32c8b510b3a 0x1924157864f0036) (w 0xb5c01c844700ea 0x6e01480570042 0x15c16b81450c95 0x342043c6470b3a)) (q (w 0xa4c064803d0496 0x50c01080e3080a 0x245c88a7d002a 0x6c00180750052) (w 0x22404386548113 0x15441fc8868810f 0x3252046c2150cba 0x24609c803d021a)))) (q (q (q (w 0x24406381a102dd 0x540a18087011a 0x1d400480510c92 0xa45c88a7d0006) (w 0x22432380570036 0x2261098644810f 0xb46b2408d983e 0xf41fc809d0142)) (q (w 0x14400a81430272 0x29f400180750012 0xf600d80291722 0x114322855d0589) (w 0x7f4159806b008e 0x50c07a80a5013a 0xb5c3258649002a 0x1d4004805100ae))) (q (q (w 0x31c0438b910006 0x21e0148a7d007a 0x24601681990149 0xc240ec84930141) (w 0xbd4171809102de 0x540a180870812 0x2402880570042 0x6c5c8800300ea)) (q (w 0x29f401e80c9018e 0x75468d40878052 0xb4017816f05c6 0x4b41fc809d0142) (w 0xf406380c9010e 0x2e4400480510036 0xc0a1802914fa 0xa6200dc075002a))))))) (q (q (q (q (q (q (w 0x50c096814107f2 0x275a014cb9114fa 0x17f41f58039055e 0x15c00a8029088e) (w 0x109c32c8649084a 0xc03a800900a2 0x6c2108b9114fa 0x2f2400288cc8053)) (q (w 0x165c88a7d0286 0x15744668c170ca5 0xfe432280050072 0x1a9c023804500e6) (w 0x192402b801500d6 0x196420d842505c6 0xc03a8009084e 0x6c2108b9114fa))) (q (q (w 0x147a017c0290556 0xd4c1948511011a 0xe435b81530ca6 0x192c5c88a7d00a2) (w 0x1440a98352807b 0x12022cb9114fa 0xf404280450256 0x274050810303a2)) (q (w 0xa4155802f0d36 0x24171865900a2 0x109c53e8b910c92 0x6c210841b084a) (w 0xc0a1802100ea 0x1608e8057002a 0x8f402880390279 0x140a180210232)))) (q (q (q (w 0x45c05e80ba802b 0x1400180090462 0xaa200dca7d198a 0x6c08c81bd075a) (w 0x1b7a014c00514fa 0x191432881730b42 0x2e4453e80a90aba 0x19442d0887c805f)) (q (w 0x14dc069804b01e6 0x274322871316d2 0xcc402382e318ba 0xb40148223005e) (w 0xaec15c864b02de 0x50c0108015047a 0x6f45c88051198a 0x6c08c839b0c8e))) (q (q (w 0x2a3a00ac00514fa 0xe415d8333197a 0x540648d23026e 0x33140a18021037a) (w 0x1440028119075a 0x565c88a7d0036 0x1f7c12082f50ca1 0x7f40ce86d705c6)) (q (w 0x191c0a180a506a6 0x1ac05486450222 0x5bc0168d230192 0xe409682bb0572) (w 0x1c001804f0d4e 0x29f400d80510232 0x2e8c5c88cc5000a 0x1ac00a86530a3e))))) (q (q (q (q (w 0xe409682bb0c96 0x1c001804f0d4e 0x2e4400d80510232 0x29200aca7d000a) (w 0xb400a8b69042e 0xaec15c80c902de 0x1a9c01c812d1a46 0x33140018143009e)) (q (w 0x1440028119000e 0x565c88a7d0036 0xa606382b9026d 0xb4017c1990f49) (w 0x14401481b102de 0x29f400d81191722 0xf60a18005198a 0x11601681990135))) (q (q (w 0xe406487f902a9 0xaec09e813700b2 0x54023804502de 0x4640288029007a) (w 0x331400281430036 0xd7a00acb9114fa 0xb943e9864b00d6 0x24543ff805500b2)) (q (w 0xa4c22e8a990ca6 0x2b5c65d80e303b6 0x6c409e81370192 0xaec1fd80090232) (w 0x840b6816900ba 0x331400280030286 0x6e00a8b9114fa 0x14014826f15ad)))) (q (q (q (w 0x664094403d8286 0x164453e8b910286 0x5466284270cb2 0x11e10b839c808b) (w 0x6c0b780070089 0x16f41268cfc808b 0x12e2be83850ca6 0x5402588350cb1)) (q (w 0x331401680470caa 0x29f45c8801b02de 0xb8411680050286 0x13846914047802a) (w 0xbbc0aa404b998a 0xb8c1888090809f 0x114023804b0192 0x6c0b7803d0556))) (q (q (w 0xa45c88015000e 0x146628a7d0232 0x99c56140558286 0x13c32580550746) (w 0x11c02580c905c6 0x9bc323823f0b3a 0x2e4401e82ab008a 0xa40b78007002a)) (q (w 0x146628a7d0232 0xb4017801b0286 0x50c08c802902de 0x2e4453e8cc5000a) (w 0x66444840158036 0xa409c816f005a 0x2408b80dd017a 0x140018143002a)))))) (q (q (q (q (q (w 0x6c5c88a7d198a 0x5bc1178188802b 0x2f45ad802d05c6 0x1b5c0ba811701ba) (w 0x54028805f0012 0x331453e8b910036 0xe00280030286 0xbc42108c6f025d)) (q (w 0xc0a1802102fa 0x1d142e583d0800b 0x108424c803902ce 0xc0a1802102fa) (w 0x12744138017000a 0x50c010817d0842 0x25fc45d40038006 0x11d401082330d16))) (q (q (w 0x16dc2c5837e800b 0x5e01b8d66802b 0x191200dc20d0c89 0x8432640298356) (w 0xbe30d8411005b 0x193a01bc02108f1 0x17c4326402f805e 0xd6c01640398042)) (q (w 0x1161ad864c807b 0x1b8a023c46f0c89 0x1de43a280b1002a 0x6e457d40158bae) (w 0x5401e404b8bae 0xbc02984750072 0x2e24324404f881a 0x5bc3958ab880ab)))) (q (q (q (w 0x341368a570bd6 0xc8c4ab4057826a 0x192c01080570e6e 0x88c2ab405988ea) (w 0x17e0b986cb04be 0xe402a80570431 0x1ae027802f0042 0x13c01784750ad5)) (q (w 0x1934209865880e7 0xa2c56140758042 0x9b40a7816f19b6 0xb7c03a804f026a) (w 0x1ac0a1849f017e 0xbc206805300e6 0x1d601080730432 0x167c313804111f1))) (q (q (w 0x84326804f07ca 0x1ac0a1849f088e 0x1884206805300e6 0x216017847500ea) (w 0x18aa043c0730eee 0x196c31484a111ea 0x127c2eb8041003e 0x1034029806b0286)) (q (w 0xe409a84750c42 0x1cc0178075009e 0x2b6c105814e803f 0x14fc322816f036a) (w 0xba419a83b300be 0x13fc323801f0c4e 0x214043861f00ae 0x1d43108039026a))))) (q (q (q (q (w 0x13c039806b0c9a 0x842eb802f08ea 0xbe6628a1e803f 0xe6327801f16e9) (w 0x13e05582bb0b81 0x15e01687bd0cb1 0x17e23a856b1585 0x8402b80410df2)) (q (w 0x1a343254057805e 0x13fc3268475003e 0x1dc418a406b8042 0xbc02b84750cb2) (w 0x19642ca805e80af 0x186c0178057005a 0x1d6c00289e8805f 0x8c44dc400588ea))) (q (q (w 0x6ac2eb855903e6 0x2e5c13684fe80af 0x84326802f003e 0x5bc0c98b9c80bf) (w 0x341388327002e 0x35427f80d705ce 0x11e41da8b9704b6 0x1934258802f003e)) (q (w 0x5e32580211aa6 0x17cc5a2887f02dd 0x1dc43a285370c8a 0x84325805f007a) (w 0x1774224405f805e 0x9fc077830d0016 0xd5423a864f1752 0x12c43268d5300be)))) (q (q (q (w 0x9c005c01f0042 0x2e005876f0042 0x7c00584751a95 0xbc13682188017) (w 0x2e240a5405f8042 0x10b432a82450c9a 0x255c23c805f02de 0xbc00580250042)) (q (w 0x1a04005c00b0ad6 0x2e005876f0042 0x2e00584750071 0x44c0fa80170c91) (w 0x114424f82eb1016 0x205c086844708a6 0x3bc1738327173a 0x35c02984750c96))) (q (q (w 0x33140a3814f01aa 0x7c2cd83b5172e 0x843268143005e 0x27a00bc00b0962) (w 0x13fc2d1834f0766 0x175c0b78c230c8e 0x94010864d003e 0x1c442e4039805e)) (q (w 0x17424f842f0852 0x19241458c7880bf 0x94006821b12ae 0x17c2438a29015a) (w 0x11d4325803910de 0x33140a3814f00a6 0x5c012800b0286 0xf541ec4017805e)))))))) (q (q (q (q (q (q (q (w 0x17466d8123077a 0x1de44cc87448073 0x1423a8053002a 0x56662800a800b) (w 0x111c2438a610335 0x17402f82af03fa 0x86c0b7864912da 0x3435e802504da)) (q (w 0x11d40358147029e 0xbc00f801500a6 0x5c00580210286 0x5627f84668017) (w 0x26ba005c00b0c35 0x1eaa00bc8bf049e 0x7e269863713a6 0x33cc0fc826b050d))) (q (q (w 0x1ec00581830ed6 0x1765c18bf6805f 0x212202fc211065d 0x17c00b863706d2) (w 0x1f9200bc00b04ae 0x1ae3cb805f86da 0x17e344805f019d 0x1c6157853d05a9)) (q (w 0x7e31b8785003d 0x193a026c1170099 0x1ce010864d196a 0x9dc025805f02dd) (w 0x9cc0ef86f50bae 0x2c080800b0c92 0x17e139800a8097 0x195401e8d0d00e1)))) (q (q (q (w 0x12c0058101002e 0x8a200bc03700e6 0x8cc3b3801f09a6 0xdc3268073002e) (w 0xf400581010042 0x28dc2f28098802f 0x84c1cb856115c6 0x2c080807b0042)) (q (w 0x128419e8c54803f 0x191c112801f14de 0x1f443248659005e 0x2e44005810100f6) (w 0x8400b864d006e 0x84537864c805f 0x2ab2025c05f0c8e 0xbc02584a11592))) (q (q (w 0x2e4401b807b148a 0x2c08087d10c92 0x1440e2402f802e 0x1ec0fb80a1189a) (w 0x1dc4109839715c6 0x2e443e8802f0ece 0xf400b814314fa 0x2a00bc00b0202)) (q (w 0x32d4016402f988a 0x5c1b28b4d005e 0x193c2eb800b0202 0x8408a8196806f) (w 0x17e68685408097 0x5c01b804b0caa 0x40401b85df0c9e 0xde00b83650016))))) (q (q (q (q (w 0x9e0108017004d 0xdc025c0171772 0x1c61068500806f 0x34542bf80070389) (w 0x1e0058a37072e 0x1ec522802f003d 0x1954017c00b0202 0x194429985270c96)) (q (w 0xdc00b80270fba 0xbc352404b8096 0x9c075879d0a4e 0xdc02586a11722) (w 0x9ac0054017802e 0x1bd4092821c804f 0x9c32386cd0c92 0x1964322874d02de))) (q (q (w 0x192c3a280050a6e 0xb43b780b10ee2 0x175c00b8475007a 0x149c33740058042) (w 0xf0432840178ce6 0x20c1b7875e805b 0x40400f8006805f 0x9d400540078016)) (q (w 0x160c00381c8803f 0x1cc0a187071722 0x3dc010800b0e7e 0x291423f4007800a) (w 0x2e442c1801f02de 0x193c003802500aa 0x1400581010042 0x4c406d8bcc800f)))) (q (q (q (w 0x60c01380130742 0x4e002800b0042 0x18ec3268cb11751 0x9e00287070042) (w 0x40401085830345 0x103c2d340378016 0x78c2bd82ad0c7e 0xdd4192833900d2)) (q (w 0x6142658549099e 0x43417f807f1662 0x89c0278cb90b72 0xac0d3804d0572) (w 0x4c32686fd0bae 0xbc0138021000e 0x2c080800501ee 0x5bc10682a6807b))) (q (q (w 0x3dc2eb802f007a 0x2c0808007000a 0x2f94275402f804e 0x1fc0c284cb1062) (w 0xae465c85b905fe 0xf600284b502d6 0xaec025cba10b71 0xf4002816f0356)) (q (w 0x2e440e18064809b 0xf40268179006e 0x1bf4013802f096a 0x8407b80130c9a) (w 0x1c0058101000a 0xbe00582750027 0x16dc11a83dd0541 0x6ac00287070bae)))))) (q (q (q (q (q (w 0x1c1c02b84bd0382 0x940b781ab1742 0xbc31d800501ee 0x1c009800b0202) (w 0x173c1b986f6806f 0x2c01085d701e2 0x12e439d403d800a 0x71a026c0050bae)) (q (w 0x58c01a803d0b66 0x940b781ab009a 0x1c0058101000a 0xd42c18cee806b) (w 0x6ac5d08037131a 0x8407b802f02de 0x2c003810104e6 0xbe0028013004a))) (q (q (w 0xaec0d5804b01ed 0x7c0b7800b0202 0x4c0128007005e 0x33ec2344013800a) (w 0x257c0f180b70236 0xac0d384ab0e92 0x1400585d702da 0x14e403584aa803f)) (q (w 0x1401085d7046e 0x2c4408d402f8356 0x11a4342818703a2 0x175c0b781ab005e) (w 0xb0c255401f803e 0xd60028021046e 0x3da01bc23b17b5 0x2c0808005003e)))) (q (q (q (w 0x140138025000e 0xae4580401f8026 0x142eb802b034e 0x3dc0178030804f) (w 0x7c013802102de 0x1c00581010026 0xbc038856f000a 0x3dc00f802702de)) (q (w 0x2c0808013000a 0x1cac358402b800e 0xbe2558c5d00fe 0x2a1c10886fb039d) (w 0xbc02d80250012 0x3dc015803508d2 0x140038013003e 0xbc01b800b0202))) (q (q (w 0xac012803508d2 0x9c00285d701ee 0x4040038013003e 0x1ce2003c64f0016) (w 0x4e00487930472 0x2c006826f0435 0x2b0a006c005000e 0x19342b582830296)) (q (w 0x1400384750042 0x84657401f80aa 0x1c23a80050ad6 0x104489841c804f) (w 0x10cc24f8447000a 0x1c029800b004e 0x16da015c01f0286 0x15ec244802f8402))))) (q (q (q (q (w 0x19444888cf50b8a 0x19342eb82af0056 0x111c23a856b0042 0x9c219849f08b2) (w 0x7c0a180530016 0xae00380050bd6 0xac3248059004d 0x2afa018c007000a)) (q (w 0x9d40b7898903aa 0x142f58459004a 0x9c219849f017e 0x7c0a180530016) (w 0x7340174035800e 0x269422d816f103e 0x127c13a80250266 0x14c00580270866))) (q (q (w 0x192400687370286 0x142b585eb0056 0x193401889110ca2 0x1c23a8021003e) (w 0x26c416c400d806a 0x195400684ab0ca6 0x127c2238031006a 0x1400580270866)) (q (w 0x7c0a1800700a6 0x60c3a88130800b 0x2e0028624800f 0x60c137869319f1) (w 0x7cc0058012801b 0x84c0c18975146a 0xabc12689208027 0x1974277401f8afa)))) (q (q (q (w 0x861cb807b0426 0x9633c81450d05 0x9e20682d70cf5 0x103420782d70c99) (w 0xbe12482d68057 0x144431824b01d1 0x1dac00382b30092 0x1ec0c181f90f92)) (q (w 0xc600285d8800f 0x191201ac05d0c89 0x4c322403792c2 0xbc4187814e8027) (w 0x19c201ec0050286 0x241a020c645000a 0x144b94049800a 0x1361e686448097))) (q (q (w 0x19e2027cac503c9 0x5ba028cd0703fe 0x1012029ca4519e6 0x18d40b0898b0d2a) (w 0x108c3164057800a 0x16e001828e80b3 0x141bd8a490fcd 0xe5c03d878280bb)) (q (w 0x16746104065800a 0x1ae002849680d3 0xdda038c0050935 0x142024073800a) (w 0x1ee002878880eb 0x118203fc0050be9 0x146a74083800a 0x21e00282ec810b))))))) (q (q (q (q (q (q (w 0x1b4a046c0051185 0x145154091800a 0x26600289768127 0x20ba04dc00516c5) (w 0x143e0409d800a 0x2860028c7e813f 0x35ba052c0051999 0x1410240a7800a)) (q (w 0x2ae0028d7c8153 0x2892056c00513a1 0x144a240b1800a 0x2d600287868167) (w 0xe3a05bc0050b0d 0x143f140b9800a 0x2f600286c28177 0x1ee2062c0050eb9))) (q (q (w 0x142fc40c7800a 0x33e0028c888193 0x1dfa068c0050785 0x1439440d3800a) (w 0x1600282f081ab 0x2fa06bc2610855 0x27606880bb013a 0x2e61c980b9019d)) (q (w 0x191206dc1bb0c89 0x60432240dd8372 0x3860c2864481bf 0x1912071c1f30c89) (w 0x84432240e783f2 0x3ae0db864481d3 0x1912078c1830c89 0x1f432240f383de)))) (q (q (q (w 0x3d60f5864480fb 0x191207bc20f0c89 0x7a432240f98416 0x1fe03f864481fb) (w 0x1912048c0910c89 0x2f3c32240ff92ea 0x40e39086448203 0x1912084c1250c89)) (q (w 0x29c322410b99e6 0x2ae0558644814f 0x1912087cbb30c89 0x2a6c32241138abe) (w 0x4660d48644822b 0x191208ec6bb0c89 0x2c9c32241219472 0x4a66058644824b))) (q (q (w 0x1912095c4c70c89 0x2934322412d9742 0x4d63c086448267 0x1912008c0110c89) (w 0x1a1c32240cd819a 0x4e63be8644826f 0x1912069c0d30c89 0x18dc322413b8e9e)) (q (w 0x51645e8644827b 0x19120a4c1ad0c89 0x30c322414b8f8a 0x54e1f486448187) (w 0x1912098c1310c89 0x1dc3224155835e 0x3e007864480ef 0x191201fc03f0c89))))) (q (q (q (q (w 0x14c322406580ca 0x17602e864480a7 0x1912006c00d0c89 0x1c32240218042) (w 0x55e001864c800f 0x2a0adc52700b5 0xf020b0c77710c2 0x28120b1c65104c2)) (q (w 0x56e32482af02b6 0x22436c8125031d 0x21f429a803f00f2 0x2e240a18b91072e) (w 0x1944327833f0c36 0x49c32a8649055e 0x98412a865102b6 0x4961b08650807f))) (q (q (w 0x16ec0258089029d 0x2b0c3b7815b8186 0x1540a181250caa 0x194412c803f04c2) (w 0x1d2c038403f84c2 0xfe01f8658824b 0xf20b3c35b02ad 0x20a01ec1431876)) (q (w 0x36c02e408385fa 0x154202ec33300fa 0x14541c4832d014e 0x1ec041800880fb) (w 0x192402c82e31112 0x17401f816300fa 0x2a8c08e405984aa 0x10d400a405d834a)))) (q (q (q (w 0x66a00ac64d081a 0x3434642801500ba 0x1f402c82af0c9e 0x89401f816304aa) (w 0x2c0ee8d5f0c92 0x2e440448064802b 0x194429a816680b3 0x9540b1801500b2)) (q (w 0x24c07240158016 0x33c0a1880b0c5a 0x58c00a839300fa 0x1d1a00ac00b007e) (w 0x2e200ac01504c2 0x30aa01fc1430006 0x2c00a86490ede 0x19240118658802b))) (q (q (w 0xe9408a80a48047 0x1760018143029e 0x2dfa032c447010d 0x1932011c0150046) (w 0x311430f406f80de 0xc0c32683b501da 0x1ee00a80230cfa 0x5bc13a80d90c35)) (q (w 0xc0c326806f1736 0x1be00a807b0046 0x1d1461580510cf9 0x1d14615864880a3) (w 0x2445f8406f80de 0x1bc0488b9100de 0x1443a2816680df 0x15c2037c06f00f7)))))) (q (q (q (q (q (w 0x1be037807d9a52 0x20e3278d0d07d9 0x192400a806f0046 0x1bc6228cc480df) (w 0x5645f8406f8046 0x19f2048c07d00de 0x244437837d1a0e 0x23bc03780150046)) (q (w 0x8c048887f03fa 0x144048c06f002a 0x2b0c5d48cde80a3 0x41c08281410c76) (w 0xebc1bf840d04f2 0x6c10a81d309be 0x21bc43f812308da 0x954048805109a6))) (q (q (w 0x5b42ce80150046 0x17ea028c06f02d2 0x2dc45c8815500f2 0x1812048c05100de) (w 0x74c26f88e70f1e 0x48c23687d5072e 0x24403e886f10fe 0x50c03780150046)) (q (w 0x1ee03d807d80a2 0xebc0a0810506fd 0x74c26f88e70c0a 0x21fc091846d042a) (w 0x1f403d84d310de 0x8c03780510286 0x142724051802a 0xdc432680d90c36)))) (q (q (q (w 0x89400a802300a2 0xf406140058c92 0x142ce802480df 0x943a28c2a804b) (w 0x18c0044025800a 0x13e405180190076 0x2e6c0ca804702be 0x21fc5ae816f188a)) (q (w 0x1ac1d287a1027a 0x266c127837f07be 0x1444cc850d0176 0x8c002802509a6) (w 0x33645614015802a 0x142ce80150033 0xac46e40058016 0x8e02d8054802b))) (q (q (w 0x35a012c0050ece 0x6c4c4403b800a 0xe9404480c8808f 0x16e025812e80a3) (w 0x3ec02b406380ba 0x2c1c20f817f08ca 0x1dc203dc4d30f16 0x50c5c88a7d0042)) (q (w 0x9c46e4021999e 0xec002879f0cfa 0x9540108b890046 0x860118025000a) (w 0x1743b8804b0185 0x8c010803b004a 0x146678055000a 0x20c32440218046))))) (q (q (q (q (w 0x9e012803b0042 0x9c012825500b1 0x14329852f0c96 0x8c0028ccf0046) (w 0x172467882ca804f 0x103418d864d0046 0xb94489806b0866 0xe4c26989e1103a)) (q (w 0x8401d8025004e 0x4f403d4059800a 0x137c12e80bb083e 0x1c202ec97f0466) (w 0xe7c0fe891312f2 0x17421683bf0f56 0x9c02c8c3d0f3e 0xec011802109a6))) (q (q (w 0x1612a8005004a 0x1954324805f0c9d 0x1964020864e8043 0x2e72011c0050c8e) (w 0x4ca012c3b5050a 0x9ac02940278292 0xee5c88cc500f2 0x10600280210c8e)) (q (w 0x128c04f83250049 0xc5c8865100f2 0x960ab859b012a 0x5242fd80bd0165) (w 0x42c136816f02aa 0x1042798b9100f2 0x8432380950006 0x1c53e4041800a)))) (q (q (q (w 0xec00181431722 0x104003c0050c8e 0x5c0b040218042 0xb200bc0050cce) (w 0x2d4276402d8ae6 0x43a020c41f0952 0x24020809f07de 0x8401880ab001e)) (q (w 0x2fc2007c017005a 0x3e005800f00f2 0x84007806f09e5 0x5e0028646801f) (w 0x3c010835d0eb1 0x3c0a68c20805b 0xb8c05682cc8083 0x400483b1023e))) (q (q (w 0x13420f81ed0b0a 0x10400b802d001e 0x3c37d86810042 0xcc0f681008003) (w 0x5c016800f0002 0x82403c80e68003 0x192415782d503fa 0x3e000801701e2)) (q (w 0xd43df83b5123d 0x84037800b0e7e 0x3c32381570006 0x32ba000c001000a) (w 0xc010806f0ece 0x7a000c001001e 0x6c013400f8726 0x7e000811302de))))))))) (q (q (q (q (q (q (w 0x5ba010c2cf0101 0x843ea80470f9a 0x1fa010c26d0472 0x21fa013c0ff0a92) (w 0x2ac40b782330036 0x254054864e805b 0x234425814e8067 0xcc1c980510e4a)) (q (w 0xce00181430cb2 0x4019815b0045 0x1402a86470286 0x54c031803a8047) (w 0x10604780708067 0x9c0f08367000e 0x8cc01b810312c6 0x401180f10066))) (q (q (w 0x15432380030286 0xfc01d4027800a 0x194c29680248067 0xcc324806f0ca2) (w 0x15432380270002 0x9b40164025800a 0x9c138802501e2 0x9600286470002)) (q (w 0x1c1c9897f0081 0x8c012800b0286 0x22011c00100aa 0x7c03780070042) (w 0x8c030800b04da 0x402a8647004a 0x5343a38001800a 0x196400a864e800f)))) (q (q (q (w 0x3c32a400b800e 0x19245bf8b8711be 0x2c00080070cb2 0x192435980010706) (w 0x1cfc46f80008017 0x21a007c00b0006 0x193c1cb802b089a 0x2c0ab86591722)) (q (w 0x3c32a800716fe 0x1c42068064802b 0x195400a83930e4a 0x50c0038b7f001e) (w 0x41c1800b02ae 0x600580030e7e 0x1e0008097002d 0x152005c03d0b49))) (q (q (w 0x402a800b000e 0x2c405f80a08003 0xc39f8440800f 0x43a2800b80aa) (w 0x2dc1398146801f 0x3c139814e802b 0x5e00280550c8e 0x1402a80970c8d)) (q (w 0x5c00a800f003f 0x154323800f0286 0x34c03b400f800a 0x57406340158152) (w 0x2e4200ac0150c9e 0x3c00a801780b6 0x15400286470cb2 0x3314028814e802b))))) (q (q (q (q (w 0x4a010c143001e 0x5c0078001001a 0x191c0078021002a 0x3602a8003000a) (w 0x192c00685370015 0x4093400b8002 0x2a006c6510b32 0x266421f4013803e)) (q (w 0x97411980130176 0x15400181430002 0x3c006800b09a6 0x3c04e8b908007) (w 0x79c328400d8286 0x9b401c82c08027 0x3443258cc50026 0x191c00680030e0e))) (q (q (w 0x2c02a814302ae 0x60078001000a 0x16f40004003845e 0x2e06e8000800b) (w 0x2006c29d0001 0xa8c000400f822e 0x5614f80008027 0x200bc2950001)) (q (w 0x3ac000401f8052 0x8e14680008043 0x2012c2910001 0x2640004027810a) (w 0xae58b80008053 0x2016cb3d0001 0x304400040339356 0xee08480008073)))) (q (q (q (w 0x201ec72b0001 0x190c000403f9966 0x11e09080008083 0x2026c7b70001) (w 0x273c000405387ee 0x16609a800080ab 0x2008c0110001 0x4e4000405f8e02)) (q (w 0x18e09d800080c3 0x2032cd670001 0x444000406b80da 0x9c400f8c148003) (w 0x36006803080db 0x53a037c0d500e9 0x1460a1805100b6 0x16e07b80f90065))) (q (q (w 0x16407180df00c9 0x1864013405980b6 0x5ec561405b8052 0x460088b9080cb) (w 0x312038c029078d 0x2c17d8a9101e6 0x4e1ee801280eb 0x2c07384bf0189)) (q (w 0x1e40798bb680f3 0x7c00587ab0aa2 0x193431d8a0a80f3 0x26c083843880f7) (w 0xd04060807b024a 0xc9419c834505c2 0x3f4016854900e6 0x13ec03a807901ea)))))) (q (q (q (q (q (w 0x840098151002e 0x18c00f813702de 0x1c40058233028a 0x514031800300b6) (w 0x1c402d813702de 0x5e0058233003e 0x9f2039c0e91849 0x341c54a40758096)) (q (w 0x2c195837d00ca 0x1c4009815100ea 0x14bc0324013802e 0x4c502877319aa) (w 0x32a009c00b002e 0xcac1cc839f00ce 0xbe2024ca290092 0xd44290406589aa))) (q (q (w 0xf5c5148049027e 0x1dc12380230042 0xc03180e100ca 0x1c4119807302de) (w 0x5c009801f00b6 0xc8c66a40038016 0xc009ca050ee6 0xe005817b002e)) (q (w 0xc008c0510021 0x2ef4318400380e2 0xaac01f80178f7e 0x16c038812b002a) (w 0x5c407140238006 0x191c16381fd0dbe 0xc011822302f6 0x18c415b80168007)))) (q (q (q (w 0x1c40088002802f 0x1d9c1ad4003804e 0x3600680028023 0x16c096803d002d) (w 0xea200bc003001a 0x3c00940238f7e 0x5ec00680031996 0x3072009c0170052)) (q (w 0x55a009c01303fa 0x4c008c0290022 0x1260288b90802f 0x29f4044800f1995) (w 0x4c00b80510092 0xe013800d0006 0xc01a806b0061 0xfbc03c400d80b6))) (q (q (w 0x1540a981510092 0x92c004811915ea 0x5bc019805f003a 0x8cc43c84c5006e) (w 0x3c4005801f0042 0x2e02d8003001a 0x13142a485450655 0x22400d80490076)) (q (w 0x34078800b01c6 0xe013805b0006 0x9c01480690c8d 0xac0578cca8017) (w 0x11b43c2893b00ae 0x21bc091801b19ca 0x8cc0a5805302de 0x16c0148031004e))))) (q (q (q (q (w 0xc6c077864c801b 0x18ec22789908027 0xf4009805d1722 0x10341218015021a) (w 0x92c3d5813d0112 0xb94070800d02da 0x8cc507802d0296 0x9c26980290062)) (q (w 0x2e02d80030016 0x134023803914f1 0x1bc0b24005800a 0x3340e98d39060a) (w 0x9a402f8059004a 0xdc094827300c2 0x40c01885b512c6 0x9c407180050466))) (q (q (w 0x3c4136806d0082 0x16005805b0006 0x14131803f0029 0x2c001806d04e2) (w 0x140a38320800b 0x1b407181fd04e6 0x2c02d80f10006 0x75c3a28044800b)) (q (w 0x400780090202 0x4c4002804300da 0x2c078800304da 0x18408d400180b6) (w 0x1402180011832 0x3c4001826d0262 0x5ba000c05b0016 0x1b407180010036)))) (q (q (q (w 0x2c078827104da 0xe0a000c05b0006 0x191c000859d0052 0x1634c80008007) (w 0x15c0fe8215009d 0x5c4136816f04ca 0x8cc558827104ba 0x140018029187a)) (q (w 0x192c29b838d0002 0xba001c08b0002 0xa411982d7161e 0x194c29880450006) (w 0xe32002c0290002 0x194c29880030636 0x11400280010052 0x401486530a62))) (q (q (w 0xa432985310a96 0x1600880038002 0x261cb886f1889 0x2e0ab859b0031) (w 0x2c00480230cb1 0x145c88cc50002 0x1d1c327800302ae 0xc0ab859b0002)) (q (w 0x51c003812e8003 0x19643de861a800f 0x1400380d10096 0xc0ab81430002) (w 0x4e 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h79 h92 h95 h96 h109 h119 h123 h126 h128 h184
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u32 := (R (R (R Z3966 u15 15) u79 79) u96 96)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u62 := (R (R (R Z3980 u15 15) u79 79) u126 126)
  have u61 := (R u63 (R u62 (R u45 Z3127 45) 62) 63)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2521792 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u32 Z1187 32),(R Z2217 u123 123),Z3866⟩,⟨(R Z347 u79 79),(R (R u92 Z1446 92) u96 96),(R (R Z2458 u64 64) u176 176),Z4060⟩,⟨(R u92 Z603 92),Z1792,Z2744,(R u92 Z603 92)⟩,⟨Z960,Z2020,(R u62 Z2978 62),Z960⟩⟩,⟨⟨Z139,(R Z1234 u96 96),Z2256,Z3928⟩,⟨Z403,(R Z1495 u95 95),Z2488,Z4135⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1841 98),(R (R Z2804 u114 114) u126 126),(R (R Z670 u79 79) u109 109)⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2055,(R u63 Z3036 63),(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1286 u81 81),(R (R (R u45 Z2299 45) u61 61) u173 173),Z3957⟩,⟨Z491,(R (R Z1550 u96 96) u126 126),Z2636,Z491⟩,⟨Z723,(R u98 Z1936 98),Z2875,Z723⟩,⟨(R Z1071 u81 81),(R (R Z2111 u97 97) u109 109),(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190),(R Z1071 u81 81)⟩⟩,⟨⟨Z289,(R u92 Z1369 92),(R (R Z2379 u109 109) u126 126),Z4028⟩,⟨Z547,(R u98 Z1739 98),Z2692,Z547⟩,⟨(R (R Z826 u79 79) u96 96),Z1985,Z2943,(R (R Z826 u79 79) u96 96)⟩,⟨(R Z1151 u151 151),Z2166,Z3328,(R Z1151 u151 151)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u32 Z1202 32),(R Z2221 u123 123),Z3900⟩,⟨(R Z352 u79 79),(R (R Z1470 u61 61) u157 157),Z2463,Z4105⟩,⟨(R u92 Z611 92),(R Z1796 u97 97),(R Z2748 u119 119),(R u92 Z611 92)⟩,⟨(R Z964 u81 81),Z2040,Z3001,(R Z964 u81 81)⟩⟩,⟨⟨Z176,(R Z1259 u17 17),Z2261,Z3935⟩,⟨(R u65 Z437 65),(R Z1499 u95 95),Z2525,Z4153⟩,⟨Z705,(R u45 Z1866 45),(R u63 Z2814 63),Z705⟩,⟨(R Z1044 u17 17),Z2059,(R (R (R Z3093 u28 28) u64 64) u188 188),(R Z1044 u17 17)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1323 82),(R u45 Z2330 45),(R (R Z3965 u15 15) u79 79)⟩,⟨Z498,(R u63 (R u32 Z1562 32) 63),(R Z2644 u123 123),Z498⟩,⟨Z790,(R u98 Z1943 98),Z2904,Z790⟩,⟨(R u82 Z1103 82),(R u34 Z2122 34),(R u63 Z3241 63),(R u82 Z1103 82)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1393 u95 95) u123 123),(R u63 Z2388 63),Z4038⟩,⟨(R Z559 u79 79),Z1763,(R Z2697 u114 114),(R Z559 u79 79)⟩,⟨(R u82 Z906 82),Z1993,Z2948,(R u82 Z906 82)⟩,⟨Z1156,(R Z2193 u171 171),Z3525,Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1215,Z2230,Z3909⟩,⟨Z391,Z1480,Z2472,Z4111⟩,⟨(R u45 Z637 45),(R u98 Z1826 98),Z2753,(R u45 Z637 45)⟩,⟨Z970,Z2044,(R u63 Z3019 63),Z970⟩⟩,⟨⟨Z186,Z1268,Z2267,(R (R Z3940 u15 15) u79 79)⟩,⟨(R u65 Z446 65),(R u62 Z1510 62),Z2594,Z4158⟩,⟨Z715,Z1888,(R u63 Z2821 63),Z715⟩,⟨Z1057,Z2063,(R u92 Z3112 92),Z1057⟩⟩,⟨⟨Z275,(R u82 Z1331 82),(R u62 (R u45 Z2335 45) 62),(R (R Z3975 u15 15) u79 79)⟩,⟨(R Z510 u66 66),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2652,(R Z510 u66 66)⟩,⟨Z795,(R u98 Z1950 98),(R (R Z2909 u119 119) u128 128),Z795⟩,⟨(R u82 Z1113 82),(R u98 Z2151 98),(R u63 Z3245 63),(R u82 Z1113 82)⟩⟩,⟨⟨Z310,(R u92 Z1429 92),(R u63 Z2399 63),Z4045⟩,⟨(R Z564 u79 79),Z1778,(R (R Z2721 u61 61) u181 181),(R Z564 u79 79)⟩,⟨Z917,(R Z2005 u119 119),(R Z2959 u123 123),Z917⟩,⟨(R Z1176 u95 95),Z2198,Z3639,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1229 u96 96),Z2252,Z3916⟩,⟨Z399,Z1491,(R Z2484 u128 128),Z4119⟩,⟨Z652,(R u98 Z1836 98),Z2789,Z652⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2051,(R u63 Z3029 63),(R u92 (R u82 Z1007 82) 92)⟩⟩,⟨⟨(R u1 Z211 1),Z1277,Z2273,Z3950⟩,⟨(R u65 Z452 65),Z1532,(R Z2620 u179 179),Z4163⟩,⟨Z719,(R (R Z1903 u97 97) u109 109),Z2859,Z719⟩,⟨Z1064,Z2093,(R u127 Z3161 127),Z1064⟩⟩,⟨⟨Z282,(R (R Z1363 u28 28) u155 155),Z2368,(R (R Z3979 u15 15) u79 79)⟩,⟨Z522,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2681,Z522⟩,⟨Z816,(R Z1979 u167 167),(R (R Z2933 u61 61) u185 185),Z816⟩,⟨(R u82 Z1120 82),(R u98 Z2158 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R u82 Z1120 82)⟩⟩,⟨⟨Z333,(R (R u92 Z1441 92) u96 96),(R (R Z2430 u79 79) u109 109),Z4053⟩,⟨Z595,Z1782,Z2733,Z595⟩,⟨Z950,(R Z2009 u119 119),(R Z2964 u123 123),Z950⟩,⟨(R (R Z1180 u95 95) u119 119),Z2207,Z3773,(R (R Z1180 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 Z1190 32),Z2218,Z3895⟩,⟨(R Z348 u79 79),Z1447,(R (R Z2459 u64 64) u176 176),Z4061⟩,⟨Z606,(R Z1793 u97 97),Z2745,Z606⟩,⟨Z961,Z2021,(R Z2989 u50 50),Z961⟩⟩,⟨⟨Z172,Z1235,Z2257,Z3929⟩,⟨Z404,(R Z1496 u95 95),Z2499,Z4136⟩,⟨(R Z694 u142 142),Z1850,(R (R Z2805 u114 114) u126 126),(R Z694 u142 142)⟩,⟨(R u82 Z1012 82),Z2056,(R u63 Z3037 63),(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u92 (R u82 Z1316 82) 92),(R (R (R u45 Z2300 45) u61 61) u173 173),Z3959⟩,⟨Z492,(R (R Z1552 u96 96) u126 126),(R (R Z2641 u119 119) u123 123),Z492⟩,⟨Z777,(R u98 Z1937 98),Z2897,Z777⟩,⟨(R Z1072 u81 81),(R (R Z2112 u97 97) u109 109),(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190),(R Z1072 u81 81)⟩⟩,⟨⟨Z293,(R u92 Z1370 92),(R (R Z2380 u109 109) u126 126),Z4029⟩,⟨Z548,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2693,Z548⟩,⟨(R (R Z827 u79 79) u96 96),Z1988,Z2944,(R (R Z827 u79 79) u96 96)⟩,⟨(R Z1153 u151 151),Z2170,Z3445,(R Z1153 u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1211,(R Z2222 u123 123),Z3901⟩,⟨Z383,(R (R Z1471 u61 61) u157 157),Z2465,Z4108⟩,⟨Z613,(R Z1798 u97 97),(R Z2749 u119 119),Z613⟩,⟨(R Z965 u81 81),Z2041,Z3007,(R Z965 u81 81)⟩⟩,⟨⟨Z177,Z1262,Z2262,Z3936⟩,⟨(R u65 Z440 65),Z1500,(R (R (R Z2537 u81 81) u97 97) u114 114),Z4154⟩,⟨Z707,(R u45 Z1867 45),(R u63 Z2815 63),Z707⟩,⟨Z1051,Z2060,(R (R (R Z3094 u28 28) u64 64) u188 188),Z1051⟩⟩,⟨⟨(R u65 Z238 65),(R u92 (R u82 Z1325 82) 92),(R u45 Z2331 45),(R (R Z3969 u15 15) u79 79)⟩,⟨Z504,(R u63 Z1566 63),(R (R Z2645 u119 119) u123 123),Z504⟩,⟨(R u32 Z791 32),(R u98 Z1944 98),(R (R Z2906 u119 119) u128 128),(R u32 Z791 32)⟩,⟨(R u82 Z1107 82),(R u34 Z2137 34),(R u63 Z3242 63),(R u82 Z1107 82)⟩⟩,⟨⟨Z300,(R u92 Z1423 92),(R u63 Z2390 63),Z4039⟩,⟨(R Z560 u79 79),Z1764,(R Z2699 u114 114),(R Z560 u79 79)⟩,⟨(R u82 Z907 82),Z1997,Z2955,(R u82 Z907 82)⟩,⟨Z1158,(R Z2195 u171 171),Z3553,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1218,Z2233,Z3912⟩,⟨Z392,Z1481,Z2474,Z4112⟩,⟨(R u45 Z638 45),(R u98 Z1827 98),(R u62 Z2755 62),(R u45 Z638 45)⟩,⟨(R u82 Z997 82),Z2045,(R u63 Z3023 63),(R u82 Z997 82)⟩⟩,⟨⟨(R Z188 u66 66),Z1271,Z2268,Z3944⟩,⟨(R u65 Z447 65),(R u62 (R u32 Z1513 32) 62),(R Z2615 u179 179),Z4159⟩,⟨Z716,Z1894,(R u63 Z2823 63),Z716⟩,⟨Z1058,Z2064,(R u92 Z3113 92),Z1058⟩⟩,⟨⟨Z276,(R u82 Z1332 82),(R u62 (R u45 Z2337 45) 62),(R (R Z3976 u15 15) u79 79)⟩,⟨Z512,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2678,Z512⟩,⟨(R u32 Z796 32),Z1955,(R (R Z2910 u119 119) u128 128),(R u32 Z796 32)⟩,⟨(R u82 Z1114 82),(R u98 Z2152 98),(R u63 Z3246 63),(R u82 Z1114 82)⟩⟩,⟨⟨Z329,(R u92 Z1430 92),(R u127 Z2414 127),Z4046⟩,⟨Z565,Z1779,(R (R Z2722 u61 61) u181 181),Z565⟩,⟨Z935,Z2006,(R Z2960 u123 123),Z935⟩,⟨(R (R Z1177 u95 95) u119 119),Z2200,Z3642,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1230 u96 96),Z2253,(R (R Z3919 u15 15) u79 79)⟩,⟨Z400,Z1492,(R Z2485 u128 128),Z4120⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1837 98),Z2795,(R (R Z666 u79 79) u109 109)⟩,⟨(R u82 Z1008 82),Z2052,(R u63 Z3030 63),(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1280,Z2275,Z3952⟩,⟨Z455,Z1534,Z2623,Z4165⟩,⟨Z720,(R (R Z1904 u97 97) u109 109),Z2862,Z720⟩,⟨Z1065,Z2094,(R u127 Z3163 127),Z1065⟩⟩,⟨⟨Z283,(R (R Z1364 u28 28) u155 155),Z2370,Z4017⟩,⟨Z541,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2682,Z541⟩,⟨Z818,(R Z1982 u167 167),(R (R Z2934 u61 61) u185 185),Z818⟩,⟨(R u82 Z1121 82),(R u98 Z2160 98),Z3317,(R u82 Z1121 82)⟩⟩,⟨⟨Z336,(R (R u92 Z1442 92) u96 96),Z2435,Z4054⟩,⟨(R u92 Z597 92),Z1789,Z2735,(R u92 Z597 92)⟩,⟨Z951,(R Z2010 u119 119),Z2965,Z951⟩,⟨(R (R Z1181 u95 95) u119 119),Z2209,Z3774,(R (R Z1181 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1191 32),(R Z2219 u123 123),Z3896⟩,⟨(R Z350 u79 79),Z1464,(R (R Z2460 u64 64) u176 176),Z4062⟩,⟨(R u92 Z607 92),(R Z1794 u97 97),Z2746,(R u92 Z607 92)⟩,⟨Z962,Z2031,Z2994,Z962⟩⟩,⟨⟨Z173,Z1248,Z2258,Z3931⟩,⟨Z405,(R Z1497 u95 95),(R (R (R Z2511 u17 17) u33 33) u50 50),Z4137⟩,⟨Z700,Z1852,(R u63 Z2808 63),Z700⟩,⟨Z1023,Z2057,Z3071,Z1023⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1319 82),(R (R (R u45 Z2302 45) u61 61) u173 173),(R (R Z3963 u15 15) u79 79)⟩,⟨Z495,(R u63 (R u32 Z1557 32) 63),(R (R Z2642 u119 119) u123 123),Z495⟩,⟨Z788,(R u98 Z1938 98),Z2898,Z788⟩,⟨(R Z1074 u81 81),(R (R Z2115 u97 97) u109 109),(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190),(R Z1074 u81 81)⟩⟩,⟨⟨(R Z295 u66 66),(R u92 Z1375 92),Z2382,Z4030⟩,⟨Z554,Z1746,(R Z2695 u114 114),Z554⟩,⟨(R (R Z828 u79 79) u96 96),Z1989,Z2946,(R (R Z828 u79 79) u96 96)⟩,⟨(R Z1154 u151 151),Z2173,Z3488,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1212,Z2223,Z3902⟩,⟨Z386,Z1478,Z2466,Z4109⟩,⟨Z618,(R u34 Z1800 34),(R Z2750 u119 119),Z618⟩,⟨(R Z966 u81 81),Z2042,(R (R Z3016 u114 114) u126 126),(R Z966 u81 81)⟩⟩,⟨⟨Z184,Z1265,Z2265,Z3937⟩,⟨(R u65 Z441 65),(R u32 Z1503 32),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4155⟩,⟨Z712,Z1881,(R u63 Z2817 63),Z712⟩,⟨Z1052,Z2061,(R (R (R Z3096 u28 28) u64 64) u188 188),Z1052⟩⟩,⟨⟨(R u65 Z239 65),(R u92 (R u82 Z1328 82) 92),(R u62 (R u45 Z2332 45) 62),(R (R Z3970 u15 15) u79 79)⟩,⟨(R Z506 u66 66),(R u63 Z1568 63),(R (R Z2646 u119 119) u123 123),(R Z506 u66 66)⟩,⟨(R u32 Z793 32),(R u98 Z1948 98),(R (R Z2907 u119 119) u128 128),(R u32 Z793 32)⟩,⟨(R u82 Z1108 82),(R u98 Z2145 98),(R u63 Z3243 63),(R u82 Z1108 82)⟩⟩,⟨⟨Z304,(R u92 Z1424 92),(R u63 (R u45 Z2394 45) 63),Z4041⟩,⟨(R Z561 u79 79),(R Z1769 u33 33),Z2700,(R Z561 u79 79)⟩,⟨(R u82 Z910 82),Z1999,Z2957,(R u82 Z910 82)⟩,⟨Z1161,(R Z2196 u171 171),Z3613,Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1224,Z2242,Z3913⟩,⟨Z395,Z1482,Z2476,Z4115⟩,⟨(R Z639 u15 15),(R u98 Z1828 98),Z2782,(R Z639 u15 15)⟩,⟨(R u92 (R u82 Z998 82) 92),Z2046,(R u63 Z3024 63),(R u92 (R u82 Z998 82) 92)⟩⟩,⟨⟨(R Z190 u66 66),Z1273,Z2269,Z3945⟩,⟨(R u65 Z449 65),(R u62 (R u32 Z1515 32) 62),(R Z2616 u179 179),Z4160⟩,⟨Z717,(R (R Z1899 u97 97) u109 109),(R u63 Z2824 63),Z717⟩,⟨Z1059,(R u45 Z2076 45),(R u92 Z3117 92),Z1059⟩⟩,⟨⟨Z277,Z1341,(R u62 (R u45 Z2339 45) 62),(R (R Z3977 u15 15) u79 79)⟩,⟨Z516,(R (R (R u32 Z1630 32) u64 64) u160 160),Z2679,Z516⟩,⟨(R u32 Z797 32),Z1958,Z2912,(R u32 Z797 32)⟩,⟨(R u82 Z1115 82),(R u98 Z2154 98),(R (R (R u63 (R Z3247 u61 61) 63) u64 64) u191 191),(R u82 Z1115 82)⟩⟩,⟨⟨Z330,(R u92 Z1436 92),(R u127 Z2416 127),Z4047⟩,⟨Z593,Z1780,(R (R Z2724 u61 61) u181 181),Z593⟩,⟨Z948,(R Z2007 u119 119),(R Z2961 u123 123),Z948⟩,⟨(R Z1178 u119 119),Z2201,Z3704,(R Z1178 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1232 u96 96),Z2254,Z3923⟩,⟨Z401,Z1493,(R Z2486 u128 128),Z4121⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1838 98),(R (R Z2800 u114 114) u126 126),(R (R Z667 u79 79) u109 109)⟩,⟨(R u82 Z1009 82),Z2053,(R u63 Z3031 63),(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1282 u81 81),(R u45 Z2283 45),Z3955⟩,⟨Z486,(R (R Z1548 u96 96) u126 126),Z2624,Z486⟩,⟨Z721,(R u34 Z1917 34),Z2863,Z721⟩,⟨Z1069,Z2100,(R u127 Z3165 127),Z1069⟩⟩,⟨⟨Z287,(R (R Z1366 u28 28) u155 155),(R (R Z2376 u109 109) u126 126),Z4018⟩,⟨Z542,(R u98 Z1735 98),Z2690,Z542⟩,⟨Z821,(R Z1983 u167 167),(R (R Z2935 u61 61) u185 185),Z821⟩,⟨Z1126,(R u98 Z2161 98),Z3321,Z1126⟩⟩,⟨⟨Z342,(R (R u92 Z1443 92) u96 96),Z2450,Z4056⟩,⟨(R u92 Z599 92),Z1790,Z2736,(R u92 Z599 92)⟩,⟨Z952,Z2011,(R u62 Z2966 62),Z952⟩,⟨Z1182,Z2211,Z3848,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1192,(R Z2220 u123 123),(R (R Z3897 u15 15) u79 79)⟩,⟨(R Z351 u79 79),(R (R Z1469 u61 61) u157 157),Z2462,Z4063⟩,⟨(R u92 Z610 92),(R Z1795 u97 97),(R Z2747 u119 119),(R u92 Z610 92)⟩,⟨Z963,Z2039,Z2995,Z963⟩⟩,⟨⟨Z174,Z1251,Z2259,Z3934⟩,⟨Z406,Z1498,(R (R (R Z2512 u17 17) u33 33) u50 50),Z4139⟩,⟨Z701,(R u45 Z1854 45),(R u63 Z2811 63),Z701⟩,⟨Z1038,Z2058,(R (R Z3092 u64 64) u188 188),Z1038⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1322 82),Z2329,(R (R Z3964 u15 15) u79 79)⟩,⟨Z497,(R u63 (R u32 Z1560 32) 63),(R Z2643 u119 119),Z497⟩,⟨(R u32 Z789 32),(R u98 Z1942 98),Z2901,(R u32 Z789 32)⟩,⟨(R Z1075 u81 81),(R (R Z2116 u97 97) u109 109),(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190),(R Z1075 u81 81)⟩⟩,⟨⟨(R Z296 u66 66),Z1381,(R u63 (R u45 Z2385 45) 63),Z4034⟩,⟨Z558,Z1751,(R Z2696 u114 114),Z558⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1991,Z2947,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1155 u151 151),(R Z2191 u171 171),Z3496,(R Z1155 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1214,Z2229,Z3906⟩,⟨Z387,Z1479,Z2470,Z4110⟩,⟨(R u45 Z628 45),(R u34 Z1810 34),(R Z2752 u119 119),(R u45 Z628 45)⟩,⟨(R Z967 u81 81),Z2043,(R (R Z3017 u114 114) u126 126),(R Z967 u81 81)⟩⟩,⟨⟨Z185,Z1267,Z2266,Z3938⟩,⟨(R u65 Z443 65),(R u62 (R u32 Z1504 32) 62),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4156⟩,⟨Z713,Z1882,(R u63 Z2820 63),Z713⟩,⟨Z1053,Z2062,Z3111,Z1053⟩⟩,⟨⟨Z244,(R u92 (R u82 Z1329 82) 92),(R u45 Z2333 45),(R (R Z3972 u15 15) u79 79)⟩,⟨(R Z509 u66 66),(R u63 Z1571 63),Z2647,(R Z509 u66 66)⟩,⟨(R u32 Z794 32),(R u98 Z1949 98),(R Z2908 u119 119),(R u32 Z794 32)⟩,⟨(R u82 Z1109 82),(R u98 Z2148 98),(R u63 Z3244 63),(R u82 Z1109 82)⟩⟩,⟨⟨Z307,(R u92 Z1428 92),(R u63 (R u45 Z2396 45) 63),Z4044⟩,⟨(R Z563 u79 79),Z1777,Z2706,(R Z563 u79 79)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2002,Z2958,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1167,Z2197,Z3632,Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1227,Z2250,Z3914⟩,⟨Z398,Z1490,(R Z2482 u128 128),Z4118⟩,⟨Z650,(R u98 Z1829 98),Z2783,Z650⟩,⟨(R u82 Z1000 82),Z2047,(R u63 Z3025 63),(R u82 Z1000 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1274,Z2271,Z3949⟩,⟨(R u65 Z450 65),(R u62 (R u32 Z1516 32) 62),(R Z2619 u179 179),Z4162⟩,⟨Z718,(R (R Z1900 u97 97) u109 109),(R u63 Z2826 63),Z718⟩,⟨Z1063,(R Z2088 u33 33),(R (R Z3118 u123 123) u128 128),Z1063⟩⟩,⟨⟨Z281,Z1356,(R u62 Z2345 62),(R (R Z3978 u15 15) u79 79)⟩,⟨Z521,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2680,Z521⟩,⟨Z814,Z1961,Z2932,Z814⟩,⟨(R u82 Z1119 82),(R u98 Z2157 98),(R u127 Z3255 127),(R u82 Z1119 82)⟩⟩,⟨⟨Z332,(R u92 Z1440 92),(R u127 Z2425 127),Z4048⟩,⟨(R u92 Z594 92),Z1781,(R (R Z2726 u61 61) u181 181),(R u92 Z594 92)⟩,⟨Z949,(R Z2008 u119 119),(R Z2962 u123 123),Z949⟩,⟨(R (R Z1179 u95 95) u119 119),Z2205,Z3756,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z1233 u96 96),Z2255,Z3924⟩,⟨Z402,(R Z1494 u95 95),(R Z2487 u128 128),Z4122⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1839 98),(R (R Z2801 u114 114) u126 126),(R (R Z668 u79 79) u109 109)⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2054,(R u63 Z3035 63),(R u92 (R u82 Z1010 82) 92)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1285 u81 81),(R (R (R u45 Z2297 45) u61 61) u173 173),Z3956⟩,⟨Z489,(R (R Z1549 u96 96) u126 126),Z2630,Z489⟩,⟨Z722,(R u98 Z1932 98),Z2869,Z722⟩,⟨(R Z1070 u81 81),Z2106,(R (R Z3175 u109 109) u126 126),(R Z1070 u81 81)⟩⟩,⟨⟨Z288,(R Z1367 u155 155),(R (R Z2378 u109 109) u126 126),Z4022⟩,⟨Z546,(R u98 Z1736 98),Z2691,Z546⟩,⟨(R (R Z824 u79 79) u96 96),(R Z1984 u167 167),(R (R Z2938 u61 61) u185 185),(R (R Z824 u79 79) u96 96)⟩,⟨Z1129,(R u98 Z2163 98),Z3325,Z1129⟩⟩,⟨⟨Z345,(R (R u92 Z1445 92) u96 96),(R (R Z2456 u64 64) u176 176),Z4059⟩,⟨Z600,Z1791,Z2743,Z600⟩,⟨Z953,Z2019,(R u62 Z2971 62),Z953⟩,⟨(R u32 Z1184 32),Z2214,Z3854,(R u32 Z1184 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
