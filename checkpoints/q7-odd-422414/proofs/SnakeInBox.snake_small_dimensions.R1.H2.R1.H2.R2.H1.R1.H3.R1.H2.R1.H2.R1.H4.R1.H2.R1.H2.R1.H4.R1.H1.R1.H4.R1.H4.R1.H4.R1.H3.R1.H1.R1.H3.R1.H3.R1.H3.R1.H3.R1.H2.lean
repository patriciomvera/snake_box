import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s2400907 : Store4 := (node (node (node (node (node (lf 155659) (lf 811075) (lf 3383707) (lf 155659)) (node (lf 14161240211) (lf 12322848423038629232654) (lf 3342697) (lf 14161240211)) (node (lf 30239724199943) (lf 12765570287955625000986) (lf 12214255644) (lf 30239724199943)) (node (lf 1466419) (lf 68727060930637) (lf 15369617486) (lf 1466419))) (node (node (lf 11208351879) (lf 56630687948871) (lf 3522863) (lf 11208351879)) (node (lf 14429642899) (lf 16174948553) (lf 3187075) (lf 14429642899)) (node (lf 15637749927) (lf 14765719760) (lf 14362001443) (lf 15637749927)) (node (lf 1499191) (lf 132506990739632) (lf 15435874394) (lf 1499191))) (node (node (lf 10403045515) (lf 14564335817) (lf 3195205) (lf 10403045515)) (node (lf 50029725442059) (lf 16443449557) (lf 1335312) (lf 50029725442059)) (node (lf 7315234829) (lf 1612345848116297766) (lf 126455514972206) (lf 7315234829)) (node (lf 3825639449) (lf 134705476960436) (lf 136355548954736) (lf 3825639449))) (node (node (lf 13892706443) (lf 7315628109) (lf 3490135) (lf 13892706443)) (node (lf 1400995) (lf 66526426882133) (lf 11677319192) (lf 1400995)) (node (lf 96218677297294) (lf 108807456308923179341512744) (lf 12214829110) (lf 96218677297294)) (node (lf 1024061) (lf 1056863) (lf 1024061) (lf 1024061)))) (node (node (node (lf 1335431) (lf 1859779) (lf 3227925) (lf 1335431)) (node (lf 29139004497941) (lf 114363102445710) (lf 3482023) (lf 29139004497941)) (node (lf 100617059360903) (lf 68725718605909) (lf 14362001436) (lf 100617059360903)) (node (lf 7717969971) (lf 13429788191944442740780) (lf 136353267253326) (lf 7717969971))) (node (node (lf 13356032135) (lf 127008023060679) (lf 3522871) (lf 13356032135)) (node (lf 14429905047) (lf 63228026216531) (lf 3416479) (lf 14429905047)) (node (lf 1400875) (lf 1035953273856082082) (lf 1876003) (lf 1400875)) (node (lf 1396146124410372118) (lf 64329148424243) (lf 1015898) (lf 1396146124410372118))) (node (node (lf 13624369291) (lf 8560262142083443769480) (lf 3244363) (lf 13624369291)) (node (lf 10478164998020038606868) (lf 1761367) (lf 13825064976) (lf 10478164998020038606868)) (node (lf 15906218125) (lf 127558852821190) (lf 11677958190) (lf 15906218125)) (node (lf 8120639529) (lf 13872528070710125068344) (lf 8120639529) (lf 8120639529))) (node (node (lf 13892968591) (lf 15906480331) (lf 3440987) (lf 13892968591)) (node (lf 1482915) (lf 66526426882073) (lf 13825064984) (lf 1482915)) (node (lf 3288719377) (lf 136904835915945) (lf 737347) (lf 3288719377)) (node (lf 8389107757) (lf 1056893) (lf 8389107757) (lf 8389107757)))) (node (node (node (lf 1597579) (lf 1679561) (lf 3178789) (lf 1597579)) (node (lf 30238247673875) (lf 62127843418129) (lf 3424627) (lf 30238247673875)) (node (lf 8486322021408760414342) (lf 68725718491165) (lf 16107044892) (lf 8486322021408760414342)) (node (lf 98968060313746) (lf 1080994217999302828) (lf 15369683030) (lf 98968060313746))) (node (node (lf 40133852274697) (lf 8486466157489772093634) (lf 3350935) (lf 40133852274697)) (node (lf 48929945346057) (lf 117661905731730) (lf 3383707) (lf 48929945346057)) (node (lf 96218878664843) (lf 893029) (lf 16644333688) (lf 96218878664843)) (node (lf 101167352037526) (lf 1666395090623021106) (lf 1876082) (lf 101167352037526))) (node (node (lf 9887797121270329483274) (lf 12175202411205714526218) (lf 3457359) (lf 9887797121270329483274)) (node (lf 1269903) (lf 12617996333166656897046) (lf 15435874320) (lf 1269903)) (node (lf 1360113478899417126) (lf 1908841) (lf 117659958689846) (lf 1360113478899417126)) (node (lf 136901614297257) (lf 136905574121688) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 10035389090457605734408) (lf 14832738445) (lf 3514795) (lf 10035389090457605734408)) (node (lf 1482925) (lf 136903762043093) (lf 1875992) (lf 1482925)) (node (lf 3288670225) (lf 9150634525732254580904) (lf 15436636262) (lf 3288670225)) (node (lf 175925887434800) (lf 3162371) (lf 175925887434800) (lf 175925887434800)))) (node (node (node (lf 1543626759) (lf 1876173) (lf 3326245) (lf 1543626759)) (node (lf 47832447000599) (lf 14027448521) (lf 3375481) (lf 47832447000599)) (node (lf 7046897705) (lf 6376054863) (lf 11678277678) (lf 7046897705)) (node (lf 7852204085) (lf 13577380161131920359472) (lf 136353804124246) (lf 7852204085))) (node (node (lf 2885787659) (lf 7047028745) (lf 3473729) (lf 2885787659)) (node (lf 10330573028832560988168) (lf 14564368595) (lf 3506559) (lf 10330573028832560988168)) (node (lf 1417261) (lf 1941733) (lf 113261375242286) (lf 1417261)) (node (lf 3825655849) (lf 68727329415221) (lf 15435972710) (lf 3825655849))) (node (node (lf 25839664226315) (lf 1679437) (lf 3162451) (lf 25839664226315)) (node (lf 352291) (lf 118761685926038) (lf 1015824) (lf 352291)) (node (lf 97318524510351) (lf 57731273269289) (lf 126456051843126) (lf 97318524510351)) (node (lf 172627352502298) (lf 14020102025498824900700) (lf 172627352502298) (lf 172627352502298))) (node (node (lf 12013707411) (lf 52232104501263) (lf 3359079) (lf 12013707411)) (node (lf 1368103) (lf 16711885013) (lf 16643981336) (lf 1368103)) (node (lf 97318457409704) (lf 1859787) (lf 1597564) (lf 97318457409704)) (node (lf 175930450837552) (lf 3350935) (lf 175930450837552) (lf 175930450837552))))) (node (node (node (node (lf 9518817198302440800262) (lf 1630403) (lf 3326221) (lf 9518817198302440800262)) (node (lf 14161436819) (lf 114912858300615) (lf 3244397) (lf 14161436819)) (node (lf 56628540203047) (lf 12765561280206010400794) (lf 548892) (lf 56628540203047)) (node (lf 3691421747) (lf 68727060930605) (lf 126457662455886) (lf 3691421747))) (node (node (lf 13355835527) (lf 98530627489893313900199942) (lf 3162419) (lf 13355835527)) (node (lf 118209782145171) (lf 1080978823360118984) (lf 3219847) (lf 118209782145171)) (node (lf 12416589993) (lf 1859683) (lf 14362632278) (lf 12416589993)) (node (lf 1396146674501828646) (lf 132506990543024) (lf 16107044954) (lf 1396146674501828646))) (node (node (lf 11476787339) (lf 15638077641) (lf 3293509) (lf 11476787339)) (node (lf 6107144219) (lf 16443482325) (lf 11677319184) (lf 6107144219)) (node (lf 11879686315) (lf 1612345848116068390) (lf 131953073193006) (lf 11879686315)) (node (lf 8120639541) (lf 2039929) (lf 16107143280) (lf 8120639541))) (node (node (lf 113811198697611) (lf 7315496973) (lf 3539287) (lf 113811198697611)) (node (lf 1466531) (lf 48934106603545) (lf 12214255640) (lf 1466531)) (node (lf 1450033) (lf 108807751456828358694338600) (lf 13826023502) (lf 1450033)) (node (lf 8389107741) (lf 25636634718) (lf 8389107741) (lf 8389107741)))) (node (node (node (lf 1597575) (lf 630857) (lf 3424537) (lf 1597575)) (node (lf 46731190542357) (lf 113813011087502) (lf 3539313) (lf 46731190542357)) (node (lf 127005875364007) (lf 68725718605901) (lf 737308) (lf 127005875364007)) (node (lf 7717937171) (lf 16175177933) (lf 13825441870) (lf 7717937171))) (node (node (lf 7305658333200028598407) (lf 127008023109831) (lf 3359035) (lf 7305658333200028598407)) (node (lf 118209782145159) (lf 102157552558725185994768402) (lf 3441021) (lf 118209782145159)) (node (lf 3154485291) (lf 1876069) (lf 16107462768) (lf 3154485291)) (node (lf 101717107859607) (lf 1666395641519816786) (lf 15436914790) (lf 101717107859607))) (node (node (lf 13624500363) (lf 1663051) (lf 3342667) (lf 13624500363)) (node (lf 10478164998020038606860) (lf 52232775720983) (lf 14362001424) (lf 10478164998020038606860)) (node (lf 8707709976289488486540) (lf 127558852821158) (lf 12214362166) (lf 8707709976289488486540)) (node (lf 8120639513) (lf 13872528070709319761976) (lf 8120639513) (lf 8120639513))) (node (node (lf 927837190347636870) (lf 14832771277) (lf 3490139) (lf 927837190347636870)) (node (lf 1417385) (lf 66526426865689) (lf 14362001432) (lf 1417385)) (node (lf 7583703087) (lf 136905372803273) (lf 1597530) (lf 7583703087)) (node (lf 8389107741) (lf 8658034801) (lf 8389107741) (lf 8389107741)))) (node (node (node (lf 1335443) (lf 1745097) (lf 3195173) (lf 1335443)) (node (lf 47830433718291) (lf 12396716465226540220488) (lf 3473779) (lf 47830433718291)) (node (lf 1384489) (lf 14832795852) (lf 933916) (lf 1384489)) (node (lf 3825639475) (lf 1974385) (lf 126458199326806) (lf 3825639475))) (node (node (lf 11275411590) (lf 7896134315035445444742) (lf 3375425) (lf 11275411590)) (node (lf 48929945329673) (lf 1744981) (lf 3408255) (lf 48929945329673)) (node (lf 11745468587) (lf 958565) (lf 1335420) (lf 11745468587)) (node (lf 100617260679318) (lf 2007157) (lf 16644874360) (lf 100617260679318))) (node (node (lf 11543879818) (lf 13893214411) (lf 3490127) (lf 11543879818)) (node (lf 1237135) (lf 12617996332616565440534) (lf 16107044880) (lf 1237135)) (node (lf 1360113478899417102) (lf 66528037642343) (lf 12214550582) (lf 1360113478899417102)) (node (lf 101717040857256) (lf 136905574121656) (lf 101717040857256) (lf 101717040857256))) (node (node (lf 1204243) (lf 15906480269) (lf 3162467) (lf 1204243)) (node (lf 1876141) (lf 14564384969) (lf 15435874328) (lf 1876141)) (node (lf 7583703057) (lf 9150666052578913616040) (lf 16107724912) (lf 7583703057)) (node (lf 1441222253529727024) (lf 3187075) (lf 1441222253529727024) (lf 1441222253529727024)))) (node (node (node (lf 2617434119) (lf 1876181) (lf 3244331) (lf 2617434119)) (node (lf 47832446984211) (lf 132505178595529) (lf 3424633) (lf 47832446984211)) (node (lf 7046766601) (lf 1810649) (lf 12214255651) (lf 7046766601)) (node (lf 12416622771) (lf 132507057856721) (lf 14362312790) (lf 12416622771))) (node (node (lf 1812062219) (lf 14027399367) (lf 3522881) (lf 1812062219)) (node (lf 10330573028832560971784) (lf 14832804051) (lf 3539327) (lf 10330573028832560971784)) (node (lf 3288703019) (lf 2007269) (lf 117659421818926) (lf 3288703019)) (node (lf 3825655833) (lf 68727597867093) (lf 136354877866086) (lf 3825655833))) (node (node (lf 25839664226311) (lf 6241755211) (lf 3408215) (lf 25839664226311)) (node (lf 417827) (lf 118761685827734) (lf 229400) (lf 417827)) (node (lf 96768768688294) (lf 66528037642313) (lf 131953610063926) (lf 96768768688294)) (node (lf 172627352436762) (lf 14020102025498824900668) (lf 172627352436762) (lf 172627352436762))) (node (node (lf 12013723795) (lf 12322848423588720623686) (lf 3424615) (lf 12013723795)) (node (lf 30239724216359) (lf 16711885001) (lf 1015832) (lf 30239724216359)) (node (lf 131953275027628) (lf 1663147) (lf 117661569302606) (lf 131953275027628)) (node (lf 581699) (lf 3449251) (lf 581699) (lf 581699))))) (node (node (node (node (lf 1138823) (lf 1663171) (lf 3457297) (lf 1138823)) (node (lf 7748434236364146507923) (lf 114363102478534) (lf 3375473) (lf 7748434236364146507923)) (node (lf 56628003266567) (lf 12765570287405265141786) (lf 1597468) (lf 56628003266567)) (node (lf 7717953587) (lf 62129722466349) (lf 131955220676686) (lf 7717953587))) (node (node (lf 11208417415) (lf 118211393167559) (lf 3359031) (lf 11208417415)) (node (lf 12282159239) (lf 1728595) (lf 3375485) (lf 12282159239)) (node (lf 15637815465) (lf 13060754226330580041762) (lf 737315) (lf 15637815465)) (node (lf 1396146674501828630) (lf 132506722107568) (lf 933978) (lf 1396146674501828630))) (node (node (lf 13624270987) (lf 14027399305) (lf 3342661) (lf 13624270987)) (node (lf 10403070090) (lf 16443416725) (lf 12214255632) (lf 10403070090)) (node (lf 11879686285) (lf 1612345298024710182) (lf 11677876270) (lf 11879686285)) (node (lf 66524279119897) (lf 13872528070710125199448) (lf 1015922) (lf 66524279119897))) (node (node (lf 11745222791) (lf 14027432139) (lf 3359067) (lf 11745222791)) (node (lf 1859747) (lf 66526426882121) (lf 548888) (lf 1859747)) (node (lf 3288719405) (lf 136905372803303) (lf 14362001475) (lf 3288719405)) (node (lf 4094074909) (lf 8658067577) (lf 4094074909) (lf 4094074909)))) (node (node (node (lf 1204363) (lf 11953940565911115726914) (lf 3391773) (lf 1204363)) (node (lf 10182981059645284720658) (lf 1712209) (lf 3359091) (lf 10182981059645284720658)) (node (lf 6715398561535624495238) (lf 68725718605853) (lf 1875996) (lf 6715398561535624495238)) (node (lf 92487031301390908245950482) (lf 16175177901) (lf 14362034262) (lf 92487031301390908245950482))) (node (node (lf 13745036271623) (lf 118211393151111) (lf 3391803) (lf 13745036271623)) (node (lf 963870385950048390) (lf 118211795902611) (lf 3539325) (lf 963870385950048390)) (node (lf 3154468875) (lf 827491) (lf 933923) (lf 3154468875)) (node (lf 101167352135846) (lf 1666395641519816754) (lf 16108003440) (lf 101167352135846))) (node (node (lf 7453250302387237781643) (lf 50033081294923) (lf 3408207) (lf 7453250302387237781643)) (node (lf 10478164998020038557708) (lf 52232641470487) (lf 737296) (lf 10478164998020038557708)) (node (lf 1433647) (lf 127558852591782) (lf 13087719478) (lf 1433647)) (node (lf 66524279021593) (lf 136905641238713) (lf 66524279021593) (lf 66524279021593))) (node (node (lf 10035389090457605750796) (lf 15906513101) (lf 3539291) (lf 10035389090457605750796)) (node (lf 1482921) (lf 66526426767385) (lf 737304) (lf 1482921)) (node (lf 62125695688721) (lf 136905372803241) (lf 1876035) (lf 62125695688721)) (node (lf 1548468) (lf 1056889) (lf 1548468) (lf 1548468)))) (node (node (node (lf 1597587) (lf 1876169) (lf 3227941) (lf 1597587)) (node (lf 30238247673863) (lf 14027448525) (lf 3539315) (lf 30238247673863)) (node (lf 7046766631) (lf 6376087639) (lf 16643981340) (lf 7046766631)) (node (lf 7852171315) (lf 13577380161132188991536) (lf 131955757547606) (lf 7852171315))) (node (node (lf 109962438189190) (lf 8486430125394151096454) (lf 3408193) (lf 109962438189190)) (node (lf 10330428896601853558792) (lf 6241820755) (lf 3441023) (lf 10330428896601853558792)) (node (lf 11745452171) (lf 1876195) (lf 100067235512366) (lf 11745452171)) (node (lf 1515577) (lf 68727597867123) (lf 1876092) (lf 1515577))) (node (node (lf 13691363466) (lf 113813212455051) (lf 3539279) (lf 13691363466)) (node (lf 10335993998) (lf 118211661586583) (lf 933904) (lf 10335993998)) (node (lf 1360113478899384334) (lf 62129454243913) (lf 12214640694) (lf 1360113478899384334)) (node (lf 136351858458792) (lf 136905573990584) (lf 136351858458792) (lf 136351858458792))) (node (node (lf 1812127763) (lf 8707854109071898132620) (lf 3309923) (lf 1812127763)) (node (lf 1876149) (lf 16711885015) (lf 16107044888) (lf 1876149)) (node (lf 132503030849709) (lf 1941731) (lf 1597554) (lf 132503030849709)) (node (lf 175930450870328) (lf 3293443) (lf 175930450870328) (lf 175930450870328)))) (node (node (node (lf 9597689991) (lf 1026937276964864194) (lf 3359023) (lf 9597689991)) (node (lf 47832446984199) (lf 16174948559) (lf 3449251) (lf 47832446984199)) (node (lf 11879653543) (lf 1810641) (lf 12215148598) (lf 11879653543)) (node (lf 16443154611) (lf 132506789224625) (lf 827482) (lf 16443154611))) (node (node (lf 2885902347) (lf 14564270279) (lf 3547567) (lf 2885902347)) (node (lf 1269787) (lf 16443416787) (lf 196624) (lf 1269787)) (node (lf 7315267629) (lf 1892455) (lf 11677679662) (lf 7315267629)) (node (lf 8120639543) (lf 68727597867061) (lf 15436054630) (lf 8120639543))) (node (node (lf 43433863553039) (lf 6241787981) (lf 3424599) (lf 43433863553039)) (node (lf 811043) (lf 118211594469526) (lf 286744) (lf 811043)) (node (lf 96768768688270) (lf 66528037642281) (lf 12214747190) (lf 96768768688270)) (node (lf 499765) (lf 14020102025498824769596) (lf 499765) (lf 499765))) (node (node (lf 14161207443) (lf 12322848423588720623630) (lf 3457383) (lf 14161207443)) (node (lf 25841275035655) (lf 52233044189267) (lf 1335324) (lf 25841275035655)) (node (lf 131953275027624) (lf 129757540335786) (lf 13825163342) (lf 131953275027624)) (node (lf 614467) (lf 3482023) (lf 614467) (lf 614467))))) (node (node (node (node (lf 1204359) (lf 1728707) (lf 3522833) (lf 1204359)) (node (lf 15944596496403) (lf 114363102478478) (lf 3457393) (lf 15944596496403)) (node (lf 100617059377319) (lf 1810525) (lf 13825064988) (lf 100617059377319)) (node (lf 3691405331) (lf 13429734148748914294828) (lf 13825359950) (lf 3691405331))) (node (node (lf 13355901063) (lf 127007486189767) (lf 3473719) (lf 13355901063)) (node (lf 14429642887) (lf 63228026200147) (lf 3391869) (lf 14429642887)) (node (lf 15637881001) (lf 13060808269526108487714) (lf 1335386) (lf 15637881001)) (node (lf 1396146674501730326) (lf 64329148555315) (lf 16643981402) (lf 1396146674501730326))) (node (node (lf 11476885643) (lf 15638143177) (lf 3342663) (lf 11476885643)) (node (lf 51129237020685) (lf 9003002018649834406036) (lf 1597456) (lf 51129237020685)) (node (lf 15906250925) (lf 128108608413863) (lf 136351119769646) (lf 15906250925)) (node (lf 3825541145) (lf 13872528070710125199416) (lf 16644014200) (lf 3825541145))) (node (node (lf 13892706439) (lf 14832738507) (lf 3391835) (lf 13892706439)) (node (lf 10773348927599370633250) (lf 48934106505241) (lf 1597464) (lf 10773348927599370633250)) (node (lf 3288719401) (lf 136904835915977) (lf 14362894422) (lf 3288719401)) (node (lf 8389107765) (lf 8658067569) (lf 8389107765) (lf 8389107765)))) (node (node (node (lf 1335435) (lf 1679555) (lf 3522845) (lf 1335435)) (node (lf 1237015) (lf 62127843434513) (lf 3391859) (lf 1237015)) (node (lf 8486285992611741450374) (lf 68725718556701) (lf 15435874332) (lf 8486285992611741450374)) (node (lf 100617462112403) (lf 132507057627309) (lf 14362124374) (lf 100617462112403))) (node (node (lf 22541666230281) (lf 127007486173319) (lf 3522875) (lf 22541666230281)) (node (lf 48929945346069) (lf 116562394103954) (lf 3359103) (lf 48929945346069)) (node (lf 10994466657705893576714) (lf 860261) (lf 1335410) (lf 10994466657705893576714)) (node (lf 101167352135830) (lf 1666395641519685682) (lf 933989) (lf 101167352135830))) (node (node (lf 42333143965709) (lf 50033081278475) (lf 3440975) (lf 42333143965709)) (node (lf 1269911) (lf 12617996333166656897094) (lf 1875984) (lf 1269911)) (node (lf 26941189349415) (lf 127008761233574) (lf 113261912113206) (lf 26941189349415)) (node (lf 136901614297269) (lf 136904835801273) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 10035389090457605750792) (lf 15906611405) (lf 3318163) (lf 10035389090457605750792)) (node (lf 1876137) (lf 14564384981) (lf 827416) (lf 1876137)) (node (lf 3288702993) (lf 8855486620552901755048) (lf 1876163) (lf 3288702993)) (node (lf 4094107697) (lf 1056881) (lf 4094107697) (lf 4094107697)))) (node (node (node (lf 873787397950750854) (lf 1745101) (lf 3309861) (lf 873787397950750854)) (node (lf 47830433718279) (lf 132505178595533) (lf 3252619) (lf 47830433718279)) (node (lf 3825606697) (lf 6376087631) (lf 1015836) (lf 3825606697)) (node (lf 4094107701) (lf 13577380161132188794928) (lf 14362230870) (lf 4094107701))) (node (node (lf 1138699) (lf 8486466154191170060422) (lf 3440961) (lf 1138699)) (node (lf 10330573028832560988180) (lf 7852433429) (lf 3473791) (lf 10330573028832560988180)) (node (lf 783720904639398026) (lf 1908965) (lf 13087653934) (lf 783720904639398026)) (node (lf 3825655861) (lf 66528306159669) (lf 131956831289446) (lf 3825655861))) (node (node (lf 1171471) (lf 13893197963) (lf 3211601) (lf 1171471)) (node (lf 319523) (lf 118761685926086) (lf 16643981328) (lf 319523)) (node (lf 1360112928808026126) (lf 62129454243881) (lf 15369420854) (lf 1360112928808026126)) (node (lf 172627352502314) (lf 136904768684216) (lf 172627352502314) (lf 172627352502314))) (node (node (lf 3422773267) (lf 1695823) (lf 3342691) (lf 3422773267)) (node (lf 1026919682631073954) (lf 136903762043081) (lf 933912) (lf 1026919682631073954)) (node (lf 132503030849705) (lf 1941707) (lf 16644595832) (lf 132503030849705)) (node (lf 175930450870320) (lf 3326211) (lf 175930450870320) (lf 175930450870320)))) (node (node (node (lf 10134610055) (lf 1630279) (lf 3457327) (lf 10134610055)) (node (lf 12282159251) (lf 16174948557) (lf 3539321) (lf 12282159251)) (node (lf 12416524455) (lf 1777873) (lf 1597603) (lf 12416524455)) (node (lf 16443187381) (lf 132506990739664) (lf 1876058) (lf 16443187381))) (node (node (lf 11476770955) (lf 15638012103) (lf 3178821) (lf 11476770955)) (node (lf 1946378251) (lf 14832836821) (lf 229392) (lf 1946378251)) (node (lf 7315365933) (lf 57731273252903) (lf 15369355310) (lf 7315365933)) (node (lf 66524279136281) (lf 136905641074869) (lf 16107061360) (lf 66524279136281))) (node (node (lf 11745222795) (lf 7315529805) (lf 3473751) (lf 11745222795)) (node (lf 1368227) (lf 1777753) (lf 1335320) (lf 1368227)) (node (lf 96768768655502) (lf 62129453998121) (lf 136351656640566) (lf 96768768655502)) (node (lf 499741) (lf 14020102025498287898684) (lf 499741) (lf 499741))) (node (node (lf 12013756563) (lf 12322848423588720590862) (lf 3211625) (lf 12013756563)) (node (lf 56628003282983) (lf 12765570287955625001034) (lf 11677319196) (lf 56628003282983)) (node (lf 131953275011240) (lf 1941613) (lf 13825253454) (lf 131953275011240)) (node (lf 680003) (lf 3547567) (lf 680003) (lf 680003))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130e0b9816b0985 0x172606b80dd0681 0xe622e5c2410439 0x12c423c45cd8986) (w 0x173e258843288f3 0x126a21dc3ff0875 0x174e21b85d1893a 0x10722eac17303f1)) (q (w 0xd4c1e245d78962 0x100425783e28bb3 0xfec24d83c88bb7 0x126e25884ae87f7) (w 0x105a2eec4b10855 0x834073844308de 0x17861fe847c8bbf 0x17641f1849b0931))) (q (q (w 0x10762e7841c8937 0xdca2f1c1b5035d 0x7c14443738242 0x179e13285ca8bcb) (w 0x17a625784b10909 0xe2420a84970905 0x12e41f1438981ce 0x17b60ef85108bd7)) (q (w 0x108a2e6c3530b99 0x39c0c684110942 0x108e05480d4831b 0x10742f7c1e103e5) (w 0x10ca2f8c16b02a2 0xd941d045f38bba 0x102624b84088beb 0x5a2fbc10b0695)))) (q (q (q (w 0x11422fcc5670a46 0x11c422944518912 0x129c254843488a7 0x11922fec1f70bf7) (w 0x12a421644658962 0x15ac29380168bff 0x16a418a859a8a4f 0x14cc2bc80168c03)) (q (w 0x180e11582848a67 0x15f225ac4b507c5 0x1632302c53d00d2 0x107a303c3170632) (w 0x10e40aa860987fa 0x183614a821c8c17 0x183e2a883150aa5 0x18462c883150b3d))) (q (q (w 0xf22309c4b10849 0x184c21946158ba6 0x117230cc1a70c2f 0x147400b445d893a) (w 0x122425b451d8a9a 0x107e0aa83e3083e 0x554210c3ff0841 0x187608581b28c37)) (q (w 0x3da30fc4a9094d 0x1062291c5910a46 0x6ca1fcc0e707f2 0xb7220cc0df01c6) (w 0x352310c203040e 0x182c0fb462380d2 0x119e25484668c4b 0x18a6180862788b6))))) (q (q (q (q (w 0x117e1a185e108bd 0x8da315c1b507a9 0x42c1a6462d8406 0x18c608581608c5f) (w 0xa2414382370096 0x77c28b463380c6 0x173c257463583c2 0x143a257c3e303ee)) (q (w 0x77c28945cf83be 0x13fc0f585488c6f 0x80c104834e8c73 0x18f61a983428c77) (w 0x146628c8537002d 0x10663108419002d 0x43a31fc2ad05b1 0x90c1b8410f81be))) (q (q (w 0x12e2121c3a30742 0xcec1e944b988e2 0x91c1d24641866e 0xff424346438482) (w 0xce413683908c8b 0x8be11782888c8f 0x7e2324c16903f1 0x192e1f081690c16)) (q (w 0x1232248c49d0921 0x12c6219848d8962 0x7d2326c12302f1 0x193e1ee85fb8bf6) (w 0x40c325465183d6 0x194e21981f48c97 0x7d432ac5f303b1 0x196625083f08caf)))) (q (q (q (w 0x196e07380030822 0x7da247c4a9091d 0x10740fb465d83d6 0xfc4001465f82a6) (w 0x8ec31643f187e6 0x1986013828887e7 0xa1a331c3b5075d 0x194a1f9c28b07e6)) (q (w 0x10960d384250802 0x19960dd81bd09f1 0x7d42f9c5f303b5 0x872333c3e103c2) (w 0xffc21746698536 0x10be1bf83de87ff 0x352335c1e307b9 0xcd4194466d811e))) (q (q (w 0xff4213432981ca 0x10ac09481da8cdf 0xf2a200c40102c2 0xff421c442b86a6) (w 0xf840ef865687fb 0xff61fe84868caf 0x62432b448783f2 0x7d430b81a48ce3)) (q (w 0x47608e815c8ce7 0x76223ec66f08f9 0xffc0eb466f8312 0x10fc25084588ceb) (w 0x162a155c20d0556 0xa741904459876a 0x19c03485188cef 0x19ee0b1815e8cf3)))))) (q (q (q (q (q (w 0x134a2eac3e10ba9 0xf2a269c54302d2 0x5ac269467d85d2 0x130c269467f829a) (w 0x10ae1f0842a89a7 0x1a06033802501a9 0xb6411282ef0439 0x89416d468385ba)) (q (w 0xa0c16d468585e6 0x87415c82bb0642 0x11ea141c6850d06 0x47c0d7447b893a) (w 0x8ac1454687821e 0x1a2e02082868d13 0xa1a346c2bf0439 0x4941b8468f80d2))) (q (q (w 0x8721b8c39f0746 0xb72348c2ef05e6 0xbec10e4693845a 0x1a5e0c081b28d2b) (w 0xb6a0eac0eb03a9 0xaec10e46998d22 0xf5c0cf83c08d37 0x186c24f469d87a2)) (q (w 0x5f4075817a8d3f 0xd0c23e81a681d7 0xd441d983d082f7 0xf54093836e82fb) (w 0x4d40b0447d87a2 0x183614c860c8d43 0xa12351c0690515 0x1a7c21546a5853a)))) (q (q (q (w 0x484086469f8206 0x1a7c2b8863b0692 0x15342738577037e 0xb5c05482df05ea) (w 0x824101851f0c42 0x2c00880150a32 0x15cc0b6828b00ae 0x131c35185190d4a)) (q (w 0x80c2b583150ace 0x18ee0058011002a 0x1a7e29383150bf1 0x5a343c6870365) (w 0x18ea26fc4e709be 0x167a31dc205040e 0x10fa2c0c581062e 0x10fe10680030cb2))) (q (q (w 0x22c0438031005a 0x169a2cfc0b70172 0x8722c4c589062e 0xcec34e46598542) (w 0xc5c2a746a787a2 0xc5c276454f8aa6 0xc542bd46a989d2 0x14ea2bdc6070afa)) (q (w 0x1422355c5390632 0x1682356c58d0186 0x14f2357c593062a 0x13b2358c53b062a) (w 0x168a359c4eb062a 0x7da35ac595062a 0x49c1ea46558caa 0x185c0fc412787a2))))) (q (q (q (q (w 0x119c2594617834a 0xbc0e680b88d6f 0x934127843e805f 0x93e17a82d8849b) (w 0x1ae61f481eb03e9 0x18561f6861503e9 0xe9235dc3650749 0x1a5235ec16306a2)) (q (w 0xa7c32c469585f2 0x47608e81608cb3 0x112a345c0490d15 0xc12883f70862) (w 0xf8c25c84608d7f 0x1b0625983e28973 0xf8c25384a90965 0x8321ecc3d9094f))) (q (q (w 0xe6c1e84445888a 0x118623884608967 0x10a2361c43b0d71 0x69425d8429887a) (w 0x9c16c46c587c6 0x8c142402785ae 0x78c0ec46c7850e 0x9c11a82d68d93)) (q (w 0xa1436382368d97 0x1b1e17a847c846f 0x43a366c2f50641 0x1b3e0d681af004a) (w 0x9b6137826d0641 0x6ba2f4c5e907c5 0x47c1eb46d180fa 0x8ca1b4c3690696)))) (q (q (q (w 0x1b4e1a4834b0052 0xdce1a48373069d 0x10b621684a90d81 0xd941e846d583b6) (w 0x1b6612982368daf 0x1b2a221c4430419 0x11c423546db85ea 0xa8e10b82a288d7)) (q (w 0x14dc35582ef0d95 0x10b621681d888e3 0x1aae1f186b70601 0xe7a35bc22b05ad) (w 0x6ec0fc46dd86ca 0x173614685cc8dbf 0x642194c2090651 0x37c086419181c6))) (q (q (w 0xf0619d83c0821b 0x8ca118c2030461 0x81c15742338406 0x4de0708136855f) (w 0x442158c2070561 0x80c11a411181be 0x179e10285e6846b 0xe421b7c33706dd)) (q (w 0x18433c43918672 0x4be06c812e8cf3 0xd822ecc3eb0bb1 0x7f41284361865e) (w 0xd8e197836284a3 0x88a1c3c331070d 0x37419241fb83f6 0x37606e83268447))))))) (q (q (q (q (q (q (w 0x632192c05f0d41 0x7f435f40db81b6 0xc9e1f785f0831b 0x1a0a2f8c0110c65) (w 0x7f412646338c42 0xa0e3108282849b 0xa1fac3f50005 0x1044073400387ee)) (q (w 0x104620980e687ef 0x39a209c41501cd 0x110410640e7882e 0x105625d83e2841b) (w 0x10321f1c4b707c5 0x1274205440d8952 0x101624484048817 0x103a203c43d080d))) (q (q (w 0x1284239440f887a 0x10462518410882f 0x104a106c4a30419 0x11bc1fa4413892e) (w 0x10f6237844287eb 0xa201c4310805 0x37c00b40038862 0x3a6074801681bf)) (q (w 0x5a072c0e5002d 0x38c00b40e181c2 0x10c6297801681c7 0x5a220c52b002d) (w 0x14c400b444389fa 0x5e260801688df 0x3da004c00901ed 0x4c07b400f801e)))) (q (q (q (w 0x3de28f80f68027 0x372111c2010445 0xcb411140dd8402 0x37619680dc8403) (w 0x3da072c20901c9 0x15d421840f78ade 0x10c62b984408447 0x11ba220c5050885)) (q (w 0x131c00b44438aee 0x11be1f485ee802f 0x1b22239c0050be1 0x840d944898186) (w 0x12760618656892f 0xe8a250c1df03e9 0x1f434344a384de 0x176c21944a9800e))) (q (q (w 0x12ee3138304896f 0xe5a260c6b70a71 0xfe2263c28d0986 0xff40fb41e983d2) (w 0x51c32643f983c2 0x7e42e983ca89fb 0xe7c0b183510797 0x1c062451f8746)) (q (w 0x14be18684fe8a57 0xf72298c1810bc5 0xc5c260456f8c3e 0x7d2260c53d0d62) (w 0x15bc3604575896e 0x151c2b7c3b503c6 0xf1a2f7c3070a8a 0xd4c2708535037e))))) (q (q (q (q (w 0x11c431985410152 0x17442f786b10982 0xc1c2a1866b0956 0xed427f82bb057e) (w 0x8742a485450a8e 0x15ba29ac5370a7e 0x15142a384ff060e 0xddc143456f8a92)) (q (w 0xa7405083710cf2 0x1ac426084710c66 0xaec15f85350ade 0x14d629b853f043a) (w 0xf7424483a90601 0x12942ff84670adf 0x30c0f185db0d82 0x17c627f85450bdf))) (q (q (w 0x17c2313c3a907b9 0x17c629e8549060e 0x1464335c257050d 0x11f414e80a10cf2) (w 0x130423882d9004e 0xb0c29a85f10d62 0x14fc10e82bf0576 0x17f41ee40278a6e)) (q (w 0x11c61da830d03d6 0x120228cc02101bd 0x15d21b0c3610006 0x72c243453583be) (w 0xc8427085cd0986 0xc5c29c86770a86 0x14f42608541090f 0x72c29a84fe8983)))) (q (q (q (w 0x177a29ac54709c2 0x18521c0c3830702 0xdca2bac1cb03c2 0x19e4115828b06f2) (w 0x121c33b82ad0a82 0xc5c17785390982 0x14fc10e853d0d62 0x14d42a380270a6e)) (q (w 0x130627e839e890f 0xf541d9852f07b9 0x12940f081f5036a 0x87417c85db0866) (w 0x13f624385370a7e 0x14d60da83b307a9 0x12ba27ec4fd0a91 0x30c2b7454183c2))) (q (q (w 0xff41cc456f861a 0x13f429e43fd83f2 0x14e418b853c89fb 0xf740be83988a73) (w 0x10d421c861f0c8a 0x152431c830d03ee 0xa3429e84c309fe 0xbe433b85430642)) (q (w 0x9c24384fd0a72 0x9e29b853f043a 0xabc0bec0830951 0x12a601182dc890f) (w 0xb6c16b807d055d 0xe1e24183868987 0x96e12e825b04f5 0x7e212ec21f05b5)))))) (q (q (q (q (q (w 0x1fc0d7427b8866 0x13f611082ce8907 0x14de109823b0985 0x8a610982290985) (w 0xeba29cc1e103e9 0x8041d5453f854a 0x104c20d812e8a87 0x177e05382da8b9b)) (q (w 0x6cc0d8819b0321 0x179e15c85e68be3 0x8722fec36b0439 0x1b4a178c2f705e2) (w 0x1a7233cc349047a 0xd9436b86838586 0xafc13585ca8d43 0x84c1b5869c8b97))) (q (q (w 0x1b261c5839e8d7f 0xf5a370c1e103ed 0x50c0bc46e383a2 0x14bc2f784fe8dcb) (w 0x13fe2a2853d0a92 0x99613282670d99 0xf021fcc3f90731 0x13f2297c36f01da)) (q (w 0x196436444fd8552 0x12e625c84fc8a7b 0xc821abc3570701 0x78c2b745ef8626) (w 0x1b261c5821c8adf 0x18fa373c22b0691 0x179416d46e98142 0xaf410e45e5845a)))) (q (q (q (w 0x84c11284c28dd7 0x1bbe1da83dc8ddb 0xa1a378c19301b5 0x9a41cf46f380ae) (w 0x1bd614b83650c06 0x19a237bc2530509 0x84436c4669852e 0x1a6e133869a8db3)) (q (w 0xaba37cc1890ce5 0x1f435b46fb8572 0xdca37ec22b05b6 0xb4237fc349048e) (w 0xaa416742d18552 0x1c0e1da86148e03 0x30c180470583c2 0x1c1e161821c8603))) (q (q (w 0x13fe2a483e909fd 0xf02384c3650691 0x1c2e07683d30582 0xeee1de83bb0701) (w 0xef6012807d01bd 0x11ba386c1cb0abd 0xd741c0470f896e 0x6641ee471186b6)) (q (w 0xfda0ccc1e703ea 0x1b820b2c16502ce 0x7d20b3c1e10be6 0x5720eec1dd0382) (w 0x5d40ae45f386f6 0x1c56031828a8e27 0x1c5e08e811102c1 0x18a638082a90c51))))) (q (q (q (q (w 0x1a5238cc02902c1 0xe8a38dc2f90a7a 0x1a4144471d8716 0xaa425d84fc8e3f) (w 0x5ac1a983ca8977 0x13f609081108797 0xf42390c26f06e1 0x14bc23e46838d06)) (q (w 0xef416d452f8d3a 0x6240d243bd85ae 0xec436184948e47 0x6cc0d88181036a) (w 0xf840dd86728d87 0x6ec30b467383be 0x186630c81f88c2f 0x38a37dc6fb05b5))) (q (q (w 0x179c16d472580f6 0x8b434986a30512 0x77c0dd84248bcf 0x8f411a442587c2) (w 0x185a349c2dd05b2 0x42c0d8461787c2 0x38406f81608e4f 0x80c10286a28e53)) (q (w 0x1a405385e68d47 0x8ac02587168bcf 0x1862395c289050e 0x484086472d8376) (w 0x1092086c349069e 0x28426f41218132 0x8ac1a7442589d6 0x436115810c8e5f)))) (q (q (q (w 0x3b408f8191035d 0x196a398c5f1021e 0x186207fc10501fe 0xca41be410587c2) (w 0x196e0c481a28c33 0xcd419b86e70b55 0x1b7e0b586de8e67 0xa1a20ec41d02a1)) (q (w 0x8fc16d473584aa 0x184c0d14247848e 0x14d41d741a38866 0xb7c12e41a5834a) (w 0x14d60b486e084bb 0x1cde052809f0bf1 0x1ce6002800d0159 0x1c9239dc73701a9))) (q (q (w 0x1cf60d881ad014a 0xd2a39fc0890175 0x264396474186ca 0x1acc0b4872d87c2) (w 0x8ba3a1c315099a 0x1c0c2d2422f80ce 0xe023a2c31505d2 0x2e435a82b70062)) (q (w 0xf4c16f8365016e 0x16741d9819507aa 0xa4a0cac5690a4a 0x1b41c0820d08ae) (w 0x167c063803100b2 0xc4418780b70172 0x19dc1c086b48063 0x181c01882df05ce)))))))) (q (q (q (q (q (q (q (w 0x15a4292859d0af6 0xf741878307062a 0xc618a83e1032a 0xd441b283950d69) (w 0xc41ed83b307a6 0x7ac3a285a70306 0x187c04c8617062a 0x191421b840b086a)) (q (w 0x6ec0fc8439080a 0x1692018c16907c2 0xc42d440598312 0x1abc28584cd0d66) (w 0xc543a1810301f6 0x77c0b486248063 0x35402b84cd0a16 0xf8404f81af00fe))) (q (q (w 0x149c062868080db 0x154c39e80f900da 0xc542b5857b0062 0x24009869e8063) (w 0x27c34f406d8c22 0xed42d440c7814a 0x190c36441958b4a 0xc3e0c486728527)) (q (w 0x142c04c80590ce5 0x1a5a02cc6b3062a 0x4a419381d701f2 0x31c0e8806d0296) (w 0x7ac0f680590aa6 0x142c1e8819f0b52 0x15407584330bba 0x534263837f052a)))) (q (q (q (w 0xa7435a839906a2 0x6d40fc84390c8a 0x13340b4828d0062 0xc9e2bd831507c2) (w 0xa43418347021d 0x55402b83210512 0x5342bd861101f2 0x52c138805488af)) (q (w 0x3fc35786a101d6 0x4a402b837f02aa 0x3541ee83df0772 0x16a40f681d7007a) (w 0x77c32b807300fe 0x6cc0c085a50be2 0x744036813908ae 0x1642a980c7039e))) (q (q (w 0x18441938321060e 0x5342b485250b3a 0x10cc2ee85d70a16 0x5a40fc84350c3e) (w 0x6d41f08315099a 0xb342cf40558062 0x1642a986c3025a 0x94c14385a901a6)) (q (w 0x142c2b485250b3a 0xb7c21b840b0d66 0x184434a8259063e 0xd2c19181530ad6) (w 0x10cc2eb815501f2 0x5a40da83e103f2 0xf3c2bd8315099a 0xc542d2803100aa))))) (q (q (q (q (w 0x1a5418f857b0db2 0xc542b5861100aa 0x15c129828680b3 0x1a5418f857b00b2) (w 0xc542b5861100aa 0xa7426083a480ab 0x16941da860080b3 0x169c17483c90b4e)) (q (w 0x7e421b85d100aa 0x6d426686b302d2 0xc618a83e10062 0xe5c1f8838507ed) (w 0xa440168089010e 0xf842cf80b9016e 0xba40ca83c880ab 0x10dc2e886b30b4e))) (q (q (w 0x5a41f081b503f2 0x39a036c315099a 0xd8c09c82390e7e 0x73c0e88481001e) (w 0x25c2a9800307ea 0x167402a80990126 0xdc18a85690a4a 0x1c2044c3c3036a)) (q (w 0xc222804f0522 0x22c043809701d7 0x46c1af80bb0172 0x15a4292859d0112) (w 0x2260da8037062a 0x554043805b01d5 0x22e08d8115016a 0x2cc20881e50199)))) (q (q (q (w 0xe5c0388261070a 0x11fc106804f0522 0xb9c165808b06c6 0x1b41e1808905c6) (w 0x14942ce8611067a 0x142c01880370ad2 0x103421985d70d66 0x191421b840b086a)) (q (w 0x6d40fc8439080a 0xc54266816907c2 0x1412b83f2809f 0xc4030804f00db) (w 0x15ec0a680590d6a 0x1c6030866a809f 0x2261cc828d0af6 0x53402c86b5009e))) (q (q (w 0x10e4322857b0062 0x5a41f081b503f2 0x1b2027c315099a 0x15ec018805980c2) (w 0xf8433e408b867a 0xd9404486b48167 0x1abc05985a70113 0x191402783510116)) (q (w 0x7e421b84390ba2 0x1acc01883e1036a 0x13e18a84cd02d2 0x1b41a883e10111) (w 0x174432280b30b4e 0xf840fc84370872 0x1acc2bd803100c2 0xd4418a84cd02d2)))))) (q (q (q (q (q (w 0x16602c857a8113 0x122c21d865d0b51 0x22e1f0828d0732 0x1a541ea82c30641) (w 0x22c1438255043a 0x1641b283670d6a 0xd4404481cb0b4e 0xc4030856b0c22)) (q (w 0x5a4359850b0af6 0x1660278315099a 0xf5c18f87350d29 0x18418a856b0c22) (w 0x164027857b0062 0x21c0168360809f 0x2dc05c80550416 0x1a2c336802f0b3e))) (q (q (w 0x15a4292859d067a 0xba40308037062a 0x15ec018806100da 0x10e4322840b0a16) (w 0x7e421b85d10166 0x72c266816907c2 0x1acc18a804f0b4e 0xbe1dd8600805b)) (q (w 0x1ad41ae835b098e 0x2cc1e4802d053a 0x10dc21c85d10c8a 0x169c17481cb03f2) (w 0x13343598169009e 0x15a4292859d07c2 0xb62bd814d062a 0x582018c23d0c59)))) (q (q (q (w 0x184c0d380f906f6 0x23c14386b90866 0x1ac4063860f0376 0x181c01686050af6) (w 0x180418a850b0d66 0x3e42008432806f 0xf840ef812103ea 0x2f4359850b0376)) (q (w 0xc54302803701aa 0x13e01686b10c0e 0x77c1f085e303e9 0x154c062807f0a16) (w 0x181401b80d5009e 0x1560168607062a 0x166109823d0bdd 0x584085862d0422))) (q (q (w 0x10cc2ee81db0252 0x3140ef800700aa 0x35405e804f0aa6 0x1ac4144850b006e) (w 0xc5401686050af6 0x16423940378c0e 0x12412a80d50e72 0x18141438289006e)) (q (w 0x15ec01686b10c0e 0x174c2154037862a 0xf840e582e903f2 0x6141aa8356809f) (w 0x19140ec83db0732 0x10e405e85dd0c3e 0x16940f58433086a 0xecc2d481f901aa))))) (q (q (q (q (w 0xf5c1e881b50356 0xdbc357804f0b4e 0x1cb42a981070216 0x14942ce83e101f2) (w 0x1ac430386050ad2 0xa34359850b005a 0x1834159831f0532 0x1ad40b986110ad6)) (q (w 0x13342bd8037053a 0xc7c1eb404f862a 0x50c0bf81250246 0x57c01b829d02c2) (w 0x18142bd86b1009e 0x1563038315005a 0xf241cb835b005d 0x10e42e886450166))) (q (q (w 0x72c17481f9086e 0x5fc08980550b4e 0x13c0b0815f0286 0xa3414e86b502e6) (w 0x181426686b3006e 0x14942b4802d0d62 0x181c1f083150b3a 0xdac1cf402d8af6)) (q (w 0xde110827e805f 0x4da027c28f0731 0xfbc2e1405581e2 0x78433a841480b3) (w 0x38406f815a810f 0x22607b800f0012 0x5740ad80410a31 0x22600980888083)))) (q (q (q (w 0x3a2045c2bb055d 0x382059c05f00ca 0x56c0af813100ca 0x4cc0b040b582ea) (w 0x1ae085806a816f 0x56c032811f0221 0x2a420c40b982ba 0x31e156821c8177)) (q (w 0x336053802301a9 0xc4a075c4590b0d 0x7ca07fc2110426 0x940af41118346) (w 0xbb41c04025803e 0xe5208ac1cd038a 0x1964190411b86a6 0x130c00382348243))) (q (q (w 0xba42714125855e 0x42401541318abe 0xa8a015c065014a 0x1a7419081398426) (w 0x6740d6414b8d06 0xb5c11f86ca8347 0x716021815a8357 0x6c40d6807b0321)) (q (w 0x736031872a80f7 0xa4a0e2c1c502bd 0x7961eb83d30582 0x22a016c2c90059) (w 0x2a439b408b8102 0x82e103869a83db 0xba106c3e90dc1 0xf94377402f8536))))))) (q (q (q (q (q (q (w 0x8fe18a82d08473 0x14da12ac1330e25 0x85435f42418482 0x9c6211873a842b) (w 0x732148c3170971 0xfac24d41cd800a 0xa6e1f284708527 0xfe2151c3e90c9d)) (q (w 0xc5c25d42b387ce 0xb2e19787108583 0x147a0ccc3e90331 0xc5438042cd87da) (w 0xb8e17b86ec85a3 0x14d20b3c3e902cd 0xfbc36f42e787d2 0xc5618a8628864f))) (q (q (w 0x21a197c3e90a81 0xfbc1e5408787d2 0xd5600f84a88697 0x14aa1abc1090be1) (w 0xd1c27e435d800a 0x8841a140298052 0xd7e03f8190868f 0x1ec0c88007021d)) (q (w 0xcdc19c83a08323 0x162c11085bc86c3 0xe0611a82da86c7 0x3540d7819d06bd) (w 0xe161b283d286bf 0xe5639e810901bd 0xeee04f80a50e51 0xf0e1e9819d035d)))) (q (q (q (w 0x1ca21e5c1e30471 0x27c24143cf8026 0xe541dd862307cf 0x18821fcc6a300d2) (w 0x7b600585f903da 0x10062cb83b50b35 0xeaa099c13302b5 0xbac08a44058552)) (q (w 0x16c41da85b4822b 0x4c072440b8b66 0x104619a8009001e 0xf0222bc01301bd) (w 0xed42df4459857a 0x4c42a844718b86 0x11ce161852e8263 0xb74310823d0d19))) (q (q (w 0x28c0d742dd85b2 0x10c025828688ff 0xf9425382388087 0x17ac22982808097) (w 0xaec35b86b28503 0x139c278860d0b96 0x1a4437e84de8903 0x180c144826700c2)) (q (w 0x8bc27384f10456 0xb72117c6b30902 0x99c1058257084a 0x10bc1be42dd89e2) (w 0x197c21a81290c3e 0x138402b816905ce 0xca416e868f050e 0x3fc25e81eb0bca))))) (q (q (q (q (w 0xf8418382f509b6 0x8be359802d045e 0x13dc26d81690535 0x13b434784e1097a) (w 0x1a12117c22f09f2 0x8bc12b82dd084a 0xc6c359802d0bca 0xa2406982da845f)) (q (w 0x13ea112c22505e6 0x8be354831d045e 0x3820f9c60b03e5 0x5ea070c0130012) (w 0x40c2dd417b8206 0x72c1a542dd8abe 0x10960b581f68697 0xe42217c1870351))) (q (q (w 0x6ec275427384e6 0xd612280348723 0x91619d833707a1 0x1cf219dc3e90e1d) (w 0x3c40ea4481838a 0x8f4189812083ab 0x16442b386a5043a 0x79e0f381e8847b)) (q (w 0x7a617e82b50555 0xe1a155c5fb07b5 0x84c11e42b58826 0x8f614e8567046e) (w 0x76404780bd0c45 0x62430985dd0e46 0xe1e0b9804e85fb 0x1422241c57b0bb5)))) (q (q (q (w 0x15ec19d448b861a 0x3e4094815b02c6 0x177417e865b03ae 0xfa40fa84330c26) (w 0xe442cb818903c2 0x8427e42fd8aa2 0x126e1d9853e8043 0xcba17ec2fd0b35)) (q (w 0x5a4265416b82d6 0x107620e846e894f 0xd141ac827903f5 0x11d422380dd0682) (w 0xfc41fa800307ee 0x184c23c81a70032 0x4ac0c48183030e 0x4440f98433025a))) (q (q (w 0xfa419d846f083a 0x15941c8810303c2 0x129c2cd85210b1e 0x75c0c485968033) (w 0x10cc2ee81e10aa2 0xee41d640dd88de 0xfd423b80e70402 0x40407d80750006)) (q (w 0x19bc0c4865b0e46 0x374096812b0b2e 0x10cc30985dd091a 0x14842c7856508de) (w 0x641c881e10aa2 0x14ec2cd8551094e 0xedc1d6401985fa 0x1d623a80e70402)))))) (q (q (q (q (q (w 0x59a06ec12b02a1 0x74429140e78252 0xe3c2fe40fb839e 0x1bc2080c3a3074a) (w 0x1de0ed81d700ee 0x6b40e280250e49 0x13aa012c10b0e4e 0x92088c1f50396)) (q (w 0x8340fa8163036a 0x18c2095c1e107d2 0x39e00c86ad01ce 0x1634096c29b0a11) (w 0xf1a0c1c5970b32 0x44c1a882b50386 0x58c09e82430742 0xf6c1bf82610306))) (q (q (w 0x10dc30f85d10472 0x14842c8858f086a 0x165c2cc81e107d2 0x7841f481110726) (w 0x45427541118b32 0x17441ed85d9078e 0x159421a84370c3e 0x44e1a985210b1e)) (q (w 0x83408ac1730995 0x100408885950226 0x16642cd81e107d2 0x122c11c41118b26) (w 0x10d430f85970b1a 0x159c29d81110256 0x16642cd81e10032 0x1634253812c8223)))) (q (q (q (w 0x1664088859b0b2e 0x44e197859a8223 0x1b641d183770479 0x1422095c567053a) (w 0x12941ff846b0ade 0x4ac24184150bd6 0x165c2cd83e90b1a 0x2d2095c11302c6)) (q (w 0x19dc07d8233000e 0x18bc341821507ae 0x4ac08583650e36 0x6408885670b22) (w 0x165408a832e816b 0xc0a05ac59b016a 0x122412583dd0752 0x119430f83f3061a))) (q (q (w 0x10d408485090bba 0x3ec0fa80b70866 0xfa403683f9036a 0x16342cb859b03c2) (w 0x2d42bd80690d5a 0x39a05bc0190222 0x1a405b810b0cf6 0x642cd80b50af6)) (q (w 0x14ec2538112816b 0x16c0f940b7816a 0x2340e380fd00a2 0x112c20484130806) (w 0xc0c0c682510892 0x98c01c81410752 0xf7c0c2818b056e 0x324065816707ba))))) (q (q (q (q (w 0x1424356830d0912 0x1774232840d0c3e 0x129c1068433086a 0x163c2cb858d0c0e) (w 0x166c0f083e90a42 0xe605b80b50a76 0xe82028c10700f5 0x1c34271405b83ca)) (q (w 0x3c070407b8cca 0x40c20f408d81ee 0x135c0de84c4816b 0x32e1b283d6816f) (w 0x38610482030691 0x8d2073c1690989 0x77c25f40fb800a 0x24009843081fb))) (q (q (w 0x50c0464109801e 0x4262d68108811b 0x1ccc37f822906e5 0xb6a088c33d0456) (w 0x2422b41138456 0x13a08ac00f01ee 0x1b3a027c16d0bd2 0x7401a412b8322)) (q (w 0x4b60a48272806b 0xda0a0c01103d9 0xfbc1c340378632 0x52610c853c8287) (w 0xf0a0b3c20f0db1 0xfac08d416d839e 0x60e19882b48237 0x4020c2c1ff03d1)))) (q (q (q (w 0xc5c140410181e6 0x16e1b0805a830f 0x5220a0c0150281 0x1840714149841e) (w 0xd5401186fa8317 0x6460618516831b 0x16820d3c28f006d 0x13d20d6c50f0186)) (q (w 0xed427d41c585d2 0x1b6031806c83b7 0x56630c8159050d 0x1420f2c24b06f9) (w 0xc341e5405181da 0xa1c0a3864681db 0x95c031815d0c32 0x20c2f841e9826a))) (q (q (w 0x1a8c39441ed8366 0x7ee04f862283e7 0xe02107c4b70c91 0x1a4c15782130572) (w 0x5dc083815a8453 0x8e604186d08467 0xe211ec3e10ca9 0x1c1ab4243805a)) (q (w 0x152431c870284a3 0x18d411e42638a8a 0xb41ae8270847b 0x9ce002857b00ce) (w 0x9e6139835d0845 0xa062d083170b05 0x63613c80070319 0x9e62d183170b09))))))))) (q (q (q (q (q (q (q (q (w 0x65215ac3170999 0x198a075c0eb062e 0x2ac0c641958962 0x1a40f9418d84e6) (w 0x9ce31a82a283e7 0xf841a981cb07f9 0x7d42ea80fc856f 0xae618f82da81fb)) (q (w 0x1a1400a80c70c65 0x9ce0e58272818f 0xa12174c2f30dd9 0xb5a142c203040a) (w 0x13da17ec2070406 0x13ec26d84ed0536 0x72c1a582628537 0x30c11e42638536))) (q (q (w 0x1c0a11ec5a70a2a 0xc0e2de85b90b9e 0x98c21b847107f5 0xa6c0e5830303f2) (w 0x60416c82df047a 0x7ec343817d09a6 0x90c054818d07c2 0x5741bd828683f7)) (q (w 0x41c0ea817f063e 0xb6434381b300d2 0x7ec040807f07ce 0x90c054818d0832) (w 0x11f415e852e80ff 0x1fc17a824505b2 0x1fe12182e90152 0x1040bf81470c31)))) (q (q (q (w 0x1240238731023a 0x1fc00680610846 0x63412180a90282 0xf8407e4041805a) (w 0xd0c12e842a8093 0x1744219847906a6 0x91c297407f886e 0x12207ec2f50296)) (q (w 0x3e407e858900fe 0x20c11c81b3036a 0x2a43498229055a 0x16042bd828104f2) (w 0x9ca020c18d0082 0xce41cf407f876a 0xe2c1b840fd866e 0x3f417a81078d22))) (q (q (w 0x5040548685053a 0x47602082430592 0xa1c343817d0315 0x19dc16c820b0d1e) (w 0x50434280fd023a 0xa7412182c90152 0x185208ec041031a 0x4742bd414b83d6)) (q (w 0x16a418b858a82fb 0x1b342c0810682ff 0xc8417982c90282 0x41e08e817d0082) (w 0x62e2be849d0a0d 0x7ee16d80ff0469 0xbd417987210d21 0x5042c0810703f6))))) (q (q (q (q (w 0x474020818d0152 0xae2083c17d0592 0x41c15082350152 0x634020811d02fa) (w 0xef4072872e8083 0x1a42072c22b0dfa 0x81402280e50dee 0x1ccc301822b0512)) (q (w 0x90c020833d031a 0x41e15a84c8808b 0x10dc2e880eb0791 0x72c08385d507c2) (w 0x9e419082df0d52 0x11412186cd0b12 0x1ae03581b2823b 0x20c035417d8846))) (q (q (w 0xaec1578423001a 0x63418d82d90116 0x90c02280a90082 0xc5c285406b823a) (w 0xe2c166408b8a0e 0x1142c486a90396 0xc8434882df0d9a 0x3f412182c90282)) (q (w 0x72c151411d80d6 0x1a840f5858901d6 0xc1c18d808b045e 0x3f408e804502fe) (w 0x1932022c04100d6 0x6bc1d085f703aa 0x604191837f06a2 0x198c1d583db078e)))) (q (q (q (w 0x1694246861f0ba2 0xc342198435086e 0x3ac0e582a30d72 0xaf40f586d70b12) (w 0xb6404586a9054a 0xf8414f86590d22 0xb240a080a9008a 0x1ae0bf85810082)) (q (w 0x5f208ec31f0089 0xabc00680810106 0x1140c6806b0272 0x104054811d05b2) (w 0x1ccc1158698801b 0x2a40a0800d052a 0x114020833d0592 0xf8437c400d8486))) (q (q (w 0x1161f082aa8083 0x6f40c4819508dd 0x6f4081810480d7 0x138c15b85588103) (w 0x1a42041c00d0ab6 0x1a4208ec20504a6 0x95c07241398716 0x18920bec5e50c06)) (q (w 0x14542a381eb05ba 0x63600683e10b8e 0x99c137860306e1 0x756239847c832b) (w 0x9bc1be8043026d 0xf0410e80f104ce 0x17b430a40438586 0x174c024413788e2)))))) (q (q (q (q (q (w 0x1442024c1370856 0x143a09bc5bf0ce2 0x52a0fdc5b90ce2 0xb320a5c17f01d6) (w 0x4e616f80fd0272 0x52a024c0490605 0x153c35481bf05be 0x8ae0458589001a)) (q (w 0x12616f81390091 0xa8a09cc22b0641 0xc1c04581eb01d6 0x16240de817f0272) (w 0x1ae209cc00d0a9e 0x151a115c00d00f6 0x8f626b85bb0c96 0x88c28e830f0881))) (q (q (w 0x179416c808f0142 0xc841178071001a 0x65410e82bb04bb 0x6561908139050a) (w 0x1a4347837b0e2d 0x1ac2a44263801a 0xb640a982a50a8a 0xdf402b80d30252)) (q (w 0xc84133826d050e 0x5f42f282630652 0x3b4280406b850a 0x1ac2b085530aba) (w 0x187c12e82bb0626 0x7e421984350bae 0xf842f2826309a6 0xa140be8321001a)))) (q (q (q (w 0x4e4006807b032a 0x82c379818c80d7 0x5cc2f2825d04c6 0xf7c1bf83710b82) (w 0xf8411584350c3e 0x14540f58321060e 0x4e4142817d0b8e 0xc4a035c06b09ae)) (q (w 0xc8403582190436 0x180c142804880d7 0x3403d8139023a 0x12411e855e8093) (w 0x1a3c301800d00f6 0x4e408e828700ae 0x10ec2ea84ce8093 0x6fc2d5842b093e))) (q (q (w 0x3f427881090dce 0x3cc19b85b30aae 0x12407a833501de 0x4e4006806b05be) (w 0x1ae05080c68093 0x1692024c0490485 0x4e2076c587062e 0xb401c8049044a)) (q (w 0x151c16e81048093 0x112079c00d0abe 0x8b42ef410583d6 0x3bc0e986408213) (w 0x1a8430c40ef81ea 0x50c16c82790416 0x75c0c5808f0252 0xd440768189061e))))) (q (q (q (q (w 0x17742c0857b0d06 0xf7c1bf84390c8a 0x7ac1f084350c3e 0x5fc35c8433060e) (w 0x342a781bb0116 0x8bc083831b01fe 0xd9433c40f58092 0x3d4366857a820f)) (q (w 0x1541be40f58092 0xc4c1ea826d03a6 0x98c10582bb0086 0xdb4194807104ba) (w 0xb8c34181090d42 0x3407780f5050a 0x752021c31b0092 0xa14171804302fa))) (q (q (w 0x124077831b01ea 0x340168019001a 0x10c36682428087 0x74c1eb40438092) (w 0x1b5c1b48365077e 0x143c06181fa8093 0x30c33840558b42 0x3d611d82d681df)) (q (w 0xc4424681850cc5 0x10cc04882ed0662 0xc3c0a5810504e6 0x5fc016808b0d72) (w 0x3b40c480eb037e 0x1aa42c4800d0a9e 0xcf4066823481d7 0xa9423b83b10402)))) (q (q (q (w 0x15a416c82db0006 0x25405e80bf01ae 0x196c244808f0122 0x9040c480410ce2) (w 0x184c2ee848d01da 0x7840fa808b0866 0x153c07582f50376 0xf840bf86a90af6)) (q (w 0xa045c043001a 0x25432b8445017e 0xbac17682610122 0xa8c02280410a1a) (w 0x15b4294832b0aea 0x342ab818903c2 0x4dc2ad40038b62 0x7e421c8645072e))) (q (q (w 0x1c5c30c84d306fe 0x34402382570d12 0xa341f080bd018a 0xb400c8043053a) (w 0x1843444041801a 0xa7408880e506f2 0x116084863b0086 0x14cc220830d00fd)) (q (w 0x11e29382230886 0x3cc041808100a9 0x35401384d3011e 0xa341f0806103d2) (w 0x22c14c829d052a 0x1fe006807b0086 0x10403f804709bd 0x106006807b0116))))))) (q (q (q (q (q (q (w 0x16d4205800309e1 0x114020806b0b66 0xa5418f810900f6 0xb400c80430116) (w 0x19c06a4003801a 0x137c0dd80ee8083 0x149c111851d0882 0x40c02a4045801a)) (q (w 0x14040618666808f 0x54402385610aa6 0x7e421985d7001a 0x4b430c404787c2) (w 0xacc2ad404d809a 0x10c146800d0ac2 0x13ec15984f480ab 0xf5c1a880550376))) (q (q (w 0x1340948047036a 0x134c15e8633019e 0x1a240f486c7004e 0x1834022806104ae) (w 0x18ec084824500d6 0xb400c800305ea 0xa54146800d07c2 0x10c0458299053a)) (q (w 0x3631a81f08007 0xef2013c1910b51 0x7c16d40298052 0x108c16d82350046) (w 0xc2f540238152 0x10e001832e805b 0x1c82022c26b0945 0xdb4371404784d6)))) (q (q (q (w 0x31407d82da809b 0x12ba011c0230152 0xfb42e340558006 0xfa42d4406187d2) (w 0x1661f4805880cf 0x1ae15d82bf0d95 0xe7a03fc0030d55 0x1ac092408186da)) (q (w 0xc167406b8d96 0x22e00182fe8107 0xc12048c00305a5 0xc13e40958006) (w 0x336001827e817f 0x176a067c0030d89 0xc20a40d58006 0x39600184b481af))) (q (q (w 0xf8a075c0030d81 0xc2b740ed8006 0x3ce001825a81df 0x21a07dc00309fd) (w 0xc18040878006 0x4460018292820b 0x12a08ec00307b1 0xc216404b8006)) (q (w 0x4b6001816a824b 0x1b5205ac0030169 0xc02741378006 0xe001820e809f) (w 0x3ea09cc3e90b89 0x15c02e814b82ba 0x54e1f4859a82a3 0x13ea0b5c3e90ac1))))) (q (q (q (q (w 0xfa42de417d87d2 0x20e22f808282ff 0x41e3848203020d 0x15e20c2c3e90b69) (w 0x1a407d418b87d2 0x162c02e84d8831b 0xfa42c5419187d2 0x1a9410582d6832b)) (q (w 0x7561f484d8837f 0x860ad802102b9 0xbf409080450625 0x32c0cf8458808b) (w 0xdd42fa41218dae 0x1260e980490246 0x82c15d868f090d 0x3ea0adc0a905b2))) (q (q (w 0x7d40da8163004a 0x11fa012c1f7084a 0x28c31f415d831e 0xf541b586ea8147) (w 0x91c1b7418f87ae 0x73c0d1838483e3 0x1b740a386ba8347 0x7e630f80ea828f)) (q (w 0xd3a0fdc4970d0d 0xa740a342018216 0x82e154807e828f 0x1b5a107c2a90129) (w 0x1c6a10dc3650e36 0x94c34a422386ca 0x8960c280610316 0x1aec326870b02f1)))) (q (q (q (w 0x8dc3478365028e 0xa7c17d82f5044a 0x614030818b0d2a 0x9c18a414780b2) (w 0x9bc03386dd06c6 0x54c16f8139060e 0x62c34a829f05ea 0x51c02c818500c2)) (q (w 0x19c1548082844b 0x17c01f816101f2 0xdb40a2805302f2 0xe7c1d1827506a2) (w 0xbd40a982df0272 0x1840c58695053e 0x3ea01fc059030a 0xe2c01f4053872a))) (q (q (w 0xbd40a985bd06c6 0x62c34a8225028e 0x88c02c818500c2 0x18402c81850316) (w 0x19c01382c0807f 0x92c13486dd0b7a 0x4e40a38195007e 0xa7c17a815305be)) (q (w 0x614030818b0d2a 0x19da01fc3e900b2 0x16401f81850d06 0x6d4006408380c2) (w 0x58c030803f07aa 0x10ec133821d0586 0x8dc125808b08da 0xaa418386a1053a)))))) (q (q (q (q (q (w 0x20c1b580670272 0x6140c5806102a6 0x3601f80590cee 0x8dc00683770745) (w 0x19dc350808306d6 0x1640c2818b053a 0x5f2006c03f00c2 0x2bc0be40838132)) (q (w 0x103c22e80c90122 0x41418a846d08d2 0xfa431a8517004e 0xc1c09c80670552) (w 0x614350817f0442 0xfc190800d032a 0x9e030805902a6 0x214015805f01bd))) (q (q (w 0x3440c081fb0366 0xecc22c82c5075e 0xf5c1e88035039e 0x23c041816b009a) (w 0x113c247845d0122 0x8c41108037089a 0x54c030813902fe 0xa84146800d032a)) (q (w 0x6140c580590cb2 0x3ea015c03f00ae 0xe840b1817502aa 0x3e408f8411071a) (w 0x1144066821f069a 0xeac24a84930842 0xefc1eb86d30646 0x4e401586d70766)))) (q (q (q (w 0x340ca803f00c2 0x9c32c82a1051a 0x15c0c2818b00b2 0xac15480668057) (w 0xb1a015c1530272 0x17c40d983cd00f2 0x20c0b581b103da 0x196401f8061063a)) (q (w 0x23c0c2818b00b2 0x3e403382a90122 0x113c22e847b0686 0xd940bf8221006e) (w 0x4e402b802b06a2 0x340ca815300c2 0xae02c8027051a 0x116c214848f0349))) (q (q (w 0x20c0c4809108c6 0xd601f80610272 0xefc09582550111 0xf5c06583d5073a) (w 0x241e74037809a 0x1ba004c255001e 0x24416880b102d2 0x1154227840708ba)) (q (w 0x2407d8191019a 0x13401b81cf02fa 0x340ca803502d6 0x6140c58659051a) (w 0xfc015802703aa 0x4e40a980670552 0x186a007c06100b2 0x3ec24a81630322))))) (q (q (q (q (w 0x47c00483ab0742 0xefc191837501f2 0x1b4c065834d0766 0x8840bf83650dae) (w 0x19c154800f043e 0xfc03081390056 0xa84006819502a6 0x62c02c80270cb2)) (q (w 0x9c40144009830a 0x3ec09a815f018a 0xb2402b819102a2 0xe74156819503aa) (w 0x196436d82bd07a2 0xfc0048215053a 0x164030818b030a 0x4d4014815e801b))) (q (q (w 0x792007c0b90166 0x11440ab80bf0252 0x40c32d84270c12 0x5ac0e9800f01f6) (w 0x5fc0ca828d0046 0x49c0c781b5055a 0xaf425983d1073a 0xca414f86590db6)) (q (w 0x2409c8215053a 0x1840c58185007e 0x122006c00d00b2 0x32c1df82d90152) (w 0x2400686d70242 0x62c32c8061007e 0x3ea006c059030a 0x74c0bd80e9039a)))) (q (q (q (w 0x5fc0ad80a102d6 0x1794341836d06a2 0x1a8403581bf043e 0x16410a81850316) (w 0x6d415d82d9011e 0x3419082c307aa 0x3e01f80610012 0x74c07880690c99)) (q (w 0x3c403481788047 0x8a013c3d50782 0x994143802702b6 0x1ac0078045043a) (w 0x1a0c1b6818b0d42 0x8540c2800d0642 0x164030803f0012 0x87436e81668013))) (q (q (w 0x382006c02f0cd2 0x17dc07d400f86ca 0xd9407086d28047 0xa606a827a804f) (w 0x352015c2a90121 0x354329402f8012 0x7d201bc009006b 0x114c016403f8012)) (q (w 0x16606a84988093 0x152030c1f907bd 0x1be0ef80678012 0x18203cc1730085) (w 0xed408e406183c2 0x47c00e80328107 0xf5c124834d0512 0x7617d8367044e)))))))) (q (q (q (q (q (q (q (w 0xaa006c38b0019 0x24016402b8442 0x242698054805b 0x21614780cc8067) (w 0xc431682130bdd 0x1b409a86308063 0x1a435180a90776 0x22610b814880db)) (q (w 0x14e200ec2990039 0x3c10d409187d2 0x2be07e83708133 0x6aa058c2fd0d95) (w 0x84402340b385fa 0x2e606c85cc808f 0x9205fc207031d 0x914297402587de))) (q (q (w 0x1ae17e806a8193 0x11a066c00903ed 0xf9404140478432 0x1861f480608107) (w 0x69a068c6ed02b5 0x6ec01a40498092 0x3860b9805481bf 0x2be05782f30641)) (q (w 0x1c6c00e87070641 0xd9414e80890132 0x2061c58080803b 0xf7c0cc813d07ed) (w 0x2660fb81f5022e 0x75c01e813b0171 0x18ac35c40b983b2 0xa2074c0d70876)))) (q (q (q (w 0x2407540298012 0x3c6004820a81d7 0x4da07ec1df0a0d 0x136a082c0c303be) (w 0x3741fb411d8396 0x3760db81b902ca 0x3204dc09b085d 0x2406b400d842e)) (q (w 0x49e12b8714823f 0x163a09bc0a50081 0xcb42ce85af080a 0x31409b413b8666) (w 0x1ba002c007000a 0x7c330400782e6 0x31631a8034803f 0x31203ac19300e9))) (q (q (w 0x31628a83eb023a 0x45608a84110e81 0x4ba058c0f50161 0x1dc06d841b0002) (w 0x7040dd80b90826 0x35c01a805507fe 0x240a685af0a5a 0x627b85c503d6)) (q (w 0x13540b4863700a9 0xe2203bc5450012 0x5c400040d784be 0x135402a807702de) (w 0x144c2e281e30272 0x1de0cd861c8003 0x37a06dc00901d9 0x78401a40df8012))))) (q (q (q (q (w 0x13e40ed811081db 0xbd427982df0002 0x11c1c580ae81eb 0xbd407a84f50cb2) (w 0xbbc27884e70d22 0xf9402c83c4808f 0xb7c00084fb076a 0x2241a882f509f2)) (q (w 0x16627884e70d22 0xfdc15384170a85 0x2261da813f0596 0x20c18481e70889) (w 0x139426e81970112 0xfac072849109de 0x1d2041c35b0232 0xc241c182cb087a))) (q (q (w 0x137404183dd07b6 0x12941da84ef09ca 0xfac072849101aa 0xf14276835b0232) (w 0xed438280d50932 0x1a4412c82df0002 0x11c19e84f109ce 0x13d417a84f907d6)) (q (w 0x12a023c4fb00b2 0x60c1ed405983c6 0x5c418584a50386 0x12c02a803502de) (w 0x12f427683b501aa 0x13e41f281e10002 0x12e27d839309ba 0x2405f81b501d9)))) (q (q (q (w 0x13c4366829f0162 0x15602584fb008e 0x11c02a821500d5 0xb0c07440558096) (w 0x1ae02380090cee 0x138405a80d109c5 0x58c14380570d1e 0x1ac10e804504ca)) (q (w 0xa74004821509b6 0x13cc02580550cee 0x13ec02384e709e2 0x13ec1868058808b) (w 0x12e26d800109f2 0x13ec26d830d0ca1 0x1b5c0da83b30012 0x11c022804b0196))) (q (q (w 0x1c26d404589da 0x11602284f5097a 0xd6004807b0069 0x158a023c29d050d) (w 0x12e10182050d4a 0x49403f84a50c4d 0x2e202ac00901aa 0x16608b8189036e)) (q (w 0xf12035c1750265 0x241ed40758012 0x20e00483dc80ff 0x33a044c0090731) (w 0x2407240af8012 0x2d600480ee8163 0x77205fc0090521 0x2409240cf8012)))))) (q (q (q (q (q (w 0x356004818681a3 0xa027c009009d 0x2425040038012 0x126004804881cb) (w 0x382074c0090209 0x2404c40e18012 0x26603785148013 0x1472076c1df006d)) (q (w 0x62405740ef8176 0x77c17a8034815f 0x8fc2a940358a02 0x6416f802d08c2) (w 0x7ac00440f5806a 0xc3407880c107e2 0x138c04980970aa6 0x152c28d855501ea))) (q (q (w 0xbc25284330a02 0x2601a80190ac2 0xd621a861f00fd 0x17d2049c0ed0a0d) (w 0x67c08a409782c6 0x5dc0ba80cb0dae 0x9c08382148183 0x3b60f085b4804f)) (q (w 0x38607680e1099d 0xd84078c16300cd 0x38607680e10b5a 0x942076c1b5006d) (w 0x134c06640ab8156 0xb540938728819b 0x1a4103807d014e 0x2ba034c07d0562)))) (q (q (q (w 0x43407786c70cca 0xb54145837904ae 0x1f404782b1014e 0x1a415e829d0532) (w 0x34c00082070c1a 0x1f4056406981c2 0xb540698288814f 0x7c05340ad80d2)) (q (w 0xac2034c069015a 0x1a603e80690152 0x87203ec71701f5 0x38414140a781c2) (w 0x2be0708658815b 0x4a069c0e10d29 0x384178401381c2 0x3d6070871a81df))) (q (q (w 0x31a082c0e10bcd 0x38404640c781c2 0x76070801c811b 0x302006c0e10019) (w 0x1a408940c181c2 0x1bd407780698d6e 0x254061850281c3 0x3ac23381ff03fa)) (q (w 0x3cc21f41078ad2 0x35404580950076 0xaa417282e1049a 0x14c4068403b820e) (w 0x17b4045c0c301ca 0x25601784330a22 0x25206ac1bb01c9 0x35204ac5a3013e))))) (q (q (q (q (w 0x144427a802f0866 0xfc204ac0950ab6 0x5cc05b40d5820e 0x47c21d8067007e) (w 0x3ce08581a2816f 0x9601784330049 0x942083c09109b1 0xf40ec410d814a)) (q (w 0x3a4220403d83ae 0x44600a81290a4e 0x44e007836500b5 0x144203bc0770e4d) (w 0x48c04640c5818a 0x3ea046c15f02c2 0x78406f411582ea 0x2440f78058822f))) (q (q (w 0x17fc01784330086 0x234393405981d6 0x39203bc10b00ee 0x18d401b408d8396) (w 0x8342e9807481d7 0xe8c1cf816306a2 0x1af403a4119876a 0x12ac21d85d1041a)) (q (w 0x4641bf807f095a 0x3ea03ac3b503c2 0x77c05b407780ee 0x3ea03fc5010ab6) (w 0x4fc06b40b78402 0x7240f7811b0112 0xfa044c3530386 0x57201ac37f006a)))) (q (q (q (w 0x6d4089403f839e 0x35e106809102c6 0x142089c2f70429 0xd42fa405183a2) (w 0x3040f081b50766 0x242b080cb0dae 0x30600780e0806b 0x38614587190e2d)) (q (w 0x13b202ac30d00a9 0x169a08cc4db016a 0x3ea05ac5c7016a 0x19407d411b826a) (w 0x42e08580fa80cb 0x3ea02fc05f01f5 0x534087406380c6 0x47619280fa821f))) (q (q (w 0x3ea091c14d0e61 0x1a8c07d4105820a 0x49e31180fa824b 0x3ea097c71f01f5) (w 0x53436741338902 0x4ae0a6812a826b 0x3ea09bc15901f5 0x7a407d41398466)) (q (w 0x4fe2f980fa827b 0x3ea0a2c14d0dc9 0x187407d40218042 0x1b603680fa828f) (w 0x3ea019c14d0065 0x534066406b80d6 0x5260f980fa819b 0x3ea079c0f301f5))))))) (q (q (q (q (q (q (w 0x14407d410d821a 0x38607080fa80a3 0x3ea055c0ab01f5 0x440884035806a) (w 0x46427d40fb8016 0x3ae0de80ea8223 0xbc21980e50a29 0x1ee07581a100f6)) (q (w 0xf5c1ea849b0165 0xccc19683ac8167 0x26c04e80d481d7 0x27617a80b28137) (w 0x2ce014817309b1 0x10cc096832709f5 0x78401940d5805e 0x35606a814d8b86))) (q (q (w 0x3240508217018d 0xbd408482e30292 0x31e0dd84fa8143 0x3ac02c85c30166) (w 0x3540c480b10922 0x196a064c0010167 0x10a42de8103018e 0x46c07040c7823e)) (q (w 0xe8a031c25700c6 0xe2c14b8253026e 0x52437480a681ab 0x494082811301de) (w 0x7c1ae804081c3 0x7c070862c803f 0x684031812f01fe 0x3540698677053a)))) (q (q (q (w 0x32403d82770096 0x11ac08b81188083 0x47c01684a507fe 0x402080c7005e) (w 0x37404d81a88083 0x13ec31a80de80c7 0x12440c480eb00b2 0xc08340598162)) (q (w 0xbc219809d036a 0x18a04dc0b10922 0x24401e80d9029e 0x31c0f08043010e) (w 0x624075809b0032 0x108421483ff0922 0xbc08f80b10866 0x10403d81a100b2))) (q (q (w 0xb9c26b40198002 0x3ec1be403d8b8e 0x35a020c209040a 0x1362031c02f0866) (w 0x6d402c80630006 0xd9400780f50196 0x400c80b300f6 0x16f403c84d08007)) (q (w 0x16608a81008033 0x152031c06d00ed 0x42a985610186 0x156001850103be) (w 0x114062808d0169 0x13b4046850a808b 0xfcc125820f0b4e 0x11ac25280450072))))) (q (q (q (q (w 0xb4017843b07fe 0x49c05e810d023e 0x11602a818d00da 0x2841f980f1027d) (w 0x434022813d0c6a 0x1160008055031a 0x140403781730989 0x1be001855b00ab)) (q (w 0x114031c18d00c5 0xdec03e404580de 0x63414e8047003e 0xd4000401f808a) (w 0x1e600f8003008a 0x1a414e813100e9 0x157c00085610012 0xc022801f00f2))) (q (q (w 0x3bc05180a6803f 0x2b401840698226 0x434023812f04a6 0x7c022806d053a) (w 0x18c00f4031831a 0x72c088401f8062 0x11ac018c635006e 0x41ff84a5005a)) (q (w 0x10cc01e811f005e 0x186201ec01f005e 0xa5c04083a3028a 0x48c03482530716) (w 0xb2406080a90282 0x11601e8005003e 0xbc21986350199 0x39c0334047803e)))) (q (q (q (w 0x18e001850103be 0x3b439e4069803e 0x34069804d021e 0x7c03880450c6a) (w 0x9dc0258005053a 0x16023803d00d2 0x72006c12d0af1 0xf400282770096)) (q (w 0x42c1144005808e 0x1405580a90be2 0x17c08d814a803b 0x7e0b181b500a6) (w 0x15cc2e180430122 0x17c071403d812a 0x11603b814700ca 0xa2023c00300fd))) (q (q (w 0x10e02180670112 0xa40728173097d 0x1a4c1148239036a 0x10ec02380ab0152) (w 0x10a025c005023e 0x17841a985c90c8a 0x1cc00b404381b6 0x6c07c803b023a)) (q (w 0x88401580bf0c7a 0x10c0b984c9099a 0x11ac2308451021a 0x17841a985c9005a) (w 0x26200bc00501b6 0x5e00b84d702e6 0x5cc01481cb09e5 0x4ec00b85bb09a2)))))) (q (q (q (w 0x2c4248804b0072 0x71405f4017808e 0x17042d1801d0072 0x5c04a85850b6e) (w 0x19a00bc005008e 0x14264817301fa 0xee00180548037 0x2a405181f10d4d)) (q (w 0x10e02882f5003a 0x133425f81df0115 0x6d41af83d2808f 0x50c014805706a2) (w 0x10cc02381730092 0xa600d802f090a 0xac28580070999 0xe400d8029011e))) (q (q (w 0xb4230803b0086 0xf2003c019002e 0x1c2ad802f0866 0x13a003c0010006) (w 0x2140aa85cf067e 0x77c25f801b00ba 0x182422880330cfe 0xcc2f6800701b6)) (q (w 0x18d40124007800e 0x10c200bc00700de 0x25402280a5023a 0x1c037810b002e) (w 0x33 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,114),(1,55),(2,207),(3,1966310),(4,119309226369078),(6,13087154223),(7,136905372786883),(9,98967590600851),(11,16107716721),(12,16107716654),(14,118209782104110),(15,7158160939599289262126),(16,8597218666330316947502),(17,1044962122311065646),(19,9187564043226314358990),(21,103367400792108542871592982),(22,428),(23,413),(24,1711558094985568371),(26,75264524642085771328012334),(27,491576),(28,1753174),(31,1121514516997644435),(32,1933507),(38,1121528812863414441),(40,136901479964718),(44,75264524556531677361709102),(45,9187564043773922443440),(48,8389492828),(49,1490991),(51,491568),(53,132502762340398),(65,1711436585662906428),(70,175929980854297),(73,13825065016),(75,1121528814205984817),(81,972895731307700371),(87,132505379938498),(90,114860719424555409096990749),(91,1040455772025577518),(92,777456570030552681882866532392),(93,968374534997622918),(95,4243215057748501389391),(101,1121528813870317752),(103,21475270681),(104,4026941466),(105,136903761952962),(109,424),(116,6107250717),(118,1515580),(121,9187564043223428407342),(123,107214464712872),(125,1597611),(126,13825065021),(133,127005875298350),(143,432),(144,1121528813870317779),(145,8486326515111373619247),(149,8486331036855224827951),(153,7158165463547868659758),(154,8486331036855090610223),(156,1085468126920122414),(166,16107044911),(182,1121523862846480534),(214,15435874331),(295,136903627784342),(419,13208337187767973437478),(511,3547451),(520,124806650757288),(560,3514711),(565,3514715),(752,3481959),(794,61),(910,132505111470256)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2400907,get4 s2400907 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2400907 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x5e00c80170299 0x824101800d016d 0x1c00b854d0ae6 0xe6c19040078006) (w 0x1440358410801b 0xd401180f30216 0x5e00383650006 0x11ac08f83ff0061)) (q (w 0x6601784a5005a 0x12941ff846b0169 0xbc08f802d0a2a 0x3a42a940198032) (w 0x6d41eb80210252 0x77c033803702c6 0xc0048501002e 0x4c05780588037))) (q (q (w 0x7417a803f0146 0x6400d8051000e 0x15f418680828027 0xd0405c83a70b16) (w 0x4cc02d80f906a2 0x19c0da81c702c6 0x3f42748093019e 0x142bf85830a0e)) (q (w 0x129421980070036 0x178408f83ff005e 0x6b200ec01901b6 0xd440c080d1068e) (w 0x4cc02d81af01f2 0x19c01b8163036a 0xe4003801b0c6a 0x4c00c80db0bc2)))) (q (q (q (w 0x7c01b4013803a 0x4c04f863500ce 0x6400b80190036 0x4aa00bc0630027) (w 0x1341ea8135033a 0x2bc38e401b800e 0x6d400d82f901a6 0x18d4033803702c6)) (q (w 0x5c00c8013000e 0x77c07680ca8027 0x1c00180090a02 0x19c1ba80968013) (w 0x1c0028635004e 0x93c17a8120802f 0x2400380170152 0x2600080190026))) (q (q (w 0xbc219808d09cd 0x24009c5770a0a 0xc1c006816c802f 0x3dc030808f05be) (w 0xdfc01580bf0af2 0xe40208001071a 0x5c01684610176 0x15c4008800b002a)) (q (w 0x153409c80050ac6 0x15ac07d80070006 0x23c091400d8012 0x153405d80390056) (w 0x5401684610006 0x158c2b880110016 0x242b5800d000a 0x3c00940018002))))) (w 0x480070002 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h29 h31 h32 h55 h59 h79 h80 h96 h112 h117 h125
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u53 := (R u117 Z2700 117)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u117 Z3152 117) 125) 127)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have good : Claims4 f s2400907 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u34 (R u1 Z1669 1) 34),Z3341,(R u1 Z12 1)⟩,⟨(R u65 Z450 65),(R Z1984 u55 55),Z3800,(R u65 Z450 65)⟩,⟨Z934,(R Z2299 u61 61),(R Z3944 u78 78),Z934⟩,⟨Z1235,Z2767,Z4107,Z1235⟩⟩,⟨⟨(R u65 Z126 65),Z1763,Z3543,(R u65 Z126 65)⟩,⟨(R u79 Z551 79),(R u112 Z2054 112),Z3866,(R u79 Z551 79)⟩,⟨(R u82 Z1000 82),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3995,(R u82 Z1000 82)⟩,⟨Z1341,(R (R Z2907 u119 119) u128 128),(R Z4127 u109 109),Z1341⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1836 98),Z3633,(R u65 Z231 65)⟩,⟨Z627,(R u98 Z2157 98),(R Z3899 u72 72),Z627⟩,⟨(R u18 Z1095 18),(R (R Z2616 u55 55) u59 59),Z4028,(R u18 Z1095 18)⟩,⟨(R u32 Z1406 32),(R (R Z3016 u121 121) u126 126),Z4163,(R u32 Z1406 32)⟩⟩,⟨⟨(R u79 Z341 79),(R u34 Z1922 34),Z3722,(R u79 Z341 79)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2226,(R Z3922 u76 76),(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2670,(R Z4049 u126 126),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u32 (R u29 Z1504 29) 32),(R u63 Z3235 63),(R u32 (R u29 Z1504 29) 32),(R u32 (R u29 Z1504 29) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u98 (R u65 Z1695 65) 98),Z3415,(R u65 Z26 65)⟩,⟨Z471,(R (R Z2009 u111 111) u119 119),Z3830,Z471⟩,⟨Z960,Z2335,(R Z3950 u78 78),Z960⟩,⟨(R u29 Z1248 29),(R Z2778 u53 53),Z4112,(R u29 Z1248 29)⟩⟩,⟨⟨(R u65 Z130 65),Z1780,Z3579,(R u65 Z130 65)⟩,⟨(R u79 Z557 79),Z2076,Z3875,(R u79 Z557 79)⟩,⟨Z1023,(R Z2538 u121 121),Z4002,Z1023⟩,⟨(R (R Z1367 u31 31) u59 59),Z2922,(R (R Z4132 u109 109) u126 126),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z238 65),Z1850,Z3665,(R u65 Z238 65)⟩,⟨(R Z694 u16 16),Z2170,(R Z3906 u72 72),(R Z694 u16 16)⟩,⟨(R u82 Z1121 82),(R (R Z2641 u119 119) u123 123),(R Z4033 u126 126),(R u82 Z1121 82)⟩,⟨(R u32 Z1412 32),(R Z3094 u59 59),(R u32 Z1412 32),(R u32 Z1412 32)⟩⟩,⟨⟨(R u79 Z346 79),(R u98 Z1937 98),Z3737,(R u79 Z346 79)⟩,⟨(R u82 Z903 82),Z2233,(R Z3928 u76 76),(R u82 Z903 82)⟩,⟨(R u32 Z1190 32),Z2682,(R Z4083 u109 109),(R u32 Z1190 32)⟩,⟨(R u32 Z1515 32),(R u63 (R u32 Z3268 32) 63),(R u32 Z1515 32),(R u32 Z1515 32)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 Z1735 98),Z3488,(R u65 Z30 65)⟩,⟨Z515,Z2027,Z3837,Z515⟩,⟨Z967,Z2349,(R Z3957 u78 78),Z967⟩,⟨(R (R Z1286 u93 93) u121 121),(R Z2805 u126 126),Z4117,(R (R Z1286 u93 93) u121 121)⟩⟩,⟨⟨Z159,Z1793,Z3613,Z159⟩,⟨Z574,(R (R Z2116 u109 109) u121 121),Z3881,Z574⟩,⟨Z1052,(R u34 (R u18 Z2560 18) 34),Z4014,Z1052⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2938 u59 59) u61 61),(R Z4148 u121 121),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R Z270 u2 2),(R Z1875 u53 53),Z3684,(R Z270 u2 2)⟩,⟨(R u80 (R u79 Z752 79) 80),(R Z2193 u59 59),(R Z3912 u72 72),(R u80 (R u79 Z752 79) 80)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2647,Z4039,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1429,(R (R Z3118 u123 123) u128 128),Z1429,Z1429⟩⟩,⟨⟨(R Z379 u16 16),(R u98 Z1949 98),Z3763,(R Z379 u16 16)⟩,⟨(R u82 Z910 82),Z2252,(R Z3933 u76 76),(R u82 Z910 82)⟩,⟨(R u32 Z1199 32),Z2697,Z4092,(R u32 Z1199 32)⟩,⟨(R u32 (R (R Z1627 u16 16) u31 31) 32),Z3317,(R u32 (R (R Z1627 u16 16) u31 31) 32),(R u32 (R (R Z1627 u16 16) u31 31) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 Z1740 98),Z3496,(R u1 Z99 1)⟩,⟨Z522,(R u112 Z2042 112),Z3858,Z522⟩,⟨(R u18 Z985 18),(R u63 Z2399 63),Z3982,(R u18 Z985 18)⟩,⟨(R u18 Z1303 18),(R Z2884 u55 55),Z4122,(R u18 Z1303 18)⟩⟩,⟨⟨(R u1 Z200 1),(R u34 Z1815 34),Z3617,(R u1 Z200 1)⟩,⟨(R Z590 u16 16),(R u98 Z2145 98),Z3885,(R Z590 u16 16)⟩,⟨Z1076,(R u98 (R u82 Z2586 82) 98),Z4022,Z1076⟩,⟨(R u32 Z1399 32),Z2972,(R Z4155 u121 121),(R u32 Z1399 32)⟩⟩,⟨⟨Z303,Z1905,Z3697,Z303⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2219 u111 111) u123 123),(R (R Z3917 u72 72) u126 126),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1158,Z2657,Z4044,Z1158⟩,⟨(R (R (R u29 Z1470 29) u31 31) u61 61),(R Z3198 u61 61),(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R (R u29 Z1470 29) u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z440 65),Z1976,Z3784,(R u65 Z440 65)⟩,⟨Z917,(R u112 Z2261 112),(R Z3938 u76 76),Z917⟩,⟨(R (R Z1229 u72 72) u96 96),(R u125 (R u117 Z2743 117) 125),(R Z4102 u126 126),(R (R Z1229 u72 72) u96 96)⟩,⟨(R u32 (R (R Z1631 u16 16) u31 31) 32),Z3328,(R u32 (R (R Z1631 u16 16) u31 31) 32),(R u32 (R (R Z1631 u16 16) u31 31) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 (R u65 Z1689 65) 98),Z3380,(R (R u1 Z18 1) u2 2)⟩,⟨(R u65 Z452 65),Z1985,Z3813,(R u65 Z452 65)⟩,⟨Z935,(R Z2301 u61 61),(R Z3947 u78 78),Z935⟩,⟨(R u29 Z1236 29),Z2768,Z4108,(R u29 Z1236 29)⟩⟩,⟨⟨(R u65 Z127 65),Z1768,Z3553,(R u65 Z127 65)⟩,⟨Z554,(R Z2060 u72 72),Z3868,Z554⟩,⟨(R u82 Z1007 82),Z2488,Z3996,(R u82 Z1007 82)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2909 u119 119) u128 128),(R Z4129 u109 109),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1837 98),Z3639,(R u65 Z232 65)⟩,⟨(R u29 Z628 29),(R u98 Z2160 98),(R Z3900 u72 72),(R u29 Z628 29)⟩,⟨(R u82 Z1103 82),(R (R Z2619 u55 55) u59 59),Z4030,(R u82 Z1103 82)⟩,⟨(R u32 Z1407 32),Z3071,(R Z4164 u126 126),(R u32 Z1407 32)⟩⟩,⟨⟨Z342,(R u34 Z1924 34),Z3724,Z342⟩,⟨(R u82 (R u65 Z864 65) 82),Z2227,(R Z3923 u76 76),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1182,Z2671,Z4080,Z1182⟩,⟨(R u29 Z1510 29),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u29 Z1510 29),(R u29 Z1510 29)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u34 Z1719 34),Z3434,(R u65 Z27 65)⟩,⟨Z472,(R (R Z2010 u111 111) u119 119),Z3832,Z472⟩,⟨Z961,Z2337,(R (R Z3951 u78 78) u109 109),Z961⟩,⟨(R u29 Z1254 29),(R u117 Z2782 117),(R Z4113 u126 126),(R u29 Z1254 29)⟩⟩,⟨⟨Z139,Z1789,Z3589,Z139⟩,⟨Z558,Z2086,Z3876,Z558⟩,⟨(R u29 Z1025 29),Z2541,Z4010,(R u29 Z1025 29)⟩,⟨Z1375,(R (R Z2933 u59 59) u61 61),Z4142,Z1375⟩⟩,⟨⟨(R u65 Z239 65),Z1852,Z3670,(R u65 Z239 65)⟩,⟨(R Z695 u16 16),Z2177,(R Z3907 u72 72),(R Z695 u16 16)⟩,⟨Z1126,(R (R Z2642 u119 119) u123 123),Z4036,Z1126⟩,⟨(R u32 Z1413 32),(R Z3096 u59 59),(R u32 Z1413 32),(R u32 Z1413 32)⟩⟩,⟨⟨(R Z349 u72 72),(R u98 Z1942 98),Z3739,(R Z349 u72 72)⟩,⟨(R u82 Z906 82),Z2239,(R Z3929 u76 76),(R u82 Z906 82)⟩,⟨(R u32 Z1191 32),Z2690,(R Z4084 u109 109),(R u32 Z1191 32)⟩,⟨(R u32 Z1516 32),(R u63 Z3269 63),(R u32 Z1516 32),(R u32 Z1516 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1736 98),Z3489,(R u65 Z31 65)⟩,⟨Z516,(R Z2032 u48 48),Z3839,Z516⟩,⟨Z970,(R (R (R Z2380 u78 78) u109 109) u126 126),(R (R Z3958 u78 78) u121 121),Z970⟩,⟨(R u18 Z1290 18),Z2859,Z4118,(R u18 Z1290 18)⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),Z1794,Z3614,(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨Z580,Z2117,Z3882,Z580⟩,⟨(R u117 Z1053 117),(R u34 (R u18 Z2561 18) 34),(R Z4016 u126 126),(R u117 Z1053 117)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2965,Z4150,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),(R u117 Z1881 117),Z3686,(R (R (R Z294 u66 66) u72 72) u78 78)⟩,⟨(R u80 (R u79 Z755 79) 80),(R Z2196 u59 59),(R Z3914 u72 72),(R u80 (R u79 Z755 79) 80)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2652,(R Z4040 u109 109),(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R Z1441 u76 76) u96 96),(R (R Z3119 u123 123) u128 128),(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩⟩,⟨⟨Z406,(R u98 Z1950 98),Z3765,Z406⟩,⟨(R u82 Z912 82),(R u112 Z2254 112),(R Z3934 u76 76),(R u82 Z912 82)⟩,⟨(R u32 Z1202 32),Z2699,Z4096,(R u32 Z1202 32)⟩,⟨(R u32 (R Z1628 u31 31) 32),Z3318,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u98 Z1742 98),Z3521,(R u1 Z102 1)⟩,⟨Z528,Z2043,Z3860,Z528⟩,⟨(R u18 Z986 18),(R u112 (R u80 Z2474 80) 112),Z3983,(R u18 Z986 18)⟩,⟨(R u82 Z1316 82),Z2897,(R Z4123 u126 126),(R u82 Z1316 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u98 Z1826 98),Z3619,(R u1 Z205 1)⟩,⟨(R Z591 u16 16),(R u98 Z2148 98),Z3886,(R Z591 u16 16)⟩,⟨(R u18 Z1077 18),(R u98 (R u82 Z2587 82) 98),Z4023,(R u18 Z1077 18)⟩,⟨(R u32 Z1400 32),Z2977,Z4156,(R u32 Z1400 32)⟩⟩,⟨⟨Z306,(R u34 Z1910 34),Z3718,Z306⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2221 u111 111) u123 123),(R (R Z3918 u76 76) u78 78),(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2664,Z4046,(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R (R u29 Z1471 29) u31 31) u61 61),(R Z3199 u61 61),(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R (R u29 Z1471 29) u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z446 65),(R Z1979 u55 55),Z3787,(R u65 Z446 65)⟩,⟨Z922,(R u112 Z2266 112),(R (R Z3939 u76 76) u126 126),Z922⟩,⟨(R (R Z1232 u72 72) u96 96),(R u125 (R u117 Z2746 117) 125),Z4103,(R (R Z1232 u72 72) u96 96)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3333,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 (R u65 Z1692 65) 98),Z3395,(R u65 Z24 65)⟩,⟨Z455,(R (R Z2005 u111 111) u119 119),Z3826,Z455⟩,⟨Z936,(R Z2302 u61 61),(R Z3948 u78 78),Z936⟩,⟨(R u29 Z1242 29),Z2769,Z4110,(R u29 Z1242 29)⟩⟩,⟨⟨(R u65 Z128 65),Z1777,Z3572,(R u65 Z128 65)⟩,⟨(R u79 Z555 79),Z2064,Z3873,(R u79 Z555 79)⟩,⟨(R u82 Z1009 82),(R Z2511 u53 53),(R Z3997 u109 109),(R u82 Z1009 82)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2910 u119 119) u128 128),(R (R Z4130 u109 109) u121 121),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1838 98),Z3641,(R u65 Z233 65)⟩,⟨(R (R (R Z669 u78 78) u93 93) u109 109),(R u98 Z2163 98),(R Z3901 u72 72),(R (R (R Z669 u78 78) u93 93) u109 109)⟩,⟨(R u82 Z1114 82),(R (R Z2620 u55 55) u59 59),(R Z4031 u121 121),(R u82 Z1114 82)⟩,⟨Z1410,(R Z3092 u59 59),(R (R Z4166 u121 121) u126 126),Z1410⟩⟩,⟨⟨(R u79 Z343 79),(R u98 Z1932 98),Z3733,(R u79 Z343 79)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2231,(R Z3926 u76 76),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u32 Z1184 32),Z2678,Z4081,(R u32 Z1184 32)⟩,⟨(R u32 Z1512 32),(R u63 Z3265 63),(R u32 Z1512 32),(R u32 Z1512 32)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u34 (R Z1729 u2 2) 34),Z3452,(R u65 Z28 65)⟩,⟨(R Z483 u2 2),Z2011,Z3833,(R Z483 u2 2)⟩,⟨Z964,Z2339,(R Z3954 u78 78),Z964⟩,⟨Z1259,(R u117 Z2783 117),(R Z4114 u109 109),Z1259⟩⟩,⟨⟨Z146,Z1790,Z3591,Z146⟩,⟨(R Z562 u76 76),Z2094,Z3879,(R Z562 u76 76)⟩,⟨(R u29 Z1037 29),(R u34 (R u18 Z2551 18) 34),(R Z4011 u121 121),(R u29 Z1037 29)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2934 u59 59) u61 61),Z4146,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z244,Z1854,Z3682,Z244⟩,⟨(R Z697 u16 16),Z2183,(R (R Z3908 u72 72) u109 109),(R Z697 u16 16)⟩,⟨Z1129,(R (R Z2645 u119 119) u123 123),Z4037,Z1129⟩,⟨Z1414,Z3112,Z1414,Z1414⟩⟩,⟨⟨(R Z377 u16 16),(R u98 Z1943 98),Z3741,(R Z377 u16 16)⟩,⟨(R u82 Z907 82),Z2243,(R (R Z3930 u76 76) u109 109),(R u82 Z907 82)⟩,⟨Z1192,Z2691,Z4088,Z1192⟩,⟨(R (R (R (R Z1549 u78 78) u93 93) u96 96) u126 126),(R u63 (R u32 Z3271 32) 63),(R (R (R (R Z1549 u78 78) u93 93) u96 96) u126 126),(R (R (R (R Z1549 u78 78) u93 93) u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 Z1737 98),Z3491,(R u65 Z32 65)⟩,⟨Z520,(R u112 Z2039 112),Z3841,Z520⟩,⟨(R u18 Z974 18),(R u63 Z2394 63),(R Z3959 u78 78),(R u18 Z974 18)⟩,⟨(R u18 Z1297 18),(R Z2881 u55 55),Z4120,(R u18 Z1297 18)⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),Z1795,Z3615,(R (R Z190 u66 66) u72 72)⟩,⟨(R Z586 u16 16),(R u34 Z2122 34),Z3883,(R Z586 u16 16)⟩,⟨(R u117 Z1065 117),(R u98 (R u82 Z2577 82) 98),Z4017,(R u117 Z1065 117)⟩,⟨Z1394,Z2966,(R Z4152 u126 126),Z1394⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z1882,Z3688,(R (R (R Z295 u66 66) u72 72) u78 78)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2211,(R (R Z3915 u72 72) u121 121),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2653,Z4042,(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R Z1446 u76 76) u96 96),(R (R Z3120 u123 123) u128 128),(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩⟩,⟨⟨(R u1 Z417 1),Z1955,Z3773,(R u1 Z417 1)⟩,⟨(R u82 Z914 82),(R u112 Z2255 112),(R Z3936 u76 76),(R u82 Z914 82)⟩,⟨Z1212,(R u125 (R u117 Z2731 117) 125),(R Z4098 u121 121),Z1212⟩,⟨(R u32 (R (R Z1629 u16 16) u31 31) 32),Z3325,(R u32 (R (R Z1629 u16 16) u31 31) 32),(R u32 (R (R Z1629 u16 16) u31 31) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u98 (R Z1745 u66 66) 98),Z3536,(R u65 Z115 65)⟩,⟨Z532,(R u112 Z2045 112),Z3861,Z532⟩,⟨(R u82 Z997 82),(R u112 (R u80 Z2476 80) 112),Z3984,(R u82 Z997 82)⟩,⟨(R u82 Z1323 82),Z2904,(R Z4125 u109 109),(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u98 Z1827 98),Z3620,(R u1 Z211 1)⟩,⟨Z618,(R u98 Z2151 98),(R (R Z3895 u72 72) u76 76),Z618⟩,⟨(R u18 Z1089 18),Z2594,(R Z4024 u109 109),(R u18 Z1089 18)⟩,⟨(R u32 Z1401 32),Z2978,(R Z4157 u126 126),(R u32 Z1401 32)⟩⟩,⟨⟨Z310,(R u34 Z1916 34),Z3719,Z310⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2222 u111 111) u123 123),(R Z3920 u76 76),(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2665,(R Z4047 u121 121),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u32 (R u29 Z1501 29) 32),(R Z3200 u61 61),(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩⟩,⟨⟨(R u65 Z447 65),(R Z1982 u55 55),Z3789,(R u65 Z447 65)⟩,⟨Z923,Z2277,(R Z3942 u78 78),Z923⟩,⟨(R (R Z1233 u72 72) u96 96),(R (R u117 Z2749 117) u119 119),(R Z4104 u109 109),(R (R Z1233 u72 72) u96 96)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3335,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 (R u65 Z1694 65) 98),Z3399,(R u65 Z25 65)⟩,⟨Z460,(R (R Z2008 u111 111) u119 119),Z3829,Z460⟩,⟨Z948,Z2329,(R Z3949 u78 78),Z948⟩,⟨(R u29 Z1247 29),(R Z2776 u53 53),(R Z4111 u121 121),(R u29 Z1247 29)⟩⟩,⟨⟨(R u65 Z129 65),Z1778,Z3577,(R u65 Z129 65)⟩,⟨(R u79 Z556 79),Z2070,Z3874,(R u79 Z556 79)⟩,⟨(R u82 Z1011 82),(R Z2513 u53 53),(R Z3998 u109 109),(R u82 Z1011 82)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2921,(R Z4131 u109 109),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1839 98),Z3651,(R u65 Z237 65)⟩,⟨Z689,Z2166,(R Z3905 u72 72),Z689⟩,⟨(R u82 Z1115 82),Z2630,Z4032,(R u82 Z1115 82)⟩,⟨(R u32 Z1411 32),(R Z3093 u59 59),(R Z4167 u126 126),(R u32 Z1411 32)⟩⟩,⟨⟨(R u79 Z344 79),(R u98 Z1936 98),Z3735,(R u79 Z344 79)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2232,(R Z3927 u76 76),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u32 Z1187 32),Z2681,Z4082,(R u32 Z1187 32)⟩,⟨(R u32 Z1513 32),(R u63 Z3266 63),(R u32 Z1513 32),(R u32 Z1513 32)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1731 98),Z3458,(R u65 Z29 65)⟩,⟨Z512,Z2021,Z3835,Z512⟩,⟨Z966,Z2348,(R Z3955 u78 78),Z966⟩,⟨Z1264,Z2795,Z4116,Z1264⟩⟩,⟨⟨Z158,Z1791,Z3596,Z158⟩,⟨Z569,(R (R Z2115 u109 109) u121 121),Z3880,Z569⟩,⟨(R Z1046 u53 53),(R u34 (R u18 Z2557 18) 34),(R Z4012 u121 121),(R Z1046 u53 53)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2935 u59 59) u61 61),(R Z4147 u121 121),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z262,Z1867,Z3683,Z262⟩,⟨(R u80 (R u79 Z751 79) 80),(R Z2191 u59 59),(R Z3911 u72 72),(R u80 (R u79 Z751 79) 80)⟩,⟨Z1130,(R (R Z2646 u119 119) u123 123),Z4038,Z1130⟩,⟨Z1424,Z3117,Z1424,Z1424⟩⟩,⟨⟨(R Z378 u16 16),(R u98 Z1948 98),Z3756,(R Z378 u16 16)⟩,⟨(R u82 Z909 82),(R u112 Z2250 112),(R Z3932 u76 76),(R u82 Z909 82)⟩,⟨(R u32 Z1196 32),Z2696,Z4090,(R u32 Z1196 32)⟩,⟨(R u32 Z1617 32),(R u63 (R u32 Z3273 32) 63),(R u32 Z1617 32),(R u32 Z1617 32)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u98 Z1739 98),Z3495,(R (R u65 Z34 65) u66 66)⟩,⟨Z521,Z2040,Z3854,Z521⟩,⟨(R u18 Z981 18),(R u63 Z2396 63),(R (R Z3960 u78 78) u126 126),(R u18 Z981 18)⟩,⟨(R u18 Z1299 18),(R Z2883 u55 55),(R Z4121 u121 121),(R u18 Z1299 18)⟩⟩,⟨⟨Z194,Z1796,Z3616,Z194⟩,⟨(R Z588 u16 16),(R u34 Z2137 34),Z3884,(R Z588 u16 16)⟩,⟨(R Z1070 u93 93),(R u98 (R u82 Z2583 82) 98),Z4021,(R Z1070 u93 93)⟩,⟨(R u32 Z1395 32),Z2969,Z4154,(R u32 Z1395 32)⟩⟩,⟨⟨Z300,(R u117 Z1894 117),Z3690,Z300⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2217 u111 111) u123 123),(R Z3916 u72 72),(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2654,Z4043,(R (R Z1155 u31 31) u55 55)⟩,⟨(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R Z3122 u123 123) u128 128),(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R (R u29 Z1469 29) u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z423 1),Z1958,Z3774,(R u1 Z423 1)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2257,(R (R Z3937 u76 76) u121 121),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1215,(R u125 (R u117 Z2734 117) 125),Z4100,Z1215⟩,⟨(R u32 (R (R Z1630 u16 16) u31 31) 32),Z3327,(R u32 (R (R Z1630 u16 16) u31 31) 32),(R u32 (R (R Z1630 u16 16) u31 31) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1746,Z3540,(R u65 Z125 65)⟩,⟨(R u79 Z550 79),(R u112 Z2051 112),Z3864,(R u79 Z550 79)⟩,⟨(R u82 Z998 82),(R u112 (R u80 Z2479 80) 112),Z3992,(R u82 Z998 82)⟩,⟨(R u82 Z1329 82),(R (R Z2906 u119 119) u128 128),(R Z4126 u109 109),(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1828 98),Z3632,(R u65 Z226 65)⟩,⟨(R u29 Z626 29),(R u98 Z2154 98),(R (R Z3896 u72 72) u78 78),(R u29 Z626 29)⟩,⟨(R u18 Z1094 18),Z2604,Z4027,(R u18 Z1094 18)⟩,⟨Z1404,Z3007,(R Z4162 u121 121),Z1404⟩⟩,⟨⟨(R u79 Z340 79),(R u34 Z1917 34),Z3721,(R u79 Z340 79)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2223,(R Z3921 u76 76),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2666,Z4048,(R (R Z1180 u95 95) u119 119)⟩,⟨(R u32 (R u29 Z1503 29) 32),(R Z3201 u61 61),(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩⟩,⟨⟨(R u65 Z449 65),(R Z1983 u55 55),Z3794,(R u65 Z449 65)⟩,⟨Z924,(R Z2297 u61 61),(R Z3943 u78 78),Z924⟩,⟨(R (R Z1234 u72 72) u96 96),Z2753,Z4106,(R (R Z1234 u72 72) u96 96)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3339,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
