import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s1872408 : Store4 := (node (node (node (node (node (lf 548871) (lf 129207314800843) (lf 3359067) (lf 548871)) (node (lf 47830433718279) (lf 118761685926038) (lf 1335320) (lf 47830433718279)) (node (lf 1400875) (lf 136905372803303) (lf 16644489336) (lf 1400875)) (node (lf 101167352037526) (lf 136905574121656) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 11208417415) (lf 1504245711217672206) (lf 3359083) (lf 11208417415)) (node (lf 14698111123) (lf 1558295504352788506) (lf 13825064988) (lf 14698111123)) (node (lf 12684992683) (lf 68727060930667) (lf 827459) (lf 12684992683)) (node (lf 12550824091) (lf 1711436585663037500) (lf 12550824091) (lf 12550824091))) (node (node (lf 7453250302387237781643) (lf 16174948553) (lf 3424627) (lf 7453250302387237781643)) (node (lf 1368227) (lf 1810641) (lf 15435874339) (lf 1368227)) (node (lf 7583703057) (lf 132506990739664) (lf 15369683030) (lf 7583703057)) (node (lf 1876169) (lf 3490077) (lf 1876169) (lf 1876169))) (node (node (lf 10035389090457605750792) (lf 14564368595) (lf 3539325) (lf 10035389090457605750792)) (node (lf 127005875314855) (lf 1612345848116297798) (lf 15436464230) (lf 127005875314855)) (node (lf 7852171315) (lf 68727329169461) (lf 15705350250) (lf 7852171315)) (node (lf 1035945575462789254) (lf 3547567) (lf 1035945575462789254) (lf 1035945575462789254)))) (node (node (node (lf 1138823) (lf 1053955576194228362) (lf 3490139) (lf 1138823)) (node (lf 12282159239) (lf 48934106603545) (lf 548888) (lf 12282159239)) (node (lf 129204361732267) (lf 136905372803273) (lf 14362820694) (lf 129204361732267)) (node (lf 3825541145) (lf 2072811) (lf 3825541145) (lf 3825541145))) (node (node (lf 22541666230281) (lf 114363102445710) (lf 3539307) (lf 22541666230281)) (node (lf 981886983751221386) (lf 68725718605909) (lf 15704342556) (lf 981886983751221386)) (node (lf 15906349229) (lf 68727060930605) (lf 117661569302606) (lf 15906349229)) (node (lf 8389107741) (lf 1139544861982818492) (lf 8389107741) (lf 8389107741))) (node (node (lf 1171471) (lf 63228026216531) (lf 3309941) (lf 1171471)) (node (lf 10773348927599370633250) (lf 63229100089443) (lf 16107462768) (lf 10773348927599370633250)) (node (lf 131953275027624) (lf 1990771) (lf 133055269191766) (lf 131953275027624)) (node (lf 1630279) (lf 3211559) (lf 1630279) (lf 1630279))) (node (node (lf 12013723795) (lf 16443449557) (lf 1490960) (lf 12013723795)) (node (lf 127005875298439) (lf 128108608413863) (lf 16644423800) (lf 127005875298439)) (node (lf 16443154611) (lf 139104933028021) (lf 128658296356966) (lf 16443154611)) (node (lf 15638012103) (lf 3359055) (lf 15638012103) (lf 15638012103)))) (node (node (node (lf 1335435) (lf 14832738507) (lf 3359079) (lf 1335435)) (node (lf 963870385950048390) (lf 14564384969) (lf 15435874328) (lf 963870385950048390)) (node (lf 129204361715851) (lf 1925227) (lf 15436562534) (lf 129204361715851)) (node (lf 101717040857256) (lf 1990875) (lf 101717040857256) (lf 101717040857256))) (node (node (lf 2885902347) (lf 44535523123217) (lf 3408241) (lf 2885902347)) (node (lf 1269903) (lf 68725718605853) (lf 1491107) (lf 1269903)) (node (lf 792729753094504590) (lf 132507057873069) (lf 126457662455886) (lf 792729753094504590)) (node (lf 581699) (lf 3293443) (lf 581699) (lf 581699))) (node (node (lf 13892706443) (lf 120410953375891) (lf 3449251) (lf 13892706443)) (node (lf 1876137) (lf 1089999767986790562) (lf 1491118) (lf 1876137)) (node (lf 102816619602099) (lf 1666395090623021106) (lf 126458467762266) (lf 102816619602099)) (node (lf 56630151012359) (lf 3162419) (lf 56630151012359) (lf 56630151012359))) (node (node (lf 14161436819) (lf 1761367) (lf 14630469648) (lf 14161436819)) (node (lf 7046766631) (lf 127008761233574) (lf 13825917006) (lf 7046766631)) (node (lf 16443220149) (lf 2039929) (lf 138553901154406) (lf 16443220149)) (node (lf 1663051) (lf 3490127) (lf 1663051) (lf 1663051)))) (node (node (node (lf 1543626759) (lf 1695823) (lf 3506535) (lf 1543626759)) (node (lf 1269787) (lf 1794139) (lf 1425436) (lf 1269787)) (node (lf 1417261) (lf 1630361895557480490) (lf 16644522104) (lf 1417261)) (node (lf 12685107379) (lf 1794235) (lf 12685107379) (lf 12685107379))) (node (node (lf 13624270987) (lf 14027448521) (lf 3506545) (lf 13624270987)) (node (lf 1335331) (lf 16980353237) (lf 13825761358) (lf 1335331)) (node (lf 96218677297294) (lf 62129722695761) (lf 136353267253326) (lf 96218677297294)) (node (lf 598083) (lf 3547567) (lf 598083) (lf 598083))) (node (node (lf 113811198697607) (lf 1089988771796639890) (lf 3391869) (lf 113811198697607)) (node (lf 1368103) (lf 1876195) (lf 14362722390) (lf 1368103)) (node (lf 133603213631667) (lf 68727597867123) (lf 136354072559706) (lf 133603213631667)) (node (lf 127007486173319) (lf 3408193) (lf 127007486173319) (lf 127007486173319))) (node (node (lf 46731190542357) (lf 1540278906820018198) (lf 16107044880) (lf 46731190542357)) (node (lf 15637749927) (lf 62129454243881) (lf 15436529766) (lf 15637749927)) (node (lf 100617327796375) (lf 1693419987324829752) (lf 138554169589866) (lf 100617327796375)) (node (lf 50033081278475) (lf 3424599) (lf 50033081278475) (lf 50033081278475))))) (node (node (node (node (lf 548875) (lf 120410416439435) (lf 3391835) (lf 548875)) (node (lf 12282159251) (lf 118761685827734) (lf 1425432) (lf 12282159251)) (node (lf 1342096881098178570) (lf 132506789404873) (lf 16912924796) (lf 1342096881098178570)) (node (lf 100617260679318) (lf 136905573990584) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 13355901063) (lf 114912858300559) (lf 3391851) (lf 13355901063)) (node (lf 12550627467) (lf 121510733373595) (lf 14362001436) (lf 12550627467)) (node (lf 15906218155) (lf 68726792478797) (lf 15435874371) (lf 15906218155)) (node (lf 12550758555) (lf 1711436585662906428) (lf 12550758555) (lf 12550758555))) (node (node (lf 15944059559947) (lf 1080978823360118984) (lf 3473779) (lf 15944059559947)) (node (lf 1400995) (lf 1777873) (lf 15436374118) (lf 1400995)) (node (lf 132503030849709) (lf 132506990739632) (lf 126458199326806) (lf 132503030849709)) (node (lf 1745101) (lf 3522845) (lf 1745101) (lf 1745101))) (node (node (lf 1204243) (lf 14832804051) (lf 3383707) (lf 1204243)) (node (lf 100617059360903) (lf 1612345848116297766) (lf 15704899690) (lf 100617059360903)) (node (lf 7852171285) (lf 112434528969722038816768052) (lf 16108003440) (lf 7852171285)) (node (lf 7047094345) (lf 3178821) (lf 7047094345) (lf 7047094345)))) (node (node (node (lf 1204359) (lf 1053962173263995018) (lf 3539291) (lf 1204359)) (node (lf 14429642887) (lf 48934106505241) (lf 13825064984) (lf 14429642887)) (node (lf 102815948431499) (lf 8855486620552901755048) (lf 14631256154) (lf 102815948431499)) (node (lf 8120639513) (lf 2072795) (lf 8120639513) (lf 8120639513))) (node (node (lf 40133852274697) (lf 113813011087502) (lf 3309933) (lf 40133852274697)) (node (lf 10478164998020038606868) (lf 51133398294557) (lf 16107044892) (lf 10478164998020038606868)) (node (lf 97318524510375) (lf 110016382146554406048989228) (lf 119860592590926) (lf 97318524510375)) (node (lf 138551150149804) (lf 3162371) (lf 138551150149804) (lf 138551150149804))) (node (node (lf 43431850270731) (lf 50033618214931) (lf 3375481) (lf 43431850270731)) (node (lf 1482915) (lf 133606435250403) (lf 16241279011) (lf 1482915)) (node (lf 131953275011240) (lf 1666395641519816786) (lf 136353804124246) (lf 131953275011240)) (node (lf 47834058006599) (lf 3326247) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 14161207443) (lf 14564368533) (lf 1523728) (lf 14161207443)) (node (lf 8486285992611741450374) (lf 127558852821190) (lf 16912859260) (lf 8486285992611741450374)) (node (lf 12685090997) (lf 136905641074869) (lf 131956831289446) (lf 12685090997)) (node (lf 14564335817) (lf 3408207) (lf 14564335817) (lf 14564335817)))) (node (node (node (lf 1335443) (lf 15906480331) (lf 3408231) (lf 1335443)) (node (lf 48929945346069) (lf 16711885015) (lf 15704342552) (lf 48929945346069)) (node (lf 129205167022219) (lf 59930565173323) (lf 15704997994) (lf 129205167022219)) (node (lf 136351858475188) (lf 1990843) (lf 136351858475188) (lf 136351858475188))) (node (node (lf 10403029131) (lf 62127843434513) (lf 3441009) (lf 10403029131)) (node (lf 1237135) (lf 14832853205) (lf 1523747) (lf 1237135)) (node (lf 96768768688294) (lf 132507057627309) (lf 128656685744206) (lf 96768768688294)) (node (lf 614467) (lf 3326211) (lf 614467) (lf 614467))) (node (node (lf 113811198697611) (lf 133605092909203) (lf 3187075) (lf 113811198697611)) (node (lf 1482925) (lf 860261) (lf 1523886) (lf 1482925)) (node (lf 100617462112403) (lf 16309313715) (lf 128657491050586) (lf 100617462112403)) (node (lf 118211393167559) (lf 3195187) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 7748434236364146507923) (lf 1540279456911474758) (lf 1875984) (lf 7748434236364146507923)) (node (lf 7046897705) (lf 1908841) (lf 14362787926) (lf 7046897705)) (node (lf 101717107957927) (lf 1693419988130267224) (lf 131957099724906) (lf 101717107957927)) (node (lf 50033081294923) (lf 3539279) (lf 50033081294923) (lf 50033081294923)))) (node (node (node (lf 10134610055) (lf 1504246261309063238) (lf 3539303) (lf 10134610055)) (node (lf 50029725442067) (lf 1558296054712647754) (lf 1490972) (lf 50029725442067)) (node (lf 7315234859) (lf 15772442795) (lf 16912957564) (lf 7315234859)) (node (lf 12685107355) (lf 1135040162709586106) (lf 12685107355) (lf 12685107355))) (node (node (lf 11476885643) (lf 132505178595529) (lf 3539313) (lf 11476885643)) (node (lf 319523) (lf 16980353229) (lf 14362001443) (lf 319523)) (node (lf 1450033) (lf 1657386792527724592) (lf 138552290541646) (lf 1450033)) (node (lf 11953940565911115726914) (lf 3383707) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 13892968591) (lf 1089990970819895442) (lf 3416479) (lf 13892968591)) (node (lf 1324080283297005574) (lf 1908965) (lf 14631157850) (lf 1324080283297005574)) (node (lf 133602945163411) (lf 66528306159669) (lf 15435874405) (lf 133602945163411)) (node (lf 127008023044231) (lf 3473729) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 14228553877) (lf 119311441748119) (lf 16241278992) (lf 14228553877)) (node (lf 12416589993) (lf 66527500755017) (lf 15704965226) (lf 12416589993)) (node (lf 828762948696850582) (lf 136905641238713) (lf 133057014022256) (lf 828762948696850582)) (node (lf 129206509478091) (lf 3473751) (lf 129206509478091) (lf 129206509478091))))) (node (node (node (node (lf 548883) (lf 129206509461643) (lf 3440987) (lf 548883)) (node (lf 14429642899) (lf 118211594469526) (lf 1490968) (lf 14429642899)) (node (lf 102816082665643) (lf 136904835915977) (lf 1523779) (lf 102816082665643)) (node (lf 1515577) (lf 136904768684216) (lf 1515577) (lf 1515577))) (node (node (lf 13356032135) (lf 114363102478534) (lf 3457387) (lf 13356032135)) (node (lf 14698111115) (lf 990912328639266970) (lf 827420) (lf 14698111115)) (node (lf 12685025453) (lf 68726792478765) (lf 15704342595) (lf 12685025453)) (node (lf 846779546229620890) (lf 1711436585126035516) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 24740957921293) (lf 1728595) (lf 3506547) (lf 24740957921293)) (node (lf 1466531) (lf 14765719760) (lf 15704342563) (lf 1466531)) (node (lf 132503030849705) (lf 132506990543024) (lf 128657222615126) (lf 132503030849705)) (node (lf 1876173) (lf 3178789) (lf 1876173) (lf 1876173))) (node (node (lf 10403094675) (lf 16443416787) (lf 1335312) (lf 10403094675)) (node (lf 127005875364007) (lf 1612345848116068390) (lf 16107552880) (lf 127005875364007)) (node (lf 12416622771) (lf 136905641320629) (lf 16241279077) (lf 12416622771)) (node (lf 14027399367) (lf 3293509) (lf 14027399367) (lf 14027399367)))) (node (node (node (lf 1335431) (lf 7315496973) (lf 3318163) (lf 1335431)) (node (lf 14429905047) (lf 66526426882073) (lf 14362001432) (lf 14429905047)) (node (lf 102816082649227) (lf 9150634525732254580904) (lf 1523813) (lf 102816082649227)) (node (lf 136901614297269) (lf 2072763) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 1138699) (lf 1712209) (lf 3285391) (lf 1138699)) (node (lf 10478164998020038606860) (lf 68725718605901) (lf 16241279004) (lf 10478164998020038606860)) (node (lf 97318524477583) (lf 139104396091627) (lf 13825253454) (lf 97318524477583)) (node (lf 499769) (lf 3187075) (lf 499769) (lf 499769))) (node (node (lf 43431850270727) (lf 63228026183699) (lf 3408249) (lf 43431850270727)) (node (lf 1417385) (lf 1053968771944571042) (lf 16241680498) (lf 1417385)) (node (lf 1466419) (lf 1666395641519816754) (lf 138552827412566) (lf 1466419)) (node (lf 56630687948871) (lf 3162411) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 12013756563) (lf 16443482325) (lf 13825064976) (lf 12013756563)) (node (lf 8486322021408760414342) (lf 127558852821158) (lf 1523894) (lf 8486322021408760414342)) (node (lf 12416622741) (lf 9150688575524852891828) (lf 133056342933606) (lf 12416622741)) (node (lf 15638077641) (lf 3440975) (lf 15638077641) (lf 15638077641)))) (node (node (node (lf 89070240874630) (lf 15906513101) (lf 3424615) (lf 89070240874630)) (node (lf 10330573028832560988180) (lf 16711885013) (lf 16241279000) (lf 10330573028832560988180)) (node (lf 8633859947400709554314) (lf 1630362445917470794) (lf 16107651184) (lf 8633859947400709554314)) (node (lf 136351858475176) (lf 1925339) (lf 136351858475176) (lf 136351858475176))) (node (node (lf 10403045515) (lf 14027448525) (lf 3457393) (lf 10403045515)) (node (lf 10403111055) (lf 14832853197) (lf 1523875) (lf 10403111055)) (node (lf 96768768688270) (lf 9298226494919463764140) (lf 131955220676686) (lf 96768768688270)) (node (lf 680003) (lf 3449251) (lf 680003) (lf 680003))) (node (node (lf 11745222791) (lf 1089990970954121427) (lf 3219847) (lf 11745222791)) (node (lf 1876141) (lf 893029) (lf 1425475) (lf 1876141)) (node (lf 133602945179827) (lf 1099011914909499570) (lf 131956025983066) (lf 133602945179827)) (node (lf 127007486189767) (lf 3277107) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 15944596496403) (lf 1540279456911474710) (lf 15435874320) (lf 15944596496403)) (node (lf 11879653543) (lf 66528037642343) (lf 14631223386) (lf 11879653543)) (node (lf 101717107957911) (lf 1693419988130267192) (lf 133056611369066) (lf 101717107957911)) (node (lf 58829174317131) (lf 3359063) (lf 58829174317131) (lf 58829174317131)))) (node (node (node (lf 11208351879) (lf 1504246261309063182) (lf 3309929) (lf 11208351879)) (node (lf 50029725442059) (lf 1558296054712647706) (lf 1523740) (lf 50029725442059)) (node (lf 7315234829) (lf 1062978719843958954) (lf 13825065027) (lf 7315234829)) (node (lf 102816351084699) (lf 2072701) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 13624369291) (lf 16174948559) (lf 3359091) (lf 13624369291)) (node (lf 352291) (lf 1135028616763703500) (lf 14362632278) (lf 352291)) (node (lf 3288702993) (lf 1657386792259289136) (lf 119861129461846) (lf 3288702993)) (node (lf 1679561) (lf 3522833) (lf 1679561) (lf 1679561))) (node (node (lf 927837190347636870) (lf 1744981) (lf 3441021) (lf 927837190347636870)) (node (lf 100617059377319) (lf 1941733) (lf 1425509) (lf 100617059377319)) (node (lf 8929061900174174208146) (lf 68727329415253) (lf 15436914790) (lf 8929061900174174208146)) (node (lf 963883583378350214) (lf 3506497) (lf 963883583378350214) (lf 963883583378350214))) (node (node (lf 1237015) (lf 119311441649815) (lf 16643981328) (lf 1237015)) (node (lf 15637815465) (lf 66527500754985) (lf 16107618416) (lf 15637815465)) (node (lf 101167352135846) (lf 136904835801273) (lf 138554572243056) (lf 101167352135846)) (node (lf 113813212455051) (lf 3490135) (lf 113813212455051) (lf 113813212455051))))) (node (node (node (node (lf 9518817198302440800262) (lf 981897982156300426) (lf 3473755) (lf 9518817198302440800262)) (node (lf 118209782145171) (lf 1777753) (lf 1523736) (lf 118209782145171)) (node (lf 96218878664843) (lf 136904835915945) (lf 13825949774) (lf 96218878664843)) (node (lf 3825639449) (lf 2072819) (lf 3825639449) (lf 3825639449))) (node (node (lf 13745036271623) (lf 114363102478478) (lf 3506539) (lf 13745036271623)) (node (lf 14698373275) (lf 1810525) (lf 15435874332) (lf 14698373275)) (node (lf 15906250925) (lf 68727060930637) (lf 16643981379) (lf 15906250925)) (node (lf 1548349) (lf 16980549853) (lf 1548349) (lf 1548349))) (node (node (lf 13691617421) (lf 50033618231379) (lf 3539315) (lf 13691617421)) (node (lf 1859747) (lf 1859683) (lf 15704809578) (lf 1859747)) (node (lf 131953275027628) (lf 132506722107568) (lf 131955757547606) (lf 131953275027628)) (node (lf 125358554317000) (lf 3309861) (lf 125358554317000) (lf 125358554317000))) (node (node (lf 10403111059) (lf 14832836821) (lf 1425424) (lf 10403111059)) (node (lf 127005338427527) (lf 1612345298024710182) (lf 16241770610) (lf 127005338427527)) (node (lf 12685058227) (lf 139104933028053) (lf 16913309820) (lf 12685058227)) (node (lf 14564270279) (lf 3342661) (lf 14564270279) (lf 14564270279)))) (node (node (node (lf 1204363) (lf 14027432139) (lf 3514795) (lf 1204363)) (node (lf 118209782145159) (lf 14564384981) (lf 14630469656) (lf 118209782145159)) (node (lf 129205167055019) (lf 9150666052578913616040) (lf 1876154) (lf 129205167055019)) (node (lf 136901614297257) (lf 1990891) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 2885804043) (lf 44535523155985) (lf 3375473) (lf 2885804043)) (node (lf 1269911) (lf 51133398229021) (lf 1425571) (lf 1269911)) (node (lf 96218744414351) (lf 132507057873101) (lf 15369617486) (lf 96218744414351)) (node (lf 175925887434800) (lf 3260675) (lf 175925887434800) (lf 175925887434800))) (node (node (lf 11745222795) (lf 118211795902611) (lf 3424633) (lf 11745222795)) (node (lf 1482921) (lf 1089997568963535010) (lf 16912769148) (lf 1482921)) (node (lf 1378130076700524562) (lf 1666395641519685682) (lf 15369715802) (lf 1378130076700524562)) (node (lf 47834057990151) (lf 3309867) (lf 47834057990151) (lf 47834057990151))) (node (node (lf 14161240211) (lf 9003002018649834406036) (lf 14362001424) (lf 14161240211)) (node (lf 3825541159) (lf 127558852591782) (lf 1491011) (lf 3825541159)) (node (lf 16443187381) (lf 9298262528114529304756) (lf 136354877866086) (lf 16443187381)) (node (lf 15638143177) (lf 3457359) (lf 15638143177) (lf 15638143177)))) (node (node (node (lf 1105927) (lf 8707854109071898132620) (lf 3457383) (lf 1105927)) (node (lf 10330573028832560988168) (lf 16711885001) (lf 1335324) (lf 10330573028832560988168)) (node (lf 8633913990596238000266) (lf 1630362445917470762) (lf 16241868914) (lf 8633913990596238000266)) (node (lf 136351858458792) (lf 1925307) (lf 136351858458792) (lf 136351858458792))) (node (node (lf 11476787339) (lf 132505178595533) (lf 3482023) (lf 11476787339)) (node (lf 10335993998) (lf 16980353243) (lf 13825064995) (lf 10335993998)) (node (lf 96768768655502) (lf 9298240007367613317292) (lf 133054732320846) (lf 96768768655502)) (node (lf 811075) (lf 3482023) (lf 811075) (lf 811075))) (node (node (lf 13892706439) (lf 981902380739747986) (lf 3375485) (lf 13892706439)) (node (lf 1026919682631073954) (lf 958565) (lf 13825851470) (lf 1026919682631073954)) (node (lf 102816619585683) (lf 2007157) (lf 133055537627226) (lf 102816619585683)) (node (lf 127008023109831) (lf 3350935) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 29139004497941) (lf 1540279456911376406) (lf 15704342544) (lf 29139004497941)) (node (lf 12416524455) (lf 62129454243913) (lf 1491045) (lf 12416524455)) (node (lf 101717107859607) (lf 1693419988130136120) (lf 136355146301546) (lf 101717107859607)) (node (lf 58829979639883) (lf 3408215) (lf 58829979639883) (lf 58829979639883)))) (node (node (node (lf 13355835527) (lf 1504246261309030414) (lf 3342697) (lf 13355835527)) (node (lf 12550627475) (lf 1558296054712582170) (lf 548892) (lf 12550627475)) (node (lf 11879686315) (lf 1941613) (lf 14362001475) (lf 11879686315)) (node (lf 12550824107) (lf 1711436585663037532) (lf 12550824107) (lf 12550824107))) (node (node (lf 13624500363) (lf 16174948557) (lf 3391859) (lf 13624500363)) (node (lf 417827) (lf 1810649) (lf 14631067738) (lf 417827)) (node (lf 3288670225) (lf 132506789224625) (lf 14362124374) (lf 3288670225)) (node (lf 1745097) (lf 3522841) (lf 1745097) (lf 1745097))) (node (node (lf 10035389090457605750796) (lf 7852433429) (lf 3473789) (lf 10035389090457605750796)) (node (lf 127005338443943) (lf 2007269) (lf 1876142) (lf 127005338443943)) (node (lf 1482805) (lf 68727329415221) (lf 15704342629) (lf 1482805)) (node (lf 1035941177416278150) (lf 3522881) (lf 1035941177416278150) (lf 1035941177416278150))) (node (node (lf 47830433718291) (lf 118761685926086) (lf 229400) (lf 47830433718291)) (node (lf 15637881001) (lf 108807751488355205353373736) (lf 16241836146) (lf 15637881001)) (node (lf 101167352135830) (lf 136905574121688) (lf 138554706460786) (lf 101167352135830)) (node (lf 120410282221707) (lf 3539287) (lf 120410282221707) (lf 120410282221707))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb822c0c14108cd 0x89a2c1c1b1036e 0x10422c2c22b03ca 0xee41ef441188c6) (w 0xf7e228844e8773 0x10ce22784510865 0xf1a2c3c4110895 0x6ec06483e5081a)) (q (w 0x105e1db84168b13 0x3dc0bf458b85ce 0x163e07c830e8b1b 0x4e22c8c463085d) (w 0x114c1e84593821e 0x165604680b687a3 0x7940ef8237038d 0x166619683408b2f))) (q (q (w 0x522cdc0e505d9 0x16c278459d897a 0x13c00a459f89a2 0x168e26884b10b43) (w 0x168626785a109d5 0xfba2d2c3bb08ad 0x103c1f843ef886e 0x169e231840087e3)) (q (w 0x115a25fc4bf0029 0x133c00a45a98b4e 0x12d625a8014899f 0x16ae15d82b9038d) (w 0xfe22d6c235038d 0x118c1fa43f988a2 0x522d7c44b07eb 0xfe41f644b18962)))) (q (q (q (w 0x16ce07281828b63 0x35a2dac45b08b1 0x6ea25ec541097a 0x29c05b454187c6) (w 0x14402784d68b6f 0x30406281828b73 0x28c04f84be8b77 0x13c05b45bd814e)) (q (w 0x12c22e0c0a30b7f 0x2da2e1c0a3013e 0x118c1f445c580b6 0x100e22d84028b8f) (w 0x172e14e85c987ee 0x4e22e6c41707f5 0x78401f85cf81ca 0x17460298229044e))) (q (q (w 0x174e2b682490aa1 0x13aa2eac10d0271 0x522ebc4990352 0x16ec00a44af895e) (w 0x12e625c80148b77 0x14c2ecc10d0269 0x3ae06080ea8bb7 0xd141a181ed0619)) (q (w 0xb6c16f83808bbb 0x17860ab817e8bbf 0xcda1dbc3b70869 0x108219bc2dd042a) (w 0x33c0c9442188c6 0x11442204193832a 0x10d6107820a832b 0x10f2220c2290456))))) (q (q (q (q (w 0xc7c1a1446388c6 0xd0c10a83348bc7 0x34606880ff068e 0xde221ec5a50879) (w 0xed422e45a58896 0xcd21dac44f0746 0x114c1d5433585ba 0x32400383c5089f)) (q (w 0x179e22d843e8bcb 0x10fe21f845b0825 0x1a2f4c35105ce 0x7821d5c3ad0756) (w 0x16d421843ad83ca 0x17b601182288bd7 0xeb611583ad044d 0xe8a2f7c11f022d))) (q (q (w 0x1f405b45f186b2 0x31c16c82ce8be7 0xfa62c883e8859f 0x4d22c8c4370849) (w 0x4d2090c121024a 0x116c21145f581ea 0x17de13282588847 0xb122fcc3590a75)) (q (w 0x16c25745fb847a 0xc841d245fd80ae 0x18061fa842e8bff 0x1cc0b6826b00f5) (w 0x74c14781c682db 0x77a0e9c2850502 0xa14140826b83ce 0x1816190833a8c07)))) (q (q (q (w 0x3aa20ac4510829 0xd411344518b1a 0x181e15a81c68b1b 0x182601080250509) (w 0x52a305c05b044d 0x3f4186460d81a6 0x71a307c341068a 0x71a148c28f0522)) (q (w 0x3340cb4611852e 0xe140b7836e8c27 0xacc303461586fe 0x185e14683768c0f) (w 0x3340a3461986b2 0x3fc18541478292 0xe120a4c37f0706 0x41c0a580fb01fa))) (q (q (w 0x4e230dc1370272 0x8e42d6461d8222 0x8ae02d822a8473 0x60a2d6c0f701d5) (w 0x120400a461f88a2 0xeec22b83a48903 0x1c22783e28777 0xac01383e38376)) (q (w 0x25404b807900ea 0xae12081c6804f 0xe0203cc1590305 0xb64166409585e6) (w 0x9060f381dc812f 0xb361bf80ff0705 0xf8a227c15302fd 0x1002310c1f303f2)))))) (q (q (q (q (q (w 0xc521ddc29b0776 0x91c1f144018642 0xa54308424b8496 0xae11f802a87c7) (w 0xa6c2128437080d 0xe3c12d44258632 0x75c1424437872a 0x17d62fa81388c23)) (q (w 0x11122c6c03d0b19 0x188e204834b081e 0x6ea312c0f501d5 0x14405b43e787ce) (w 0xff620783fc8c4f 0x18a613f80230501 0x18ae113801f0449 0xac422d84590749))) (q (q (w 0x18a40ef827e88b3 0x89431581e088b7 0x52613281488c53 0x602315c2f505c1) (w 0x1ac0bf462d81f6 0x18c607082ec8c5f 0xac41dd4307860e 0xbb401281dc8c67)) (q (w 0x163c178463585d6 0xc041bf458f85d6 0x18e607c830a8c6f 0xbfa0ddc3e50375) (w 0xf9617082e701e2 0x102222dc29308b5 0x70c1214409881e 0x18f604684d08c77)))) (q (q (q (w 0x18ae270862b09c9 0x9fa31fc1cd0435 0xc041a0464183ae 0x191606c82e28c87) (w 0x57204bc0c7012d 0xb7c1b6415d818a 0xdbe16f836e86db 0x45a168c0c705a1)) (q (w 0x30c08a41178186 0x3b606080ec822b 0xc3a185c2db0615 0xb6c186430f85b6) (w 0x17f602885fc861b 0xbfa2f7c0c30bdd 0xb5c1b142ff85a6 0x2fe05f814e86c7))) (q (q (w 0xcaa05dc0bb01b5 0x2f408140db85aa 0x53e027861c8207 0x92a195c1b30c41) (w 0x13c30d424b836a 0xec61d880068c37 0x1a1d9c3b3000d 0xf140644007875e)) (q (w 0x3261e380c8875f 0xef21e0c40f0781 0xf841df43bd87c2 0xf0e1f083c2877f) (w 0xf4a1e2c4530799 0x10b400343c788aa 0xec620683b0800f 0xf2a0ddc40d0375))))) (q (q (q (q (w 0xf5c1d943cb87ae 0x30606080148767 0x52065c0cb0029 0x2e400a40c7818e) (w 0x30e06180148173 0x52062c0c50029 0x133400a43cd8986 0xf5e264801487a7)) (q (w 0x521f0c4970029 0x119400a440d898e 0x3600680d6802b 0x35a008c01101ad) (w 0xb6416840138026 0xb4600485d081af 0x18fa207c28d0905 0x114e26b842d83ee))) (q (q (w 0x114a22ac40307d5 0x134a229c22d047a 0x3406244658726 0xbf42c444978022) (w 0x1ac30f42fb85f6 0x16c411042fd8016 0x131e2e482a08987 0x82a264c1410675)) (q (w 0x89611482250072 0xd041a381270669 0x8b42c0833a899b 0x22404180c68b13) (w 0x95e03582568ba3 0xcee19d85eb0741 0xa1230ec00b0151 0x10f41cf41db83b6)))) (q (q (q (w 0xd6416483210696 0x188604280c2887b 0xd2c31fc19507d9 0x1340e8821e8c8f) (w 0x192e22a829a8c93 0x135c0fb824908a6 0x16d42094453847a 0xc84315839f0c9b)) (q (w 0x16a414e462b8592 0xc840fb83ba8c9f 0xa6c20484188ca3 0x194e0fb81cd05c2) (w 0x1956271839709a5 0xd64315443d887a 0x72432a84e109ca 0x10f412484d904fe))) (q (q (w 0x9ca21ec4e509c2 0x72422b83f5081e 0x35c190858f073e 0x924269839709c6) (w 0x139c274835909be 0x19522c7c4e508ca 0xa02315c39f0642 0x195e26c86558c7a)) (q (w 0x139c274843d0b1e 0x98c13382a708ca 0xae427582b309b6 0xe8a21ec4df038e) (w 0xa6c2d384570352 0x92411e84d703ee 0x139c153835909b2 0xc4c1cf458f88ca))))))) (q (q (q (q (q (q (w 0xc4e2da829b0696 0x112c22685a708c6 0x103c1b9439f86b2 0x163c26682f3073e) (w 0x924269839709c6 0x136c24c82a709b2 0x139c27483590566 0x71c15c84eb08ca)) (q (w 0x8821b9c43d09be 0x19541b9439f87de 0x137c0e3826304ce 0x11841dc81ae86e7) (w 0x175c1d28581081f 0x138c190818509d6 0xa9c27284d3072e 0x784114443d89d6))) (q (q (w 0x82c226c0390012 0x114c32984d70c52 0x134c1cb84e30592 0x92421e863709c2) (w 0x136c15c82a709b2 0xe0c23284e70566 0x9b41b9837f05e6 0x195426f81c704ce)) (q (w 0x137c0e3826704c6 0x22404184ae84cf 0x10f600e80c086e7 0x6a41dac3b506ed) (w 0x12642c0c3590562 0x10aa2c7c28d0316 0xfea06dc0db0376 0xb2413983150b22)))) (q (q (q (w 0x10ae12481f7039a 0x13ac314c38d09a5 0xa340c584990b02 0x195e32b86558906) (w 0x7dc158864b0435 0xa0c27184eb0392 0x134c31e8397071a 0x8b426b84990cb3)) (q (w 0x136432b8245058a 0x139c13384e90caa 0x193c315465b88ca 0x13ac04c83590562) (w 0x134c31e838d016e 0x17ec27285fd0932 0x195426c824f0cb6 0x137c0e38657048a))) (q (q (w 0x99c23284e709d2 0x136c1cc84d28c57 0x13aa315c62b0c9f 0x136a32bc38d06b2) (w 0x134c32a865b8732 0x71c315828f09b2 0x119427384e909be 0x195618086348c57)) (q (w 0x139c138845309c2 0x914140445388ca 0x114c26c86590c7a 0x35c27584990562) (w 0xe5c1c6824309c6 0x71c14a846509a6 0xb1426b822d09be 0x99c26f81c7052a))))) (q (q (q (q (w 0x175c22c44538c56 0xc842c484310932 0xe5c1c684e309d6 0x114c2fd84e509a6) (w 0x71c14a8267058a 0x99e327862b09be 0xa12218c6230535 0x1ac12d4453803e)) (q (w 0x76a22cc28304fe 0xb41d5408f811e 0xbc40f482ec83b7 0x7ac0f785988b13) (w 0x188e0e682728b33 0x1162315c39709c5 0xaf2327c1bf03ca 0x133232cc1bd037e))) (q (q (w 0x5f2181c1bd0606 0x5940ae465d82b2 0x3a432fc1830302 0xa1c1c146618112) (w 0x199618481c68cc7 0x1852333c30505d5 0xc2430a466984da 0x76c2a0466b837e)) (q (w 0x6fc0f6861483b7 0xebc1e281028a83 0x19b60ab8182878b 0x99a337c18d0705) (w 0x188a338c1bf0386 0x8b41a246238492 0x19be1b2866e8ce7 0xbaa15ec2bd0589)))) (q (q (q (w 0xd9c0e3467583ae 0x19de01b822686cf 0xd8e0dd844906c5 0xd02224c205044d) (w 0x2fa33cc4cd0426 0x98412d43d587aa 0xa0c03586408cf7 0xff4222406b83ae)) (q (w 0x19061ab834e888b 0x9d20eac1d50ccd 0x92413942758492 0xa6c2e482788ccf) (w 0x19f614684e88b93 0x6f40f385990449 0xda61b48382844b 0x16660fb864b0859))) (q (q (w 0xbaa213c3f1084d 0xe4430a467f8602 0x1a0e134836e8d03 0xd641da46858702) (w 0x1a260c585008d0f 0x12c2345c1430269 0x4e2346c08b010a 0x172a076c5f501da)) (q (w 0x4e22e5c6670492 0x8a22f7c1370bde 0x98412b468f80b6 0x16961fa85a484af) (w 0x130e0e684c30c45 0x131e12484c70c45 0xbd41bc858705c9 0x19a41bf45878316)))))) (q (q (q (q (q (w 0x1a4621f834a8cd3 0x4d221fc43f0699 0x19ec1414693867e 0x1a5e03480c48d2b) (w 0x10d611584350451 0xa920ebc1d701d9 0x3940c046998412 0x30c06081388d37)) (q (w 0x183c10982268d3b 0x1a5414245978b2e 0x1a8617982e28d3f 0xa0a351c1fd044d) (w 0x104a352c1ef03d2 0x1a9e17383190846 0xa14140801f04d5 0x1a86350838084d7))) (q (q (w 0x1aa600e801f05e1 0x1672355c3450a29 0x2422cec0890106 0x2da048c009001e) (w 0x22434b46ad8b3a 0x8a2357c18102fa 0x133611d84cd03d2 0x35a11dc23b03c1)) (q (w 0x8141d646b18712 0x7a40f046b38012 0xb0c35183e28d6b 0x1ae60f381e08d6f) (w 0x60a14bc2970579 0x1af609c86bb833a 0x10e02180450bc9 0x11604d80750155)))) (q (q (q (w 0x87a1a6c2c90699 0x8cc19e45e5839a 0x40c1d883ce8d7f 0x4400684b48d83) (w 0x115410e46c38a1e 0x8b411986aa88ab 0x4cc01a843c8d57 0x4c361443d826a)) (q (w 0x18141f4821c8d8b 0x17fa363c23303ee 0x1b260d482b1081e 0xd0c1a382150669) (w 0x1b2e0d18138842b 0x1b3600e805b01d5 0x4ca0eec58903b9 0x101a367c0fb01ee))) (q (q (w 0x4242f746d18b16 0x50436346d38272 0x1b5602a80b68d8f 0x1b5e07d80f70261) (w 0x9aa36cc0e30271 0x143c009408f811e 0x15409b46db813e 0x1b7e09781828dbb)) (q (w 0x165a370c293032d 0x161c28a81d3051e 0x144436d818d0a32 0x3dc06c850f090e) (w 0x3940ef81c9050e 0xa040f3806d0306 0x74e046806f050a 0x3dc0e980d30dc1))))) (q (q (q (q (w 0x1bc140806d0306 0x74e269808d0b76 0x161e13580e500b9 0x134a2cbc6110d99) (w 0x74c2cb826b01ca 0x1b4037818301ee 0xaf20e9c08d0b76 0x6fc0f2825b070e)) (q (w 0x3c14181df037a 0x23426980e50c06 0x18ca2cbc1d3014a 0x144c28d81f70352) (w 0x85c18f8437070e 0x96c16182bf0522 0x142c283859704c2 0x180c122850f093a))) (q (q (w 0x294019803d001e 0x134c072808d03a6 0x65c0a482388067 0xa040a580d301aa) (w 0x161421e82c3047a 0x134c07280330b1a 0xd401e803b001e 0xce07b808d03a6)) (q (w 0xec019813909a5 0x1852019c1d3006a 0x1a94162837f074e 0x1b8414181df0c9e) (w 0x94c2878149832e 0x60c07b8251049e 0x16ec02d826b00e2 0xcc2ca808d009e)))) (q (q (q (w 0x85e352830c83a7 0x10a148c02b068d 0x17c03086490052 0x10ec21783bd0b8e) (w 0x8cc0a082f5067a 0x146410b82910a2a 0x1240e9815f031a 0x1434287850500c6)) (q (w 0x11ac28384870966 0x3dc1278511093a 0x9ac0388183025a 0x23402785bb00b6) (w 0x17c2014c0330b2a 0x1ac428d405f881e 0xddc179835905da 0x87c1f683df06f2))) (q (q (w 0x145c23585070466 0xa42030c519050e 0xa3c0cb80fb01fe 0x74c030851483a7) (w 0xa0414281c90526 0x60c0b2815b00e2 0x234024818501ca 0xa42ca805b0a1e)) (q (w 0xcc2ca804f0b76 0x60a014c4d3011a 0x134c0cb80e302ca 0x3dc36e84d28067) (w 0x234019406181f6 0x1b0a019c02900c2 0x134c07180550da6 0x2c0308033031a)))))))) (q (q (q (q (q (q (q (w 0xd0a014c0290012 0xa42764033865a 0x15402780148053 0x5940b581a4802b) (w 0x434030c6d70322 0x22c04680af0962 0x1a520e9c0150052 0x4e410bc609004a)) (q (w 0xa3e05b80a70726 0x2dc05184b10346 0xafe014801503a6 0xcb62dd80e30d79) (w 0x74c05b80a3057e 0x52200ac029002a 0x93c129825102d6 0x3940978587034a))) (q (q (w 0x2c0ab818301ee 0x5b41404149801e 0x11cc0a4846882db 0x27c04280b700b6) (w 0x1b5200ac029002a 0x67c0b641d38116 0x4340e980c3010a 0xb340c842518052)) (q (w 0xe341b781930526 0x1b1c27e42bf8052 0x18dc27d84f50a06 0xdfc14186a503be) (w 0x5bc024859f0526 0x7241cf8406859b 0xb340c9433d8536 0x43c00a838d057e)))) (q (q (q (w 0x16c04280290732 0x21405b812f0306 0x944129824f00e2 0xa408681d30186) (w 0x93e04685ba802b 0x94604f85bb0b85 0x5215fc0e30305 0x168a00ac0290346)) (q (w 0x165403042cd80aa 0x942030c0a3009e 0x5ac0d280af051e 0xb3436b819102ca) (w 0x946014801500c2 0x2342dd80550db1 0xa400a806104a2 0x2c2c3866c84a3))) (q (q (w 0xa3c1498192851f 0x16c00a80610502 0x214014809f016e 0x3540d5406184a2) (w 0x5ac36781910292 0x18403881a5071a 0x27c04280b700b6 0x56014801504a2)) (q (w 0x174035837d0ce9 0x27c07580b700bb 0xe5c06b800b001e 0x18607b81970726) (w 0x98414182e906fd 0xa02035c25b04ca 0x74075806b0dc2 0xe4c1cc819b016e))))) (q (q (q (q (w 0x16ea035c0f7032e 0x6940518149842e 0x5cc046806100d6 0xe4c1cc801509a2) (w 0x27c0a440618052 0x1840b581a50146 0x23401483990726 0x18600a84d102e6)) (q (w 0x9ac37080ff05d9 0x3fc0cb406b8502 0x77c12182ed0c6e 0x9841318283058a) (w 0x96c0df81c304ca 0x1ae004805100d6 0x15c00f8695011d 0xe6406b806b0b76))) (q (q (w 0x60c0b28079072e 0xa404680610cda 0x1652035c01509a2 0x60c014806b0342) (w 0x18400a84d1011a 0xdc00f85ba80c3 0x16ec304818280d7 0x1ac2ca80a3033a)) (q (w 0x5b2035c08d050a 0x234035809f02ae 0x34c02e819680d7 0x3dc1cb80d7022a) (w 0x19b412982fd016e 0x2c007809f02ae 0x1344030806b011a 0x60a02ec029002a)))) (q (q (q (w 0x16ec00e806b833e 0x18404680b7006e 0x174014801509a2 0x5601480610346) (w 0x14da014c64b0441 0xe4c34f405d8bf2 0x23e16484f880c3 0x45600d8021026d)) (q (w 0x52618e838f059d 0xe041c181ef0c71 0x6fc31c838482db 0x64e0b6836f04d2) (w 0x1b3c09b8037022d 0x65e07d80f7019a 0xae0df802b0605 0xb820cdc1f7053d))) (q (q (w 0x2c0ef41a38d22 0xeba121c25b08b2 0xc140e3425187a2 0x806100822684a7) (w 0x121a131c2490b91 0x1212134c519051a 0xc3a147c501051a 0x1c40ae42cd83da)) (q (w 0x7b4349830a85fb 0xc160df863a8607 0x191c2164377858a 0x3021bec2c90492) (w 0x5f21cfc0a1014a 0x7fc152416982d2 0x193417141ff856a 0x13c03885ba856b)))))) (q (q (q (q (q (w 0x16540e9828102fe 0xdc09943bd811a 0x5f4034815c806f 0xdc09b40698302) (w 0xf462e682e2806f 0x92413a844506a1 0x3f407c8136881f 0x28c04f85ba886f)) (q (w 0x8a2222c08d0b2a 0x1332181c6b50606 0x82c2c24473837a 0x20c2f044cd837a) (w 0x165e02785d88b0f 0x168e051809f0181 0x7dc16486d10541 0x17862d180b68bb3))) (q (q (w 0x167212bc27b04ad 0x4c24b427b811a 0x1676084868a892f 0x19aa2fcc1eb0c9d) (w 0x7ac11246098382 0x18462ca86ac844b 0xd8a30ac00b0cc1 0x2f436042d785ae)) (q (w 0x5b62ef816c86c7 0x182169c2d305f5 0xe2c34040618732 0x10d602d843485f7) (w 0xc0a319c1410d91 0xa8c10543038bea 0x143c362420b807a 0x114e00d84528547)))) (q (q (q (w 0x17ca31bc0e30cbd 0x17c428045f38092 0x1876004861c8c73 0x4cc01b8123022d) (w 0xcd60de83348247 0x130a227c083089d 0x8ec115463b83ee 0x1c4301423b8c16)) (q (w 0x16ee00a817f0b76 0xb7616d82dd0685 0x191e29d81cd0ae1 0xc32325c1df0505) (w 0x3940b6430d866a 0x20c0ad818282db 0x10d426681e0866b 0x10f601d843c886b))) (q (q (w 0xc3a266c31b01ad 0x9da187c2ed0b12 0x16260e682f50b4a 0x3022d2c44f0025) (w 0x1a72326c6af01c6 0xe02327c0830112 0x1642f6466182e2 0x19ae009869c8bdb)) (q (w 0x5ee071808902f5 0x52a0eec1dd05e1 0xd642a64307860e 0x7dc18c46758a92) (w 0x1a4600a817e8d03 0xe82349c35706a9 0xad619082c9056a 0x340088013018d))))) (q (q (q (q (w 0x4c06042d985b2 0x1a7e132836e8743 0x1a9623d82330a6d 0x1ab627f83590a01) (w 0x2ac03a80770085 0x6a42ff4043815a 0x17fc2f5860480eb 0x17ae011818080ef)) (q (w 0x56432e802102fd 0x17fe1cb80d68043 0xa3413a465d85e2 0x7400d81808d63) (w 0x5640a8836e803b 0x694033817e86df 0xbd415a406782ae 0x92432942b586b2))) (q (q (w 0xc3618682148ca7 0x1a6a35ec0e502f9 0x63c16c46c1811a 0x3406142d9831a) (w 0x3425c46c38026 0x14be29780130022 0x1422329c2c90ca5 0x145c288850b0c76)) (q (w 0x341e6463b8a26 0x15762ae80110026 0xb7e16f82db06fd 0x8740e681f70ad1) (w 0x161c32646c5843e 0x184a364c5970d8f 0x10dc187461381a6 0x94405f443785da)))) (q (q (q (w 0xb6608482d884a3 0x1842366c203044d 0xe02308c27b0dbe 0x50c25e43818602) (w 0xbcc2f144bd828a 0x1b4615385fa8bc7 0x1afa36ac099016d 0xc2414846d78282)) (q (w 0x3fc01981968523 0xd1c19986648067 0x45434b4333868a 0x39434d817d006e) (w 0xce0a280328ccb 0x18c234bc2c906a1 0x5ac0be463181fe 0xbcc32246db82ce))) (q (q (w 0x1b7e06e80688c8b 0x1b860d881b504f1 0xe12371c0590271 0x9b41b746858d0a) (w 0x1a26344848484db 0x1b0a372c1890191 0x188c27046c38022 0x1b9e26d84d709ce)) (q (w 0xe12070c0e100d1 0xdbc1c146e98602 0x3400983d68dd7 0xb242f440138022) (w 0x47c36145e9839a 0x4e2b180128ddb 0xe8a1b4c18d06d1 0x19d62a6854b0cea))))))) (q (q (q (q (q (q (w 0x60414280250c05 0x1bbe0f882a4850b 0xe82070c0cf01c1 0x9021d0c011001a) (w 0x1a2120c02304fa 0x82a0c9c5df0326 0x234348420b8422 0x9f616f82fa8423)) (q (w 0x1772015c1c10055 0x7042a042dd85ba 0x150604685ba85f7 0x36a05ec0bd0789) (w 0x6fc14840db85aa 0xb5606a83328523 0x30a0f5c1eb05f5 0x111217dc0890106))) (q (q (w 0x23405880a7042e 0x114c00f8694842f 0x5fc17e82848667 0x100c2f3831285fb) (w 0xf16164840e8627 0x1272134c2690a11 0x1542229c50b0562 0x9dc13a85bb839a)) (q (w 0x1a4611985e48bbb 0x31234ac6e10a3d 0x1c1ea46e182ae 0x150c1468490800f) (w 0xb7618682dc87ab 0x1112186c0530d65 0x60432680e3009e 0x234108801502ae)))) (q (q (q (w 0x1b7e06786de8d67 0xe7a377c2450ddd 0x414361439f81c6 0x1bce06e80368de3) (w 0x1e237ac0830cd9 0x187a37bc15908a2 0xcda043c157010e 0x4d40a48227024e)) (q (w 0x14e088820500a6 0x4d60c180710cbd 0x8160ab84510cd9 0x165219bc09f07c1) (w 0x7940ef4451809e 0x7960e6853683bf 0x96c0df82610c95 0x192e1c685708c3f))) (q (q (w 0x19da023c237008d 0x3642c54237807e 0x19de12486968b17 0x9d413b81e50ad9) (w 0x180e30f860283cb 0x183a30fc1450de5 0x4ca0e2c1c50426 0x193a109c14501ba)) (q (w 0x1c4317460f8166 0x16fc2e282088c5f 0x81e11182068d2f 0xe5432f801b0bdd) (w 0x2c00483910732 0x110601284408447 0x1bce1cb81a10306 0x4dc09c80fb0de1))))) (q (q (q (q (w 0xcce00583328de3 0x142237cc0a50c4d 0xe9c1bf46fb871a 0x1bf60c58580874f) (w 0x382224c0510891 0x50403b46ff8c62 0x11a436b84fc80ef 0x28c1eb470189e2)) (q (w 0x4340764703813e 0x1de0d4807681db 0x1002382c1230689 0x8cc03b440183ee) (w 0xa0c122833c8e0f 0x115414d42818502 0x95c0bf433d83ee 0x17602e853884af))) (q (q (w 0x92a22ac01b0db1 0x884117804b009a 0x8be0e681f7085a 0x17aa125c25706a9) (w 0x91413c4257804a 0x7dc36285448bd7 0xcce00d83328d8b 0xc1a0b7c16f0321)) (q (w 0xe0a183c11f099a 0x7720b4c18d02d2 0x1a408f84550bfe 0x1a6072869b0cca) (w 0x185407481d90cb9 0xdc18385ce823f 0x61c37241d981ca 0x19761c68678860f)))) (q (q (q (w 0x1a2a332c09d053d 0x3c21e4679809e 0x81e1078206887b 0x102107c021042d) (w 0x302020c227008e 0x6040bf80e302ae 0xd642d78616808f 0x100c14d42278d62)) (q (w 0x58412845af87ee 0x188a128c3510696 0xbc22d8c5e50b62 0x39c2f0468b81ca) (w 0x1b6636580b68d37 0x1104365469b8d36 0x1ec0394441872e 0x38c2f0407384aa))) (q (q (w 0x1b960fb802880f7 0x8be2168231045d 0x2f2107c20f0301 0x83a384c11b02c2) (w 0xa82045c08b013e 0x34335420f8492 0x16762ce800d8022 0x792335c24d0541)) (q (w 0x36403e82e30b9a 0x59e0b386db02fe 0x130c26380490da9 0x131e040832a8987) (w 0x11d2121c24304a9 0xe3428842558caa 0x1c2e03680b68cab 0x1c3628b82630a15)))))) (q (q (q (q (q (w 0x1b32387c24904f1 0x22432f46cd80a2 0x1b1410e47118016 0x16602c84408d8b) (w 0xe12220c16b0cc1 0x1ba20b7c37f02de 0x10a330c3810d06 0xac40d481af0312)) (q (w 0x1ba607187028d07 0x73415882490dc9 0x1241cc85350aaa 0x1acc05b85c50a8e) (w 0xe4c2bd83970ae6 0x3942b584ab0dd2 0x604255c38d0afa 0x1b3c09280128ae7))) (q (q (w 0x130a2bec16b0266 0x15437844c383ee 0x158c2b981510956 0x15ce2e0815707ae) (w 0x60a372c6a90b9d 0xf5a255c4ab0ae6 0x12ac04180890b2e 0x4e00980fb0ae7)) (q (w 0x12aa374c14b006d 0xd40d247138106 0x6c38980cb021a 0x6e0b584ab02ea) (w 0x4e201ac0cf0dd1 0x4c00d803505f6 0x692009c4ab02ee 0x158c378857d016a)))) (q (q (q (w 0x34c255817502ee 0x692009c013020a 0x115409c81790e06 0x19c1eb804f0956) (w 0x6e25584550026 0x3742b981250295 0x4c00d819902fa 0x12ac08682fa8027)) (q (w 0xe3434240138026 0x199c12485ae8037 0x6dc18a8524806b 0xe410340678366) (w 0x6fc0f786ea8073 0x5440ac86850616 0x32e0a18496816b 0x6660a882130266))) (q (q (w 0xe0c136837706dd 0x125c05a80690526 0x177c0cc815102b2 0x1a60bc810d02ea) (w 0x1a7c12c82610705 0x7be04486e0816b 0x662103c1cd0e1d 0xd342a94199821a)) (q (w 0xf1426d42598aae 0x139c26c84e309c2 0xa1c0e381ff04c3 0x28c03e814d052a) (w 0x6641848157016a 0x7bc1cb808d02f2 0x54433085df0d0a 0xdba05ac15902ea))))) (q (q (q (q (w 0x2d4136c3830ce2 0x5e40ba85df0332 0x175205ac38d03de 0x234130419980a2) (w 0x1f40bc81ef0332 0x8a2130c14d02b2 0xe1411c86b500a2 0x98414384df0ce2)) (q (w 0x664046800902ea 0x9b2114c17903de 0x66402886b702ea 0x35c17682db071a) (w 0x7bc0bc822902b2 0x434027813880a3 0x98630086d68453 0x1544298847504ea))) (q (q (w 0xb2423b426d8ada 0xedc20b86d705c2 0xa562ee81cd07f6 0xa5429583c50a65) (w 0x11ec13081e4852b 0x9b414a85370aae 0xd3c124825883cb 0xe0c231864084b3)) (q (w 0x9b436b8287085e 0x15b429884750ba6 0xe3403442618ad6 0x5e4086813101fa) (w 0x1b5c26b406983de 0x110c1db806908ce 0xbcc1ab82590166 0x5440ba80510036)))) (q (q (q (w 0x79207ec159029a 0x98407e8383050e 0x1440a8801b05e6 0x56403e8175016a) (w 0x4c27240fd829a 0x10b207ec0b501fa 0x11ec35286d707d2 0x15d429b85570af6)) (q (w 0x6c179826101fa 0x1f40ba80b500a2 0x7740a6815902a2 0x23402880d70012) (w 0x3f60ac817903de 0x874024806909b1 0x1b5c119842f0b8e 0x14a429e846f03ee))) (q (q (w 0xbcc07e85450a8e 0x5440ac80510036 0xe5c04680b502ea 0x99412d401b8732) (w 0x1a6149838280a3 0x14633d80510705 0x19ba05ac233043d 0x6340aa83650496)) (q (w 0x2435486d281fb 0x2420bac0e503ba 0x246011810d03ae 0x4dc2ed81150181) (w 0x17f4379411580b6 0x28c04f8373095e 0x75e26884d3014e 0x2dc02b82050bf9))))))))) (q (q (q (q (q (q (q (q (w 0x139415a84e880af 0x69410a8685034e 0x5e406780cd01f2 0x36431280eb0b5a) (w 0x138c1c984e709d6 0x3ae27084d3072e 0x99c2748239052d 0x5f40c282270ce2)) (q (w 0xe4c27384eb09be 0x136403e839909b6 0xfc07581fd0906 0x20c2fe808d075a) (w 0x134c02b808906e6 0x6c33e840e81d7 0x136424180eb029a 0xb2402b807d011a))) (q (q (w 0x138c1c984e709c2 0x134c1cc84db072e 0x13a40c5822680af 0x1f400d84d90906) (w 0x3142fe86270b2a 0x13aa062c4d302ae 0x1ca075c4e70b1e 0x3ac274818d0ce2)) (q (w 0x120c10884d909b6 0x314313817f095e 0xe6426d8057023e 0x13ac269839309ce) (w 0x99c11c86a281f3 0x13a40ea84df0ce2 0x20c1b985fd01d6 0x84426c848301f2)))) (q (q (q (w 0x136c02b811f018a 0xe5c1cc84e701ae 0x75c27584d30726 0x15e26884d70c52) (w 0x17142e080590b85 0x4840a540c58732 0x1dc27e40eb834a 0x13ca07cc22d047a)) (q (w 0x24413184b1010a 0x1a3c2f681f10392 0x126c15880f90c16 0x13d4062807d08d2) (w 0xe341cc84ff0a06 0x167c1cb84fb0726 0x24602b84ed09e2 0x31632c81e70589))) (q (q (w 0x16c046864f05a2 0x1ae207cc2990d1e 0x1b42fd80e50422 0x2a430e85150bde) (w 0x16434e41d580b6 0x1d40ea8059813e 0x82c14f85a708ae 0x3e42e280990b1a)) (q (w 0x1a3c1ce805b0532 0x756188860b03e2 0x16f407186bb0dc5 0xe7c28541d78b8a) (w 0x17142c681d70bde 0x1b3406241d780b6 0x75c046864f05a2 0xe7402d831103aa))))) (q (q (q (q (w 0x1b3432740c58d1e 0x75602d81d70aa6 0x17142c980e30b79 0x1124100864f0a16) (w 0x164a0eac05b03aa 0x6fc15e407b80f6 0x8442d986b903c2 0x1ec054861d00da)) (q (w 0x11240fd864f0b8a 0x182c347839d00b6 0x4fc34141bf8532 0xee41e180438086) (w 0xa7c34e840b002e 0x171404c809f0926 0x131429280f90b82 0x16c0df85130abe))) (q (q (w 0x182c0f881a9073a 0x1ea07cc0c503aa 0x11dc23584490c9e 0x31602d80c501f2) (w 0x193c18681110b9d 0x14a07cc05b011a 0x30a029c14f01ca 0x173c08f85b300da)) (q (w 0xa8208fc5c500b6 0x9240f883a30b52 0x9bc28483ad06ae 0x1b403780650422) (w 0xe5428580a90c3a 0x8e428b8053023e 0xb0c160850f071e 0x3e42e2807b0132)))) (q (q (q (w 0x14e11e839d00b6 0x28403682110869 0x16c32785c50d3a 0x52c07d817a80cb) (w 0x4dc2f78105033a 0x193c2e280e30dc6 0x1b42d9406f80b6 0x1714037869d00ca)) (q (w 0x1452036c05b0c9e 0x1be235851300ee 0x6642fa817901d5 0x170408a80a3021a) (w 0x1b4007806f00ef 0x314116823d00a6 0x6a402b805b0122 0x3c02d807680a7))) (q (q (w 0x14240e485ea80df 0x8ac152807d07ea 0x80c37c842f08a2 0x114c0a08605014a) (w 0x1bc23585130a2a 0x24402b822d047a 0x17ec0374077854e 0x2342e7850b0d72)) (q (w 0x1a3c0eb82370d9a 0x16c048800900ee 0x75a03bc2a700ae 0x1dc327806d047a) (w 0x1b602b805b0122 0x3e403d839508a5 0x24402982b100da 0x1132029c05700b6)))))) (q (q (q (q (q (w 0x173c11e823b08e6 0x3e424e810d00de 0x16c044808d0c9e 0x15c0488053073a) (w 0xf8407186ca80db 0x171424e85c1013e 0x24402d805300da 0x29c02c405380ae)) (q (w 0x187202cc05b0b8a 0x1b62e280e30446 0x47c036838900c9 0x16602c851b070e) (w 0xe1c10880d302b9 0x173c11e81e10296 0x146c11585850bea 0xf421e803b0b1a))) (q (q (w 0x164004800f0b82 0xc3a007c05b0b8a 0xee07286ff03b2 0xf617a83d10d61) (w 0x146402cc3e30709 0x142c06c8177007a 0x80c0fe81390606 0x14441d682c9007e)) (q (w 0x22403e85150076 0x121c287805b0c9e 0x145c289808d0a12 0x1c3201dc0f901ae) (w 0x7c40e482250da2 0x182c34786cd05a2 0x14241c3803b047a 0x193c046807d0a36)))) (q (q (q (w 0x10201dc05b001e 0x173c181823d0cba 0x165c086806f0286 0x193c07c803b0146) (w 0x14c0078089011a 0x3e02b805b0122 0x244283809f0659 0xee05b800f00ae)) (q (w 0x179c0d7813f04a1 0xb8c20d84130772 0x92429a834305e6 0x14ac08c81290c66) (w 0xb24250852f0a76 0x69c0b5838d0732 0x4bc1c981a50a6e 0x14b406c80dd025a))) (q (q (w 0x2443598529096e 0xe5c299818508da 0x60c007850700ae 0x55c2c385b30a62) (w 0x15425c8063013e 0x15c00785070076 0x141c02b85c10122 0x1754283403b801e)) (q (w 0x22404184b90b72 0x3c02b80910076 0xa341c18538807b 0x110402e403f850e) (w 0x59c1fb82f30626 0x5c4158803f04ea 0x14ac29784a10492 0x14cc1cc81210592))))) (q (q (q (q (w 0xe341cb81a50a76 0xf406e817902ee 0xe4c2e785370a62 0x122c2dc80a3021a) (w 0x1f404480830972 0x141c35985290076 0x3e02b8091001e 0x6e0be801b0301)) (q (w 0xee02a8089016d 0x28c19b403d814e 0x1060e08290807f 0x19e2029c00b010d) (w 0xa40074057820e 0x17600582048053 0x3a032c2df0cd1 0x1624007406d86fa))) (q (q (w 0x1de2ec800e80df 0x6ea043c09f042d 0x14f2048c2af0556 0x2a6362821f0b76) (w 0x11c42aa86910aa1 0xe5401c40c58a7a 0x62c28c40398292 0x169c14d40eb890e)) (q (w 0x3d607a862c81f3 0x41634084270441 0x45624e81a90a35 0x16ca065c1450195) (w 0xb1c1678351029a 0x8437b411f8692 0x51607381388043 0xc2a0a4c3570701)))) (q (q (q (w 0x5d20a5c1ed067e 0x3340a5837b0d82 0x145c03685108297 0x1b628485130a16) (w 0x52c2cd824308b6 0xd5c1c6814709da 0x6f411680d70716 0xe1c1d481c306da)) (q (w 0xe24162823501a6 0xb320a5c125024e 0x35406681ed06ce 0x59e10c800e82bb) (w 0x5f6162817b860a 0x5f41b6819100b1 0xe1c06a80cd01a6 0xea4162814b02ba))) (q (q (w 0x1b2069c125024e 0xd5c06a81c70bf2 0x51c2cd817b045a 0xe340a5815d01a6) (w 0xe2406b838b0752 0x49409382c5070e 0x1b40a184d280db 0x354129406d871a)) (q (w 0x34e03682bb0572 0x15ac09d86bf08e9 0x194c14d8407076e 0xc24179800f03ee) (w 0x1b415380d30b56 0x144a069c24901aa 0x142a069c0d3071a 0xadc0698125871a))))))) (q (q (q (q (q (q (w 0xe3428b40d380da 0x34e0698127870e 0x7a406984590df5 0xe1c15c80d50b56) (w 0xe9c1c4806d056e 0x8cc264406d80da 0x35626682f081a7 0x11ea0a3c3490c11)) (q (w 0x11d20a5c2490726 0xd0432182f30ca6 0x7ac2cc825482bb 0x17c423e815d045a) (w 0xeec2d3831f08ae 0x11ec06b82490536 0xc441ce82190726 0x19420aec46f03ee))) (q (q (w 0x11bc0ae84790296 0x11a423584670d66 0xb8a0a5c1a90562 0x1442077c0f301de) (w 0x13ea079c5130592 0x107c17f408f811e 0xf542c0864a82bb 0x161c0c284a70d66)) (q (w 0x13e427083930ada 0x19cc2b5417b8a22 0x4a41588633067a 0x4bc1c681a50ae2) (w 0x634336855d025a 0x9240bd856f031e 0x11d43598543001e 0x161c0c28157094e)))) (q (q (q (w 0xe4c2b680b70092 0x138404f83970ad2 0x15420bdc51109f2 0x17041e6817b0732) (w 0x10a0bdc51109c2 0x15c2021c2b10352 0xee41e180430caa 0x2640fb82a10816)) (q (w 0x2dc2a885d30ad2 0x15401e807900f6 0x129c0bd801701c6 0x1304291855b08ea) (w 0x12443598543001e 0x5e27c851109c2 0xf62b881a9094d 0x183203cc00b0c6d))) (q (q (w 0xe4c08a407b819e 0x20c04483e0819f 0x8c035865e82f7 0x133406a81dd0016) (w 0x1ae34485808017 0x1c041808501051e 0xbcc00782190936 0x120c37e84e881ab)) (q (w 0x17c4274417d8932 0x13942d3830108ae 0x7dc15886510536 0xe7427184990bae) (w 0x8c36c86148323 0x39434581dd003e 0xac407c842e8333 0x13ec24d80d503ee))))) (q (q (q (q (w 0x92406b81910332 0x9c400782190692 0x13b41c984fe81ab 0x3ac0a4851481f3) (w 0x6bc03a83a3030a 0x10a421083b908ae 0x144c24e84530d02 0x4ec2e78101021a)) (q (w 0x31c01b804f019e 0xb1c00782990112 0xe7407280d7066a 0x1d41a985b280eb) (w 0xe5c28b407581ae 0x1d607c80750596 0x1d4067c46509cd 0x1b0c0aa85b280eb))) (q (q (w 0x95c37280230c62 0x3c10c81dd02ea 0x166c16d868b01ca 0x5d600a86c08293) (w 0x16cc0b2c1650dd9 0x7c0118631026e 0x5d40ee82570dca 0x394345859b05b6)) (q (w 0x86407c8075019e 0x5d40cc401f801e 0x139203ac00f0432 0x64432886350056) (w 0x1364124821909c6 0xe742eb84990562 0xd2403a84d3072e 0x77207cc00f003e)))) (q (q (q (w 0x3c10c82f104ae 0xa1c149817c8323 0xac400781f70502 0x1114024862b0932) (w 0x54046818101d2 0xd2403a84d301f2 0x17fc26940e9803e 0x3e600f834901d2)) (q (w 0x4ec28c82d90265 0xee422581af0c32 0x92408f844708c6 0x61408a8509090e) (w 0xd2406b814f0ba2 0x154063417d873a 0x17440be85930cda 0x3940ba814f0d5e))) (q (q (w 0xd2407480d701f2 0x35431a40e9803e 0xd2406b821909e6 0x1c1c27e802b003e) (w 0x13ec24d82b108d2 0x3c1ce84ed072e 0x1ac280402b81d2 0xac14082870526)) (q (w 0x126c158801f0092 0x13b41cb84fb03ee 0x134434d800f01d2 0x772015c0e909da) (w 0x4e4011810d0c42 0x1a2402f402385e2 0x9040b7405f8a02 0xa4c13f406b85d6)))))) (q (q (q (q (q (w 0x17c028806b05d2 0x21425885970276 0x6a41588299002a 0x8c06f80e70936) (w 0xe5c06b802b0166 0x864276801f0692 0x8e07484d1001e 0x169c33f84570c71)) (q (w 0x194414d81c909fa 0x8c27982490b92 0x35c0fb802b00fa 0xac40d4839709f6) (w 0xd2407484ed0936 0x1d200fc00f003e 0xb2c0a4402381ae 0x60c07a81648057))) (q (q (w 0x73c0ed405f8c9a 0x22413183cd0396 0xd7400b807d0106 0xf0c22b80450746) (w 0xa6c191840b0b4e 0xac40fb84910776 0x129c2b685690ba6 0x148c2ad84c1007a)) (q (w 0x7c00782990a86 0xe5c1c9839d0d66 0xa42f985c8807b 0xe942f182e480d7) (w 0x16d420a80d9025a 0xfac1f6866d0026 0x11ec11083d30e0e 0x170405b804900aa)))) (q (q (q (w 0xb5a03ac1a9001e 0x9dc0c583230516 0xfe40d783a50746 0xfac1f683b90b6a) (w 0x6ac0af822f07e6 0x11ec0bc81a50242 0x4342cb81390276 0x20c04483d3009e)) (q (w 0x1594265807500fa 0x1ac0da8249048e 0xac41c9839d03ee 0x3c01e81cd0352) (w 0x15dc04a82e480eb 0x17c406c817706ae 0x105c2da81390746 0xfec1fb804f021a))) (q (q (w 0x20c0448279081a 0x21600781cd00fa 0x2d41d2828b01b5 0xefc1f785b5004e) (w 0x9e41ff83fb07ee 0x8c42d840d5801e 0x354040832b0516 0x1cc1d0825d0232)) (q (w 0x37409781a502d6 0x103403181570cda 0x12402a8477030a 0x2142e080b7008e) (w 0x92403581f303f2 0x14942af85610aea 0xa640e68075098a 0xe5c1c986b3001e))))) (q (q (q (q (w 0x18e0d482b1007a 0x944077813f035d 0x105c0ca814b008a 0x101c20283b90786) (w 0xa6c1dd811b0816 0xb240d482b1084a 0xd0a039c00f03ee 0x1a8203ac1330c8a)) (q (w 0x5ac0b8867501b2 0xf640d285b50db6 0x4ec25e81af02a2 0x164418a831f00ea) (w 0x1acc2a482c9082e 0xeac0e886a680eb 0x4cc1d780bd01b2 0x4ec09f809d06be))) (q (q (w 0x117c0d7819b0746 0x6a403a83db080e 0xb2425d851f0a7e 0x7dc01e83930a92) (w 0x151415887070026 0x3c1cb839d0d66 0x4340cf86108103 0xf6c09e81ae810b)) (q (w 0xf41c980750102 0x4c04281f70352 0x1acc2a282b10e0e 0x1d60078397073a) (w 0x1a0418a83250179 0xbcc17184130846 0x54406c81a50882 0x193425e801b005a)))) (q (q (q (w 0x6242c386c90a96 0x1d40c2818b030e 0xb2415887070026 0x1cc126800f03ee) (w 0x14fc25d83970a8a 0x2141c98549007a 0x1acc237848d0d66 0x9240fb806a8037)) (q (w 0x1ce00784950926 0x1ce03982b108fd 0x108c20a840107c9 0x6ec1f583ed083a) (w 0x124145828d0442 0xab416480b70986 0x734124806b0552 0xfea03ac00f03ee))) (q (q (w 0x9e408681390b16 0x1d403e817b0166 0x127c25682490592 0x1cc03184a9094a) (w 0xe5c1c9800f039a 0x6c2514063807a 0xafa00dc6b300c6 0xfe051803f02f6)) (q (w 0x18e0c180e30b45 0x9ec039c1cd04c5 0x22420683d303ee 0xfc158806300fa) (w 0x6c04f80a30342 0x3c1c98397007a 0x1840e684f28037 0x1b6406c802505ce)))))))) (q (q (q (q (q (q (q (w 0x23c0cd8407082e 0x3c27f839709f6 0x126c158801f09f2 0x2c42e1809f0132) (w 0x10c2012c3930036 0xa0412282930d5a 0x121403a84f304d6 0x23c0fb80b70092)) (q (w 0xe4c27f839709f6 0x13dc0078219004a 0xac400f84f909de 0x3b2012c01b0936) (w 0x13ca004c0b30012 0xe4c27f80730d1a 0x241cb84fb03ee 0x126c158802500fa))) (q (q (w 0x7c007801b09f2 0xd541ab83b48013 0x914134851901d6 0x1ac38680fd02aa) (w 0x187c02b81cd001a 0x2bc059860f0a12 0x3c14c807d011a 0xe6a00dc50f09da)) (q (w 0xee40d780eb01fa 0x10f40cd813b0816 0x15c00685bf0132 0x3c14c804f0c3e) (w 0xc4408a850f09da 0xb2416982d6804b 0x58c106811d03c6 0xb941d283a304be)))) (q (q (q (w 0x2ac056842d05ce 0xf0c1f7841708ae 0x66c20584070b4e 0x142436a800f039a) (w 0x17bc06c80e30a82 0x141425985110432 0x1a4a01ec311001e 0x16d428b83a302b6)) (q (w 0xa41f582450492 0x12d428481cd0442 0xf402480550a82 0x144410c801b004a) (w 0xa64229849d09da 0x7dc1ce8009022a 0x7c1888097001e 0x1454383846a8037))) (q (q (w 0x114c24e800f0036 0xec200dc0090532 0x10c0c380c9013a 0x19240d782f90652) (w 0x50435f80d3008a 0xedc23584870466 0x117c1dc83c30b8e 0x12cc007846108ae)) (q (w 0x322012c5050a1a 0xbdc17c83e706c2 0xee418381ae8053 0xecc01486d70876) (w 0xa60a0800f0762 0x192401481f90cc9 0xf041f88409008a 0x3aa014c00f0466))))) (q (q (q (q (w 0x6bc35f8185012a 0x50401483dd0872 0x12cc007846b090e 0xca419385050a1a) (w 0x941d18357074a 0x114c24e801f0a22 0x241ce81150532 0xa600a8068804b)) (q (w 0x44417d812b00bd 0x7c40a1831d0b4a 0xb0c01a832f068a 0x1b7c1c1828707c6) (w 0xe41a24035871e 0x167408481430662 0xd40c6818f0546 0x14640148509039a))) (q (q (w 0xe3c28b82cf06b2 0x13b400f8511001e 0x144c14c84530a1e 0x2401285150036) (w 0x18740ef402986ae 0x2341de8283068e 0x142414382f3002a 0x185c1da83750276)) (q (w 0x86428c80eb035e 0x45422984ed001e 0x14201ac487073a 0x234108828500e2) (w 0xe60078219002a 0xa2c13c84c70535 0x73431182490512 0xe3c28b80390a12)))) (q (q (q (w 0x13b4288800f0532 0x11401a850d0966 0xfd42d383df090e 0x115c22e83b90786) (w 0x145401483a308c2 0x7c00d8513004a 0x45414c8453093a 0x9e2004c39d0012)) (q (w 0xf0c1fc80ab0126 0x172c14e840b080a 0xa1426c401b8492 0x3c10c82450492) (w 0x13642f4862a804b 0x740a680d90c06 0x940bf818100ba 0x3c10c8299016e))) (q (q (w 0xd2426984e109a2 0x1ac0fb862a803b 0x18f426c81cd0492 0xac426984e1001e) (w 0x9600f80090932 0x5426c80750c55 0x7c2708025003a 0x120c26a84dd09a6)) (q (w 0x7600480cf0012 0x6a012c009019d 0x22a00dc00f039a 0x9400d84d9002a) (w 0x26404f80a3095e 0x175c1588483003a 0x1384268839d0932 0x2600484d3003e)))))) (q (q (q (q (q (w 0x14c30183330b29 0x3c10c84d9011a 0x33c1a484d309a2 0x155c004857e8037) (w 0x7628b8399071a 0x1b3a00fc05b03b9 0x72012c6310636 0xe4c00e40298722)) (q (w 0x123c1468558806b 0xe613b82790492 0x35a01ec0090a35 0xd4c00e403f8692) (w 0x1160ac801c8087 0x197a028c3490bed 0xd2403240538692 0x1761a4863a80b7))) (q (q (w 0x64a02fc3490dcd 0xd2417e40618692 0x1a61a480e080cb 0x21a038c3490dbd) (w 0xd2409a40738692 0x2061a4860280eb 0x72042c3490e21 0xac00e40218042)) (q (w 0x8e1a480228057 0x66203cc34900f1 0xd2400540878692 0x7619a801c8017) (w 0x22e041870b0305 0x23e27a80090a05 0x15e2049c0cd01a1 0x133a04ac5530012)))) (q (q (q (w 0x25e2de838d0012 0x23a04ec24f0961 0x2ae1c6808f8732 0x16fc06040ad8d66) (w 0x2426d40bd83a6 0xf428540c189d6 0x3260148127007b 0x1a067c38b0249)) (q (w 0x26c335400782c2 0x16cc0ce85ce8137 0x34e2c9803e81a3 0x51206ac0c703b9) (w 0x17f406a40d780aa 0x356087859301ae 0x12e200fc01f086d 0x16f4107840d03ee))) (q (q (w 0xfa06bc099013e 0x1540b381dd072e 0xfc072808e807f 0x34c043403f871a) (w 0x59c01f80ab01ca 0x23e1cc80c0807f 0x12d201fc38d007e 0x159a050c0a1014a)) (q (w 0x143c2a78009071a 0x71c069c50f0732 0x46069801081b7 0x3206fc0d30c0d) (w 0x34c1d0400d81a6 0x166069805881c3 0xb72065c0d30195 0xe5c28240938126))))) (q (q (q (q (w 0x39e01a850481a7 0x2fa023c5c1008d 0x2ec1ad83c9078e 0x160c1a5835101e2) (w 0xfdc20b85e705ce 0x1224146827307f6 0x148c28286b30a3e 0x1400081b70362)) (q (w 0x149c26a84ef036a 0x34c011400581ce 0x2fe27784d501ce 0x3c405d4005800a) (w 0x6dc0d882e70b06 0xce40ae40018002 0x403380f10796 0x105c2c8821b05ce))) (q (q (w 0x68c1a5844307de 0x6d40db81b30362 0x1c22000c0e70372 0x19c18c835101e2) (w 0x16442f382e70b06 0x6c41fd83f7082e 0xc29081b70366 0xe29280e7036a)) (q (w 0x5340248063016d 0x110c1f883510442 0xbcc17084170832 0x9cc03e828706fe) (w 0x41ab80030d2a 0x1acc291851f072e 0x6dc0d981b1017e 0xdc426a80e7036a)))) (q (q (q (w 0x1474002850509de 0x4c28a400182ce 0xe24011400389ca 0x1626984ed024e) (w 0x1a0404d811b06c5 0x13402581f70856 0x11ac28980f300ba 0xf41388389093a)) (q (w 0x100c1fd85910532 0x1444007862307ee 0x45434340138002 0x1e4050404b8a36) (w 0x134c28584ed016e 0x3ac11f8058809b 0xc7c0138341030a 0x40418c831703ea))) (q (q (w 0xb9c17980d90272 0xefc20b859105c2 0xffc1fd851301e6 0x193c13b802d072a) (w 0x12cc276804d00fa 0x3c28881cd0a1a 0x121c235849d09a6 0x9ca013c0010a16)) (q (w 0xfc41fe82210dde 0xb9c020841901be 0x3c0e680d9025a 0xa92016c04909a6) (w 0x1c1406f823f0d2e 0x1d40c680cb0082 0x3cc01681810306 0x134c28884ed072a))))))) (q (q (q (q (q (w 0x6f411f81c4805b 0x1d415240418412 0xa9c15b804a809b 0x4b430980928097) (w 0xa94026838b0c5e 0x13b400782190082 0x134c02a804f096a 0x1464075804b072a)) (q (w 0x9c05880b3005a 0x10cc36b40278a16 0x146407582f506f2 0x33c08a402d801e) (w 0x10621d83b9035e 0x10430280cf0a35 0xc00782330282 0x142c27683950a26))) (q (q (w 0xdc1ab816c8083 0x113c03d833b0c9a 0x33c28d80610642 0x144c0208185035a) (w 0x504119802d072a 0x3c28884d308d6 0x4c01380030a16 0x29405e401389da)) (q (w 0x54c0c0809d0102 0x84400a807900ca 0x13b40078219011a 0x10fc173404189a6) (w 0xe0c06c814d06ae 0xb52025c18102fe 0x8b428a82c50566 0x10641f885e50d22)))) (q (q (q (w 0x134c06c812d05ce 0x136024800f039a 0x179409d81230d55 0x10641dc83f1035e) (w 0x166269800f0836 0x9f402d81c30d31 0x45402c82e105e6 0xa8c02680750716)) (q (w 0x3cc0258185031a 0x14440e68219072a 0x11ac2df8287001e 0x1e405080b70092) (w 0x104284801304d2 0xa8a025c4ed09a6 0x51c02b80db06d6 0x7fc36b85150716))) (q (q (w 0x10441798051085e 0x5dc17383850706 0x14240e684d301b2 0x20c25a80af001e) (w 0x13623584ed0112 0x5a415180570c35 0x12d41ca80f3009a 0x134c02580830112)) (q (w 0x4c13482870a22 0x12e27680410a12 0x2cc25a81070261 0x13626984ed0106) (w 0x12433b863f0441 0x14c0c1808b029a 0x13b40e68085009a 0xf3a026c00f03ee))))) (q (q (w 0xc4081806b0122 0x36403b86a70132 0x1274243828b009a 0xa1c0e6850d00da) (w 0x3c0fb81190492 0xe2428980f30002 0x142c01e83690546 0x4c14382690096)) (w 0x144427680410a12 0x138192 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67),(1,16107626608),(2,16980435130),(3,35363515423647906922577926),(4,1024091),(5,69823362217050522556612723),(6,810744151738220686),(7,78),(8,98967590600843),(9,15436562600),(10,1761465),(11,15436267622),(13,1035947772740845654),(14,100616455217266),(15,614090803558139187329536147590),(16,69520134538887693346193522),(17,1053969318680060019),(18,8671010147874519769257),(19,72846266971788072819818583),(20,1794162),(21,71032915261994104947859570),(22,9150422792219948417041),(25,9335137971074227364009),(26,1532018),(27,96768768655499),(28,103372308143959300899389462),(29,100617059254407),(30,16913219770),(31,127007955837043),(33,15235178610),(34,102816619585650),(35,842274297670394006),(47,846820508149536202534379257943),(49,6899906540167461298326),(52,8523233532751855820915),(55,36574175471422336863240214),(56,6863017558368448749683),(57,7932942225441947869299),(67,69823804974949733793914995),(71,16912965806),(74,138554170359914),(75,842258352268460166),(84,827014676889565655717609332750),(85,1532086),(86,14429937839),(90,12322933991431280402446),(92,80273610948643),(96,16913219758),(97,94018043199622),(98,827016490278295077662042480654),(99,124804368777350),(100,1523826),(104,69822365989283351690920078),(106,581901641826260206933842739338),(107,7018293141068443015225189143044183),(112,98967590600871),(117,16644522041),(130,264948790447315183715521740814),(139,1053944578930204810),(143,111834013960417611940257874),(144,103915594293390),(167,129204361674891),(200,8523413693229692280998),(202,3449203),(203,1053944579802652841),(259,103367400792108542871592982),(265,1085468127255675049),(276,102816082608267),(308,136353804664921),(381,100616790794378),(441,100616992120970),(486,1035908187906162790),(503,3481935),(504,3514703),(506,3383639),(508,3449175),(510,3514711),(518,1053922586415644778),(576,80273610948632),(602,102264380407942),(607,981864992377716826),(707,102816686727315),(712,3481963),(720,1134987380043858044),(731,120409073827982),(734,102814740168794),(742,2941271),(752,842264949606695046),(779,13872496542762007986201),(783,1085468127255666827),(803,9298194954321929101383),(806,828762948495360138),(811,842268795951030387),(813,12550783066),(817,136905573728345),(827,111829881547431942942285874),(832,13355924648408021327914),(855,101167352037514),(862,1040432681274720431),(864,1040449723772100783),(867,842274297670393994),(871,101716571013289),(876,842269348727013518),(878,96768768655495),(890,102816619479187)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1872408,get4 s1872408 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1872408 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x4c01480050079 0xc61ca803c8053 0x4c0148023000a 0x642002c4d309da) (w 0x65c35e86c10086 0x134c27680dd0046 0x943574013800a 0x1406e8013029e)) (q (w 0x322012c4ed09a6 0x13b4002818f00e2 0x1bc001402989a6 0x187c075850904d2) (w 0x604357807d011a 0x134c276800501ba 0x106288803d8a32 0x10e001802d08d5))) (q (q (w 0x9a42888249004e 0x10400a850909da 0x187c36e80c2804f 0x13b400280dd0426) (w 0x9c00e804309a6 0x10400a80fb04d2 0x37401285110052 0x9626984ed000a)) (q (w 0x15401b801d0969 0x1406e80fb026e 0x2d200ec4d309da 0x47c0e4844307de) (w 0xb4288801f05de 0x15400e82fb08d6 0x1b3c09b80370092 0x5407d80ff04d2)))) (q (q (q (w 0x1406e800f031e 0xe276800309a6 0x1b04034802b0025 0x4e26984ed000a) (w 0x4c28880290079 0xe01280030027 0x45c00980330061 0x13b400182130c3e)) (q (w 0xe00280cd09a6 0xc002c38d011d 0x8c0a780d48027 0xc009858701ca) (w 0x1200ec003006a 0x16001801d015a 0x8403983990035 0x9c404680ad0302))) (q (q (w 0xa00dc0050006 0x16dc001401d871a 0x861c680c0803f 0xfec26d85910d01) (w 0x961cc80028047 0x9e00180470025 0xa617385cd040d 0xae00186c70025)) (q (w 0x191c2b882c90051 0x3c10c80090a9a 0x9dc33180388053 0x734173841907fa) (w 0xa42a8853d0592 0x254090800d02e2 0xe341cc8035034a 0xe5c015810d009e))))) (q (q (q (q (w 0x6c0028003001e 0x4c06e80d900fa 0x1932002c02702f2 0x4c2c380050146) (w 0x8a401540058006 0x160098003000a 0x27c0518089012d 0x1fc003400d8006)) (q (w 0x19dc1a58019005e 0x654110868104f2 0x10141f7859107f2 0x9240fb82c9080e) (w 0x2e4240840d01ae 0x27c05182190b7a 0x400781cd0006 0x38c02a86d88003))) (q (q (w 0xc1cb80010006 0x1140314001801a 0x6001800d0002 0x29c00080210005) (w 0x29c01040018006 0x34400b40078006 0x36001808900aa 0x86406380870799)) (q (w 0x28c0028015001e 0x1c0068003013e 0x600180350002 0x14f4004801d0a99) (w 0x5400180a70002 0x1e01d8001800a 0x14f41c680090a99 0x1400a80030732)))) (q (q (q (w 0x3c0fb8104801b 0x1c37a80c28033 0x12fa00dc003021a 0xfc01a40098012) (w 0x760018005002a 0x7c02f82c90045 0xc0078219006a 0xd200fc4e1001a)) (q (w 0xfd422586170cae 0x73400f807d04ee 0x3c146801d09c2 0x120c080800d030a) (w 0xc08984e3000a 0x634008401d8036 0x42c00e84e9031e 0x4600d80050006))) (q (q (w 0x40088373016d 0x6432d40118036 0x12408084e30592 0xc00d8011006a) (w 0x46007800d039a 0x5400782190015 0x2e0018035000a 0x2c27083970021)) (q (w 0x1682005c0030036 0x4e402786f50012 0x4c0038025071a 0x312004c0030016) (w 0x2a40fb822d068a 0xb9c20c83f10442 0x4a400b81cd0592 0xe340b5809501c2)))))) (q (w 0x4bc0968399034a 0x3942f083970092 0x3400a800f000e 0xd40b980f701b2) (w 0xc002800902ee 0xc05580130002 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h31 h32 h55 h59 h61 h79 h80 h95 h96 h97 h112 h123 h125
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have good : Claims4 f s1872408 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1892,Z3733,(R u1 Z11 1)⟩,⟨Z521,(R (R Z2219 u111 111) u123 123),(R Z3921 u76 76),Z521⟩,⟨Z1023,Z2678,(R Z4048 u27 27),Z1023⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z3119 u123 123) u128 128),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1984 u47 47) u55 55),Z3801,(R u65 Z128 65)⟩,⟨(R u79 Z657 79),(R (R Z2302 u47 47) u61 61),(R Z3949 u78 78),(R u79 Z657 79)⟩,⟨(R u82 Z1107 82),Z2755,Z4087,(R u82 Z1107 82)⟩,⟨(R u125 Z1492 125),(R (R Z3199 u61 61) u64 64),(R u125 Z1492 125),(R u125 Z1492 125)⟩⟩,⟨⟨Z244,(R u112 Z2054 112),Z3837,Z244⟩,⟨(R u82 (R u65 Z859 65) 82),(R u112 (R u80 Z2476 80) 112),Z4005,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u32 Z1202 32),(R (R Z2906 u119 119) u128 128),Z4117,(R u32 Z1202 32)⟩,⟨(R u98 Z1737 98),Z3456,(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨(R Z378 u16 16),(R u98 Z2145 98),Z3879,(R Z378 u16 16)⟩,⟨Z952,(R (R Z2615 u55 55) u59 59),(R Z4028 u23 23),Z952⟩,⟨(R u18 Z1297 18),Z2984,Z4144,(R u18 Z1297 18)⟩,⟨(R Z1796 u97 97),Z3620,(R Z1796 u97 97),(R Z1796 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z1901 u97 97),Z3739,(R u65 Z24 65)⟩,⟨(R u79 Z555 79),Z2227,(R Z3926 u76 76),(R u79 Z555 79)⟩,⟨Z1053,Z2690,(R Z4054 u29 29),Z1053⟩,⟨(R u32 Z1411 32),(R u127 (R u125 Z3152 125) 127),(R u32 Z1411 32),(R u32 Z1411 32)⟩⟩,⟨⟨Z158,(R (R Z2009 u111 111) u119 119),Z3809,Z158⟩,⟨(R Z669 u78 78),Z2335,(R Z3956 u78 78),(R Z669 u78 78)⟩,⟨(R u82 Z1120 82),Z2768,Z4103,(R u82 Z1120 82)⟩,⟨(R u32 Z1516 32),(R Z3229 u128 128),(R u32 Z1516 32),(R u32 Z1516 32)⟩⟩,⟨⟨Z300,Z2076,Z3848,Z300⟩,⟨(R u18 (R Z900 u2 2) 18),Z2499,Z4010,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1233 u72 72) u96 96),Z2912,Z4121,(R (R Z1233 u72 72) u96 96)⟩,⟨Z1746,Z3500,Z1746,Z1746⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z2157 98),(R (R Z3901 u27 27) u72 72),(R u65 Z446 65)⟩,⟨Z963,Z2630,(R Z4032 u23 23),Z963⟩,⟨(R u82 Z1323 82),Z3004,Z4153,(R u82 Z1323 82)⟩,⟨(R u98 Z1828 98),Z3680,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1936 98),Z3784,(R u65 Z29 65)⟩,⟨(R Z562 u76 76),(R u112 Z2254 112),(R Z3934 u76 76),(R Z562 u76 76)⟩,⟨Z1065,Z2700,(R Z4059 u29 29),Z1065⟩,⟨(R (R Z1441 u76 76) u96 96),(R u127 (R u125 Z3162 125) 127),(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩⟩,⟨⟨(R u1 Z211 1),Z2018,Z3827,(R u1 Z211 1)⟩,⟨(R u80 (R u79 Z752 79) 80),Z2339,(R Z3984 u27 27),(R u80 (R u79 Z752 79) 80)⟩,⟨(R Z1176 u95 95),Z2783,Z4108,(R Z1176 u95 95)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3325,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R u79 Z341 79),Z2103,Z3861,(R u79 Z341 79)⟩,⟨(R u82 Z909 82),(R Z2539 u97 97),(R (R Z4017 u23 23) u27 27),(R u82 Z909 82)⟩,⟨Z1262,(R (R Z2938 u59 59) u61 61),Z4127,Z1262⟩,⟨Z1765,Z3553,Z1765,Z1765⟩⟩,⟨⟨(R u65 Z452 65),Z2170,(R Z3908 u72 72),(R u65 Z452 65)⟩,⟨(R u18 Z974 18),(R (R Z2646 u119 119) u123 123),(R Z4038 u27 27),(R u18 Z974 18)⟩,⟨(R u82 Z1332 82),Z3071,Z4157,(R u82 Z1332 82)⟩,⟨Z1852,Z3686,Z1852,Z1852⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1958,Z3791,(R u1 Z99 1)⟩,⟨Z618,Z2276,(R (R Z3943 u23 23) u78 78),Z618⟩,⟨Z1076,(R (R Z2726 u55 55) u61 61),(R Z4063 u29 29),Z1076⟩,⟨(R u125 Z1480 125),(R u127 (R u125 Z3166 125) 127),(R u125 Z1480 125),(R u125 Z1480 125)⟩⟩,⟨⟨(R u65 Z233 65),(R u112 Z2042 112),Z3831,(R u65 Z233 65)⟩,⟨Z830,(R u112 Z2367 112),Z3994,Z830⟩,⟨(R (R Z1181 u95 95) u119 119),Z2871,Z4112,(R (R Z1181 u95 95) u119 119)⟩,⟨(R u34 Z1714 34),Z3339,(R u34 Z1714 34),(R u34 Z1714 34)⟩⟩,⟨⟨Z345,(R Z2114 u97 97),Z3874,Z345⟩,⟨Z917,(R u98 (R u82 Z2577 82) 98),(R Z4023 u23 23),Z917⟩,⟨Z1274,Z2966,Z4131,Z1274⟩,⟨Z1791,Z3615,Z1791,Z1791⟩⟩,⟨⟨Z472,(R (R Z2196 u47 47) u59 59),(R Z3914 u72 72),Z472⟩,⟨(R u82 Z1000 82),Z2654,(R Z4044 u27 27),(R u82 Z1000 82)⟩,⟨Z1381,(R (R Z3096 u59 59) u64 64),Z4161,Z1381⟩,⟨Z1867,Z3719,Z1867,Z1867⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1893,Z3735,(R u1 Z14 1)⟩,⟨(R u79 Z550 79),(R (R Z2221 u111 111) u123 123),(R (R Z3922 u23 23) u76 76),(R u79 Z550 79)⟩,⟨(R (R Z1044 u23 23) u29 29),Z2679,(R Z4049 u27 27),(R (R Z1044 u23 23) u29 29)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z3120 u123 123) u128 128),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z129 65),Z1988,Z3803,(R u65 Z129 65)⟩,⟨(R u79 Z658 79),Z2311,(R Z3950 u78 78),(R u79 Z658 79)⟩,⟨(R u82 Z1109 82),Z2761,Z4091,(R u82 Z1109 82)⟩,⟨(R u125 Z1493 125),(R (R Z3200 u61 61) u64 64),(R u125 Z1493 125),(R u125 Z1493 125)⟩⟩,⟨⟨Z249,(R Z2060 u72 72),Z3839,Z249⟩,⟨(R u82 (R u65 Z862 65) 82),(R u112 (R u80 Z2479 80) 112),Z4006,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1212,(R (R Z2907 u119 119) u128 128),Z4118,Z1212⟩,⟨(R u98 Z1739 98),Z3458,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z406,(R u98 Z2148 98),Z3881,Z406⟩,⟨Z960,(R (R Z2616 u55 55) u59 59),(R Z4029 u23 23),Z960⟩,⟨(R u18 Z1308 18),Z2989,Z4146,(R u18 Z1308 18)⟩,⟨(R u34 Z1811 34),Z3632,(R u34 Z1811 34),(R u34 Z1811 34)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1903 u97 97),Z3741,(R u65 Z25 65)⟩,⟨(R u79 Z556 79),Z2232,(R Z3928 u76 76),(R u79 Z556 79)⟩,⟨Z1057,Z2696,(R Z4055 u29 29),Z1057⟩,⟨(R u32 Z1413 32),(R u127 (R u125 Z3153 125) 127),(R u32 Z1413 32),(R u32 Z1413 32)⟩⟩,⟨⟨Z159,(R (R Z2010 u111 111) u119 119),Z3816,Z159⟩,⟨(R Z694 u16 16),Z2336,(R Z3957 u78 78),(R Z694 u16 16)⟩,⟨Z1156,Z2776,Z4104,Z1156⟩,⟨(R (R Z1552 u78 78) u96 96),Z3317,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩⟩,⟨⟨Z304,Z2077,Z3858,Z304⟩,⟨(R u82 Z903 82),Z2525,Z4011,(R u82 Z903 82)⟩,⟨(R (R Z1234 u72 72) u96 96),(R (R Z2933 u59 59) u61 61),Z4122,(R (R Z1234 u72 72) u96 96)⟩,⟨Z1751,Z3506,Z1751,Z1751⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z2158 98),(R (R Z3902 u29 29) u72 72),(R u65 Z447 65)⟩,⟨Z966,(R (R Z2641 u119 119) u123 123),(R Z4033 u23 23),Z966⟩,⟨(R u82 Z1325 82),Z3007,Z4154,(R u82 Z1325 82)⟩,⟨(R u98 Z1836 98),Z3682,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1937 98),Z3786,(R u65 Z31 65)⟩,⟨Z569,(R u112 Z2255 112),(R Z3935 u76 76),Z569⟩,⟨Z1069,Z2706,(R Z4060 u29 29),Z1069⟩,⟨(R (R Z1443 u76 76) u96 96),(R u127 (R u125 Z3163 125) 127),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩⟩,⟨⟨(R u65 Z225 65),Z2021,Z3828,(R u65 Z225 65)⟩,⟨(R u80 (R u79 Z755 79) 80),(R u112 Z2356 112),(R Z3985 u29 29),(R u80 (R u79 Z755 79) 80)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2795,Z4109,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3327,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨Z342,Z2106,Z3866,Z342⟩,⟨(R u82 Z910 82),(R u34 (R u18 Z2557 18) 34),(R (R Z4018 u23 23) u29 29),(R u82 Z910 82)⟩,⟨Z1264,(R u125 Z2956 125),Z4128,Z1264⟩,⟨Z1777,Z3555,Z1777,Z1777⟩⟩,⟨⟨Z455,(R (R Z2191 u47 47) u59 59),(R Z3911 u72 72),Z455⟩,⟨(R u18 Z985 18),Z2647,(R Z4039 u27 27),(R u18 Z985 18)⟩,⟨Z1369,(R (R Z3092 u59 59) u64 64),Z4158,Z1369⟩,⟨Z1854,Z3688,Z1854,Z1854⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1979 u47 47) u55 55),Z3792,(R u65 Z125 65)⟩,⟨Z625,(R (R Z2297 u47 47) u61 61),(R (R Z3944 u27 27) u78 78),Z625⟩,⟨(R u18 Z1083 18),(R u125 Z2744 125),(R Z4064 u29 29),(R u18 Z1083 18)⟩,⟨(R u125 Z1483 125),(R u125 Z3175 125),(R u125 Z1483 125),(R u125 Z1483 125)⟩⟩,⟨⟨(R u65 Z237 65),Z2043,Z3832,(R u65 Z237 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u112 Z2369 112),Z3995,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1182,(R (R Z2883 u55 55) u64 64),Z4113,Z1182⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3341,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u79 Z346 79),(R Z2115 u97 97),Z3875,(R u79 Z346 79)⟩,⟨(R (R Z938 u23 23) u27 27),(R u98 (R u82 Z2583 82) 98),(R Z4024 u23 23),(R (R Z938 u23 23) u27 27)⟩,⟨Z1277,Z2969,Z4141,Z1277⟩,⟨Z1792,Z3617,Z1792,Z1792⟩⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u78 78),Z2200,(R Z3915 u72 72),(R (R (R Z511 u66 66) u76 76) u78 78)⟩,⟨(R u82 Z1007 82),Z2655,(R Z4045 u27 27),(R u82 Z1007 82)⟩,⟨(R Z1388 u95 95),Z3112,Z4162,(R Z1388 u95 95)⟩,⟨Z1881,Z3721,Z1881,Z1881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1894,Z3737,(R u1 Z16 1)⟩,⟨(R u79 Z551 79),(R (R Z2222 u111 111) u123 123),(R (R Z3923 u27 27) u76 76),(R u79 Z551 79)⟩,⟨Z1051,Z2681,(R Z4051 u29 29),Z1051⟩,⟨Z1394,(R (R Z3122 u123 123) u128 128),Z1394,Z1394⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z2005 u111 111) u119 119),Z3806,(R u65 Z130 65)⟩,⟨(R u79 Z659 79),(R Z2324 u111 111),(R Z3953 u78 78),(R u79 Z659 79)⟩,⟨(R u82 Z1113 82),Z2762,Z4093,(R u82 Z1113 82)⟩,⟨(R Z1494 u95 95),(R (R Z3201 u61 61) u64 64),(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨Z261,Z2064,Z3840,Z261⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z4007,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1215,(R (R Z2909 u119 119) u128 128),Z4119,Z1215⟩,⟨(R u98 Z1740 98),Z3488,(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z2151 98),(R Z3899 u72 72),(R u65 Z437 65)⟩,⟨Z961,(R (R Z2619 u55 55) u59 59),(R Z4030 u23 23),Z961⟩,⟨(R u82 Z1316 82),Z2995,Z4147,(R u82 Z1316 82)⟩,⟨(R u98 Z1826 98),Z3639,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u34 Z1924 34),Z3756,(R u65 Z26 65)⟩,⟨(R u79 Z557 79),Z2233,(R Z3929 u76 76),(R u79 Z557 79)⟩,⟨Z1063,Z2697,(R Z4057 u29 29),Z1063⟩,⟨Z1424,(R u127 (R u125 Z3154 125) 127),Z1424,Z1424⟩⟩,⟨⟨Z194,Z2011,Z3823,Z194⟩,⟨(R Z695 u16 16),Z2337,(R Z3958 u78 78),(R Z695 u16 16)⟩,⟨Z1161,Z2781,Z4106,Z1161⟩,⟨(R u32 (R u31 Z1607 31) 32),Z3318,(R u32 (R u31 Z1607 31) 32),(R u32 (R u31 Z1607 31) 32)⟩⟩,⟨⟨Z307,Z2083,Z3859,Z307⟩,⟨(R u82 Z906 82),(R Z2537 u97 97),Z4012,(R u82 Z906 82)⟩,⟨Z1235,(R (R Z2934 u59 59) u61 61),Z4123,Z1235⟩,⟨Z1763,Z3517,Z1763,Z1763⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z2160 98),(R Z3906 u72 72),(R u65 Z449 65)⟩,⟨Z967,(R (R Z2642 u119 119) u123 123),(R (R Z4034 u27 27) u29 29),Z967⟩,⟨(R u82 Z1328 82),Z3015,Z4155,(R u82 Z1328 82)⟩,⟨(R u98 Z1837 98),Z3683,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u98 Z1943 98),Z3787,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R Z588 u16 16),(R u112 Z2261 112),(R Z3937 u76 76),(R Z588 u16 16)⟩,⟨Z1072,(R (R Z2721 u55 55) u61 61),(R Z4061 u29 29),Z1072⟩,⟨(R (R Z1445 u76 76) u96 96),(R u127 (R u125 Z3164 125) 127),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩⟩,⟨⟨(R u65 Z231 65),(R u112 Z2039 112),Z3829,(R u65 Z231 65)⟩,⟨(R u79 Z761 79),(R u112 Z2357 112),(R Z3986 u29 29),(R u79 Z761 79)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2804,Z4110,(R (R Z1179 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3333,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u79 Z343 79),(R Z2111 u97 97),Z3868,(R u79 Z343 79)⟩,⟨(R u82 Z912 82),(R u34 (R u18 Z2560 18) 34),(R Z4020 u23 23),(R u82 Z912 82)⟩,⟨Z1265,(R Z2962 u123 123),Z4129,Z1265⟩,⟨Z1778,Z3559,Z1778,Z1778⟩⟩,⟨⟨Z460,(R (R Z2193 u47 47) u59 59),(R Z3912 u72 72),Z460⟩,⟨(R u82 Z997 82),Z2652,(R Z4040 u27 27),(R u82 Z997 82)⟩,⟨Z1370,(R (R Z3093 u59 59) u64 64),Z4159,Z1370⟩,⟨Z1855,Z3716,Z1855,Z1855⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1982 u47 47) u55 55),Z3799,(R u65 Z126 65)⟩,⟨Z627,(R (R Z2299 u47 47) u61 61),(R (R Z3945 u29 29) u78 78),Z627⟩,⟨(R u18 Z1095 18),(R Z2749 u119 119),Z4079,(R u18 Z1095 18)⟩,⟨Z1490,Z3177,Z1490,Z1490⟩⟩,⟨⟨(R u65 Z238 65),(R u112 Z2045 112),Z3833,(R u65 Z238 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2380 u78 78),Z3996,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u32 Z1196 32),(R (R Z2884 u55 55) u64 64),Z4114,(R u32 Z1196 32)⟩,⟨(R u98 Z1735 98),Z3399,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R Z349 u72 72),Z2117,Z3876,(R Z349 u72 72)⟩,⟨Z948,(R u98 (R u82 Z2586 82) 98),(R Z4026 u23 23),Z948⟩,⟨Z1286,Z2971,Z4142,Z1286⟩,⟨(R Z1794 u97 97),Z3618,(R Z1794 u97 97),(R Z1794 u97 97)⟩⟩,⟨⟨Z512,Z2205,(R Z3916 u72 72),Z512⟩,⟨(R u82 Z1009 82),Z2656,(R Z4046 u27 27),(R u82 Z1009 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3117,Z4164,(R (R Z1389 u95 95) u123 123)⟩,⟨Z1882,Z3722,Z1882,Z1882⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1900 u97 97),Z3738,(R (R u1 Z18 1) u2 2)⟩,⟨Z554,Z2223,(R (R Z3924 u29 29) u76 76),Z554⟩,⟨Z1052,Z2682,(R Z4053 u29 29),Z1052⟩,⟨(R u32 Z1406 32),(R u127 (R u125 Z3151 125) 127),(R u32 Z1406 32),(R u32 Z1406 32)⟩⟩,⟨⟨Z146,(R (R Z2008 u111 111) u119 119),Z3808,Z146⟩,⟨(R u79 Z660 79),Z2329,(R Z3955 u78 78),(R u79 Z660 79)⟩,⟨(R u82 Z1115 82),Z2767,Z4099,(R u82 Z1115 82)⟩,⟨Z1500,(R u125 Z3209 125),Z1500,Z1500⟩⟩,⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),Z2065,Z3841,(R (R (R Z299 u66 66) u72 72) u78 78)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2488,Z4008,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1232 u72 72) u96 96),(R (R Z2910 u119 119) u128 128),Z4120,(R (R Z1232 u72 72) u96 96)⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3495,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z2154 98),(R (R Z3900 u23 23) u72 72),(R u65 Z443 65)⟩,⟨Z962,(R (R Z2620 u55 55) u59 59),(R Z4031 u23 23),Z962⟩,⟨(R u82 Z1319 82),Z3003,Z4152,(R u82 Z1319 82)⟩,⟨(R u98 Z1827 98),Z3641,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1932 98),Z3763,(R u65 Z28 65)⟩,⟨Z558,(R u112 Z2250 112),(R Z3930 u76 76),Z558⟩,⟨Z1064,Z2699,(R Z4058 u29 29),Z1064⟩,⟨Z1429,(R u127 (R u125 Z3161 125) 127),Z1429,Z1429⟩⟩,⟨⟨(R u1 Z206 1),Z2015,Z3826,(R u1 Z206 1)⟩,⟨(R u80 (R u79 Z751 79) 80),Z2338,(R Z3982 u23 23),(R u80 (R u79 Z751 79) 80)⟩,⟨Z1167,Z2782,Z4107,Z1167⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),Z3323,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩⟩,⟨⟨(R u79 Z340 79),Z2094,Z3860,(R u79 Z340 79)⟩,⟨(R u82 Z907 82),(R Z2538 u97 97),Z4016,(R u82 Z907 82)⟩,⟨(R (R Z1256 u27 27) u29 29),(R (R Z2935 u59 59) u61 61),Z4126,(R (R Z1256 u27 27) u29 29)⟩,⟨Z1764,Z3524,Z1764,Z1764⟩⟩,⟨⟨(R u65 Z450 65),Z2166,(R Z3907 u72 72),(R u65 Z450 65)⟩,⟨(R u18 Z972 18),(R (R Z2645 u119 119) u123 123),(R Z4036 u27 27),(R u18 Z972 18)⟩,⟨(R u82 Z1329 82),Z3016,Z4156,(R u82 Z1329 82)⟩,⟨(R u98 Z1839 98),Z3684,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨Z88,Z1955,Z3789,Z88⟩,⟨(R Z590 u16 16),(R u112 Z2266 112),(R Z3942 u78 78),(R Z590 u16 16)⟩,⟨Z1074,(R (R Z2722 u55 55) u61 61),(R Z4062 u29 29),Z1074⟩,⟨(R (R Z1446 u76 76) u96 96),(R u127 (R u125 Z3165 125) 127),(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩⟩,⟨⟨(R u65 Z232 65),Z2040,Z3830,(R u65 Z232 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u112 Z2358 112),Z3993,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2805,Z4111,(R (R Z1180 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3335,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u79 Z344 79),(R Z2112 u97 97),Z3873,(R u79 Z344 79)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 (R u18 Z2561 18) 34),(R Z4022 u23 23),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1273,Z2965,Z4130,Z1273⟩,⟨Z1789,Z3613,Z1789,Z1789⟩⟩,⟨⟨Z471,(R (R Z2195 u47 47) u59 59),(R Z3913 u72 72),Z471⟩,⟨(R u82 Z998 82),Z2653,(R Z4042 u27 27),(R u82 Z998 82)⟩,⟨Z1375,(R (R Z3094 u59 59) u64 64),Z4160,Z1375⟩,⟨Z1866,Z3718,Z1866,Z1866⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1983 u47 47) u55 55),Z3800,(R u65 Z127 65)⟩,⟨(R u79 Z656 79),(R (R Z2300 u47 47) u61 61),(R Z3947 u78 78),(R u79 Z656 79)⟩,⟨(R u82 Z1103 82),Z2753,Z4081,(R u82 Z1103 82)⟩,⟨(R u125 Z1491 125),(R (R Z3198 u61 61) u64 64),(R u125 Z1491 125),(R u125 Z1491 125)⟩⟩,⟨⟨(R u65 Z239 65),(R u112 Z2051 112),Z3835,(R u65 Z239 65)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u112 (R u80 Z2474 80) 112),Z3998,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u32 Z1199 32),Z2904,Z4116,(R u32 Z1199 32)⟩,⟨(R u98 Z1736 98),Z3439,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R Z377 u16 16),(R u34 Z2137 34),Z3877,(R Z377 u16 16)⟩,⟨Z950,(R u98 (R u82 Z2587 82) 98),(R Z4027 u23 23),Z950⟩,⟨Z1288,Z2972,Z4143,Z1288⟩,⟨(R Z1795 u97 97),Z3619,(R Z1795 u97 97),(R Z1795 u97 97)⟩⟩,⟨⟨Z516,(R (R Z2217 u111 111) u123 123),(R (R Z3918 u76 76) u78 78),Z516⟩,⟨(R u82 Z1011 82),Z2673,(R Z4047 u27 27),(R u82 Z1011 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z3118 u123 123) u128 128),Z4166,(R (R Z1390 u95 95) u123 123)⟩,⟨Z1887,Z3724,Z1887,Z1887⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
