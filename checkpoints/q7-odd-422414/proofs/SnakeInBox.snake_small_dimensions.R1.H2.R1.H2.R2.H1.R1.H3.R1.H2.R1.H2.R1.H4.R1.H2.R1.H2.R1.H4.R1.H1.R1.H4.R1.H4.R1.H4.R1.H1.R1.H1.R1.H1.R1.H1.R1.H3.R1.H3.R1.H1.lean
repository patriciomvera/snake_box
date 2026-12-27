import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s1359466 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 14027432077) (lf 3482023) (lf 141838208024582)) (node (lf 100615985504407) (lf 123709890977949) (lf 136350046027806) (lf 100615985504407)) (node (lf 1368103) (lf 1135039063399170220) (lf 1368103) (lf 1368103)) (node (lf 1499191) (lf 3482023) (lf 1499191) (lf 1499191))) (node (node (lf 10403029131) (lf 132506252353737) (lf 3473789) (lf 10403029131)) (node (lf 50031738740763) (lf 106390194929471084095537232) (lf 126456320278586) (lf 50031738740763)) (node (lf 10994736881380184383498) (lf 68727597867123) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 33539064487963) (lf 3326251) (lf 33539064487963) (lf 33539064487963))) (node (node (lf 3154370575) (lf 14832836821) (lf 123154966773776) (lf 3154370575)) (node (lf 120409073868939) (lf 57731273482279) (lf 138553095848026) (lf 120409073868939)) (node (lf 25841409253391) (lf 136355684073654) (lf 25841409253391) (lf 25841409253391)) (node (lf 11658900734476825231388) (lf 3522875) (lf 11658900734476825231388) (lf 11658900734476825231388))) (node (node (lf 14161207443) (lf 1117012018828214424) (lf 138548666662936) (lf 14161207443)) (node (lf 10671571094) (lf 130307900334251) (lf 138555109113976) (lf 10671571094)) (node (lf 32439284424723) (lf 1056831) (lf 32439284424723) (lf 32439284424723)) (node (lf 15638077641) (lf 3473761) (lf 15638077641) (lf 15638077641)))) (node (node (node (lf 9799024774) (lf 5436432399) (lf 3424627) (lf 9799024774)) (node (lf 1253401) (lf 123709890863261) (lf 1425454) (lf 1253401)) (node (lf 30239724199943) (lf 1657395039200706640) (lf 30239724199943) (lf 30239724199943)) (node (lf 11437260579116744491030) (lf 3522833) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 11476885643) (lf 1080987069898653840) (lf 3441023) (lf 11476885643)) (node (lf 87421711769739) (lf 106390194929469984315408416) (lf 136351925076026) (lf 87421711769739)) (node (lf 129204361715851) (lf 68727597867061) (lf 129204361715851) (lf 129204361715851)) (node (lf 11584834534455804051482) (lf 3457327) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 96217938911367) (lf 14832803989) (lf 136349106503696) (lf 96217938911367)) (node (lf 86321998758028) (lf 1044962122311188646) (lf 133055940280416) (lf 86321998758028)) (node (lf 11142112669538808283150) (lf 1693423836756607064) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 4228309039) (lf 3342661) (lf 4228309039) (lf 4228309039))) (node (node (lf 810733705035423890) (lf 121510733373595) (lf 123155772080156) (lf 810733705035423890)) (node (lf 18144022470681) (lf 1062978719843958954) (lf 18144022470681) (lf 18144022470681)) (node (lf 102816619602099) (lf 8658067569) (lf 102816619602099) (lf 102816619602099)) (node (lf 8560262142083443769480) (lf 3309923) (lf 8560262142083443769480) (lf 8560262142083443769480)))) (node (node (node (lf 9597689991) (lf 1504253957554880526) (lf 3449251) (lf 9597689991)) (node (lf 1269787) (lf 9298154428528259072156) (lf 102266795671606) (lf 1269787)) (node (lf 126456052375686) (lf 132506990739664) (lf 126456052375686) (lf 126456052375686)) (node (lf 1499289) (lf 3490079) (lf 1499289) (lf 1499289))) (node (node (lf 918828891648401546) (lf 1522266157712302098) (lf 83572547584016) (lf 918828891648401546)) (node (lf 102814874558603) (lf 1859683) (lf 1917034) (lf 102814874558603)) (node (lf 1417261) (lf 1135043461982863540) (lf 1417261) (lf 1417261)) (node (lf 12550815914) (lf 3424567) (lf 12550815914) (lf 12550815914))) (node (node (lf 936828446616682632) (lf 66526426865689) (lf 100065759117336) (lf 936828446616682632)) (node (lf 1302559) (lf 66528037642313) (lf 131956831289446) (lf 1302559)) (node (lf 1433745) (lf 68726792364093) (lf 1433745) (lf 1433745)) (node (lf 1679561) (lf 3490127) (lf 1679561) (lf 1679561))) (node (node (lf 30238247673875) (lf 1810525) (lf 100066161770526) (lf 30238247673875)) (node (lf 53328528793617) (lf 62129722712141) (lf 53328528793617) (lf 53328528793617)) (node (lf 133603213631667) (lf 8657969249) (lf 133603213631667) (lf 133603213631667)) (node (lf 129207314768011) (lf 3457383) (lf 129207314768011) (lf 129207314768011)))) (node (node (node (lf 13355901063) (lf 7583965201) (lf 3219847) (lf 13355901063)) (node (lf 32437539397651) (lf 778331) (lf 131953610063926) (lf 32437539397651)) (node (lf 32438747488267) (lf 1666395090623021106) (lf 32438747488267) (lf 32438747488267)) (node (lf 2039961) (lf 3326245) (lf 2039961) (lf 2039961))) (node (node (lf 2080514063) (lf 1744981) (lf 100065222246416) (lf 2080514063)) (node (lf 102815008776331) (lf 15705358563) (lf 2064508) (lf 102815008776331)) (node (lf 1941677) (lf 2039991) (lf 1941677) (lf 1941677)) (node (lf 68723570860085) (lf 3359035) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 5570256915) (lf 123709622493337) (lf 128653061865496) (lf 5570256915)) (node (lf 86441664369572614550765582) (lf 59930564976683) (lf 138554169589866) (lf 86441664369572614550765582)) (node (lf 1974417) (lf 16980541660) (lf 1974417) (lf 1974417)) (node (lf 1630279) (lf 3490139) (lf 1630279) (lf 1630279))) (node (node (lf 30238650327047) (lf 68725987057741) (lf 126454441230366) (lf 30238650327047)) (node (lf 53328528744465) (lf 139104127639725) (lf 53328528744465) (lf 53328528744465)) (node (lf 1482931) (lf 3326211) (lf 1482931) (lf 1482931)) (node (lf 14832738507) (lf 3457387) (lf 14832738507) (lf 14832738507))))) (node (node (node (node (lf 1138823) (lf 15906611405) (lf 3506545) (lf 1138823)) (node (lf 100615985488019) (lf 139103322218709) (lf 138549069316126) (lf 100615985488019)) (node (lf 30239724216359) (lf 1974385) (lf 30239724216359) (lf 30239724216359)) (node (lf 1396149973036711974) (lf 3514795) (lf 1396149973036711974) (lf 1396149973036711974))) (node (node (lf 10403045515) (lf 123709085524113) (lf 3359103) (lf 10403045515)) (node (lf 50031738707987) (lf 106390194929471084095537184) (lf 128655343566906) (lf 50031738707987)) (node (lf 102816082665643) (lf 66528306159701) (lf 102816082665643) (lf 102816082665643)) (node (lf 33539064422427) (lf 3359023) (lf 33539064422427) (lf 33539064422427))) (node (node (lf 87420906365067) (lf 16443449557) (lf 126453501706256) (lf 87420906365067)) (node (lf 8043618172539877081226) (lf 1612345848116297766) (lf 126458870415456) (lf 8043618172539877081226)) (node (lf 1360121175480811558) (lf 2039929) (lf 1360121175480811558) (lf 1360121175480811558)) (node (lf 4228341815) (lf 3309885) (lf 4228341815) (lf 4228341815))) (node (node (lf 12013756563) (lf 1117015867454455960) (lf 100066027552796) (lf 12013756563)) (node (lf 10671571086) (lf 129758144512202) (lf 10671571086) (lf 10671571086)) (node (lf 63225878470707) (lf 778303) (lf 63225878470707) (lf 63225878470707)) (node (lf 14027399305) (lf 3490145) (lf 14027399305) (lf 14027399305)))) (node (node (node (lf 1105927) (lf 6375956551) (lf 3375481) (lf 1105927)) (node (lf 48929945346057) (lf 139103322218653) (lf 126455514972206) (lf 48929945346057)) (node (lf 56628540203047) (lf 1657395039200673872) (lf 56628540203047) (lf 56628540203047)) (node (lf 1499315) (lf 3162391) (lf 1499315) (lf 1499315))) (node (node (lf 13624500363) (lf 1080987069898621072) (lf 3473791) (lf 13624500363)) (node (lf 102815008792731) (lf 15101296856) (lf 1785946) (lf 102815008792731)) (node (lf 837765199746654346) (lf 139104933028083) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 11584834534455803985946) (lf 3522863) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 10035389081661512728588) (lf 16443416725) (lf 138548129792016) (lf 10035389081661512728588)) (node (lf 120956816408724) (lf 1908841) (lf 136354475212896) (lf 120956816408724)) (node (lf 11745452175) (lf 1693423836756508760) (lf 11745452175) (lf 11745452175)) (node (lf 4228309023) (lf 3359055) (lf 4228309023) (lf 4228309023))) (node (node (lf 954862087250813074) (lf 120960977617050) (lf 131951865233436) (lf 954862087250813074)) (node (lf 18144022470673) (lf 129207784521898) (lf 18144022470673) (lf 18144022470673)) (node (lf 102816485367955) (lf 8658067553) (lf 102816485367955) (lf 102816485367955)) (node (lf 1663051) (lf 3342691) (lf 1663051) (lf 1663051)))) (node (node (node (lf 10134610055) (lf 1712209) (lf 3473785) (lf 10134610055)) (node (lf 17044376608787) (lf 6510338139) (lf 1490998) (lf 17044376608787)) (node (lf 1400875) (lf 1990771) (lf 1400875) (lf 1400875)) (node (lf 2039991) (lf 3522847) (lf 2039991) (lf 2039991))) (node (node (lf 918828892453707914) (lf 119860996235410) (lf 85771570872336) (lf 918828892453707914)) (node (lf 120409073885339) (lf 63229100089443) (lf 1966192) (lf 120409073885339)) (node (lf 1417387) (lf 1117027414004367540) (lf 1417387) (lf 1417387)) (node (lf 12550815898) (lf 3473719) (lf 12550815898) (lf 12550815898))) (node (node (lf 1204243) (lf 66526963769369) (lf 102264782405656) (lf 1204243)) (node (lf 17044242358287) (lf 66528037642281) (lf 136354877866086) (lf 17044242358287)) (node (lf 1974447) (lf 14020102025498824900700) (lf 1974447) (lf 1974447)) (node (lf 1745097) (lf 3293523) (lf 1745097) (lf 1745097))) (node (node (lf 17044108140551) (lf 68725987057755) (lf 102265185058846) (lf 17044108140551)) (node (lf 18143888220177) (lf 68727060930637) (lf 18143888220177) (lf 18143888220177)) (node (lf 133603213598867) (lf 3162371) (lf 133603213598867) (lf 133603213598867)) (node (lf 119860459298954) (lf 3359083) (lf 119860459298954) (lf 119860459298954)))) (node (node (node (lf 5033287691) (lf 62127843418129) (lf 3375485) (lf 5033287691)) (node (lf 50031738724379) (lf 6376087583) (lf 138550679928886) (lf 50031738724379)) (node (lf 58827831894059) (lf 134706483716275) (lf 58827831894059) (lf 58827831894059)) (node (lf 136351657132184) (lf 3162407) (lf 136351657132184) (lf 136351657132184))) (node (node (lf 3154255887) (lf 6241853525) (lf 102264245534736) (lf 3154255887)) (node (lf 120407194820747) (lf 16242229475) (lf 123159932829786) (lf 120407194820747)) (node (lf 15906218125) (lf 1990887) (lf 15906218125) (lf 15906218125)) (node (lf 33539064438813) (lf 3391803) (lf 33539064438813) (lf 33539064438813))) (node (node (lf 10403094675) (lf 136904298930377) (lf 131951596797976) (lf 10403094675)) (node (lf 86441664369572064459407374) (lf 1630362445917470762) (lf 136355548954736) (lf 86441664369572064459407374)) (node (lf 131953073684624) (lf 16980476124) (lf 131953073684624) (lf 131953073684624)) (node (lf 6912794631) (lf 3318163) (lf 6912794631) (lf 6912794631))) (node (node (lf 10256524826167014998022) (lf 68725987057693) (lf 128653464518686) (lf 10256524826167014998022)) (node (lf 160532187676712) (lf 130307900154029) (lf 160532187676712) (lf 160532187676712)) (node (lf 16443154611) (lf 3350935) (lf 16443154611) (lf 16443154611)) (node (lf 15906480331) (lf 3375473) (lf 15906480331) (lf 15906480331))))) (node (node (node (node (lf 1204359) (lf 14832738445) (lf 3539313) (lf 1204359)) (node (lf 100615985488007) (lf 123709890928797) (lf 100067235512366) (lf 100615985488007)) (node (lf 56628003282983) (lf 13577380161132188991568) (lf 56628003282983) (lf 56628003282983)) (node (lf 1396149973036711958) (lf 3547567) (lf 1396149973036711958) (lf 1396149973036711958))) (node (node (lf 11476787339) (lf 132506252353681) (lf 3383707) (lf 11476787339)) (node (lf 50031738707979) (lf 106390194929471084095471648) (lf 131953878499386) (lf 50031738707979)) (node (lf 129205167038635) (lf 66528306159669) (lf 129205167038635) (lf 129205167038635)) (node (lf 32439015923739) (lf 3408175) (lf 32439015923739) (lf 32439015923739))) (node (node (lf 87420906365063) (lf 14564368533) (lf 131951059927056) (lf 87420906365063)) (node (lf 1286173) (lf 1612345298024710182) (lf 128657893703776) (lf 1286173)) (node (lf 1360121175480811534) (lf 13872528070710125199448) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 4228341807) (lf 3350935) (lf 4228341807) (lf 4228341807))) (node (node (lf 14161240211) (lf 12765570287955624935450) (lf 1277980) (lf 14161240211)) (node (lf 10671538318) (lf 129758144512170) (lf 10671538318) (lf 10671538318)) (node (lf 63225610002451) (lf 210015311609918) (lf 63225610002451) (lf 63225610002451)) (node (lf 15638143177) (lf 3514795) (lf 15638143177) (lf 15638143177)))) (node (node (node (lf 1543626759) (lf 1504246260973486094) (lf 3408249) (lf 1543626759)) (node (lf 14563877013) (lf 9298167940976811344028) (lf 131953073193006) (lf 14563877013)) (node (lf 56628003266567) (lf 16175177961) (lf 56628003266567) (lf 56628003266567)) (node (lf 12282290327) (lf 3440927) (lf 12282290327) (lf 12282290327))) (node (node (lf 15944059559947) (lf 1728595) (lf 3506559) (lf 15944059559947)) (node (lf 120407194837147) (lf 15101296848) (lf 1835104) (lf 120407194837147)) (node (lf 1053937981860438154) (lf 139104664576181) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 11584834533905444192282) (lf 3359031) (lf 11584834533905444192282) (lf 11584834533905444192282))) (node (node (lf 10035389081661512728584) (lf 9003002018649834406036) (lf 85772107743256) (lf 10035389081661512728584)) (node (lf 120956816408716) (lf 66528037642343) (lf 138553498501216) (lf 120956816408716)) (node (lf 96218677297294) (lf 2040053) (lf 96218677297294) (lf 96218677297294)) (node (lf 4228243487) (lf 3408207) (lf 4228243487) (lf 4228243487))) (node (node (lf 954862087519248530) (lf 120960977551514) (lf 138548935098396) (lf 954862087519248530)) (node (lf 18144022437905) (lf 1941613) (lf 18144022437905) (lf 18144022437905)) (node (lf 133603213615283) (lf 8658034801) (lf 133603213615283) (lf 133603213615283)) (node (lf 7181393995) (lf 3359079) (lf 7181393995) (lf 7181393995)))) (node (node (node (lf 13355835527) (lf 7584096337) (lf 3539321) (lf 13355835527)) (node (lf 17044376608779) (lf 794719) (lf 119858981978166) (lf 17044376608779)) (node (lf 32438747504683) (lf 1666395641519816754) (lf 32438747504683) (lf 32438747504683)) (node (lf 1482905) (lf 3178789) (lf 1482905) (lf 1482905))) (node (node (lf 1171471) (lf 133055135768722) (lf 86871082516496) (lf 1171471)) (node (lf 102815008776339) (lf 194620672491619) (lf 1982578) (lf 102815008776339)) (node (lf 15906218155) (lf 2040051) (lf 15906218155) (lf 15906218155)) (node (lf 12550750362) (lf 3506487) (lf 12550750362) (lf 12550750362))) (node (node (lf 1812127763) (lf 66526426767385) (lf 1245208) (lf 1812127763)) (node (lf 86441664369572614550798358) (lf 136355549880520) (lf 138553901154406) (lf 86441664369572614550798358)) (node (lf 1417361) (lf 14020102025498824769596) (lf 1417361) (lf 1417361)) (node (lf 1745101) (lf 3359067) (lf 1745101) (lf 1745101))) (node (node (lf 30238650343447) (lf 53332555816989) (lf 1294366) (lf 30238650343447)) (node (lf 53328528777241) (lf 68727060930605) (lf 53328528777241) (lf 53328528777241)) (node (lf 1089971177462849682) (lf 3187075) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 128656552321162) (lf 3391851) (lf 128656552321162) (lf 128656552321162)))) (node (node (node (lf 5033517067) (lf 62128917192721) (lf 3391869) (lf 5033517067)) (node (lf 32437673615379) (lf 778271) (lf 1523770) (lf 32437673615379)) (node (lf 58827026554891) (lf 1099011914909499570) (lf 58827026554891) (lf 58827026554891)) (node (lf 1531963) (lf 3211559) (lf 1531963) (lf 1531963))) (node (node (lf 25840603750411) (lf 14564368595) (lf 1179664) (lf 25840603750411)) (node (lf 120409073901723) (lf 16242262243) (lf 128657491050586) (lf 120409073901723)) (node (lf 1433647) (lf 1990839) (lf 1433647) (lf 1433647)) (node (lf 68723570860077) (lf 3440955) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 10403111059) (lf 123709622395033) (lf 133051108442136) (lf 10403111059)) (node (lf 87421510402190) (lf 1630362445917274154) (lf 138554572243056) (lf 87421510402190)) (node (lf 1466419) (lf 139104597410012) (lf 1466419) (lf 1466419)) (node (lf 7047159881) (lf 3375457) (lf 7047159881) (lf 7047159881))) (node (node (lf 87421443301523) (lf 123709890978005) (lf 131951999451166) (lf 87421443301523)) (node (lf 1482925) (lf 139104396091565) (lf 1482925) (lf 1482925)) (node (lf 1482901) (lf 3416479) (lf 1482901) (lf 1482901)) (node (lf 14832771277) (lf 3408241) (lf 14832771277) (lf 14832771277))))) (node (node (node (node (lf 1204363) (lf 15906480269) (lf 3391859) (lf 1204363)) (node (lf 819738705199775878) (lf 139103322218701) (lf 102266258800686) (lf 819738705199775878)) (node (lf 56628540153895) (lf 1657395039200706664) (lf 56628540153895) (lf 56628540153895)) (node (lf 1396149973036613654) (lf 3383707) (lf 1396149973036613654) (lf 1396149973036613654))) (node (node (lf 13624270987) (lf 1080978823225868432) (lf 3408255) (lf 13624270987)) (node (lf 87421711769747) (lf 106390194929471083827036192) (lf 133053390143546) (lf 87421711769747)) (node (lf 129205167055019) (lf 68727597867093) (lf 129205167055019) (lf 129205167055019)) (node (lf 11584834534455804051498) (lf 3440943) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 96217938911371) (lf 16443482325) (lf 133050571571216) (lf 96217938911371)) (node (lf 121506572230805) (lf 15638257891) (lf 131956428636256) (lf 121506572230805)) (node (lf 1360121175480778766) (lf 1693423836756607080) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 4228341791) (lf 3547567) (lf 4228341791) (lf 4228341791))) (node (node (lf 99516339626131) (lf 121510733439131) (lf 119857237147676) (lf 99516339626131)) (node (lf 87421510402190) (lf 129758144315562) (lf 87421510402190) (lf 87421510402190)) (node (lf 63225878437907) (lf 8658067577) (lf 63225878437907) (lf 63225878437907)) (node (lf 14564270217) (lf 3162467) (lf 14564270217) (lf 14564270217)))) (node (node (node (lf 2617368583) (lf 1504253957957566478) (lf 3424633) (lf 2617368583)) (node (lf 972861642219094152) (lf 9298167940976811278492) (lf 136351119769646) (lf 972861642219094152)) (node (lf 10847144912192706764806) (lf 16175177937) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1499317) (lf 3473695) (lf 1499317) (lf 1499317))) (node (node (lf 24740957921293) (lf 63228026183699) (lf 3539327) (lf 24740957921293)) (node (lf 102814874558611) (lf 15101264080) (lf 1884262) (lf 102814874558611)) (node (lf 1053944578930204810) (lf 139104933028021) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 102816283967642) (lf 3408183) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 9731956877) (lf 1777753) (lf 86871619387416) (lf 9731956877)) (node (lf 120956816359564) (lf 66527500754985) (lf 128658296356966) (lf 120956816359564)) (node (lf 1433773) (lf 2072701) (lf 1433773) (lf 1433773)) (node (lf 178126521466952) (lf 3457359) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 1237015) (lf 120410617757850) (lf 95668115193886) (lf 1237015)) (node (lf 53328528793625) (lf 68727060930667) (lf 53328528793625) (lf 53328528793625)) (node (lf 102816619585683) (lf 8658034785) (lf 102816619585683) (lf 102816619585683)) (node (lf 7181262859) (lf 3424615) (lf 7181262859) (lf 7181262859)))) (node (node (node (lf 11208417415) (lf 6510223377) (lf 3187075) (lf 11208417415)) (node (lf 32437673631771) (lf 6510338079) (lf 128655075131446) (lf 32437673631771)) (node (lf 58827026571307) (lf 1666395641519685682) (lf 58827026571307) (lf 58827026571307)) (node (lf 2039989) (lf 3309861) (lf 2039989) (lf 2039989))) (node (node (lf 25840603766799) (lf 133055538421906) (lf 95667175669776) (lf 25840603766799)) (node (lf 120407194820755) (lf 194621209395299) (lf 2031736) (lf 120407194820755)) (node (lf 1417357) (lf 2040039) (lf 1417357) (lf 1417357)) (node (lf 33539064504349) (lf 3522871) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 5570224147) (lf 136904298930389) (lf 119856968712216) (lf 5570224147)) (node (lf 86441664369572614550798350) (lf 1925227) (lf 136355146301546) (lf 86441664369572614550798350)) (node (lf 1974445) (lf 16980541676) (lf 1974445) (lf 1974445)) (node (lf 14228750536) (lf 3391835) (lf 14228750536) (lf 14228750536))) (node (node (lf 30238650327059) (lf 68725718605853) (lf 123155906297886) (lf 30238650327059)) (node (lf 53328528777233) (lf 139104396091627) (lf 53328528777233) (lf 53328528777233)) (node (lf 1482805) (lf 3293443) (lf 1482805) (lf 1482805)) (node (lf 14027432139) (lf 3441003) (lf 14027432139) (lf 14027432139)))) (node (node (node (lf 9597722763) (lf 132506252353741) (lf 3416479) (lf 9597722763)) (node (lf 32437673615371) (lf 1843297) (lf 123157785346106) (lf 32437673615371)) (node (lf 10994736874783114616842) (lf 2007157) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 33539064487979) (lf 3195179) (lf 33539064487979) (lf 33539064487979))) (node (node (lf 25840603750407) (lf 14832804051) (lf 119856431841296) (lf 25840603750407)) (node (lf 120409073868947) (lf 1892455) (lf 131956025983066) (lf 120409073868947)) (node (lf 34637770743847) (lf 1892535) (lf 34637770743847) (lf 34637770743847)) (node (lf 68723570860061) (lf 3473723) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 12013723795) (lf 1117015867454554264) (lf 136349643374616) (lf 12013723795)) (node (lf 87421510402190) (lf 1630361895557480490) (lf 136355683172466) (lf 87421510402190)) (node (lf 32439284441139) (lf 1056863) (lf 32439284441139) (lf 32439284441139)) (node (lf 14564335817) (lf 3440993) (lf 14564335817) (lf 14564335817))) (node (node (lf 87421443301511) (lf 139103322218715) (lf 133051511095326) (lf 87421443301511)) (node (lf 1474732) (lf 1080994218401956012) (lf 1474732) (lf 1474732)) (node (lf 2007221) (lf 3449251) (lf 2007221) (lf 2007221)) (node (lf 15906513101) (lf 3457393) (lf 15906513101) (lf 15906513101))))))
set_option maxRecDepth 65536 in
private def p1359466 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfb2271c1df03ad 0x10441d343ed884a 0x139e208840e89cb 0xf7a1d1c4250745) (w 0x103e153840f0822 0xb341a244e98692 0xe1c2118364868b 0x13ae21283dc870f)) (q (w 0xf74276c4250845 0x13c615384ef86ca 0x110a1dcc4250771 0xfc2221c4d1043a) (w 0x13b420543f18702 0x138a276c36509a3 0x10941fd41f783ee 0xe4a27ac42309e7))) (q (q (w 0x49c0a64393870a 0x13e6085814289ef 0xd9227dc3a307f5 0xe441c1842d885a) (w 0xd941c2842e89fb 0xea4200838e89ff 0x11bc0938472871f 0x140e08d81448a03)) (q (w 0x72c077807501b1 0x141e17b83108a0b 0xaac156823d03ed 0x3fa0fbc26d04d6) (w 0xf941f14509832a 0xf3e20083ce8a17 0xf42286c221055d 0xdfc1d843d187ca)))) (q (q (q (w 0xf5621283d48a1f 0x107c1dd451187ba 0x73c1bd83c88a27 0x10a41b245158732) (w 0x13fe27f83b68853 0x145e143828303ad 0x12aa28cc13906b5 0xe041d4451b8532)) (q (w 0x147e14a84ac8a3b 0x22290c29d08e9 0xa6425580b70176 0xeb621283ac8a47) (w 0xe440c383830769 0x149e287838c8a4b 0xd941d484010855 0xeaa294c1470753))) (q (q (w 0xe0c1c843ab870a 0xe460a780fe8707 0x14240e4814f090d 0xdec1cc44878922) (w 0x1f4070437b81f6 0x22248c0b50733 0x39a295c0b9016a 0xeba073c0b9008e)) (q (w 0x6240d4852d8a26 0xf2e21283ca8a5f 0xec21ebc41f07ad 0x13960a383b189ca) (w 0x14c623a829b0955 0x16c12480c700d9 0x11fc159847a80b7 0x31e27e80d880db))))) (q (q (q (q (w 0xffa299c1690361 0x9dc25d43818702 0xc021ffc469099a 0xd340cd446983fe) (w 0x10941f9434d82fe 0x12ee07e819a884b 0xfca204c4110811 0x107c1d743f389e6)) (q (w 0x5740d844f3880e 0x14de205834a8a6b 0xb7618483f305b9 0xfce257833b0969) (w 0x60a29cc1790365 0xdca29dc1490762 0x3ec0008395082e 0x45e08b811d0a7b))) (q (q (w 0x120208ec2530691 0x107c203453f8642 0xc542798184880f 0x2dc00444f386c6) (w 0x150e19b84ae8a83 0x14fc2414545896e 0x12dc19a84b48a7f 0x124c19e84b48a8f)) (q (w 0xdd41b980008a93 0xdd605680e286e7 0x4ba2a5c321062d 0x107c1d2412f8266) (w 0x5322a7c3bb0a9b 0x46c247412f825e 0x93c1a445518952 0xd8c0b181ac8aa7)))) (q (q (q (w 0x155e08581488aab 0x6aa1c2c3850781 0x13ec0a343c18226 0x1566166834a89f7) (w 0xc522adc2f705c9 0x874185455d863e 0x14b40c1455f859a 0x158e19c84928ac3)) (q (w 0x159619b83350575 0x159e19e833f0575 0x3822abc3630aad 0x90c199456980c2) (w 0x7a616581e88487 0x442165c40107f1 0x5321fcc14d002e 0x6a2097c12f0052))) (q (q (w 0xe140d3440182c6 0x15b608082c88ad7 0xb7c0a2854d07e9 0x2f40da454d86c6) (w 0x15c6123835a8adf 0xb122acc35f0ab1 0xfd41f782df0416 0xe941d3837d06fe)) (q (w 0xd8c159811b0292 0xb1617783088417 0x50a16fc41107dd 0xdfe0c3837d8762) (w 0x61212dc25b03ad 0x4a40a643b18a5a 0xefc28e81448253 0xfd609c846887df)))))) (q (q (q (q (q (w 0x15541d8c1630761 0x58429e441186c6 0x8840eb446982be 0xabc0fe82aa8443) (w 0x7440ea82610a5b 0x15562a785548ae7 0x176071805d01c9 0xaaa28ac51501f5)) (q (w 0x148a2bac2ad03be 0x784157452380fe 0x12ac04d846483c3 0x15de03080868137) (w 0xa3614681d5051d 0x100a147c21d054d 0x9fc1ac457987ca 0x9bc0fc826a8af7))) (q (q (w 0xd9426883488afb 0xa8a2bfc32109a3 0x9640eb458189de 0x95c12d425984ba) (w 0x87e10f822084af 0xd2a0bdc17b0361 0x8861668253081e 0x96e21880eb0899)) (q (w 0xf8a12ec27304c9 0x13fc0c243e38af2 0x10ae2158364881f 0x61227fc4fd01a9) (w 0xd92293c0d50a4e 0x9ec2c04579884e 0x107420f84268b07 0xf240e7441d86ca)))) (q (q (q (w 0xf260e58484839f 0x108e21184eb0541 0x10ba213c213055d 0x13ae1b281ad070a) (w 0x3821dbc3c7076d 0x93c155458580de 0x16261db81888b0f 0xa92276c4ed0689)) (q (w 0x13d41b245118a22 0xeec20f857889eb 0x44c0f582e68777 0x108e2118364883f) (w 0x9ba1ecc3e507b1 0xeec0d440c18182 0xf261e4846e8777 0xaba1f2c4ef0549))) (q (q (w 0x35a237c2ad0482 0xdb41a240398072 0xa5e14b8504868b 0x4a208ec36f0239) (w 0xa4c12e4129808e 0xa4e0c8848684bb 0x61a147c371051d 0x70c29744878386)) (q (w 0x8861b7822089df 0x21bbc3770001 0xe5407d400186f2 0x3ee1cb80fa86f3) (w 0xe221b2c42f06c9 0x105c1f34389878e 0xe2e20b838a872b 0xe7a1cbc4170735))))) (q (q (q (q (w 0xf6c1e9439b8832 0xdde1ed8376873f 0x21d0c3c50741 0xf5c1e64001878a) (w 0xf1e1eb8578878b 0xc221e6c0290259 0x940da43d389ea 0xd404880e287b7)) (q (w 0x8641c0830887cf 0x18411944178842 0x10660ab80fe80c3 0xbbc1e94421832a) (w 0x100e1ec8402885f 0x149a27ac19701fd 0x114072450582c6 0x13f627e80388a4f))) (q (q (w 0xbce17a82f30a29 0xd4a297c0910b09 0xbf41ab435385de 0xd4e19083528b17) (w 0x77e0ef81e50a0d 0x141e135822d062d 0x138a0efc1df0a19 0x3620fec24103fa)) (q (w 0xd6a026c04d0116 0x18c0ba408b85f2 0x3fa0bac1b1036a 0x10242144241865e) (w 0x35603a80d4865f 0xc22271c1350255 0xc841aa450d87c6 0xb3c08382c286ab)))) (q (q (q (w 0x16360aa8508859f 0xc2a0eac1d505fd 0x163e10e828f07c6 0x38206fc0a701bd) (w 0xbf427a45918106 0xd5c0ab82408b27 0x165628b82aa8483 0x9022cbc32d06ad)) (q (w 0x4e41ab42418b26 0x16660bf83568b27 0xa3e10e850d051d 0xb52046c08d019d) (w 0xc9c17941e583ca 0x7b413243278652 0xb4416982f28653 0xa2414281d685e7))) (q (q (w 0x166e09381b48a1b 0x1822cec0ab01c5 0xc741a04061847a 0x74c131423d8572) (w 0x5cc0d9425f84be 0x6d403181b084c7 0x167e0b1831480c7 0x17c2d0c0130011)) (q (w 0x168e19084f280bf 0xdda1bfc36306fd 0x15840d445a58232 0x5142a781a68ac3) (w 0xd8c2aa81448a9f 0xbac27182e28aab 0x434082853c89c7 0xb141f182a8820b))))))) (q (q (q (q (q (q (w 0xaa61d58142821b 0x51a1f1c1630305 0xc9428a45a78076 0xd8c2a745158646) (w 0x20e04180088a9f 0x8fc13645a9810a 0x69a060c0c1046a 0x16ae0e1815f0372)) (q (w 0xb6016802f0a79 0x6c409a828705fd 0xbaa017c35706b2 0x10d20fdc2e503f6) (w 0xc2a143c03b0082 0x72423845ad8432 0x42c2944471839a 0x16be10a820e8a53))) (q (q (w 0x9922b5c56b06c9 0xd8c1b082750a22 0x1fc02480e48a23 0x16ce05b83988b63) (w 0xd8c13283c5041d 0x14240a78484878b 0x12160c881c3038a 0xe422dac1ed0a21)) (q (w 0x11c41e445b7832a 0x9dc1ad849a8793 0xb9c24b447184e2 0xec1e281eb03da) (w 0x118c23882190392 0x24405e80ab092a 0x55424c8439036a 0x1424099813902ae)))) (q (q (q (w 0x16dc1e484890392 0xa4e0c884850526 0xcca231c0b90369 0xd6c123c357048e) (w 0x7b410b851088e3 0x14460248008890b 0x20407045b9808e 0xbe4123808a8103)) (q (w 0x8ce11f82328117 0x7d6137857d03e9 0x6c211fc5710665 0x8fc198424782f2) (w 0x9cc13a846c847f 0xd8c1b0828e84eb 0x3e410c822088db 0x4be09780e28443))) (q (q (w 0x54c16a81e503c1 0x7960e9822683c3 0x130216ac2150b69 0x9d613a846704f6) (w 0x9ee2258321088d 0xf6e05c83db01c5 0x111e155852d0521 0x119e24981c90911)) (q (w 0x17e071805f0365 0x3fa195c32b0b25 0xf6c02f44c18266 0x54c149845a80bf) (w 0x99420183088ae3 0x11640f682ef0432 0x15c4218814d024e 0x118400b827702a2))))) (q (q (q (q (w 0x24405e8457089a 0xd8407185b101ca 0x9de233804906c6 0x49c101c20305fd) (w 0x5fc123835906ae 0x100e0a7839105ff 0x9de233827702a6 0x113a22cc29308a1)) (q (w 0x116622c81cb0526 0x2e4071427784ee 0x3fc0b581ae8ae3 0x2d42bec14b029e) (w 0x119c02380090b6b 0x38a2ddc27708b2 0x15c400445bd816a 0x16f42dd827708b2))) (q (q (w 0x2213bc4590b76 0x38c02480470afa 0x11440e5844f0156 0x9de149827708ce) (w 0x32406582050061 0x12404380e0840b 0x119c05580e308a3 0x119a22cc2770112)) (q (w 0x38c13b808908a2 0x13dc00b80e488a3 0x5322b8c0090092 0xcec11e414d8092) (w 0x119c2b884b0847b 0x12122b8c4510172 0x86416e448581ea 0xd0216ec36103da)))) (q (q (q (w 0x12e2164c2bd0592 0xb7417682ef06ae 0xabc0f284468afb 0x8f2017c02f0ae6) (w 0x78401782c900c2 0x54c0a882770112 0x1214263402f88ce 0x54c13b857d08d6)) (q (w 0x3d416a406188ce 0x1842198441088a 0x53408984ab005e 0x9dc0728019002e) (w 0x114405e809108b2 0x544024857105ae 0x5e40a784f502a6 0x24233839102fe))) (q (q (w 0xb7200bc4510172 0x16f400b401985de 0x1c2b481f4805f 0x7440e9829080c3) (w 0x53613a83fe8173 0x11ba05cc0b90ae9 0x74e05c81d7044e 0x119c00b85b5005d)) (q (w 0x12640e5847c802f 0x78619d82b8805f 0x194031831d024e 0x5c23a41e584c6) (w 0xd5c101835883eb 0x18c093817f0407 0x125c00c849484c7 0x6cc0898127017e)))))) (q (q (q (q (q (w 0xbc0e5849b00c6 0x7d40e5843902d6 0x53c0a980ff04c6 0x66233801702a2) (w 0x124a05fc2710b0d 0x99c119416b8396 0x784119c31d03eb 0xd84138835308fe)) (q (w 0x3e414741e188f6 0x15cc113426384a6 0x14e40f082ad0aea 0x11dc0bf81790112) (w 0x9dc0cb848104c6 0xbbc00c841706c6 0x3fc23d82ff0906 0x10d40a9802f029e))) (q (q (w 0x5c0b5846702a2 0x14040d8401986c2 0x4f40ce81790032 0x119c0a780ff02d6) (w 0x7441154017802e 0xb3418340198452 0x5ae18d82ba805f 0x7b4258814b05d5)) (q (w 0x2dc0f984ab078a 0x12402380910012 0x84c07280e1006a 0x11c09741d184e2) (w 0x7440c685a90252 0x12b429682af0556 0x11d425b82bb04a6 0x1154249824f067e)))) (q (q (q (w 0x71c0ce85490626 0x158c0e281c30912 0x94c22a40478386 0xe042d6418d895a) (w 0x7460c684b6838f 0x352023c293008d 0x55407f40d581d2 0x7b614081f683c3)) (q (w 0xb1206cc04101b1 0xd9c1aa41f786d2 0xe614e80388453 0x182045c0fd0115) (w 0xdb42764061816e 0x98e1b3857e8457 0x432133c371051d 0xa542d7410d86d2))) (q (q (w 0x5ce0b981e484eb 0x1c03380a70409 0x19e0e18492800f 0x16420e1c3eb056d) (w 0xd2c24741e5816e 0x63c07f42058326 0xa3e053859084ef 0x9d2148c33f00cd)) (q (w 0xb34270427583d6 0xac095429389aa 0x812015c2e505c6 0x714033804706c2) (w 0x4ae0ab8276808f 0x71c209420580ce 0x5541668437008e 0x12340c98277091e))))) (q (q (q (q (w 0x122c0338361040a 0xc02023c1c50522 0xe420e2c2e503f6 0x19c0238205831e) (w 0x19e1778266808f 0x99e25a83210971 0x6ca019c2070065 0x81e07e8533079a)) (q (w 0x10640a9818f0791 0xbf411f858a8523 0xb1629f847e852b 0x24e04a80930001) (w 0x25619e83390589 0x6ba0b8c1710361 0x139c1a341af815e 0x1b416682db07ee))) (q (q (w 0x120423d82ef06c2 0xd5c2418339012a 0x3fc0928135047e 0x11e4148818f08fa) (w 0x11c239833f067a 0x5c239406d8226 0x1b40d84095808e 0x11cc04a83390316)) (q (w 0x5c4045406d808e 0x7541994095824a 0x13a20b8c20308e2 0xd8c1b08253043a) (w 0x5c409c84708317 0xd9c20e822882e3 0x8fe0b1818483ab 0x1152148c03b0a05)))) (q (q (q (w 0xdbc1f2407580ea 0x3dc07a8430858b 0x32c01080308593 0xdbc2784021819e) (w 0x32e02383e28063 0x6aa03ac0750925 0xaa41b242d587de 0x11c1b4842a85bb)) (q (w 0xbf602383ba85c7 0x38217fc37d0305 0x42c17f431b8026 0x1540b0818885ff) (w 0x734036434b808e 0xd1c16080ca80db 0xe1c1b2840b076e 0xa2412c42c1808e))) (q (q (w 0x864217428988ca 0x1d4282435386d2 0x35a1aac0470926 0xd8e0508361806e) (w 0xdf607180a90011 0x43a02fc05f01c1 0x3e0a18145001e 0xe62057c0af0011)) (q (w 0xe5c00740a7814e 0x99c2cf400f86f2 0xd441524391896a 0xb2c16d42a58612) (w 0x12cc10a84f08597 0xbbc16582e286a3 0x14c405082fc8597 0x12a1cbc4750956)))))))) (q (q (q (q (q (q (q (w 0xf02016c1db005a 0x39407183f90122 0x1f406f404b808e 0xe40a8843c80fb) (w 0x151c1b383650726 0xe60508313008e 0x544259855f0879 0x11c215838102a6)) (q (w 0x25c0f6846481bf 0x16dc03a40978122 0x37c256809709fe 0x12bc18980470a8e) (w 0xd9c2a340df8676 0x8206fc31301be 0xa040ca857302fa 0x95408383268043))) (q (q (w 0x15641a38187060e 0xd7c20683af07fa 0x37c2554107859a 0x11d4290849d0072) (w 0x37e0a984b28073 0x14c405085b706a9 0x47a0edc4750956 0x77417a81cf0742)) (q (w 0xc240d3823b04f2 0x13c41f281f70616 0x87404f8381070a 0x12b417e82e306ca) (w 0x47e1b480470a3e 0x47c04b852105f9 0x544259843d06d2 0x76c0b1813d02a6)))) (q (q (q (w 0x127425a849308ea 0xe0428582a4823f 0x12b4171842d043a 0x7761b480470a3e) (w 0x77404b852109fd 0x544259843d06d2 0x1d423a804702a6 0x11d40ed811f0b6e)) (q (w 0xe601c849d096a 0x3b408fc19508a9 0x5440a7843d01fe 0x28404b84aa83b7) (w 0x11d40ed8038812f 0x2860e382e28073 0x4a409741c786d2 0x146c2d985b90012))) (q (q (w 0x151c08882cd038e 0x10f419d85b1095e 0x54c24e84b30626 0xc2088c03902a2) (w 0x12b428f84b703a2 0xc6256821d066a 0x12c083c513020d 0x394166806f038e)) (q (w 0x1c0cb85b9096e 0x54421e8493008e 0x54c259814f01fe 0xb2094c33b095e) (w 0xf2c1f6820d059e 0xfec0f582b10712 0x16b417381c5080a 0x16e402980610432))))) (q (q (q (q (w 0xb340bb80350296 0x41a016c4af0966 0xb4072804b00de 0xb3418081c70a36) (w 0x124c19a85470ae6 0x12bc1898369069e 0xc409484650676 0x54421e814f01fe)) (q (w 0x115402381530966 0xb624e80390222 0xdd4018c51b0141 0x1c25b85b9059a) (w 0xb40df8465032e 0x10f424e833b095e 0xda40a780ff02a2 0xb601c81530966))) (q (q (w 0xdd4037851b081d 0x124c00385b901ca 0x1bc207404b81fe 0x11c17e809101c2) (w 0x6fc0b1836900a7 0x168c25b40a188ca 0x384158856500de 0x16e403080b7038a)) (q (w 0x53c0a9834f0296 0x2441d881a880c3 0x18407280e300de 0x11940df80a10a36) (w 0x54401c80470096 0x54c2598369029e 0x124c01684b502c6 0x146c1b2402d893a)))) (q (q (q (w 0x84166803080c3 0x12b40cb83f30a8e 0x115407980f908ca 0x10f4016849d0222) (w 0xda40a780ff02a2 0x8618981530966 0x1154079804b08c9 0x12d40b18195087a)) (q (w 0x12cc07f83690042 0x11c0a98151029e 0xb401c849d0926 0xb60f684aa8043) (w 0x1342018c07906e5 0x684207403983a2 0x7fc12c404b808e 0x2de13584aa8143))) (q (q (w 0xbf420380910a0d 0x41e02383970af2 0x13aa01cc51f0071 0x91406740a5814a) (w 0x4a602384008223 0x38c13580130aed 0x4be048809b01c2 0xb120a5c17f06b1)) (q (w 0x11c2db845501f2 0x52c138843d043a 0x53c07f851f095a 0x12dc0a984b302a2) (w 0xbb410c83d28297 0x146c02384b306ae 0xdb40a5817f0af6 0x53c25980ff087a)))))) (q (q (q (q (q (w 0x12e424e815302a2 0x13d2010c4b70042 0xbf2010c021029e 0xd941db81610696) (w 0xadc167414b808e 0xdcc1bb837907d2 0xfac08c8000829f 0xad40d3810900aa)) (q (w 0x58c065823f0252 0x54e02384b50722 0x146a0e2c33b095d 0x15120e3c21f04fa) (w 0x56421e41db8216 0x7fe08583f283db 0x83618980470292 0x69406d8079029d))) (q (q (w 0x52c0c1804702be 0xedc21683830216 0x11c21482df06ca 0x52e1f981150232) (w 0x12242498041041a 0x147c1b283ab096e 0x11c25c84ad06d6 0x5120a7c2d70626)) (q (w 0x84244849d008e 0x8660818182834b 0x1dc03c837306f2 0x4640d1819f01b6) (w 0x6f40dc8041034a 0x842448493029e 0xedc1d5842d0706 0x12b41b5851f06ca)))) (q (q (q (w 0x53e24e80470972 0x12c402380410a05 0x8ee0238142834b 0x58427542458236) (w 0x69204ec047013a 0xeac0108489029e 0x12e4256836b06ca 0x53e24e80470a3e)) (q (w 0x6960a480d30311 0x69408481030a79 0x13ac0d3809f037a 0xedc1d585ab013a) (w 0x2760238365070a 0x11c0ea8271020d 0xdec08180ca813f 0x6e416082b507d6))) (q (q (w 0xd941db82d7013e 0x58c04e8115008e 0x46c258409f88ea 0x58c04e809f020f) (w 0x53c25a82670722 0x11c25b84290812 0x127401084890926 0x12b41b5851f08ea)) (q (w 0x42c2a1414f8972 0x66422a41a58292 0x10b41c18041052e 0x147c256836b029e) (w 0x842448493008e 0x53e23a849d0972 0x1224135c4f907e5 0xd941d584930626))))) (q (q (q (q (w 0x8425c84b706ce 0x9e6290849d008e 0xd9c08d83130295 0xc20a5c4930082) (w 0x5040c4403180ee 0x8641bc803101b6 0xedc0a581b9033e 0x11c21683650706)) (q (w 0x4641b380970926 0x12dc13c8521022a 0x53c23a84b90912 0x11a20a5c49d0042) (w 0x45408c81090206 0xa5e0cc807484f3 0x2720a5c3350295 0x11d425c83670a42))) (q (q (w 0x69204ec4b502c6 0x124c02383bf0a3a 0x11c04b81ad0082 0x12dc249816308ea) (w 0x27624984b5013a 0x10a404f84090721 0x12e41b384b5008e 0x36a04fc52104ce)) (q (w 0xa5c11f41a5852e 0xe342878493008e 0x12d40238097034a 0x124c04f84b70082) (w 0x11d404e811b0962 0x53c0a585210912 0x11a204ec021093a 0x424081825d0036)))) (q (q (q (w 0x11941ba81430956 0x6b40d581bf037a 0xf64106803507ce 0xeac2bc8513085a) (w 0x12b41b5851f06ca 0x7fc0a3401b808e 0xd941d583130926 0x12e4256836b0a3e)) (q (w 0x84244849d008e 0x3940378186813f 0x27c01a81410297 0x11c1b283b70036) (w 0x127401084890926 0x12b41b5851f013a 0x42403d401b8972 0xde41c58143081e))) (q (q (w 0x144c2d581a7037a 0x11c1b283ab0af2 0x9c413980b680f7 0x16403d81a303aa) (w 0xedc10c80d10122 0x12b41b5851f06ca 0x1ee116804702c6 0xde41ca82c10569)) (q (w 0x4a408d81150372 0x86408e807b09d6 0xedc2058391062e 0xd941c38513080e) (w 0x12d413381630af2 0x124c02384b70036 0x27424e80210912 0x12e4256836b0a3e))))))) (q (q (q (q (q (q (w 0x27e0ab84f480f7 0x2de023811b0ad5 0x12bc085858906c9 0x244070833700de) (w 0xdac25a8163008e 0x147c17e851f095a 0x12d40b184ad06d6 0x10f407c81dc823b)) (q (w 0x66407f845502aa 0x47404f84b3032e 0x1274256807b0036 0x12e401084890926) (w 0x1394243401b813a 0xc4c1f9810b008e 0x38c070803500de 0xd40a3407b8122))) (q (q (w 0xd40a5411d81c6 0x9e40a380470283 0x144c1d583b70356 0x11c2bc836505fa) (w 0x27403d84b706ce 0x124c01084890972 0x69628d814f893a 0x147428781410aad)) (q (w 0x11c0d583bf077a 0x11c2b041418216 0x40e182ce83bb 0xfc4000c16108d2) (w 0x241d984ef0016 0x1740a5806f0176 0x17602380e501c6 0x121a0a5c0230a81)))) (q (q (q (w 0x2c0a580e100de 0x143c16f81a90002 0x51c1d283a70a26 0x46408a805d006a) (w 0x12bc08581a50282 0xc4c02382d70676 0x122404e807b096e 0x53c24e84930042)) (q (w 0xefc28e826a80bb 0x174258811b0356 0x1274249804700f6 0x84244809d0626) (w 0x38c01a853a80bb 0x11c04881a30342 0x384056851a80f7 0x10ac0c3806f0283))) (q (q (w 0x52e1d3851d0a1e 0x60c1ba83b700c1 0x50c0a3819f006a 0xcec257810b0296) (w 0x11942498489008e 0x12dc1b3805d037e 0x8404e849d0972 0x147427c405d866a)) (q (w 0x18602381a7077e 0xbf408ec0910239 0x6220a7c10b008e 0x144c28781290a5e) (w 0xd020d1c3a5074e 0x4740ee41a5857e 0x47625a8163008e 0x144c20383b702a5))))) (q (q (q (q (w 0x11c05b857906ca 0x12e41b384b502c6 0x28c016846482a7 0x13ca016c0910132) (w 0xb41bb83e9056a 0xd4037854f0232 0x58c04880e301c2 0x9c42a982aa8133)) (q (w 0xee4273841b0452 0x26409480a3877a 0x69a0d4c367096a 0x58c023811b0146) (w 0x68c08e40a386ce 0x47625a8163008e 0x47408481a902a5 0x124c25a81a50146))) (q (q (w 0x28e25b82670972 0xd41b283750a35 0x52c0658147076e 0x12ca08ec0470216) (w 0xdec14282d3043e 0x93c1f582ab055e 0xd241a3811b056a 0x101c20581ad0722)) (q (w 0x1ec1d783ad0a26 0x6f40b180470196 0x6fc232811d0372 0x12e425a836704ce) (w 0x103c29784ea80f7 0xcbc1c882b50236 0xd9c25a8163008e 0xf9c20841538972)))) (q (q (q (w 0xad428e811b0a06 0x1bc0c284f30766 0xdec1f581530282 0x119408e807b0206) (w 0x28c0df81bd0372 0x11c25b836704ce 0x124c25a81630972 0x11c1d4814e80f7)) (q (w 0xabc0e383f48147 0xb940fd82570556 0x58c02381a2823b 0x28c089811c8283) (w 0x42c12284b100c2 0xda404f84b280c3 0x42c15d814100c2 0x12d40b184b9057e))) (q (q (w 0x122402e807b0926 0x8404e801b093a 0x17403d83430a8a 0x27400d849d0912) (w 0x52c2d340618042 0xda421e81db008e 0x27c07f84b302aa 0x1840df8465032e)) (q (w 0x6c02e807b0686 0x124c24e84b9013a 0x29200dc0210912 0x15c11883770232) (w 0x101c18a83190646 0x1761cf80470af2 0x1bc06980dd08e9 0x8ea030c0350122)))))) (q (q (q (q (q (w 0x340a3407b8216 0x46408a8001030e 0x6085804700f6 0x3608580470305) (w 0x91400681630001 0x10a41d583b705be 0x36023810b06ca 0xc5203dc36f038a)) (q (w 0xfa407d82b5064a 0xddc02a840e813b 0x4540658109013a 0x2dc0d382190232) (w 0x1ec25a81630252 0xd942898407076e 0x1274023800d0af2 0x147c01084890926))) (q (q (w 0x15625684b706de 0x12cc07f82f70b2d 0x55c259407b859a 0x1ee166807b0147) (w 0xbaa052c0410911 0x184258811304ea 0x4a405b81a70312 0xcd425a82bb02c6)) (q (w 0xd941e88513076e 0xafc085842d0af2 0x12cc1b88493008e 0x147c24e85450482) (w 0x15401084890686 0xdda02ac4ad0036 0x50a01ec03f007a 0x50a01fc047022a)))) (q (q (q (w 0x60c0858047033e 0xdbc1b283ab076e 0x12b428f8047096e 0x15424e83350216) (w 0x2de01084890926 0x34e1b283b70195 0x37602384b706de 0x904259837101a5)) (q (w 0x42c05b84b501ba 0x1224249849d008e 0x12b428f801b0042 0x2dc06e83f2816f) (w 0x1274249851f095a 0xeac030814481a7 0x11c0b184eb06ca 0x58c275804b06de))) (q (q (w 0x12e25a836f008e 0xc5c1f5832506f5 0x27402e8057056a 0x15e0238579080e) (w 0x45404e8377081e 0x58c025811b0232 0x42408181c5096a 0xdbc2bc840701a6)) (q (w 0x124c24e8047096e 0x12b428f80210912 0x12bc19b80b700aa 0x38423a404b816e) (w 0x1d423a405580de 0x24404b805480bb 0x144c28781ab030e 0x15602383a5074e))))) (q (q (q (q (w 0x36249800d07e5 0xbdc0ab859701fd 0xeb41f6800080c3 0xaba000c1630746) (w 0xc2c2ac8213049e 0x41fd840b016f 0x12c403084b300f6 0x341f98163096a)) (q (w 0x912000c49302c6 0x7fc006c11b00aa 0x624981630002 0x3402ac10b0389) (w 0xdb425980610962 0x124c0b184b50002 0x3602382a88003 0x12cc1b6807b016d))) (q (q (w 0x12d41f9807b80c2 0x34202841506ca 0x184259836d03fe 0x3625a8493008e) (w 0xd6418e80650465 0x3fc16680a280cb 0x19418f832d068e 0xae41bf806f01c2)) (q (w 0xd9429083f30676 0x12d424982a9082a 0x3425a804700aa 0x124c0b18001033e) (w 0xf0c0e040b782ba 0xfc0a480d5007a 0xecc1da851d0706 0x11c22a8075030e)))) (q (q (q (w 0x16140c3403d8926 0xe9c196850f00ca 0xcec15c81430336 0x124c023803d08ea) (w 0x12cc0ff8421069e 0x3405b835f06da 0x12dc00081a1033e 0x12d40b0815f02ba)) (q (w 0x122424e849302c6 0x6025801b0042 0x124c02380550305 0x50c03d8106801b) (w 0x102c1b283f30216 0xeb41db83810a3a 0x124c023800d0766 0xbfc257400d8626))) (q (q (w 0x184258811b0676 0x11c006836d0966 0x84244849d0926 0x425b804b0036) (w 0xddc085809c801b 0x46408a82190306 0xedc03c80770236 0xd9420784eb080e)) (q (w 0xde201ec0470af2 0x46408a81770062 0x1040ab814501fe 0xac42ae4031830a) (w 0x12c417b855b06ae 0x101c0d681130236 0xc201fc0470a26 0xfc1d283af0432))))))))) (q (q (q (q (q (q (q (q (w 0x148401e836d0966 0x124c0238475012e 0x26a018c4b5096e 0x146a01ec12f04fe) (w 0x38c291834d0af6 0xd940a3803501ca 0x60c1d983b70a3a 0x1562448493008e)) (q (w 0xab415580a106b5 0xddc04e406184fe 0x140c08c811500ae 0x38401a809109d6) (w 0x101c1d5806f01ca 0x146c2bc8365081e 0x12d425b804700c2 0x15e08181090216))) (q (q (w 0x38401a80910aa9 0x143c0c2806f01ca 0x124c02381a7077a 0xdda030c031096a) (w 0x10240c2809d00e2 0xc9407d40658a1e 0x4a4016809906ee 0x46408a8065077a)) (q (w 0x11c02980610236 0xc425a84b70926 0x1c42d2402d88aa 0x146c023840f09d6) (w 0x119401e81bb01f6 0x5fc2bd83590516 0xb425d80ff02ee 0x424081805708aa)))) (q (q (q (w 0xc424980550216 0xe94148402d8912 0xf40ef803f0962 0x5fc1ac828b0a2e) (w 0x56407f843d032a 0xb41b684b302ae 0x12dc24480470062 0x1274000800d096a)) (q (w 0x6025801b0042 0x1394065400d866a 0x10f401d81db008e 0xd0c0cb80ff02aa) (w 0x400684b50926 0x60108489093a 0xb2a006c11b001d 0x92c199400f8566))) (q (q (w 0x824184401b819e 0xb608d82d48043 0x4018c18f03c1 0xfe10e84dc807b) (w 0x12e10b82150889 0x10fa029c093039d 0x2ba02ac44b04e6 0x1406140578162)) (q (w 0x154426b40058006 0x196179830a80c3 0x1c626c82730979 0x13203ac0fd0405) (w 0x10f2026c3930712 0x10ca03bc45501f2 0x1e6164844d01f2 0x1ee21e836108e9))))) (q (q (q (q (w 0x24e26d810d09ad 0x118204bc03b087d 0x15407c845704e6 0xa7c0e8804b0846) (w 0x26e05581b48133 0x25e1328097041d 0x324066824900d5 0x1c403384be80d7)) (q (w 0x19e1a7827300aa 0x9dc038c0fd0529 0x19c01f409d8482 0xfe15382a300aa) (w 0x15621e8037018d 0x12cc25782670455 0x12dc0e8857e80cf 0x60419c85490972))) (q (q (w 0x226044806d053e 0x135c030800f09b5 0x12a427084df09a6 0x94c19c84b6801f) (w 0x2860b4820680c3 0x110c222827b0689 0xe1c29b40af8892 0x22419e809c8163)) (q (w 0x2de2c982028113 0x128425282210875 0x1b41a840c38952 0x11d404480ef00c2) (w 0x22609c815a80c3 0xe2032c0650611 0x1174190806d053e 0x64422f8461067a)))) (q (q (q (w 0xf4a065c19300c2 0x11c422d82ed043a 0x64c036833d013a 0x1840c880cb031e) (w 0x2740aa8430813b 0x1840c7819101fe 0x10cc10e846a80c3 0x12c04c84f0813b)) (q (w 0x13c42c1809c8133 0x112c2c784dc813b 0x274065c4dd0526 0x33605d80e2813b) (w 0x114a067c0850a4d 0x74404e40c38186 0x1aa04ec079053e 0x2405480e3003e))) (q (q (w 0x2b404c401f851e 0x27400f808501c2 0x74409580c3008e 0x63c030829f067e) (w 0x63c0f081930322 0xce09d8032803f 0x140a04cc0470359 0x904038409d808e)) (q (w 0x1e07e800680e3 0xb2017c36d005d 0x3e40c5402d808e 0x34e0e683628187) (w 0x13a206ac1c90a51 0xdc42c740dd86de 0x3f614e84fc81f7 0x192026c0ed0099)))))) (q (q (q (q (q (w 0xa64194406586ce 0x34e14d80d2820f 0x3fa060c0270181 0x874049410d8a66) (w 0x87405740938892 0xc2c16684ce815f 0xe0404980af03ee 0x32c1ef84e707c2)) (q (w 0x38402180828127 0x33c29580cf01c6 0x4c1ed80828087 0x22041c0e301c2) (w 0x3842c880130182 0x24a009c0bd01c6 0x53401f84b3067e 0xfe14f81d100f2))) (q (q (w 0xa3c035813702b5 0x24e0c8818f0156 0x64c095813d007e 0x18400f80130322) (w 0xfe00f80610086 0xbec18281e903ad 0x7ac09282e705da 0x4400a809701fe)) (q (w 0x39402580190966 0xf2c1ea8381049a 0xf8411b8069010a 0x24405a852b07ba) (w 0x53414680830546 0x4ac09e809300f2 0xa7c0c881d104be 0x4c0c9818f0662)))) (q (q (q (w 0x4600f803f00c2 0x1840088043003d 0x4e407f4011867a 0x3fa00ac0a108e2) (w 0x25407f4019826a 0x4f40c98015031e 0xb4c28a40158022 0x30c09882f105a2)) (q (w 0x114c07f846d01f6 0x129425384a90876 0x3fa00fc0470946 0x6c1ae403f8a32) (w 0x1604138803e8037 0xa7c0e881e1003e 0x10ec07c8452803f 0x9c402582a0807f))) (q (q (w 0x11c1c383dd0036 0x56c0448137007e 0x74400f803d00f2 0xa7c09e818f0322) (w 0x9da00ac0150022 0x4ac00880150116 0x19a008c33d0672 0x5625b806d067e)) (q (w 0x1cc10d805300f5 0xd9402a804d0726 0x12cc1288255006e 0x11542328475087a) (w 0x5603684b7002a 0xacc16d813f0585 0xfec1f68425070e 0x130a00dc2ef005e))))) (q (q (q (q (w 0x44256401f867e 0x6e166801a805f 0xbc2b9809303a5 0x98201bc13d0026) (w 0x89c01fc2af08de 0xde0c880368087 0x12c2021c5730085 0x12e425784b30036)) (q (w 0x12e05c80428037 0x3a026c0bf04c5 0xdc007c13d0036 0x12e0c8804a8037) (w 0x1ac05481f305cd 0x56c04481370266 0x15cc00d804b051e 0x63c09e802f0322))) (q (q (w 0x3842c885a08037 0xb9c13481f101c6 0x12e0ad80890266 0x14e0ea80470939) (w 0x3c021804b0ae9 0x4f401781910036 0xc419f84b5006e 0x6e1c08064801f)) (q (w 0x14a007c12b001d 0x5bc0d7402f809a 0x93c13384d0806f 0x2e4113404b855e) (w 0x444155404d8ae6 0xe6c0904053850a 0x43c00e82d9073a 0x9c40a28147012e)))) (q (q (q (w 0x14c0eb8575050e 0x1ac04880570016 0xb4c166804d006e 0x12c109830b0612) (w 0x4c409b8133096e 0x6740c0813d02b6 0xf5c1fd818f0ae6 0x10ac1e7851d0af2)) (q (w 0x12b403683870966 0x63c0f08011001e 0x84c032400b8322 0x12ac07680d2803b) (w 0x115423a843d093a 0x2c0c780ff02aa 0x3c036842d0706 0x96c227400b8322))) (q (q (w 0x11d40748464806f 0x6d40598015006e 0x2c09e815b0266 0x2e0c88031001e) (w 0x744190822b003d 0x4426584cd098e 0x6e400e401580da 0x115424e82af04a2)) (q (w 0x12e40178263049e 0x1b41c383fb0966 0x3c0058015096e 0xce40958191096a) (w 0xbe400c810c8017 0x32007c47102e2 0xc9428e82d3059a 0xe421580b1098a))))))) (q (q (q (q (q (q (w 0x74402381310116 0x1324263849f01fe 0x90c1ac400d8996 0xccc05b40158556) (w 0x5407f808b0506 0x6040088191001a 0x1064005818f001e 0x2e19e8339031e)) (q (w 0x2e00582050911 0xaa006c1f903e5 0x15d40218157061e 0xc2718269055a) (w 0x1242b380cf0672 0x147c04280e50322 0x4140b380988007 0xe940dd81b70a26))) (q (q (w 0x153404e802d03de 0x1194105811b0566 0x12c42a484af093a 0xd402484890006) (w 0x60404880ad01ca 0x214070833f010a 0x146c290833d0026 0x9b413e82348007)) (q (w 0x1482007c51f04de 0x334290401183ca 0x4e00180110012 0x2ec0098027001d) (w 0xcf400180110012 0x17a001c51b0a42 0x4290800f817a 0x1372001c51b0006)))) (q (q (q (w 0x136a008c36d06ce 0xf1a009c36706d2 0xaba00ac1070006 0x4427040198446) (w 0x13ec2d640118026 0x7600184288027 0x7e001852501b1 0x36a013c00301ad)) (q (w 0xc132402b8006 0xbe001820e805b 0x31a01bc0030421 0xc13140398006) (w 0x11e001840e8087 0x10b2024c00306c9 0xc215404b8006 0x14e00180dc809b))) (q (q (w 0xb7202ac00306a5 0xc06a40618006 0xe001800a80cf 0x512005c04f0191) (w 0x5d2017c02f083e 0x159c11e404f848e 0x642ca4069863a 0x39405a85108033)) (q (w 0xa1c013406b81c2 0x3cc08f402788ea 0x84c11c801a80e7 0x2e401f81d7009a) (w 0x12e42b984b706da 0x2402280508037 0x145c05a803303ce 0xd640d983db03fa))))) (q (q (q (q (w 0x12cc00d83570032 0x6540bb801702b2 0xc40cb817f02f2 0x2a00cc03d001e) (w 0x5f400c859d0156 0xe3c015400b807a 0x91c0898041028a 0x11d402e85390122)) (q (w 0x54424480170016 0x2e018803d032a 0x119423a80ab0a71 0x2c25680f501de) (w 0x3fc01e819508aa 0x1f41be400b82aa 0x3dc23280f108ea 0x2c2568077087a))) (q (q (w 0x6e0da80008033 0x2401180250102 0x3c423a80a70032 0x1dc21e80f708ca) (w 0x200cc00b095a 0x1fc07080ab0322 0x119423a80190047 0x12b407b807701e2)) (q (w 0x23200cc00b087a 0x96414482ad0402 0x11a012c0c50032 0x14047806f0a6a) (w 0x44249801b00b6 0x4cc0c8819903c6 0x1434140828b02ae 0x9415782ab01fe)))) (q (q (q (w 0x16dc0ca848900da 0x712002c0190046 0x12cc1b6817500ce 0x12dc07f84c102ae) (w 0x42498199032a 0x39424480350322 0x3ac23a807f0b62 0x2c21e800508ca)) (q (w 0x2ac18d859c800b 0x3fc1b680a28023 0x63c0c984b70006 0x11d400880010007) (w 0x1154079846501da 0x16005843d000a 0x3fc260832b02e9 0x12dc25c8011832e))) (q (q (w 0x66000836d06d2 0x3b4232809b08e9 0x65c22a84c101e6 0x4005843d0332) (w 0x118c004401b8006 0x2600080050922 0x3ac23280570369 0x66c260800908ea)) (q (w 0x4002800b087a 0x21a004c01b0006 0x15c23a80e1000e 0x1cc22a846501da) (w 0x2c21e8009032a 0x160018001000a 0x1e02a81550879 0x12aa004c0550971)))))) (q (q (q (q (q (w 0x2e048856f002a 0x56027813508e1 0xa1c1b682cd0025 0x6642c684b7087a) (w 0x4c02e801e8027 0x1419d84af0216 0x34424484670926 0xdb405280388027)) (q (w 0x1742338005096e 0x65c260401b81a2 0x4009804f0036 0x65400a85088037) (w 0x4009801b0332 0x12c400682e88027 0x6c41ab800b02d6 0xcec099813904e2))) (q (q (w 0x14641ed805f06da 0x142425b8015001e 0x42338199032a 0x8ca005c01308ea) (w 0xd6403a80b505c2 0x1664123817f0a72 0x4181819b02f2 0xe040108144801b)) (q (w 0xf64026802d0756 0x9c4255804b0092 0xbb41ac8091017a 0x13042cc817f0a72) (w 0xdb4006804f0226 0x11d40058467096e 0x4424480010026 0xedc024400b8002)))) (q (q (q (w 0x119c030400d8306 0x2c25c83690912 0x10f401d8066801f 0x13a008c48902aa) (w 0x124c00884af0676 0x400584b906d2 0x44c00740118a12 0x130402740118022)) (q (w 0x4408584af0676 0x42448493032a 0x5dc21380648023 0x93c0c682510336) (w 0x4422a83430086 0xcec0268381096a 0x12e41b48467095e 0x1c25840118016))) (q (q (w 0x12dc0cb80ff024a 0x12bc19d804f0022 0x122423384930216 0x1e000800b0972) (w 0x574006400f801e 0xda423384930362 0x1c000800b0972 0x1aa003c00f0226)) (q (w 0x48c284400b81ce 0x1bc005805d0362 0x40c1818702ba 0x7428780070926) (w 0x3600b80008017 0x400c80170015 0x640e580fc8017 0x10f42dc809108ea))))) (q (q (q (q (w 0x13dc0a8859b00c6 0x1c2498005024e 0x2e00581010002 0x54420180090879) (w 0x2c00684b10606 0x11c2003c0070002 0x1c06f40098b32 0x3616383108017)) (q (w 0xaf417b82410011 0x12ca004c0070966 0x3615d8007001a 0x415e82e1009d) (w 0x6540e88052801f 0x461a18005095a 0x12c1d583d1005d 0x89421e803b0092))) (q (q (w 0x99c1b380110426 0x342a282130972 0x2c2448467001e 0xafc15e80070966) (w 0x3fa004c0090576 0xaf40048175024a 0x15b425740098002 0x24405e8026801b)) (q (w 0xec0f6400f800a 0xeac009c1450023 0x1c25981130092 0x56005848908ce) (w 0x7640a380670019 0x7ac1868011006e 0xf4400a82eb05ca 0x124c024804b0756)))) (q (q (q (w 0x2423380070966 0x9a004c00b0912 0x8bc02c84ab0ade 0xcdc0b284b70a96) (w 0x40c08484af022e 0xec0bb814700ce 0x4c21e80ff0226 0x14000815702b2)) (q (w 0x12d400384b30926 0x102402483930756 0x2c2448467003a 0x1600484b10972) (w 0x3c13881070955 0x5ec0da83590122 0x56400980ff0226 0x12cc000800500e2))) (q (q (w 0xe4c1d584b1000e 0x2402583d90092 0x16005848908ce 0x261b3809f096d) (w 0x91c29c82f70799 0x12e4038800b0b32 0x1c25980010012 0x12e403880ff000a)) (q (w 0x1c25980050012 0x3600380a2800b 0x4b4034817303e9 0xd5c1ac802905ee) (w 0x5b419681b10366 0x12cc120800d01fe 0x360008005000e 0x44c1f9810b00c1)))))))) (q (w 0x55c07f816d0362 0x2400283130926 0x1c259800d0972 0x2c24484670002) (w 0x6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1359466 : (runProg 5 (evenMask 217) (s1359466,get4 s1359466 0) p1359466).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h43 h55 h59 h61 h80 h94 h95 h96 h107 h123 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u92 := (R (R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1656 u80 80) u94 94) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3995 u43 43) u107 107)
  have u81 := (R (R Z3996 u43 43) u107 107)
  have u33 := (R (R Z4081 u43 43) u107 107)
  have u97 := (R (R Z4082 u43 43) u107 107)
  have u50 := (R (R Z4116 u43 43) u107 107)
  have u114 := (R (R Z4117 u43 43) u107 107)
  have u84 := (R u92 (R u88 (R u82 Z1007 82) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have good : Claims4 f s1359466 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u98 Z1944 98),Z3830,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z544,Z2359,Z3979,Z544⟩,⟨Z917,(R Z2805 u114 114),Z917,Z917⟩,⟨Z1341,Z3335,Z1341,Z1341⟩⟩,⟨⟨(R u65 Z225 65),Z2054,Z3877,(R u65 Z225 65)⟩,⟨Z634,Z2456,Z4059,Z634⟩,⟨(R Z1048 u17 17),Z2966,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z1453,Z3525,Z1453,Z1453⟩⟩,⟨⟨(R u39 Z320 39),(R u98 Z2154 98),Z3909,(R u39 Z320 39)⟩,⟨Z664,Z2598,Z4132,Z664⟩,⟨Z1141,(R u123 (R Z3068 u107 107) 123),Z1141,Z1141⟩,⟨(R Z1526 u32 32),Z3596,(R Z1526 u32 32),(R Z1526 u32 32)⟩⟩,⟨⟨(R u65 Z447 65),(R Z2273 u107 107),Z3939,(R u65 Z447 65)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2733,Z4167,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨Z1247,(R u63 Z3236 63),Z1247,Z1247⟩,⟨(R u98 Z1837 98),Z3761,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u39 Z1962 39),Z3837,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z565,Z2370,(R (R Z4023 u43 43) u107 107),Z565⟩,⟨Z934,(R (R Z2883 u24 24) u55 55),Z934,Z934⟩,⟨(R Z1367 u59 59),Z3399,(R Z1367 u59 59),(R Z1367 u59 59)⟩⟩,⟨⟨(R u65 Z237 65),(R Z2061 u103 103),Z3883,(R u65 Z237 65)⟩,⟨Z646,Z2461,Z4063,Z646⟩,⟨Z1065,Z2978,Z1065,Z1065⟩,⟨(R Z1470 u61 61),Z3540,(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩,⟨⟨Z343,(R u98 Z2161 98),Z3916,Z343⟩,⟨(R (R Z718 u80 80) u94 94),(R Z2643 u119 119),Z4138,(R (R Z718 u80 80) u94 94)⟩,⟨(R Z1155 u55 55),(R (R Z3094 u28 28) u59 59),(R Z1155 u55 55),(R Z1155 u55 55)⟩,⟨(R u63 Z1571 63),Z3641,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨(R Z506 u66 66),Z2311,Z3952,(R Z506 u66 66)⟩,⟨Z778,(R Z2751 u125 125),Z778,Z778⟩,⟨Z1262,(R u63 Z3266 63),Z1262,Z1262⟩,⟨Z1850,Z3773,Z1850,Z1850⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R u39 Z1984 39) u55 55),Z3861,(R u65 Z115 65)⟩,⟨Z618,Z2380,Z4034,Z618⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z2906 u119 119) u128 128),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u96 (R u92 Z1426 92) 96),Z3465,(R u96 (R u92 Z1426 92) 96),(R u96 (R u92 Z1426 92) 96)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z2086 u33 33) u43 43),Z3895,(R Z296 u66 66)⟩,⟨Z652,Z2488,(R (R Z4119 u43 43) u107 107),Z652⟩,⟨Z1076,(R Z3013 u114 114),Z1076,Z1076⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z3575,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩⟩,⟨⟨(R Z401 u80 80),Z2239,Z3923,(R Z401 u80 80)⟩,⟨Z724,Z2664,Z4154,Z724⟩,⟨(R u96 (R u88 Z1216 88) 96),Z3197,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u98 Z1735 98),Z3686,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z515,Z2329,Z3964,Z515⟩,⟨Z786,Z2756,Z786,Z786⟩,⟨Z1274,(R u63 Z3272 63),Z1274,Z1274⟩,⟨Z1898,Z3789,Z1898,Z1898⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u39 Z2021 39),Z3868,(R u65 Z129 65)⟩,⟨Z624,(R u63 (R u39 Z2396 39) 63),Z4046,Z624⟩,⟨Z1037,(R (R Z2938 u59 59) u61 61),Z1037,Z1037⟩,⟨(R u96 (R u92 Z1439 92) 96),Z3496,(R u96 (R u92 Z1439 92) 96),(R u96 (R u92 Z1439 92) 96)⟩⟩,⟨⟨(R u39 Z309 39),Z2117,Z3901,(R u39 Z309 39)⟩,⟨Z658,(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z4123 u43 43) u107 107),Z658⟩,⟨(R u88 (R u82 Z1115 82) 88),(R u127 (R u123 Z3051 123) 127),(R u88 (R u82 Z1115 82) 88),(R u88 (R u82 Z1115 82) 88)⟩,⟨Z1507,Z3589,Z1507,Z1507⟩⟩,⟨⟨(R u1 Z424 1),Z2262,Z3935,(R u1 Z424 1)⟩,⟨Z749,Z2710,Z4161,Z749⟩,⟨(R u96 (R u88 Z1228 88) 96),(R (R (R Z3226 u94 94) u125 125) u128 128),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z1746,Z3739,Z1746,Z1746⟩⟩,⟨⟨Z529,Z2343,Z3975,Z529⟩,⟨Z795,Z2788,Z795,Z795⟩,⟨(R u92 (R u82 Z1316 82) 92),Z3327,(R u92 (R u82 Z1316 82) 92),(R u92 (R u82 Z1316 82) 92)⟩,⟨(R u98 Z1936 98),Z3806,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1948 98),Z3831,(R u65 Z24 65)⟩,⟨Z550,Z2367,Z3980,Z550⟩,⟨Z922,Z2859,Z922,Z922⟩,⟨(R (R Z1363 u28 28) u59 59),Z3337,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z231 65),Z2055,Z3880,(R u65 Z231 65)⟩,⟨Z637,Z2458,Z4060,Z637⟩,⟨Z1051,Z2968,Z1051,Z1051⟩,⟨Z1455,Z3536,Z1455,Z1455⟩⟩,⟨⟨Z328,(R u98 Z2157 98),Z3912,Z328⟩,⟨Z670,(R (R Z2616 u55 55) u59 59),Z4135,Z670⟩,⟨(R (R Z1151 u24 24) u55 55),Z3071,(R (R Z1151 u24 24) u55 55),(R (R Z1151 u24 24) u55 55)⟩,⟨(R u63 Z1566 63),Z3603,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z2274 u107 107),Z3944,(R u65 Z449 65)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R (R Z2747 u119 119) u125 125),(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨Z1248,(R u63 Z3246 63),Z1248,Z1248⟩,⟨(R u98 Z1838 98),Z3762,(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩⟩,⟨⟨⟨Z88,(R u39 Z1969 39),Z3858,Z88⟩,⟨Z574,Z2371,Z4028,Z574⟩,⟨Z935,(R (R Z2884 u24 24) u55 55),Z935,Z935⟩,⟨(R u123 (R u92 Z1371 92) 123),Z3422,(R u123 (R u92 Z1371 92) 123),(R u123 (R u92 Z1371 92) 123)⟩⟩,⟨⟨(R u65 Z239 65),(R Z2062 u103 103),Z3884,(R u65 Z239 65)⟩,⟨Z647,(R (R (R Z2484 u80 80) u111 111) u128 128),(R (R Z4114 u43 43) u107 107),Z647⟩,⟨(R Z1070 u81 81),Z2992,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R Z1471 u61 61),Z3543,(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩,⟨⟨(R Z377 u24 24),(R u98 Z2163 98),Z3917,(R Z377 u24 24)⟩,⟨(R (R Z720 u80 80) u94 94),Z2647,Z4139,(R (R Z720 u80 80) u94 94)⟩,⟨(R u88 Z1158 88),(R (R Z3096 u28 28) u59 59),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u63 Z1572 63),Z3680,(R u63 Z1572 63),(R u63 Z1572 63)⟩⟩,⟨⟨(R Z509 u66 66),(R (R Z2325 u111 111) u125 125),Z3957,(R Z509 u66 66)⟩,⟨Z779,(R (R Z2752 u119 119) u125 125),Z779,Z779⟩,⟨Z1267,(R u63 Z3267 63),Z1267,Z1267⟩,⟨Z1852,Z3774,Z1852,Z1852⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2011,Z3862,(R u65 Z125 65)⟩,⟨Z619,(R u63 Z2385 63),(R (R Z4039 u43 43) u107 107),Z619⟩,⟨Z1023,Z2912,Z1023,Z1023⟩,⟨(R u96 (R u92 Z1427 92) 96),Z3467,(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z2112 u97 97) u107 107),Z3896,(R Z298 u66 66)⟩,⟨Z654,Z2499,(R (R Z4120 u43 43) u107 107),Z654⟩,⟨(R u88 (R u82 Z1103 82) 88),(R Z3015 u114 114),(R u88 (R u82 Z1103 82) 88),(R u88 (R u82 Z1103 82) 88)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z3577,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩⟩,⟨⟨Z406,Z2242,Z3924,Z406⟩,⟨Z735,Z2665,Z4156,Z735⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z3198 u61 61),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u98 Z1736 98),Z3704,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z517,Z2332,Z3965,Z517⟩,⟨Z788,Z2767,Z788,Z788⟩,⟨Z1280,Z3317,Z1280,Z1280⟩,⟨(R (R Z1900 u97 97) u103 103),Z3801,(R (R Z1900 u97 97) u103 103),(R (R Z1900 u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z2027,Z3873,(R u1 Z207 1)⟩,⟨Z628,(R u63 Z2398 63),Z4049,Z628⟩,⟨Z1038,Z2947,Z1038,Z1038⟩,⟨(R u92 (R Z1444 u84 84) 92),Z3498,(R u92 (R Z1444 u84 84) 92),(R u92 (R Z1444 u84 84) 92)⟩⟩,⟨⟨(R u39 Z310 39),(R u34 Z2128 34),Z3902,(R u39 Z310 39)⟩,⟨Z659,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4124,Z659⟩,⟨(R u82 Z1121 82),(R u127 (R u123 Z3055 123) 127),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1508,Z3591,Z1508,Z1508⟩⟩,⟨⟨(R u65 Z437 65),Z2266,Z3936,(R u65 Z437 65)⟩,⟨Z750,(R (R Z2722 u55 55) u61 61),Z4163,Z750⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R (R Z3227 u94 94) u125 125) u128 128),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R u39 Z1765 39),Z3756,(R u39 Z1765 39),(R u39 Z1765 39)⟩⟩,⟨⟨(R Z534 u43 43),Z2345,Z3976,(R Z534 u43 43)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2789,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1323 82),Z3328,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u98 Z1937 98),Z3826,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1949 98),Z3832,(R u65 Z25 65)⟩,⟨Z555,Z2368,Z4017,Z555⟩,⟨Z924,(R Z2880 u55 55),Z924,Z924⟩,⟨(R (R Z1364 u28 28) u59 59),Z3339,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z232 65),Z2057,Z3881,(R u65 Z232 65)⟩,⟨Z638,Z2459,Z4061,Z638⟩,⟨Z1058,Z2969,Z1058,Z1058⟩,⟨Z1464,Z3538,Z1464,Z1464⟩⟩,⟨⟨Z331,(R u98 Z2158 98),Z3914,Z331⟩,⟨Z671,(R (R Z2620 u55 55) u59 59),Z4136,Z671⟩,⟨(R (R Z1153 u24 24) u55 55),(R Z3092 u59 59),(R (R Z1153 u24 24) u55 55),(R (R Z1153 u24 24) u55 55)⟩,⟨(R u63 Z1568 63),Z3613,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z2300 u61 61),(R (R Z3950 u43 43) u107 107),(R u65 Z450 65)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R (R Z2748 u119 119) u125 125),(R (R (R Z775 u80 80) u95 95) u111 111),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨Z1251,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z1251,Z1251⟩,⟨(R u98 Z1839 98),Z3763,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R u39 Z1981 39) u55 55),Z3859,(R u1 Z99 1)⟩,⟨(R u92 Z607 92),Z2378,Z4030,(R u92 Z607 92)⟩,⟨Z936,(R u88 Z2898 88),Z936,Z936⟩,⟨(R u123 Z1387 123),Z3463,(R u123 Z1387 123),(R u123 Z1387 123)⟩⟩,⟨⟨Z249,Z2064,Z3885,Z249⟩,⟨Z648,(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R Z4115 u43 43) u107 107),Z648⟩,⟨(R Z1072 u81 81),Z2998,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R Z1473 u61 61),Z3572,(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩,⟨⟨(R Z378 u24 24),Z2166,Z3918,(R Z378 u24 24)⟩,⟨(R (R Z721 u80 80) u94 94),Z2652,Z4140,(R (R Z721 u80 80) u94 94)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u123 (R u92 Z3101 92) 123),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u63 Z1573 63),Z3682,(R u63 Z1573 63),(R u63 Z1573 63)⟩⟩,⟨⟨(R Z510 u66 66),(R (R Z2326 u111 111) u125 125),Z3960,(R Z510 u66 66)⟩,⟨Z782,Z2753,Z782,Z782⟩,⟨Z1268,(R u63 Z3269 63),Z1268,Z1268⟩,⟨(R u39 Z1866 39),Z3784,(R u39 Z1866 39),(R u39 Z1866 39)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u39 Z2019 39),Z3864,(R u65 Z127 65)⟩,⟨Z620,(R u63 (R u39 Z2390 39) 63),Z4040,Z620⟩,⟨Z1025,(R (R Z2934 u59 59) u61 61),Z1025,Z1025⟩,⟨(R u96 (R u92 Z1432 92) 96),Z3488,(R u96 (R u92 Z1432 92) 96),(R u96 (R u92 Z1432 92) 96)⟩⟩,⟨⟨Z300,(R (R Z2114 u97 97) u107 107),Z3897,Z300⟩,⟨Z656,(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z4121 u43 43) u107 107),Z656⟩,⟨(R u82 Z1109 82),(R u127 (R u123 Z3045 123) 127),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z3578,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z417 1),Z2243,(R (R Z3929 u43 43) u107 107),(R u1 Z417 1)⟩,⟨Z747,(R (R Z2699 u84 84) u114 114),Z4157,Z747⟩,⟨(R u96 (R u88 Z1222 88) 96),(R Z3200 u61 61),(R u96 (R u88 Z1222 88) 96),(R u96 (R u88 Z1222 88) 96)⟩,⟨(R u98 Z1739 98),Z3733,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z518,Z2333,(R (R Z3970 u43 43) u107 107),Z518⟩,⟨Z790,Z2768,Z790,Z790⟩,⟨(R Z1285 u81 81),Z3318,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R (R Z1901 u97 97) u103 103),Z3803,(R (R Z1901 u97 97) u103 103),(R (R Z1901 u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z2031,Z3874,(R u1 Z213 1)⟩,⟨Z630,(R u63 (R u39 Z2402 39) 63),(R (R Z4054 u43 43) u107 107),Z630⟩,⟨Z1039,(R Z2963 u125 125),Z1039,Z1039⟩,⟨Z1447,Z3500,Z1447,Z1447⟩⟩,⟨⟨Z314,(R u98 Z2145 98),(R (R Z3907 u43 43) u107 107),Z314⟩,⟨Z660,(R (R (R Z2539 u81 81) u97 97) u114 114),Z4128,Z660⟩,⟨Z1129,(R u127 (R u123 Z3057 123) 127),Z1129,Z1129⟩,⟨Z1509,Z3593,Z1509,Z1509⟩⟩,⟨⟨(R u65 Z443 65),Z2267,Z3937,(R u65 Z443 65)⟩,⟨(R (R Z771 u80 80) u95 95),(R (R Z2724 u55 55) u61 61),Z4164,(R (R Z771 u80 80) u95 95)⟩,⟨Z1235,(R (R Z3229 u94 94) u128 128),Z1235,Z1235⟩,⟨(R u34 Z1813 34),Z3758,(R u34 Z1813 34),(R u34 Z1813 34)⟩⟩,⟨⟨Z539,Z2356,Z3977,Z539⟩,⟨(R u82 Z910 82),Z2794,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u92 (R u82 Z1328 82) 92),Z3331,(R u92 (R u82 Z1328 82) 92),(R u92 (R u82 Z1328 82) 92)⟩,⟨(R u98 Z1942 98),Z3827,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u98 Z1950 98),Z3835,(R u65 Z28 65)⟩,⟨(R Z562 u107 107),Z2369,Z4018,(R Z562 u107 107)⟩,⟨Z926,(R (R Z2881 u24 24) u55 55),Z926,Z926⟩,⟨(R (R Z1366 u28 28) u59 59),Z3341,(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z233 65),(R Z2060 u103 103),Z3882,(R u65 Z233 65)⟩,⟨Z645,Z2460,Z4062,Z645⟩,⟨Z1064,Z2977,Z1064,Z1064⟩,⟨(R Z1469 u61 61),Z3539,(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩,⟨⟨Z340,(R u98 Z2160 98),Z3915,Z340⟩,⟨Z704,(R u123 Z2622 123),Z4137,Z704⟩,⟨(R (R Z1154 u24 24) u55 55),(R (R Z3093 u28 28) u59 59),(R (R Z1154 u24 24) u55 55),(R (R Z1154 u24 24) u55 55)⟩,⟨(R u63 Z1569 63),Z3620,(R u63 Z1569 63),(R u63 Z1569 63)⟩⟩,⟨⟨Z491,Z2309,Z3951,Z491⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2750 u119 119) u125 125),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨Z1254,(R u63 Z3265 63),Z1254,Z1254⟩,⟨(R u98 Z1840 98),Z3765,(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R u39 Z1982 39) u55 55),Z3860,(R u1 Z100 1)⟩,⟨(R Z613 u80 80),Z2379,Z4032,(R Z613 u80 80)⟩,⟨(R Z941 u17 17),(R u88 Z2901 88),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u96 (R u92 Z1421 92) 96),Z3464,(R u96 (R u92 Z1421 92) 96),(R u96 (R u92 Z1421 92) 96)⟩⟩,⟨⟨Z261,Z2083,Z3886,Z261⟩,⟨Z650,(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R Z4118 u43 43) u107 107),Z650⟩,⟨(R Z1074 u81 81),Z3004,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R (R Z1494 u94 94) u95 95),Z3574,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩⟩,⟨⟨(R u88 Z382 88),Z2223,Z3919,(R u88 Z382 88)⟩,⟨(R (R Z723 u80 80) u94 94),Z2656,Z4153,(R (R Z723 u80 80) u94 94)⟩,⟨(R u96 (R u88 Z1210 88) 96),Z3177,(R u96 (R u88 Z1210 88) 96),(R u96 (R u88 Z1210 88) 96)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3684,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨Z512,(R (R Z2328 u111 111) u125 125),Z3963,Z512⟩,⟨Z784,Z2755,Z784,Z784⟩,⟨Z1273,(R u63 Z3270 63),Z1273,Z1273⟩,⟨(R u39 Z1868 39),Z3787,(R u39 Z1868 39),(R u39 Z1868 39)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u39 Z2020 39),Z3866,(R u65 Z128 65)⟩,⟨Z621,(R u63 Z2392 63),Z4045,Z621⟩,⟨Z1027,(R (R Z2935 u59 59) u61 61),Z1027,Z1027⟩,⟨(R u96 (R u92 Z1433 92) 96),Z3495,(R u96 (R u92 Z1433 92) 96),(R u96 (R u92 Z1433 92) 96)⟩⟩,⟨⟨Z308,(R (R Z2116 u97 97) u107 107),Z3900,Z308⟩,⟨Z657,(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z4122 u43 43) u107 107),Z657⟩,⟨(R u88 (R u82 Z1114 82) 88),(R u127 (R u123 Z3049 123) 127),(R u88 (R u82 Z1114 82) 88),(R u88 (R u82 Z1114 82) 88)⟩,⟨Z1506,Z3579,Z1506,Z1506⟩⟩,⟨⟨(R u1 Z421 1),Z2261,Z3930,(R u1 Z421 1)⟩,⟨Z748,Z2700,Z4160,Z748⟩,⟨(R u96 (R u88 Z1223 88) 96),(R (R (R Z3225 u94 94) u125 125) u128 128),(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3735,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨Z524,Z2339,Z3972,Z524⟩,⟨Z792,Z2781,Z792,Z792⟩,⟨Z1288,Z3325,Z1288,Z1288⟩,⟨(R u98 Z1932 98),Z3805,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z2051,Z3875,(R u65 Z221 65)⟩,⟨Z632,Z2435,Z4056,Z632⟩,⟨(R Z1046 u17 17),Z2965,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1452,Z3519,Z1452,Z1452⟩⟩,⟨⟨Z317,(R u98 Z2148 98),Z3908,Z317⟩,⟨Z663,Z2594,Z4129,Z663⟩,⟨Z1140,(R u127 (R u123 Z3062 123) 127),Z1140,Z1140⟩,⟨Z1510,Z3594,Z1510,Z1510⟩⟩,⟨⟨(R u65 Z446 65),(R Z2272 u107 107),Z3938,(R u65 Z446 65)⟩,⟨(R (R Z772 u80 80) u111 111),(R (R Z2726 u55 55) u61 61),Z4165,(R (R Z772 u80 80) u111 111)⟩,⟨Z1236,(R u63 Z3235 63),Z1236,Z1236⟩,⟨(R u98 Z1836 98),Z3760,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z543,Z2358,Z3978,Z543⟩,⟨(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u84 84) u114 114),(R Z2802 u114 114),(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u84 84) u114 114),(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u84 84) u114 114)⟩,⟨(R u92 (R u82 Z1329 82) 92),Z3333,(R u92 (R u82 Z1329 82) 92),(R u92 (R u82 Z1329 82) 92)⟩,⟨(R u98 Z1943 98),Z3829,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1359466 ok1359466)
