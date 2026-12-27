import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2457765 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 126454307012636) (lf 90119) (lf 90119)) (lf 127005338443943) (lf 58829979639883) (lf 1990771)) (node (node (lf 6493974569610265067656) (lf 12214362166) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1369121227708629008) (lf 63228026200147) (lf 3408159)) (node (node (lf 84122774184073) (lf 15705350250) (lf 84122774184073) (lf 84122774184073)) (lf 101717107957911) (lf 12765570287955624935450) (lf 3490127)) (node (lf 18144022454287) (lf 1432179320012849182) (lf 1908965) (lf 3187075))) (node (node (node (lf 40134926082057) (lf 15369224222) (lf 40134926082057) (lf 40134926082057)) (lf 15637749927) (lf 6241755211) (lf 66528306159701)) (node (node (lf 12013723795) (lf 12483076154) (lf 12013723795) (lf 12013723795)) (lf 92487031301390908245950482) (lf 133605361377491) (lf 3309867)) (node (node (lf 32437673631771) (lf 15704457322) (lf 32437673631771) (lf 32437673631771)) (lf 11511025036863824265240) (lf 6241869853) (lf 3539291)) (node (lf 87421510402190) (lf 1745097) (lf 127008761233574) (lf 85771570872336))) (node (node (node (lf 112161729937549) (lf 14362001443) (lf 112161729937549) (lf 112161729937549)) (lf 837765199746654370) (lf 44535523106831) (lf 206716307046456)) (node (node (lf 1237015) (lf 983107) (lf 1237015) (lf 1237015)) (lf 8929061901273685835922) (lf 14832836821) (lf 3359035)) (node (lf 102815008792731) (lf 11584834534455804051498) (lf 778331) (lf 3457383)) (node (lf 10805829777) (lf 98530627489893313900199942) (lf 59930565173323) (lf 133050571571216))) (node (node (node (lf 113260302041231) (lf 1335420) (lf 113260302041231) (lf 113260302041231)) (lf 12684992653) (lf 5436465225) (lf 3293443)) (node (node (lf 118208171548823) (lf 128657222615126) (lf 118208171548823) (lf 118208171548823)) (lf 16443220149) (lf 118761685926086) (lf 3260741)) (node (lf 85837127663781805736280084) (lf 68723570860077) (lf 193520221159456) (lf 3482023)) (node (lf 1384611) (lf 14027399367) (lf 62129722712109) (lf 10201464856)))) (node (node (node (node (lf 1335443) (lf 10469965852) (lf 1335443) (lf 1335443)) (lf 1035923583082487970) (lf 99739700883462732043010058) (lf 1666395641519816786)) (node (node (lf 7674638256168252833928) (lf 12214640694) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318524493969) (lf 50033618214931) (lf 3522847)) (node (node (lf 101715094446217) (lf 16242221170) (lf 101715094446217) (lf 101715094446217)) (lf 101167352135846) (lf 121510733373595) (lf 3391829)) (node (lf 86441664369572614550798350) (lf 1548449) (lf 57731273252903) (lf 3416479))) (node (node (node (lf 109962438312073) (lf 133051511095326) (lf 109962438312073) (lf 109962438312073)) (lf 12416524425) (lf 14832738507) (lf 68727597867093)) (node (node (lf 14161436819) (lf 12483166266) (lf 14161436819) (lf 14161436819)) (lf 133602945179827) (lf 981902380739747986) (lf 3162419)) (node (node (lf 50031738724379) (lf 1015920) (lf 50031738724379) (lf 50031738724379)) (lf 12416639129) (lf 8389369933) (lf 3408225)) (node (lf 18144022437905) (lf 1876181) (lf 62129454243881) (lf 11678122000))) (node (node (node (lf 43431850270731) (lf 1876003) (lf 43431850270731) (lf 43431850270731)) (lf 3288703019) (lf 12322848423588720623630) (lf 68726792364093)) (node (node (lf 30238247673863) (lf 13825253454) (lf 30238247673863) (lf 30238247673863)) (lf 3557187605) (lf 14832803989) (lf 3522875)) (node (lf 120409073885339) (lf 11584834533905444192282) (lf 6376087639) (lf 3342697)) (node (lf 10805780625) (lf 127007486189767) (lf 1630362445917274154) (lf 86871619387416))) (node (node (node (lf 26939175837705) (lf 13825851470) (lf 26939175837705) (lf 26939175837705)) (lf 97318524510375) (lf 7583965261) (lf 3482023)) (node (node (lf 118209782145171) (lf 14362312790) (lf 118209782145171) (lf 118209782145171)) (lf 34638441930803) (lf 119311441764505) (lf 3211591)) (node (lf 103914386186389) (lf 11658617006051033448476) (lf 106994141352965631956762658) (lf 3424627)) (node (lf 1482921) (lf 14564335817) (lf 68727060930605) (lf 86871887822876)))) (node (node (node (node (lf 4764852231) (lf 11678236702) (lf 4764852231) (lf 4764852231)) (lf 3825541159) (lf 129207314784459) (lf 133605898215603)) (node (node (lf 5570224147) (lf 12214730806) (lf 5570224147) (lf 5570224147)) (lf 797232803100295312) (lf 102158438002440724053245970) (lf 3260709)) (node (node (lf 7969714099905612644488) (lf 1876092) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1515577) (lf 120960977617050) (lf 3473751)) (node (lf 88521357615247) (lf 103366442483872) (lf 1612345298024710182) (lf 3359103))) (node (node (node (lf 5033287691) (lf 1425571) (lf 5033287691) (lf 5033287691)) (lf 58827831877675) (lf 15906513101) (lf 112434676543674628493180980)) (node (node (lf 46731190542357) (lf 13825065027) (lf 46731190542357) (lf 46731190542357)) (lf 102816619585683) (lf 7852433491) (lf 3408183)) (node (lf 50029859659787) (lf 833265998702641304) (lf 68725718491165) (lf 3514795)) (node (lf 2214830105) (lf 56630151028807) (lf 66528037642281) (lf 113259361976336))) (node (node (node (lf 43432789794827) (lf 15704342563) (lf 43432789794827) (lf 43432789794827)) (lf 7315267629) (lf 113813078204559) (lf 1711436585126035516)) (node (node (lf 30238650327047) (lf 13825343566) (lf 30238650327047) (lf 30238650327047)) (lf 7852236853) (lf 47834326425623) (lf 3211583)) (node (lf 120409073868947) (lf 102816351084699) (lf 6376054815) (lf 3457387)) (node (lf 811043) (lf 126457663258823) (lf 129207851638955) (lf 102264782405656))) (node (node (node (lf 97316511015053) (lf 1876142) (lf 97316511015053) (lf 97316511015053)) (lf 792729753094504590) (lf 114912858316945) (lf 3490055)) (node (node (lf 963870386017198226) (lf 128657491050586) (lf 963870386017198226) (lf 963870386017198226)) (lf 30239992635415) (lf 119311374647448) (lf 3162443)) (node (lf 6936696433977169445004) (lf 103916399665309) (lf 1089997568963535010) (lf 3252619)) (node (lf 1876149) (lf 14564270217) (lf 62129722695761) (lf 100066027552796)))) (node (node (node (node (lf 79187223900077411688054791) (lf 113260301500446) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 7046897705) (lf 128657491853515) (lf 1099011914909499570)) (node (node (lf 10403094675) (lf 12482797626) (lf 10403094675) (lf 10403094675)) (lf 32439284424723) (lf 118211795902611) (lf 3309863)) (node (node (lf 7969822190145161560200) (lf 15436021862) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279136297) (lf 1810525) (lf 3391835)) (node (lf 720663361889681550) (lf 811075) (lf 127558852821190) (lf 3473791))) (node (node (node (lf 42333143965709) (lf 12483584058) (lf 42333143965709) (lf 42333143965709)) (lf 102816082665643) (lf 15906480269) (lf 66528306077753)) (node (node (lf 99516339658901) (lf 15435874371) (lf 99516339658901) (lf 99516339658901)) (lf 6863008549520194945170) (lf 14564368595) (lf 3522871)) (node (lf 85231410240267290920763402) (lf 34638710399003) (lf 121510666338508) (lf 3342691)) (node (lf 88521357631633) (lf 56630687948871) (lf 108807751488355205353373736) (lf 15369109520))) (node (node (node (lf 113810124972175) (lf 16241680498) (lf 113810124972175) (lf 113810124972175)) (lf 15906218155) (lf 114363102445710) (lf 3187075)) (node (node (lf 87421443301523) (lf 119861129461846) (lf 87421443301523) (lf 87421443301523)) (lf 12148170901) (lf 12617996332616565440534) (lf 3547567)) (node (lf 981886983952621714) (lf 103366643761306) (lf 1585318752055590944) (lf 3375473)) (node (lf 1859747) (lf 7047028807) (lf 129207784521898) (lf 119856968712216))) (node (node (node (lf 97316510998665) (lf 16241770610) (lf 97316510998665) (lf 97316510998665)) (lf 96218677297294) (lf 114912656949392) (lf 3244315)) (node (node (lf 10330320810210796666888) (lf 14630748250) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11437233557518980268054) (lf 51133398278171) (lf 3457357)) (node (lf 8117414155484147122316) (lf 851282596235411612) (lf 860261) (lf 3449251)) (node (lf 56628540137479) (lf 58829174317131) (lf 1657386792527921200) (lf 117658213859356))))) (node (node (node (node (node (lf 286727) (lf 128653330300956) (lf 286727) (lf 286727)) (lf 127005875314855) (lf 50033081278475) (lf 64329148555347)) (node (node (lf 7674638247921714299016) (lf 113261912113206) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879702701) (lf 50033483997203) (lf 3440927)) (node (node (lf 101715094462613) (lf 917605) (lf 101715094462613) (lf 101715094462613)) (lf 101717107859607) (lf 12765570287405265141786) (lf 3162451)) (node (lf 18144022421519) (lf 1548473) (lf 1941733) (lf 3219847))) (node (node (node (lf 92919001391241) (lf 126454441230366) (lf 92919001391241) (lf 92919001391241)) (lf 12416589993) (lf 6241787981) (lf 66528306159669)) (node (node (lf 14161207443) (lf 15369453626) (lf 14161207443) (lf 14161207443)) (lf 92487031319405306755432466) (lf 120410953375891) (lf 3326251)) (node (node (lf 50029859676187) (lf 15704490090) (lf 50029859676187) (lf 50029859676187)) (lf 12416639157) (lf 68725718605853) (lf 3244381)) (node (lf 1318945) (lf 1876169) (lf 1908841) (lf 86871082516496))) (node (node (node (lf 112161730035853) (lf 14362632278) (lf 112161730035853) (lf 112161730035853)) (lf 1053937981860438178) (lf 43435743043599) (lf 68727329366109)) (node (node (lf 30238247673875) (lf 1015875) (lf 30238247673875) (lf 30238247673875)) (lf 1482805) (lf 16443449557) (lf 3391803)) (node (lf 120407194837147) (lf 11584834534455804051482) (lf 778327) (lf 3506535)) (node (lf 88521223381137) (lf 98531217785703672605851654) (lf 59930564976683) (lf 9664659472))) (node (node (node (lf 113261375783055) (lf 12215238710) (lf 113261375783055) (lf 113261375783055)) (lf 15906349229) (lf 7583965263) (lf 3326211)) (node (node (lf 118209782161559) (lf 14362214486) (lf 118209782161559) (lf 118209782161559)) (lf 16443154581) (lf 118761685926038) (lf 3293509)) (node (lf 85837127663781805736280076) (lf 68723570860061) (lf 1859683) (lf 3506545)) (node (lf 1417379) (lf 14564270279) (lf 68726792478797) (lf 133051108442136)))) (node (node (node (node (lf 1327250) (lf 10469998620) (lf 1327250) (lf 1327250)) (lf 1035927981128999074) (lf 99740291179273090748661770) (lf 1666395641519816754)) (node (node (lf 1204243) (lf 15369420854) (lf 1204243) (lf 1204243)) (lf 11879702673) (lf 63227757748243) (lf 3178789)) (node (node (lf 119309428007061) (lf 983141) (lf 119309428007061) (lf 119309428007061)) (lf 101167352135830) (lf 120410684874907) (lf 3359063)) (node (lf 86441664369572614550765582) (lf 1515697) (lf 1612345848116297798) (lf 3441021))) (node (node (node (lf 5033271307) (lf 10604183582) (lf 5033271307) (lf 5033271307)) (lf 15637881001) (lf 15906480331) (lf 68727597867061)) (node (node (lf 7748434236364146507923) (lf 133053390143546) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 102816485367955) (lf 1089988771796639890) (lf 3277107)) (node (node (lf 32437673615379) (lf 16241328242) (lf 32437673615379) (lf 32437673615379)) (lf 101717107875993) (lf 6241755165) (lf 3440993)) (node (lf 2214846489) (lf 125358554317000) (lf 66527500755017) (lf 100065222246416))) (node (node (node (lf 17043571204103) (lf 1876131) (lf 17043571204103) (lf 17043571204103)) (lf 4094009387) (lf 12322848423588720590862) (lf 1711436585663037532)) (node (node (lf 47832447000599) (lf 15369617486) (lf 47832447000599) (lf 47832447000599)) (lf 7852171315) (lf 16443416725) (lf 3244349)) (node (lf 102815008776339) (lf 103916399648939) (lf 6376087631) (lf 3359083)) (node (lf 319523) (lf 127008023060679) (lf 1630361895557480490) (lf 10939990040))) (node (node (node (lf 82209907429036952849072140) (lf 14362722390) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 97318524510351) (lf 7583965257) (lf 3514795)) (node (node (lf 118209782210711) (lf 14630559834) (lf 118209782210711) (lf 118209782210711)) (lf 34638441930791) (lf 119311441666201) (lf 3260743)) (node (lf 103914386186381) (lf 12685107381) (lf 106994141370980030466244642) (lf 3506547)) (node (lf 1876137) (lf 15638077641) (lf 110016824868412175078228012) (lf 10469269532)))) (node (node (node (node (lf 2617434119) (lf 100066161770526) (lf 2617434119) (lf 2617434119)) (lf 7046766631) (lf 129207314800843) (lf 134156727894226)) (node (node (lf 5570256915) (lf 133053121708086) (lf 5570256915) (lf 5570256915)) (lf 1466419) (lf 102158438020455122562727954) (lf 3309861)) (node (node (lf 7969822190145161576596) (lf 128658296356966) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339772813337) (lf 120960977551514) (lf 3490135)) (node (lf 88521357582479) (lf 581699) (lf 128108608643271) (lf 3383707))) (node (node (node (lf 2885902347) (lf 12214255651) (lf 2885902347) (lf 2885902347)) (lf 58827831861259) (lf 14027432077) (lf 134706483601589)) (node (node (lf 86321931657363) (lf 14362001475) (lf 86321931657363) (lf 86321931657363)) (lf 133603213631667) (lf 7852499029) (lf 3424567)) (node (lf 50031738740763) (lf 1531963) (lf 105181121517887267174711324) (lf 3539297)) (node (lf 2214830097) (lf 43435608825863) (lf 62129453998121) (lf 117657408552976))) (node (node (node (lf 43432789794823) (lf 15704809578) (lf 43432789794823) (lf 43432789794823)) (lf 11879686315) (lf 114363102478534) (lf 778303)) (node (node (lf 47830836371463) (lf 133054732320846) (lf 47830836371463) (lf 47830836371463)) (lf 7852171285) (lf 1540282755446358086) (lf 3277119)) (node (lf 837756402579759250) (lf 846779546229620890) (lf 6375989279) (lf 3506539)) (node (lf 1368227) (lf 126458200129735) (lf 129758144512202) (lf 10201096216))) (node (node (node (lf 97316511015049) (lf 15436464230) (lf 97316511015049) (lf 97316511015049)) (lf 96768768688294) (lf 114912858284177) (lf 3244303)) (node (node (lf 963870386419851410) (lf 14630649946) (lf 963870386419851410) (lf 963870386419851410)) (lf 34638307581975) (lf 119311374549144) (lf 3244363)) (node (lf 8117288054694580748428) (lf 103916399599773) (lf 1089999767986790562) (lf 3375481)) (node (lf 1026919682631073954) (lf 15638012041) (lf 62129722695729) (lf 102265050841116)))) (node (node (node (node (lf 13745036271623) (lf 117658348077086) (lf 13745036271623) (lf 13745036271623)) (lf 11879653543) (lf 128657491869899) (lf 133605831098546)) (node (node (lf 12013707411) (lf 113262180548666) (lf 12013707411) (lf 12013707411)) (lf 63225878470707) (lf 133605361361107) (lf 3326247)) (node (node (lf 1269787) (lf 15436054630) (lf 1269787) (lf 1269787)) (lf 66524279136281) (lf 6241869909) (lf 3440987)) (node (lf 87971601793174) (lf 696393) (lf 127558852821158) (lf 3506559))) (node (node (node (lf 95118293082253) (lf 1335363) (lf 95118293082253) (lf 95118293082253)) (lf 129204361732267) (lf 1695823) (lf 206716307144808)) (node (node (lf 117108525703317) (lf 15704342595) (lf 117108525703317) (lf 117108525703317)) (lf 8929061901273753084066) (lf 14832804051) (lf 3211577)) (node (lf 85232590957988797898440714) (lf 33539064487963) (lf 121510666338460) (lf 3359079)) (node (lf 10805829789) (lf 47834057990151) (lf 1049465172316979368) (lf 126453501706256))) (node (node (node (lf 113811198713999) (lf 983075) (lf 113811198713999) (lf 113811198713999)) (lf 12685025453) (lf 113813011087502) (lf 3195139)) (node (node (lf 100615582834835) (lf 14362124374) (lf 100615582834835) (lf 100615582834835)) (lf 16443154611) (lf 119311441748167) (lf 3178821)) (node (lf 1286173) (lf 102816283967642) (lf 193520355475488) (lf 3408241)) (node (lf 335907) (lf 7047094345) (lf 1941613) (lf 15369175064))) (node (node (node (lf 114910844559501) (lf 1425528) (lf 114910844559501) (lf 114910844559501)) (lf 1450033) (lf 1728595) (lf 3277083)) (node (node (lf 10330428900450345598996) (lf 15435874405) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11437260579666835849238) (lf 50033349713947) (lf 3359055)) (node (lf 8117414157133615890572) (lf 4228341815) (lf 893029) (lf 3473785)) (node (lf 10846928731713944436742) (lf 43435877294091) (lf 1657386792527724592) (lf 119857237147676))))) (node (node (node (node (node (lf 548871) (lf 10469900316) (lf 548871) (lf 548871)) (lf 127005875364007) (lf 58829174300683) (lf 64329148424243)) (node (node (lf 7674638256168252850316) (lf 117659958689846) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318524526737) (lf 63227623530515) (lf 3473695)) (node (node (lf 101715094462601) (lf 1876080) (lf 101715094462601) (lf 101715094462601)) (lf 100617327796375) (lf 121510733439179) (lf 3277139)) (node (lf 17044242358287) (lf 12685025441) (lf 2007269) (lf 3375485))) (node (node (node (lf 110511187435657) (lf 128653464518686) (lf 110511187435657) (lf 110511187435657)) (lf 11879653513) (lf 100344827939109294114947084) (lf 68727329415253)) (node (node (lf 12013756563) (lf 126456320278586) (lf 12013756563) (lf 12013756563)) (lf 102816619602099) (lf 133605092909203) (lf 3211569)) (node (node (lf 50029725442067) (lf 16241279088) (lf 50029725442067) (lf 50029725442067)) (lf 101717107974297) (lf 8389369941) (lf 3318163)) (node (lf 18144022470681) (lf 1745101) (lf 66528037642343) (lf 9663963152))) (node (node (node (lf 1171471) (lf 14630469667) (lf 1171471) (lf 1171471)) (lf 1053944578930204834) (lf 12322848423588720623686) (lf 68727329366077)) (node (node (lf 30238650343447) (lf 117661569302606) (lf 30238650343447) (lf 30238650343447)) (lf 3825639475) (lf 14564368533) (lf 3473723)) (node (lf 102814874558611) (lf 11584834534455803985946) (lf 778319) (lf 3211625)) (node (lf 10805813401) (lf 98531217821732469624815622) (lf 1630362445917470794) (lf 9664692240))) (node (node (node (lf 113261375897743) (lf 12483674170) (lf 113261375897743) (lf 113261375897743)) (lf 15906218125) (lf 5436465169) (lf 3350935)) (node (node (lf 100615985488019) (lf 133055269191766) (lf 100615985488019) (lf 100615985488019)) (lf 9002857885867424759956) (lf 118761685827734) (lf 3342661)) (node (lf 85837127663781805736230924) (lf 68723570810909) (lf 63229100089443) (lf 3359091)) (node (lf 1482915) (lf 15638012103) (lf 68726792478765) (lf 10201530392)))) (node (node (node (node (lf 1543626759) (lf 10603487262) (lf 1543626759) (lf 1543626759)) (lf 1384489) (lf 120410416455883) (lf 1666395641519685682)) (node (node (lf 1812127763) (lf 126456051843126) (lf 1812127763) (lf 1812127763)) (lf 11879686289) (lf 63228026183699) (lf 3195173)) (node (node (lf 119309428007049) (lf 1876088) (lf 119309428007049) (lf 119309428007049)) (lf 101167352037526) (lf 120960977617098) (lf 3408215)) (node (lf 86441664369572064459407374) (lf 1515681) (lf 1612345848116297766) (lf 3473789))) (node (node (node (lf 1812062219) (lf 10604216350) (lf 1812062219) (lf 1812062219)) (lf 15637749897) (lf 13758980237) (lf 68727329169461)) (node (node (lf 15944596496403) (lf 12483231802) (lf 15944596496403) (lf 15944596496403)) (lf 133603213615283) (lf 1089990970819895442) (lf 3309875)) (node (node (lf 50029859659795) (lf 16241361010) (lf 50029859659795) (lf 50029859659795)) (lf 12416622745) (lf 8389369885) (lf 3473761)) (node (lf 2214846481) (lf 1630279) (lf 66527500754985) (lf 102264245534736))) (node (node (node (lf 43431850270727) (lf 15435874339) (lf 43431850270727) (lf 43431850270727)) (lf 7315234859) (lf 12322848423038629232654) (lf 1711436585663037500)) (node (node (lf 30238650327059) (lf 126457662455886) (lf 30238650327059) (lf 30238650327059)) (lf 4094107701) (lf 9003002018649834406036) (lf 3277117)) (node (lf 120407194820755) (lf 103916399648923) (lf 6376087583) (lf 3391851)) (node (lf 352291) (lf 127008023109831) (lf 130307900334283) (lf 11678187544))) (node (node (node (lf 82209907429036952849072136) (lf 14631157850) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 97318524477583) (lf 5436416017) (lf 3547567)) (node (node (lf 819742003801809042) (lf 15369715802) (lf 819742003801809042) (lf 819742003801809042)) (lf 34638441930775) (lf 119311374647496) (lf 3342663)) (node (lf 103914386137229) (lf 12685107373) (lf 133606435250403) (lf 3309941)) (node (lf 1482925) (lf 14027399305) (lf 130307900154029) (lf 10940022812)))) (node (node (node (node (lf 4764917767) (lf 102265185058846) (lf 4764917767) (lf 4764917767)) (lf 3825606697) (lf 119860593524939) (lf 134156727894194)) (node (node (lf 5570453523) (lf 12214796342) (lf 5570453523) (lf 5570453523)) (lf 32439284441139) (lf 120410953392339) (lf 3326245)) (node (node (lf 7969822186296669536392) (lf 15435956326) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279136309) (lf 990912328639266970) (lf 3539287)) (node (lf 87421577519247) (lf 614467) (lf 128108608413863) (lf 3408255))) (node (node (node (lf 5033385995) (lf 12215148598) (lf 5033385995) (lf 5033385995)) (lf 10994520700901422022666) (lf 15906611405) (lf 134706416615604)) (node (node (lf 117108257235091) (lf 14630469699) (lf 117108257235091) (lf 117108257235091)) (lf 133602945163411) (lf 7852433429) (lf 3473719)) (node (lf 50031738707987) (lf 34638710399027) (lf 121510733455517) (lf 3162467)) (node (lf 2214797329) (lf 56630687899719) (lf 108807456308923179341512744) (lf 119856431841296))) (node (node (node (lf 9961593089371192508422) (lf 917539) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 12684992683) (lf 936862535504150670) (lf 25636356158)) (node (node (lf 47832447049751) (lf 13825409102) (lf 47832447049751) (lf 47832447049751)) (lf 12416622771) (lf 1540282755446358038) (lf 3326271)) (node (lf 981871590655615122) (lf 103366643826858) (lf 6241787937) (lf 3342701)) (node (lf 1400995) (lf 1646665) (lf 129758144512170) (lf 113259898847256))) (node (node (node (lf 114908697059465) (lf 15704899690) (lf 114908697059465) (lf 114908697059465)) (lf 96768768688270) (lf 114912791199888) (lf 3522833)) (node (node (lf 1253401) (lf 133055537627226) (lf 1253401) (lf 1253401)) (lf 11437260579666835947558) (lf 119311240331416) (lf 3342667)) (node (lf 8117414157133615939732) (lf 12685058205) (lf 1876069) (lf 3408249)) (node (lf 1368103) (lf 1663051) (lf 62129454063665) (lf 10469531676)))) (node (node (node (node (lf 22541666230281) (lf 119857371365406) (lf 22541666230281) (lf 22541666230281)) (lf 12416524455) (lf 1679437) (lf 2007157)) (node (node (lf 14161191059) (lf 117660227125306) (lf 14161191059) (lf 14161191059)) (lf 63225610002451) (lf 120410819158163) (lf 3162411)) (node (node (lf 17044376608787) (lf 15704391786) (lf 17044376608787) (lf 17044376608787)) (lf 66524279119897) (lf 6241869901) (lf 3473755)) (node (lf 87971601793166) (lf 11953940565911115726914) (lf 1044962122311188646) (lf 3539327))) (node (node (node (lf 112710479126669) (lf 13825064995) (lf 112710479126669) (lf 112710479126669)) (lf 129205167038635) (lf 44535523139655) (lf 1693419988130267192)) (node (node (lf 954862087250813074) (lf 917571) (lf 954862087250813074) (lf 954862087250813074)) (lf 8929043885775664726162) (lf 16443416787) (lf 3309881)) (node (lf 85232590957989897410068490) (lf 33539064422427) (lf 121510666272924) (lf 3408231)) (node (lf 88521357598865) (lf 56630151012359) (lf 128108407095464) (lf 128652524994576))) (node (node (node (lf 113811198828687) (lf 1335416) (lf 113811198828687) (lf 113811198828687)) (lf 11879686285) (lf 1712209) (lf 3227907)) (node (node (lf 118207768879251) (lf 15369683030) (lf 118207768879251) (lf 118207768879251)) (lf 12685090997) (lf 119311441649815) (lf 3195205)) (node (lf 33537319477275) (lf 1548349) (lf 1585318752055590944) (lf 3441009)) (node (lf 434221) (lf 7047028745) (lf 68727060930667) (lf 126454038577176))) (node (node (node (lf 114910844559497) (lf 1425532) (lf 114910844559497) (lf 114910844559497)) (lf 62125695672337) (lf 50033618231379) (lf 3522845)) (node (node (lf 10330428900450345598984) (lf 15436914790) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11437260579116744491030) (lf 12765570287955625001034) (lf 3408207)) (node (lf 1302559) (lf 4228341791) (lf 958565) (lf 3506553)) (node (lf 10847144904496058220550) (lf 58829979623499) (lf 1657386792259289136) (lf 10469810204))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133051376877596) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 819750800968704162) (lf 58829979607051) (lf 63228563054643)) (node (node (lf 7674638256168252850312) (lf 119858981978166) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879702697) (lf 63228026216531) (lf 3490079)) (node (node (lf 119309428007063) (lf 16241279077) (lf 119309428007063) (lf 119309428007063)) (lf 828762948696850582) (lf 121510733439131) (lf 3342675)) (node (lf 86441664369572614550798358) (lf 1548465) (lf 1892455) (lf 3391869))) (node (node (node (lf 109962438246537) (lf 10604118046) (lf 109962438246537) (lf 109962438246537)) (lf 15637815465) (lf 14027432139) (lf 68727329415221)) (node (node (lf 14161240211) (lf 128655343566906) (lf 14161240211) (lf 14161240211)) (lf 100617462112403) (lf 133605361344659) (lf 3326257)) (node (node (lf 50029725442059) (lf 983152) (lf 50029725442059) (lf 50029725442059)) (lf 12416639145) (lf 6241820701) (lf 3375457)) (node (lf 2214846493) (lf 1876173) (lf 62129454243913) (lf 10939924496))) (node (node (node (lf 17043571204107) (lf 14631067738) (lf 17043571204107) (lf 17043571204107)) (lf 1417261) (lf 100948774286038799349235726) (lf 68727329235005)) (node (node (lf 47830836387863) (lf 119860592590926) (lf 47830836387863) (lf 47830836387863)) (lf 4094074931) (lf 16443482325) (lf 3506491)) (node (lf 120407060603027) (lf 11584825526706189451290) (lf 778271) (lf 3309929)) (node (lf 10805813393) (lf 118211393167559) (lf 1630362445917470762) (lf 85772107743256))) (node (node (node (lf 1187857) (lf 1425475) (lf 1187857) (lf 1187857)) (lf 8707709976289488486540) (lf 62127843434513) (lf 3449251)) (node (node (lf 118208171532435) (lf 14362280022) (lf 118208171532435) (lf 118208171532435)) (lf 1499191) (lf 118211594469526) (lf 3162439)) (node (lf 86322065875085) (lf 68723570745373) (lf 106993846205060452603936802) (lf 3391859)) (node (lf 1417385) (lf 13490512009) (lf 68727060930637) (lf 10201563160)))) (node (node (node (node (lf 2617368583) (lf 10940039198) (lf 2617368583) (lf 2617368583)) (lf 3288670247) (lf 129206509478091) (lf 1666395090623021106)) (node (node (lf 3422740499) (lf 128655075131446) (lf 3422740499) (lf 3422740499)) (lf 11879653521) (lf 102157552558725185994768402) (lf 3227941)) (node (node (lf 6789122479188201341064) (lf 1015909) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 100617260679318) (lf 990912328639266970) (lf 3424599)) (node (lf 88521357615255) (lf 1450145) (lf 1612345848116068390) (lf 3506557))) (node (node (node (lf 2885804043) (lf 1425443) (lf 2885804043) (lf 2885804043)) (lf 1400875) (lf 14832771277) (lf 112434528969722038816768052)) (node (node (lf 29139004497941) (lf 12483264570) (lf 29139004497941) (lf 29139004497941)) (lf 133602810945683) (lf 6241820755) (lf 3359031)) (node (node (lf 32437673615371) (lf 1015928) (lf 32437673615371) (lf 32437673615371)) (lf 12416524441) (lf 68725718556701) (lf 3490145)) (node (lf 18143888220177) (lf 47834058006599) (lf 66528037642313) (lf 9664225296))) (node (node (node (lf 43432789811215) (lf 15436374118) (lf 43432789811215) (lf 43432789811215)) (lf 4094042157) (lf 114912858300615) (lf 1711436585662906428)) (node (node (lf 47830836371475) (lf 128656685744206) (lf 47830836371475) (lf 47830836371475)) (lf 7852204085) (lf 1761367) (lf 3309885)) (node (lf 120409073901723) (lf 103916399583387) (lf 6376054863) (lf 3441003)) (node (lf 417827) (lf 117661570236615) (lf 130307900137643) (lf 100065759117336))) (node (node (node (lf 79724190736521) (lf 1425509) (lf 79724190736521) (lf 79724190736521)) (lf 96218744414351) (lf 7583965201) (lf 3383707)) (node (node (lf 963857191877664914) (lf 126458467762266) (lf 963857191877664914) (lf 963857191877664914)) (lf 31339772698647) (lf 977398781112287384) (lf 3424585)) (node (lf 121508719730829) (lf 12685107357) (lf 1053968771944571042) (lf 3342709)) (node (lf 1876141) (lf 15638143177) (lf 130307430383788) (lf 11678220316)))) (node (node (node (node (lf 4765048839) (lf 10603749406) (lf 4765048839) (lf 4765048839)) (lf 7046832169) (lf 128656686547147) (lf 134156727763122)) (node (node (lf 10134659219) (lf 12214829110) (lf 10134659219) (lf 10134659219)) (lf 63225878454323) (lf 133605092925651) (lf 3211559)) (node (node (lf 7969822190145161576584) (lf 133056342933606) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339772715033) (lf 120410617757850) (lf 3359067)) (node (lf 720663361889681550) (lf 680003) (lf 127008828350631) (lf 3441023))) (node (node (node (lf 5033517067) (lf 12482723875) (lf 5033517067) (lf 5033517067)) (lf 10994736873683535806474) (lf 14832738445) (lf 134705476960436)) (node (node (lf 99516339626131) (lf 1876035) (lf 99516339626131) (lf 99516339626131)) (lf 133603213598867) (lf 12544308438262509879316) (lf 3506487)) (node (lf 50031738707979) (lf 34638710399019) (lf 121510733389981) (lf 3309923)) (node (lf 88521357631641) (lf 56629748359175) (lf 108807751456828358694338600) (lf 9664503824))) (node (node (node (lf 96217938927759) (lf 1335408) (lf 96217938927759) (lf 96217938927759)) (lf 11611234445) (lf 114363102478478) (lf 3162371)) (node (node (lf 47832446984199) (lf 13825441870) (lf 47832446984199) (lf 47832446984199)) (lf 12685058227) (lf 1540282755446259734) (lf 3350935)) (node (lf 981886983818403986) (lf 103366643826842) (lf 193520355475536) (lf 3285391)) (node (lf 1466531) (lf 5436416071) (lf 129758144315562) (lf 117657945423896))) (node (node (node (lf 114909770817679) (lf 1425520) (lf 114909770817679) (lf 114909770817679)) (lf 96768768655502) (lf 114912791167120) (lf 3522841)) (node (node (lf 31338296188951) (lf 14630715482) (lf 31338296188951) (lf 31338296188951)) (lf 11437260579666835947542) (lf 1794139) (lf 3391821)) (node (lf 8117414157133615939724) (lf 12684992669) (lf 827491) (lf 3424633)) (node (lf 56628540153895) (lf 50033081294923) (lf 1657386792527921232) (lf 113260167282716)))) (node (node (node (node (lf 40133852274697) (lf 10604027934) (lf 40133852274697) (lf 40133852274697)) (lf 11342766217) (lf 5436448843) (lf 68727597867123)) (node (node (lf 10403111059) (lf 119859250413626) (lf 10403111059) (lf 10403111059)) (lf 92484965266054652776169490) (lf 133604958691475) (lf 3244331)) (node (node (lf 17044376608779) (lf 133056611369066) (lf 17044376608779) (lf 17044376608779)) (lf 66524279021593) (lf 8389369947) (lf 3490139)) (node (lf 87971601760398) (lf 1679561) (lf 127558852591782) (lf 83572547584016))) (node (node (node (lf 112711552966797) (lf 13825761358) (lf 112711552966797) (lf 112711552966797)) (lf 129205167055019) (lf 44535523139599) (lf 206716307144760)) (node (node (lf 954862087519248530) (lf 16241279043) (lf 954862087519248530) (lf 954862087519248530)) (lf 8929061900174174208146) (lf 14295916693) (lf 3326265)) (node (lf 87421711769747) (lf 32439015923739) (lf 121510263619740) (lf 3424615)) (node (lf 10805829785) (lf 56630687883271) (lf 1925227) (lf 9664593936))) (node (node (node (lf 95668115996815) (lf 1015843) (lf 95668115996815) (lf 95668115996815)) (lf 15906250925) (lf 5436465229) (lf 3260675)) (node (node (lf 100615985504407) (lf 126458199326806) (lf 100615985504407) (lf 100615985504407)) (lf 16443187381) (lf 118211661586583) (lf 3227973)) (node (lf 33537051025429) (lf 68723570860085) (lf 193520355377184) (lf 3457393)) (node (lf 10773348927599370633250) (lf 12101532530700077023240) (lf 62129722712141) (lf 128653061865496))) (node (node (node (lf 114910844690577) (lf 102266795671606) (lf 114910844690577) (lf 114910844690577)) (lf 62125695639569) (lf 63227757764691) (lf 3359007)) (node (node (lf 10330428900450345582600) (lf 15704342629) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 101717107957927) (lf 12765570287955625000986) (lf 3457359)) (node (lf 18144022454295) (lf 4228309023) (lf 1876195) (lf 3539321)) (node (lf 100617059377319) (lf 58829040082955) (lf 13577312604388730732592) (lf 15369207836))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17aa498c4a109c1 0x151422245eb8af6 0x162a49ac4631267 0x163249bc3930732) (w 0xeaa49cc1cb03a2 0xf8422b493b87d2 0x1e4c39d493d88b6 0x19fe3c9867e927f)) (q (w 0x115a4a0c09f06ad 0x1dda4a1c05b08e2 0x1de43ae49458ef2 0x25262fe89478eee) (w 0x16624a5c3e909e9 0x13ac1d5494d8ada 0x25463bc872a929f 0x25562af89538eee))) (q (q (w 0x169431d49578c7e 0x23bc09988a492b3 0x257633f872692b7 0x19ac4afc79b0ca9) (w 0x62c4b1c68712c3 0x19bc3c8865492cb 0x1dca4b4c77312cf 0x1e4c393496b8f26)) (q (w 0x1c9c3c9879092db 0x25c62af896f8caa 0x162c4b9c93f0ee5 0x1b024bac5a512b2) (w 0x11bc3dd46c18f26 0x11bc3d14977922a 0x1a4a4bdc82712f3 0xe740ef86e30e4a)))) (q (q (q (w 0x25fe4b4863e92fb 0x16444c0c6690e81 0x261615a800a9307 0x1aba4b4c96912b1) (w 0x104c286498792d6 0x262e11085bc9313 0x24ea4c6c4a10a19 0x264622c898f884e)) (q (w 0x1e444c9c7930eb1 0x11c423983aa932b 0x36c15a830a932f 0x266e335877c9333) (w 0x116c4cec93d07a5 0x1a263368688933f 0x25624d0c23f04f1 0xacc18549499292))) (q (q (w 0x269615983549347 0x269e47985211009 0x11624d4c5430ca9 0x27c0ce49ab875a) (w 0x1e444d449ad833e 0x26a631f87730cde 0x26be15b814b06ad 0x26c6408823f1029)) (q (w 0x26ce23781b50abd 0x6224dac14d0a21 0x264422d49b78266 0x15042a3881c9323) (w 0x75c15b800a9373 0x23641e688ee9377 0x1aa63c086a8937b 0xa860ef82a10d16))))) (q (q (q (q (w 0x16561f285950b75 0x19322ddc2df0c6d 0x13924dfc62b06be 0x1cea4e0c3e107d2) (w 0x27162fb89c39326 0x169432089470bf1 0xb5415c49c78bba 0x272e1c6819e9393)) (q (w 0x166a4e6c4b9131d 0xdbc45749cf840a 0x1e1c3c4872893a3 0x2756070819e93a7) (w 0x2a4ebc05d0339 0x17444149d99086 0x20d400549db90c6 0x277e430800a93bb))) (q (q (w 0x1cba4f0c66f0f09 0x1d8437f49e38e62 0x1c0639887008dff 0x2072359c6670d65) (w 0xdec40a49e58a92 0x27a60a3800a93cf 0x1c9c4f5c7930e2d 0x27be33586c693db)) (q (w 0x1a044f8c7890d85 0x27be4f7871e93e7 0x27a641c89e9113d 0x514423c8470015) (w 0x1e124f4c9e90292 0x20e400549f593d6 0x27de33286e49073 0x19524fcc3cd08a5)))) (q (q (q (w 0x13a44a749fb8f2e 0x20642a888c4929f 0x154c2a7881a93fb 0x212c00549fd93fa) (w 0x27fe0a6800a9097 0x18fa357c7930d5d 0xa4c1a1499b9336 0x280e33586b69403)) (q (w 0x1a0c502c7790e1d 0x1c2a504c4d7140f 0x28363b98a0b8f26 0x1e62507c6b30d05) (w 0x266c3894a118ec2 0x284e102830e9337 0x1e1a50aca0b0e4d 0x19ac3434a178f12))) (q (q (w 0x21f414181f28cd7 0x9d2343c91110c2 0xa1c43e4a1980ba 0x210c0f946878d0e) (w 0x1b6c1ce484391ba 0x244443081f29437 0x77c332869490c3 0x1a5606c819a8ccb)) (q (w 0x161430a4a1d8296 0x28740054a1f8afe 0xc3a41ac87f106a 0x211a510c1d303ae) (w 0x2a511c14f0296 0x8fc2eb4a258296 0x28a602e81a0944f 0x1582515c0a50015)))))) (q (q (q (q (q (w 0x15b42ea4a2d93a6 0x28c60a6819a945f 0x1bea519c5430ab9 0x28de3938a358f26) (w 0x28ee2ae8a398896 0x1c3451ec7890e31 0x186a520c4ff147f 0x1bfc3424a438ada)) (q (w 0x163c4c087108d0b 0xdf44324a4589ae 0x279440d4a479022 0x15442a688d893cb) (w 0x8142cf49e593ca 0x245c24388ee9493 0x29362d2858e9497 0x17f2527c823104e))) (q (q (w 0x209c2d28a4f1386 0x20c400549c39046 0x2886510800a949f 0x206a41fc83f0015) (w 0x208a528c5430a8e 0x15944124a538a8e 0x295e2a38a559052 0x208252cc2d9017d)) (q (w 0x151c4074a5b8a8e 0x270e4e1882a94bb 0x297e2bf85850c25 0x1266274849909c5) (w 0x1e6a104c1d30411 0xa941aa4a618e62 0xac41854a6386d6 0x11e2533c0db14cb)))) (q (q (q (w 0x116422d83e9084e 0x29ae334875e94d3 0x29b61d083a508f1 0x1dcc537c7930e95) (w 0x29ce4a3864094e3 0x7b41984a758bee 0x11ec28b4a7783ce 0x1de43b44a7987ea)) (q (w 0x29f6213841894f7 0x1d9253fc9930e95 0x10a420b4a818f26 0x174541c5110a2e) (w 0x2a1e5378784950b 0x2a043ac4a898b8a 0x2a363c486b09517 0x15823b2c9e10ec9))) (q (q (w 0x1dcc32049e192a6 0x17ec53f85c8951f 0x2a46360877294ff 0x1ddc32786670f15) (w 0x2a4e073800a8ccf 0x29d254ac45d08b1 0xd5a54bc5dd0b4a 0x1dd254cc2d505ba)) (q (w 0x1e0432b4a9b942e 0x77c003868b153b 0x205402c87ac953f 0x187c4154aa19136) (w 0x1d9e3c487669547 0x2a963058a810ee5 0x20b2553c3f1004d 0x195c0034aa39546))))) (q (q (q (q (w 0x39400546578cb2 0x19bc3a585c68cb3 0x1d2e30f860c8cdf 0x261e17d89870c81) (w 0x14fa554c2530489 0x15144694aab8976 0x2abe2a28882955b 0x231a558c54511ad)) (q (w 0x1f22559c5410a8a 0xa6c1a44ab58636 0x19b43644ab78ca6 0x14b41b1864e8cdb) (w 0x2ae618d863e8d93 0x3040d049e193c2 0x7642bf85709577 0x2af636087848ae3))) (q (q (w 0x1ad255fc52d0c95 0x104c22d46698cd2 0x2b0e2a188c49583 0x1584562c9530c81) (w 0x2b262d28640958f 0x20624c9c9930df5 0x104c565c5450a8e 0x8bc13c4acd9372)) (q (w 0x8fc13a4acf83ea 0x2b4e23785fc95a3 0x1f22539ca730bf9 0x151c4094ad58a8e) (w 0x2b664ff851695af 0x145a561c5451585 0x66a56dc1510946 0x29740054add8146)))) (q (q (q (w 0x2b7e2a3881094bb 0x2092570c1510a21 0x1d843a84ae38a8e 0x95412d82748ea3) (w 0x2b9610d827484b7 0x164417a86690e81 0xa6c1a146698ca6 0x2ba62a0886c95cf)) (q (w 0x20fa3a6c7890e99 0x6fc3eb4aeb8a8a 0x3640054aed8636 0x2bc6144827695df) (w 0x1da63b487790e9d 0x1c0a579c54111dd 0x2b1a381c6db0f02 0x1bc2563c46f0b4a))) (q (q (w 0x102436d86f18f02 0x187c46b4af5873a 0x2be64ff88f695ef 0x194257dc05d149d) (w 0x282c3ac4afd8bba 0x26d605189b495ff 0x139c27183e307a1 0x2c0e25085169603)) (q (w 0x1cfa582c5dd0bf5 0xf3422d4b078ef2 0x2c2e26083aa9613 0x270621789c109c6) (w 0x114a586c05d08ad 0xf8c2714b0f878e 0x25ae4b586fa9623 0x682589c4290a21))))))) (q (q (q (q (q (q (w 0x27342724b15829a 0x130c1f883aa939b 0x2a365468718962f 0x194258cc7890e19) (w 0x1d442e44a899512 0x2c76103859a9637 0x116a58fc14d149d 0x1f2c0054b2180ba)) (q (w 0x1c54e86da8f97 0x7c00d8a9d873a 0x3ec07e80b1015a 0xa6454f4b23835e) (w 0xb8431b4b25852a 0x7860f0800a964f 0x21aa594c2b3061d 0xd62595c8690a9e))) (q (q (w 0x2a445644b2d86da 0x236409487f89523 0x21ac2a4886c965f 0x15be2bf856e9663) (w 0x14f2599c54510d1 0x157a29dc53b074a 0x1cc43b14b3588de 0x2ce625084e2966f)) (q (w 0x144459dc4c70c25 0x104c2294b3d8936 0x2c4658884e6967f 0x2a5a0c28b04e9) (w 0x130c31b4b4381d2 0x156a5a2c61709c6 0x2c4c28b4b4792ba 0x154406381869627)))) (q (q (q (w 0x2d2e159861a9693 0xc2a5a6c5970ae1 0x187c4bf4b4f854e 0x2d4e4b7855a96a3) (w 0x13f45aaca3d0f29 0x150428f8b578caa 0x13fc54682f696b3 0x2a361bd84870536)) (q (w 0x2d6e1fb84031539 0x62a5aec4170a19 0xd5a5afc2f7141e 0x17441ad4b61829e) (w 0x155a5b1c14f0a2e 0x2d962318449146e 0xa25b3c5dd0b89 0x157a5b4c22907ce))) (q (q (w 0x61a5b5c4d7142a 0x2a725b6c13306fa 0x157a5b7c48908fa 0x4840c34b7192ba) (w 0x25543204b7386fa 0xf342734b758b4a 0x2de628f850096ef 0x156a572cae504f1)) (q (w 0x1c7a5bdc4ff13da 0x1b5c37a496192c2 0x2df6003840b0cc6 0x1640dec1bd033d) (w 0x2cde59b872e96ff 0x17da5c0caef16fd 0x6725c1c5a708d6 0x1640dc8b858282))))) (q (q (q (q (w 0x2e260a1819c970f 0x11125c5c0e116fd 0x1c4a5c6c55f146e 0x283c17b4a039406) (w 0x1c3c4a8855a941f 0x25465b881868e1f 0x61a5b8c4630bed 0x28261bf80d51412)) (q (w 0x162a5c7c4610abd 0x1f325c8c7370ad6 0x29843894b938356 0x2e5626b8a618caa) (w 0x19524b1c96316d9 0x14b45a94b978f2a 0x219452389629733 0x147c5a94b9b9022))) (q (q (w 0x1e1c3c48794973b 0x192c5d0c655173f 0x187443e851f1747 0x1b96372839c974b) (w 0x3dc0d181130f99 0x156c26b8311174f 0x1dd4394870d0c7e 0x147c32587870f12)) (q (w 0x187426184cb10fa 0x1e1c58c84d69753 0x147c5d4864b0182 0x135a58cc61d10fa) (w 0x1d0c385859105e6 0x1cbc39387310f26 0x2eae3c2864c85e7 0x21da5d6c37f10c5)))) (q (q (q (w 0x2d2c2b18baf92ea 0x15340d58b9a9763 0x21cc5d88b9b9022 0x30407180eb0f9a) (w 0x130c27084e3075a 0x1d025d8c87b0c3a 0x16942c586551422 0x261430b4a1190ee)) (q (w 0x2e925d8c8311762 0x1f34070881106fe 0x1e1c3c487751572 0x176c2a0851f0c96) (w 0x138c43e861d10c6 0x25cc3204ba58986 0x21cc43b85a50b16 0xc6c27383ad1767))) (q (q (w 0x2ede050800a976b 0x20c427487cd176a 0x184c2b1861710c6 0x1e6432a4bb5974a) (w 0x284650888729773 0x2044431837f0a82 0x1f3418d8bb29777 0xeb44318bbb01c2)) (q (w 0x158c5da84e309c2 0x2ec443d8ba50c26 0x27142c54ba590da 0x155c4e9864a938b) (w 0x2ec630e887d0a3e 0xc443b086b505ed 0x43c3af80d506fe 0x1dc03a85f71022)))))) (q (q (q (q (q (w 0x21dc23c85a500b2 0xa4c2ed845d10e6 0x1de4188bb680eb 0x26c5cd80750f99) (w 0x354418800b1376 0x16423c40759022 0x218c03b80750d6b 0x185c4c2887b10d6)) (q (w 0x11745d883a51062 0xf4c229845b0bb6 0x1d64368ba51662 0x21dc2d2846314e9) (w 0x1f342ed88630636 0xacc0758b9a94eb 0x185c3e6887b14ea 0x138406084c309d2))) (q (q (w 0x155a53ac87309ce 0x27124b6c79112da 0x1c4a4e2c5a508c6 0xdfc5ca47138e62) (w 0x271443b4b9581aa 0x19545cf86509737 0x184c2b18b9a973f 0x176c2a583b91632)) (q (w 0xf4453a887b10d6 0x21cc436807510d2 0xd24336879c80eb 0x20c451543498caa) (w 0x145c28684c70c2e 0x2edc271407580ea 0x162426882fc94eb 0x13f44318ba906f6)))) (q (q (q (w 0xad405088650c76 0x26ec3ba86b10e2e 0x1e143c487930016 0x20c428f864b0f0e) (w 0xa4c30e83f50bb6 0x184c43e887b0c36 0x2cc443688730b9a 0x28ac28844d190d6)) (q (w 0x131c53a84d10b13 0x20c4309861b0986 0x204203ac0750b9a 0x1b6435c44d18336) (w 0x195417b879d0b9b 0x32c35cc31b0d63 0x2c664ac88769457 0x192c3c387890eea))) (q (q (w 0x21f443d861d0a3e 0x1cc43c786509663 0x2e962ad8b9b8e5e 0x155a5d4c3630685) (w 0x2ed62fb8bb1966e 0x81a5dbc1c1033d 0x79c2de859b130a 0x21c41d285ef0ada)) (q (w 0x1d42b6861b1062 0xf461e884e080eb 0x184c30d82db0c6d 0x20425dec8711777) (w 0xdfc3d48bbf80b2 0x1e642fb865508de 0x1d043c987610eb2 0x21ec2d2858b0e76))))) (q (q (q (q (w 0x21dc2298457075a 0x2ed25e0c87310c6 0x21a4231887b0b4a 0x2f0643988771782) (w 0x293a5e1c3d308a5 0x147c2a08bc1056a 0x256443d4bc18ac6 0x1dd430b861d10e6)) (q (w 0x187432587870f12 0x176c5de8bc10c2e 0x147c43b84310856 0x21c403a83ab10fa) (w 0x2f061048308977b 0x291c1bf82b310c5 0x2ef4286886c978b 0x1d41d584350856))) (q (q (w 0x118c5da4bbd90e2 0x15b45dd4bc78a3e 0x21c403a8bbd1793 0x2ef62528a4e80eb) (w 0x27b42ae4bcb9786 0x2f2c5e38868979b 0x1d42ed843110fa 0x21dc43d85a50a82)) (q (w 0x2bfc2694bc790e6 0x2bfe23183b90bee 0x157c18880c1174d 0x1c44396864109aa) (w 0x17dc3af87610ef6 0x2bfc4348bc308ba 0x125c25f84b910d6 0x21ec2d28bc70756)))) (q (q (q (w 0x11ec2ed887110ee 0x12fe2a0887300ea 0x46c0ae81750fdd 0x293a3afc1a306ba) (w 0x10ac1d58ba7893e 0x12fe25f807510e2 0x21a25e3c0d5030d 0x21ec2d28aff1786)) (q (w 0x150c215843110ee 0x128424d886b0756 0x176c43884bf10da 0x12fe439807508f6) (w 0x1b6a4cac9950ca9 0x1b6e1ce87350f02 0x68c0d381730fdd 0x1b8c392876c95ff))) (q (q (w 0x162a5e5c39d0c62 0x281426a4bcf8b4a 0xc9c1844bd18e56 0x2f56101859a97a7) (w 0x115a36fc6df0739 0x21a43d48aff177e 0x13fc231846f0236 0x1ca438b85570ab6)) (q (w 0x1e1c3c287890f26 0x187431b82e30c96 0x21f428f854110e2 0x219419c86548f0f) (w 0x1c5c4dd865109fe 0x1cc43c9879b0f1e 0x118c2ab872f0e4e 0x2a425489f910d2)))))))) (q (q (q (q (q (q (q (w 0x13dc23d87870c2a 0x21f428f856d0a82 0x10ac21a84310872 0x1d42ed88710756) (w 0x166219cc877097e 0x2e9c19c4431879e 0x262c2d0433980ea 0x129c00544bf8b32)) (q (w 0x1d4418833910da 0x1b0c3c48b9680eb 0x2f0a361c3450673 0x204238bc45d07ea) (w 0x2c54980dd1726 0x1c945c847879062 0x1c5b786610b4e 0x135c2018489001a))) (q (q (w 0x1c2c49a844b09a6 0x1cc43c987430df6 0x150c2ab872f0e4e 0x140237dc4630772) (w 0x28542ab470b8266 0x11c402f498b89ae 0xeb4270899108a6 0x1e5c3bc873f0b16)) (q (w 0x21c4408837f0caa 0x2d1417180aa80bf 0x2894549800b0c2e 0x20c41bd88651376) (w 0x38427a4a2590e2 0x162c1d684e109ce 0x19543cb87790e7e 0x174c2b1805f144a)))) (q (q (q (w 0x1d443883ab081e 0x2d0c2dd830a80bf 0x1cfe52382b30c2e 0x138427380e309e9) (w 0x2e2c23787a88f2f 0x3ac27184f50aae 0x1c9c3cc86550e7e 0x1cec3a087930ec2)) (q (w 0x218c3cb83ad0b16 0x20c42a0851f00be 0x174c2b1887b0b4a 0x1d443883ab081e) (w 0x185c0f6863680bf 0x2c0a880a50482 0x175c02f886d1626 0xeac03a8831081e))) (q (q (w 0x1b8c1ce405f90e2 0x162c39283b10dc7 0x184c0ef85630d26 0x1874314862b042a) (w 0x1d8c4ac86410bfa 0x1cbc398877d0e86 0x16945da85570bd2 0x1044286473f88c6)) (q (w 0x1cfc28c851f10da 0x219c02f88691666 0x1074439886f105e 0x21ec43b88710756) (w 0x1e5e2b1861280bf 0x7ec1ce89f70d35 0xed41df82eb0422 0x19542c5858d0c52))))) (q (q (q (q (w 0x1e6c3a189590c82 0x155c39787310efa 0x21a42078bc308ba 0x20bc433851f0e7e) (w 0x21ec2d2841d10de 0xeac435854910e6 0x21c45dd856310ee 0x2cac39f42eb80be)) (q (w 0x14642178bc310d2 0xbac43684110a1a 0x21bc417886700be 0x21c41d5841d10e6) (w 0x17e43e887b10ee 0x156a175c9530c75 0x25b432a472f834e 0x112451b855c8f33))) (q (q (w 0xe724b6c04f0f37 0x28e42af47038e06 0x1c7e398871e93ef 0x46c1a8834910c9) (w 0xa4c2eb8517045e 0x28e606a82f6944b 0x1bea57fc96910ed 0x21ca37dc51f0bce)) (q (w 0x25ac4ac4aff95fe 0x179c5da496b926a 0x20440988b6e9657 0xfd402c8b5916f2) (w 0x11a45e184590f52 0x1c642ab845d08de 0x1e543c987890e4e 0xeb41da83bf0f22)))) (q (q (q (w 0x219c43b8a110caa 0x21ac439886f105e 0x1bec4e243bf8a3e 0x21ec437882f10ce) (w 0x204238cc86b0772 0xdec4324791978a 0x180438c88768f2b 0x1dc0cd471990e6)) (q (w 0x1ad422d40778282 0x19640cf46b59786 0xdec43182b515f6 0x14f40dd807710ca) (w 0x1e4443483a51062 0x1ea45bf87cc80ef 0x135c23780f70182 0x1c9c38885570ab6))) (q (q (w 0x1cec3a087930ec2 0x21dc2d28bb30b16 0x26c00540f790e6 0x20c41df8077099a) (w 0x1c6443484f700be 0x185c30985630b7e 0x174a03bc87d10f6 0x1bec43b453d882a)) (q (w 0x21bc417886710d2 0x1d7c32746598b7e 0x1c6c3c5855b16f2 0x2c6237dc51f0e56) (w 0x155a39dc7790eee 0x147c39586fb0e2e 0x21f459886590e76 0x1dc30e84cb098e)))))) (q (q (q (q (q (w 0x21cc43d805f0c02 0x2940cd407790d6 0x29a457d8aef0cb3 0x3dc5c081bf075a) (w 0x13cc41883bf0f22 0x16fc38c88690a3e 0xd0a1dfc87b10d6 0xefc43e43398672)) (q (w 0x130c30986170ac6 0x21da03bc05f00ee 0x29d21dfc873179e 0x2caa37dc6171062) (w 0x1c5e2d2873f08c6 0x2ecc18d898510c5 0x2a4c27347199062 0x1c664188719075a))) (q (q (w 0x20443c881ab1739 0x253c3e6887b0e32 0x184c30b85630df6 0x1dc02f83a510e2) (w 0x1c665d688108df7 0xeb42b18baf10e5 0x130c53a84e10c36 0x17c41886fb0c3a)) (q (w 0x1de43e807710f6 0x1c5c4e2864312e9 0xeb435a46fb8772 0x1464512879101ee) (w 0x1bec43489890826 0x1d4437882f10ce 0x158c30b8873074a 0x1dc436886b0c26)))) (q (q (q (w 0x21f443b805f10f6 0xee44b5887681ef 0x14344c483f510d2 0x17c07b861d098e) (w 0x1dc436887310f6 0x26241e840f790d6 0xf4426085888d6b 0x1dc43680f71062)) (q (w 0x28922c4c61700be 0x145c1a889ff148e 0x20c42c484130bae 0x185c03b886d00ea) (w 0x130c26386b48b13 0x1dc43680f70b12 0x104c56c405f80be 0x20c456f854110da))) (q (q (w 0x13fa02fc05f1666 0xd5a03bc65516aa 0x16260a080f786de 0x111235ac0a10335) (w 0x16f458e46fb8772 0x2c12082b503ce 0x1c5e43888311376 0x28ba39dc3cd09c1)) (q (w 0x1d42b6861b0e2e 0x7d42c6405f80be 0x1cfe02781888e2f 0x15ba3a0c09b14b1) (w 0x75c15f456f83b2 0x81e0e98206857f 0xaf22b9c1d90ae5 0x75412042bd83ae))))) (q (q (q (q (w 0x9160ea82448483 0x82a121c1d50485 0x75c160420b83a6 0x16562c085948583) (w 0xaea31ac5850c69 0x75c15c42bb83ae 0x16ee2c285ba8573 0x16f231bc5850c6d)) (q (w 0x160c2f745bd8b02 0x1d7e0eb89c88bdf 0x2aa23bbc585162d 0x131c593479183aa) (w 0x8de0e682368f27 0x18c22dac5790b69 0xe4c1e246318afa 0x102e1ca840a878b))) (q (q (w 0x16da204c3950811 0x15e42dc45b78af2 0x18be2be862e8b73 0xa7a151c1cf0545) (w 0x72c0fd429f839e 0x124e1cb849283f7 0x1242247c397091d 0x73411a4491872e)) (q (w 0x7f60e581fc846b 0xf021e1c3930785 0x7442b443c18726 0x159e0e885668ad3) (w 0x12622b5c1d10ad5 0x15345b6449981ba 0x25ae2a08b789063 0x2be24c2caed11cd)))) (q (q (q (w 0xdfc5e349c590ba 0xa860e782a09393 0x2df20eac1d50015 0xdfc5af49ff872a) (w 0x28962a18b6a9423 0x2e3252cc39516b5 0x15045ce4a698a8a 0x2a4e1cb8b6e94eb)) (q (w 0x25424c5c5431315 0x15045bd49518a8e 0xbce32982f29553 0x1a56cc1a91061) (w 0x198c00346618cc2 0x196e32d80068cc7 0x1a32ec65d000d 0x19c400c40078cbe))) (q (q (w 0x197e34581de8033 0x77a338c68d03bd 0x1a440ef468b8d1e 0x77e34981de8d1b) (w 0xe02347c6d50701 0x1b441c046918da6 0x1a4e36e839c8703 0xf7a1cec6e10739)) (q (w 0x1be421243df8dde 0x109637b84248da3 0x195225bc709096d 0x1e2421246558f3a) (w 0x12de3c484b6884b 0x1b421efc77907bd 0x1cc400c46d18ec2 0x19d636c86748033))))))) (q (q (q (q (q (q (w 0x19f233bc6d90ced 0x1e0439a467d8db2 0x1b563c086e68da7 0x196a34ec7810d39) (w 0x1e0c338465b8f06 0x1a4e3c186928ce3 0x1a2a32ec7710cb9 0x1dc436f468b8ee2)) (q (w 0x1b763ab86ea8db3 0x1a32003c757000d 0x1d5c1ce468d8eae 0x19863928660873b) (w 0x1a6a36fc7250dc5 0x1b5c351469b8dae 0x1a9e36b86a68d47 0x198a35fc6d70d7d))) (q (q (w 0x1b5c34746638dae 0x74e0e9800a8d1f 0x2a0f2c1e50015 0x75c00541d983b2) (w 0x78e0f1800a83af 0x2a36bc83b0015 0x213c00546e1901e 0x1b9e42c800a8dc7)) (q (w 0x2a375c8570015 0x217400546ef8fda 0x1be6429800a8def 0x7ca005c7a70015) (w 0xe642b440098012 0x159e1cc856683e7 0x7ca2b4c3990ad5 0x15dc2b341f38aee)))) (q (q (q (w 0x15a62bb85688acf 0x16522b5c57f0ae5 0x16143c945738442 0x1c262a889c88b2b) (w 0x2e52392c54516c9 0x152454647318aa2 0x1d5e32185f68e6b 0x1bea3b0c3ad08a5)) (q (w 0x28f437e46fb8802 0x1dc60948ba88dfb 0x1de61bd80eb10c5 0x1e062d585ad12f9) (w 0xd6c1ab82550485 0x17ea3c4c0a70f07 0x283426a4793932a 0x10345e1479d8c7e))) (q (q (w 0x1fb609187088f4f 0x186a407c4bb1675 0x114a25ec615097a 0x1d445dc483b8832) (w 0x213e43a887716ce 0x214e06980cf0cc5 0x27d428048578316 0xd8c29181290ca2)) (q (w 0xeec1d78a9c90b3 0x1e5e23d879690bb 0x293a4e4c0a90951 0x11ec30b4a0d8012) (w 0x2bb60fa859e951b 0x2e7a577c0c10331 0x2be643a88770bba 0x2c5e15a80e50615))))) (q (q (q (q (w 0x13523c9c5dd0f25 0xdc2044b1988f6 0x11ec2884b1d8b8e 0x139a595c11b164f) (w 0x19ac0c34b31894a 0x285c3274b3392be 0x1341de844a9677 0x2d0e2468a58877b)) (q (w 0x13525a2ca170e79 0x1e725aac4ff147e 0x1de4523479d8196 0x18242e0864a8ef3) (w 0x21925adca1709fa 0x39452747798ef2 0x2d9612c85ee96bf 0x2db62e98b6b8bb2))) (q (q (w 0x25f25b7c0cb09a9 0x26fc2d785b1049e 0x1e142fb85fb0c9a 0xc6c3ce4b798eb2) (w 0x199e333863e8f3b 0x15944ac8a7116cd 0x53c2894a718c3e 0x135c02289aa96f7)) (q (w 0x17a42f3897c9357 0x26564ca85f696fb 0x2db25bfc5dd0bed 0x148c27f4b6d8826) (w 0xa4c1ab4b818246 0xe6e1cd84909717 0x1242506c8711419 0x10045ab44918e06)))) (q (q (q (w 0x2d5e00883c48e07 0x16d25c6c4630f31 0x38427145b58432 0x17f410a863c9723) (w 0x17743254b938b62 0x46c23d84fe972b 0x2e7e2b3860a973b 0x11125d3c56d0a79)) (q (w 0x21da5abc44916ae 0x15b42e94ba9971a 0x2ea428f887c975b 0x2ece1e584e4975f) (w 0x18ec32082cf0c61 0x108c21084448c63 0xc40068662977f 0x124a5e1c44b088a))) (q (q (w 0x24626984d70122 0x1c1402f83d50739 0x21bc269809108f6 0x1442048c87910ce) (w 0x16d431f439d8286 0x28c52744938c76 0x19322dac5110336 0x17a45e2c5fb049e)) (q (w 0x159c30582c503be 0x18ec2d786df0e6e 0x29ec30f8b511726 0x2e5c50b89fb128a) (w 0x18ea5e3cbb914d6 0x25325ebc5f70c86 0x2f1c43c8091075a 0x20bc433886f0b7e)))))) (q (q (q (q (q (w 0x2f6643989fb140a 0x2de4166824f06d1 0x2de630f8b510c9a 0x9240ef89bf0469) (w 0x7cc42785c7080a 0x21d42ee85fb16f2 0x20bc433886f17b2 0x2e5c50b874d12ce)) (q (w 0x1cdc43b8bb914d6 0x1b7c34f86cb0b4a 0x168c2d885af0db2 0x14b4294852517ae) (w 0x27ec4a2886710de 0x21dc2318bb914d6 0x2f5e0a38a4e880b 0x14ce36c87230a65))) (q (q (w 0x21ec435840510f9 0x1cdc2b34405975e 0x14342518a4e8e47 0x2f6e5eb851097b3) (w 0x14b43f785190942 0x2f7e231887697bb 0x17743658b790bf5 0x25642d78bc70db2)) (q (w 0x187c31d8bdf10ee 0x14a42928bdd10f2 0x20bc433886f0a5a 0x10145d7886d10f6) (w 0x285c4fd894512ce 0x21f45dc8a6b172e 0x1b663328748880b 0x156a202c4051751)))) (q (q (q (w 0x2de632789d393a6 0x21c45e483a100bd 0x2ebe30f8b949753 0xfd42244bc790fa) (w 0xe7c2f74bdd808a 0x2eb42ec807504b2 0xf942cd40758ada 0x2f442ad4be18b42)) (q (w 0x2f8e170863697a3 0x1fbc408852d0e5d 0x14f2397c149029e 0x2f962b68bad0852) (w 0xd6c1ac82d70579 0x2fa60d3855c97cf 0x2fae28980a70955 0x28025f6c0a50615))) (q (q (w 0x2fbe28886170236 0x134a5f8c31112fd 0x2a43c44bf38772 0x2fd61ae864e8f13) (w 0x2fde1b6823d06b1 0x18325fcc5e70bed 0x144a5fdc29308f6 0x159c3044bfd87ea)) (q (w 0x300620b851297ff 0x1572601c2b30611 0x50c3f74c058a5a 0xe7623d839c980f) (w 0x302629b85350755 0x174c2ec843516c9 0x302e4b7855c96cb 0x21ac40887870335))))) (q (q (q (q (w 0x6e42da4c0d8346 0x2e6c2ae45b58286 0x166a5cdc52d06c6 0x2f740ce4c0f840e) (w 0x39c5274bdd8a26 0x304e23d850c9823 0x24ee260842f1275 0x14425f5cbeb0a19)) (q (w 0x29415e4c15828e 0x289260bc35506b2 0x8d260cc1ab018e 0x182234ec65f0d3a) (w 0x166260dc9fb14f6 0xac41874c1d8b46 0x2d0e2408b42983f 0x66a5f9c48717e5))) (q (q (w 0x29845f94c218236 0xacc11e835494c3 0x118c2ee8bb4847b 0x10d4215850c9847) (w 0x309e36d81f2984b 0xeaa614c9e30ea5 0x118c5bf4c2b885e 0x30b636d856896ff)) (q (w 0x272630989c90c29 0x197a617c2b31781 0x30ce2b48c318da6 0x6723b0c3f50ec1) (w 0x13f261ac0590372 0x282c4f584d30ec2 0x2d941d28bea8ec3 0x46c2684c3796da)))) (q (q (q (w 0x135427f80c102fe 0x13460d187130e3e 0x6c44088c071819 0xf342cc4c078356) (w 0x1643c3819e981b 0x6ac0da88110f52 0x1640ce4c398346 0x2bd601b8af49877)) (q (w 0x2d4a61ec4b91311 0x2faa268c95f09a2 0x121c2684c3f881a 0x310e60888109883) (w 0x102a622c6710d49 0x5c2623ca1b0de2 0x12745274c498076 0x30fa625cbeb0a1a))) (q (q (w 0x6cc2ae4c3f874a 0x104c61b4c4d88de 0x313e59b85fa986f 0x139c060818b1885) (w 0x1a244f584fd08f6 0x30e42ad87330e4e 0x103c022894f0f9a 0xf344fc845907ea)) (q (w 0x30e6202886910e2 0x135426980150785 0x293c05184e49887 0x1392628c73b079a) (w 0x130461e4c538f0e 0x21a461c8c50987b 0x11743cc4c39880a 0x30e64368c3918ab))))))))) (q (q (q (q (q (q (q (q (w 0x21e443e861f15fd 0x27e261cc87b1872 0x21a461c841318aa 0x2b6c5274c57880a) (w 0x174c2ec82590482 0x30e462b85710826 0x2d4a12cc40510d2 0x302440887ef034e)) (q (w 0x11bc3d48c4b00b2 0x21a422b88710f32 0x29c5274799880a 0x30e620989890a26) (w 0x114c1e4879910ed 0x21e4620886d0826 0x3154435840510d2 0x310461b886c8f33))) (q (q (w 0x96443587990ae2 0x96643c840510d2 0x81c24a80e916ed 0xfbc20683ab149e) (w 0x8844388c5113f2 0x310630f864e8f33 0x12fa625c44f0a19 0x1e145e34c5187de)) (q (w 0x2f1e43a887712ce 0x21ea4a9c9530ab5 0x96643c8259178e 0x13f43c3847b09cd) (w 0x314a3c3c45307ea 0x21c4229840d129e 0x2f1e2678c070f9a 0x7de2d681f70b19)))) (q (q (q (w 0x1d82603c0d50315 0x2ef402f4761890e 0x13f25dec787078e 0x18ba3cbcb670f2e) (w 0xf0a629c6df0eda 0x10a45854c558022 0x155c22e878698af 0x259c4af87270e3e)) (q (w 0x21a41e6887d14ea 0x11742ab4787880a 0x259c5a98727178e 0x21a41e6878710da) (w 0x11ec2684787880a 0x20425d4c86b1752 0xeb402c84d701a6 0x101c22984570cc6))) (q (q (w 0x1ea4372879707ea 0x11bc234846b0c3a 0x1d342ab864b08ba 0x1c9c3c287130e3e) (w 0x257c5cb847d0912 0x21d42ee84d112ce 0x20bc433886f1752 0x1014434887d10ee)) (q (w 0x104c03a479790d6 0x7cc58e884e80eb 0x18a450d86d30de2 0x155c325846908d6) (w 0x2e5c39387850e9a 0x1d443a85dd12ce 0x161c3c3879710da 0x1014434886710de))))) (q (q (q (q (w 0x21ec43e88770c02 0x854140407584b2 0x2be42ee85f9049e 0x1b945de86a710ea) (w 0x1174237846908d6 0x1dcc38f85570c82 0x257c31487270eb2 0x21bc53a8aff12ce)) (q (w 0x1694202886910ce 0x14fa353c87710e6 0x145c1cf83a117ae 0x1284209805f1312) (w 0x184c30e8afe80bf 0x21b4250805f0ade 0x21f420288690d4e 0x17e03a825910f6))) (q (q (w 0x77c328824f0bf1 0x163436f821116fa 0x19042b1846908d6 0x1e1458386130aae) (w 0x18ac39387590ee6 0x27ec23d847d0c3a 0x21bc2688aff12ce 0x21cc2d2882f10ce)) (q (w 0xeb4048447d90ee 0x155c22e846908a6 0x257c31487270e26 0x104c43b8aff12ce) (w 0x1804202886910da 0x93c10a86648123 0x11ac37285f90c82 0x18a43ac877308d2)))) (q (q (q (w 0x259c57c8bb50c56 0x24443a85dd15fe 0x169402f886b08fa 0x21bc43e807510e6) (w 0x21dc12c882f10ce 0x294288405f90f6 0x3a427140758c2e 0x54428b4091894a)) (q (w 0x18745fa4259894e 0x134625284e288fb 0x1a9e1cf83a509d9 0x1fba378c2d70571) (w 0x187430b47878376 0x2be615b835a8f2f 0x185a57fc9ad149d 0x1db223ec35708fa))) (q (q (w 0x2cdc2af476d8dbe 0x1e6422e8b1d8bee 0xf3460685a10b46 0x171c5c18af48f33) (w 0x2ee4427874d14d6 0x219c4378565172e 0x21d443b85dd080a 0x135c62a8964909f)) (q (w 0x62257ac9fb140a 0x8cc09785c90062 0x1b544298af49753 0x149423586e51436) (w 0x11744aa48538a52 0x104c5ec49558c76 0x17c28f886d0a32 0x21ca57ac40510d2)))))) (q (q (q (q (q (w 0x15ac42785dd0f32 0x10144348af510ea 0x147c43685290a4a 0x21f443b887900be) (w 0x134c3978b268f33 0x2ea436a83c310ca 0x11ac4298a1b0002 0x20bc433886f0abe)) (q (w 0x21b429485250a32 0x1774202805f0a3e 0x1c4c33589670e4e 0x213c5cb874d12be) (w 0x1e644358c3910ea 0x1464202886910ee 0x147c43685290a4a 0x1cbe43e887900be))) (q (q (w 0x2cd2429c47b17b5 0x21dc57ac9670e4e 0x6e457784d4964f 0x257c3d4871300b2) (w 0x50c2028869164e 0x11ec3cc886b10da 0x21b428c81430a22 0x14b43f7872f1022)) (q (w 0x6e643e805f0a3e 0x293c397c4a71829 0x14b43f781b90f33 0x146443e851f10da) (w 0x28c39d41b980be 0x2dda577c3cd09ca 0x1662593c0a7013e 0xbac2af4ba998a2)))) (q (q (q (w 0x1dae389876a85d7 0x17f25dec01b01f1 0x11bc59a8bd7966e 0x2f1e1e68bc697b3) (w 0x16641d6885309a5 0x1c4c3ac85f70b46 0x21ac2ee895f12ce 0x6e42aa8bc710ee)) (q (w 0x30e443a852d0fde 0x17c28f886d0a32 0x21ca429c40510d2 0x15ac429884f909e) (w 0x14a429285191872 0x21a402f851f10da 0x134a429c879080a 0xeb4227886b1826))) (q (q (w 0x17dc2d18599181a 0x257c4b387130eb2 0x30e443a856b0bba 0x6e42aa851910ee) (w 0x21a402f851f10da 0x213c43e8853080a 0x146420288691872 0x147c43685290a4a)) (q (w 0x1e6443c805f10fa 0x21b428c852d0fde 0x17e02f887d0a3e 0x134a0dcc48709a9) (w 0x16942fe4405890e 0x213e4dd83568f33 0x1e72429c0e50335 0x5c25e3c61f090e))))) (q (q (q (q (w 0x27bc1a24bdb86ea 0x2fd6380875293df 0x1fba609c5cd05f5 0x14b45d24c51838e) (w 0x31565d885fc974b 0x313e2378c4f1669 0x2de262cc52d16f1 0x252262dc52d0366)) (q (w 0xba414f49498b4a 0x159c304860b090a 0x199432f87390d52 0x187c333448596fa) (w 0x317602c819e8d53 0xffe2e383ff0469 0x5242888bfb06ad 0x317e4298a4e97f7))) (q (q (w 0x3186315862916f9 0x1212631c42d0081 0xd941b185b10b5e 0x18fc31d895906ce) (w 0x187c3278baf0c96 0x1ca450b87271502 0x2e7a242c72b128a 0x286c5be86d3058a)) (q (w 0x149429485af0bba 0x18fc31d89590c9a 0x1c9c540861f0c9e 0x1cac4a28729142e) (w 0x16c418f8640973f 0x11ac2d785fc98cb 0x31a609484fe98cf 0x17ba25fc56d097d)))) (q (q (q (w 0x74a635c63703da 0x2a4c26a4c6d8146 0x145c44383f70806 0x11241d783bb07ea) (w 0x1c9c51a8a0b0896 0x31be44488330abe 0x27725b1cb630c35 0x175c4474c71827e)) (q (w 0x2772639c5db0bba 0x31c40cd8c7581b2 0x31de3e787f1036e 0x187463cc6171125) (w 0x31f61d78c6098f7 0x29644498259110d 0x222441986290c3e 0x223a63fc3f50116))) (q (q (w 0x17cc3254c81847e 0xac349806b0a4a 0x31fc32d863b07f6 0x112c22483af0776) (w 0x19d451a8a17128a 0x1ccc39387290e56 0x22244198881166a 0xae04584630a86)) (q (w 0x68c0da88350f9d 0x1140be83810056 0xccc4488895112e 0x31bc0d887f08057) (w 0x28c05087cf0b12 0x7040cd88350182 0x1140a5802b0f56 0xccc44884630a86))))))) (q (q (q (q (q (q (w 0x6d4637402b93ba 0x30406c80a30f9e 0x31ea035c5430336 0x6cc5548c5b090e) (w 0x1fc4443852d06c6 0x4fc0a680a5014e 0x31f21c0c5430236 0x251462d844b18ca)) (q (w 0x1cac1b18b9b146a 0x2cd43f887cf0e4e 0x1ac0d181bb037e 0x277402b87ab0702) (w 0x2204015887f10c6 0x225c02288891066 0x22442318543112a 0x14b44d98c768057))) (q (q (w 0x225c4b38b8d0e4e 0x1ae01585431122 0x146428f8bdd110d 0x31c45dc8b8d0dfe) (w 0x22442318543112e 0x1ac3d581c10056 0x1fc42968b8c80d7 0x22442a1889700d6)) (q (w 0x1fc2015c9db0056 0x68c0d9819b027e 0x139c228851680d7 0xb340ef43818946) (w 0x14841d68a3a8d27 0x29c3f8888709ce 0x1514022813f029a 0x39c03589db08ca)))) (q (q (q (w 0x15c3d5802b110a 0x27da41ac86313ba 0x28ee2a284e7075a 0x21fc5cdc23f06b5) (w 0x13fc2008129111e 0x1c9c51a89eb0892 0x2f762a285210aba 0x221c5ee81bb0fe1)) (q (w 0x28ec23d80a90946 0x15c3d5846500d6 0x20d40cd804513b6 0x221443189dd01ce) (w 0x50c443402b8056 0xa2c13b406b8fe2 0x276e04f89dc906b 0x31ca5eec3630ca1))) (q (q (w 0x2eda637c5dd1902 0x2ede01587ab13b6 0x1ae296851f00d5 0x31ce2d785b116f9) (w 0xa8263bc14d13b9 0x193c04a82c90c0a 0x2561b1834702c2 0x25443f814b13b9)) (q (w 0x9fc4318275045e 0xac444827b04fa 0x285c399866d0cfa 0x31dc44384ff0e52) (w 0x157439389eb0236 0x1ac5db889108de 0x12046394095912e 0x193c5d683651126))))) (q (q (q (q (w 0x16bc2d28c61111a 0x22042fd85fd0bb6 0x2c1444788891066 0x225404a85fd0b62) (w 0x1ca450b872d14d6 0x221c27f850107ea 0x1c9c4f5811b18ee 0x2edc448846f0aba)) (q (w 0x1fc2035c89700d6 0x221a035c06b18e2 0x1ae035854118ee 0x1ac63881b30fe1) (w 0x187c63c406b976e 0xd8c62d80958c3a 0x28c050835710fe 0x1eac44a88970712))) (q (q (w 0x6740dd87f10382 0x2774015806b0342 0x221407389dc8543 0x1ac0d082a10a86) (w 0x4bc331402b8056 0x8fc5a0406b8256 0xb2620789428543 0xd6a1a3c14f0a2d)) (q (w 0x27725a0c35905ae 0xd625dbc88b0012 0x12e403a4c778292 0x1d641d84c10986) (w 0x13b406e84a516ed 0xe9403a483b89ea 0x2aa241dc83b00eb 0x158c60e4c798a42)))) (q (q (q (w 0x130c25c8612983b 0x31f611f835898f7 0x9e263fc56d18f5 0x2902640cae50416) (w 0x9e2520c405090e 0x14323c8c2770f22 0x166a641c513014e 0xac4094c858402)) (q (w 0x32264a2863a990f 0x2a4a645c05d08b1 0x27b427e4c8d8092 0xab41aa4c8f8ab6) (w 0x175421584149923 0xe842794c938bb2 0x1db431844f189e2 0x157c1ef872a89e7))) (q (q (w 0x218a00fc01f036a 0xadc1ab43df8516 0xddc1ba8bb68c63 0x19044b9858e8edb) (w 0x5dc04c817a92e7 0x2eb42b68b6a992b 0x325e100827296d7 0x32661b6836b176d)) (q (w 0x326e1ac80a506a9 0x2e7a150c05b0541 0xa4c1aa835d1726 0x15b4449861f0c16) (w 0x222441988810ac6 0x1cac4a287271502 0x1025c9c9e30ec6 0x32760b9817504c2)))))) (q (q (q (q (q (w 0x327e196832f176d 0x3286091854d0311 0x2b7a651c3c90755 0x114433481f50f22) (w 0x54c04f84e7075a 0x142c5658a5102b6 0x2b3457185651372 0x2972334c29b0666)) (q (w 0xc6c33487e9028e 0x10344a78ad51056 0x296c52889b91596 0x2b8452e46698a8e) (w 0x142c2848669102a 0x2972334c5471372 0x19a4414861b014a 0x142c56685870ade))) (q (q (w 0x2972285c5471372 0x142c4118669964e 0x142e2a38acb14a2 0x19a6565866914a1) (w 0x312a652c1b30fd1 0x29724e0c4e71382 0x329e28b8c4b813e 0x26e41d584951382)) (q (w 0x32a652d8a511596 0x138449d8c4b0a21 0x2b2c4e08ca9089e 0x294452d83ab092a) (w 0x2b2c23884731372 0x1256625850e889f 0x29442718ca71371 0x159455189749383)))) (q (q (q (w 0x130428649759056 0x296c4dc83ab1382 0x2bf454385c69383 0x27044a18ade950f) (w 0x2b2c5288b0f1596 0x1e1436449c1889e 0x185c1a2861d0d82 0x1b062eb8571045e)) (q (w 0x29444dc84a31381 0x7d42d046c994ba 0x185c0f486369383 0x16642cf856b040e) (w 0x2c3e3b98ab895bf 0x312e52880e914b9 0x1384273850b15ae 0x25d4414450b94a2))) (q (q (w 0x128c052861b12eb 0x329c59e8974994f 0x294c2b78a5d0756 0x296c1d683cd078e) (w 0x2b2c4dc840d14a2 0x1b245668ae3104e 0x29c430d882892eb 0x128c27380a11056)) (q (w 0x29442c3856f14ba 0x2b3457189b907ea 0x25d441688270d92 0x20ec1f78ade9953) (w 0x2845d4856b00ea 0x128c57784e71896 0x296c22c8a5d00b6 0x1d64dc8acb14a2))))) (q (q (q (q (w 0x25d403a8ca914a5 0x1d622786c9159a 0x2052227c46f152d 0x12544dc46c986ae) (w 0xc6c2278826892b 0x1d43d18c4b15ae 0x20ac2738ae3105a 0x2944270894f15aa)) (q (w 0x24ec24a444f94b6 0x139c227840d08a6 0x2b2c5288a5b09c2 0x28b457e444f9372) (w 0x14344dc449588de 0xd8c24a88268a1b 0x2b8c4168151102a 0x30243f481b30a32))) (q (q (w 0x2944565844f078e 0x1d43d18a5b1372 0x29744dc850d0a2e 0x20ee21784788a1b) (w 0x2a241ae83630d91 0x28441688270bba 0x203c3f484e314ae 0x14642848c090982)) (q (w 0xfd42c3856f15c6 0x296c1e3840d0756 0x113c4dc850d14ba 0x209a284cacb14a2) (w 0x2b8c2848511194e 0x29741d685870ade 0x113e528844f1372 0x17da284c29b0c15)))) (q (q (q (w 0x2a8c2d286091516 0x14b424a450d9056 0x11bc2ee850c8d93 0x12844148a57104e) (w 0x2944571844f08f6 0x20b403a87a31372 0x113e2518a5c80eb 0x1382286c9b914a2)) (q (w 0x25d64c48b3f1276 0xeac61286c10ba5 0x138c40a84c106c6 0x297404f8151014a) (w 0x25d41e38c090fd2 0x14344c485170236 0x194c4168075159a 0x26e45658a5114b6))) (q (q (w 0x1a2c37940758b0e 0x2b342b58ba88a1b 0x1d441183cd14b6 0x26e452884a11596) (w 0x138463684e48d83 0x1dfc18d8c128de7 0x304625863b15ae 0x2ddc4158aa315aa)) (q (w 0x7d437986c1129e 0x15ac2cc85a10b46 0xf3452d86531052 0x2b3452880751046) (w 0x1b0656589b9081a 0x185c357861d161d 0x29740fa80a105f6 0xeac18d83ef0b3e)))))))) (q (q (q (q (q (q (q (w 0x20ac56a84c115ae 0x253c28880c11896 0x12844988b770a16 0x296c329840d0d82) (w 0x1d441183cd1372 0x143a285ca511596 0x1bcc49d8a5d0946 0xf344fc89b914b6)) (q (w 0x142c3348acb14a2 0x25d2357c0751046 0x1abc2d0856b089e 0x2c0c56583cd14b6) (w 0x142c03a88230cd2 0x261a03aca511372 0x16642d085a303ea 0x142e05081d6889f))) (q (q (w 0x144203ac54700e9 0x2c4c334c3ab0982 0x139c27183e30d5f 0x1dfe0738b148d83) (w 0x9d2498c38f04ed 0x142c1ab4975871e 0x144c25d8c2a930f 0x28b61f089b98a2e)) (q (w 0x82c528c1e70489 0x14fa529c7911902 0xb6c15c4a578376 0x116252dc61b0c26) (w 0x29f65908a5d94fa 0x19324e6c9cd08b1 0x39c5184a898bca 0x2acc03a8aeb1463)))) (q (q (q (w 0x128c5804a979586 0x2b2e250861a9587 0x128430982db0c35 0x2b3415c861a959b) (w 0x24c454b4ad58942 0x2b7e1c78a9695af 0x1584571c46f11a1 0x8bc1a086c713c6)) (q (w 0xd8c2968adf04e6 0x1ec455881bb0fee 0x194c14d8ad700ae 0x2a5c0d1854500ea) (w 0xf8c3344561955a 0x2a5e25186c08cd3 0x53c41f8aad81ce 0x232c03a85611136))) (q (q (w 0x2acc2a18545118a 0x26ec5b184168ac3 0x138a558c14f1626 0x2bac07384e70cd2) (w 0x158425088cb1626 0x150c2a288c51566 0x534575456180ea 0x74a334cab300ea)) (q (w 0x23144658075155a 0x158455985430a8a 0x165c2b745618cd2 0x19a454b8a20955b) (w 0x2abc0758ab31196 0x151446280750ac2 0x81418645618a86 0x3ac07289d88cd3))))) (q (q (q (q (w 0x1740d08543152f 0x2782557c0750ac2 0x239c471861f08de 0x1fe43d988e90a5a) (w 0x68c47281bb0382 0x1f5c5578885033a 0x1740d089d901b2 0x2abe2a180750ac2)) (q (w 0x144458984c714ad 0x2840518aaf0c2e 0x6740d0854313b2 0x295e03a856100ba) (w 0x2abe0ea81d304f1 0x158402e8a570efe 0x5345574a5780ea 0x1d42b0805d14ae))) (q (q (w 0x1744ba819e94af 0xc2a4bac0750ac2 0x2a4455b4ab39396 0x271447a88f30636) (w 0x17444a7861b0fb2 0x2acc4438a53081e 0x227c08d8975045e 0x2c9c57980a51446)) (q (w 0x23b442380a709c6 0x1d42b0805d0342 0x150c2a08a5711b2 0x17dc2d289c49523) (w 0x1b142ed8a6b11e6 0x23d42b88ab70ba6 0x1174511889f0236 0x2ade26186368d8b)))) (q (q (q (w 0x82c0f486c50c2e 0x288c02e888714a6 0x29459083cd161a 0x8bc5598847014e) (w 0x29c271893112ea 0x6840cf8847014a 0x2c844de88d900ba 0x295c2a180751522)) (q (w 0x211a2b0c5610a82 0x23642b086c581ce 0x1d42a1854114ae 0x168411082068ac3) (w 0x158443642078b32 0x158c2e549318a82 0x15142b0886892eb 0x294e57d8074937b))) (q (q (w 0x20e252bc0e70335 0x39c3e54a918536 0x2b5e1e685a09567 0x21aa529ca531379) (w 0x115a56fc5430ac2 0x81a516c45b145a 0x28c45274aeb879a 0x158403a893115be)) (q (w 0x158458f8ae895e7 0xa6c3064ae980ea 0x2c5618d8ac6961f 0x304258fc7670c19) (w 0xbd22b0c0750ac2 0x15840d04b638536 0x23f22b0cae900ea 0x2ba62bf8581181a)))))) (q (q (q (q (q (w 0xf3458489cd16ed 0x12e426d8990939b 0xe642bb8a9e9613 0x304e1e6859e9823) (w 0x29e62e58a790c1d 0x1aba612c2630bdd 0x1abe27384e30796 0x24c2529ca530ac1)) (q (w 0x64c0c88a530702 0x1d42b089bd15e6 0xe06237892480eb 0x68203ac07515bd) (w 0xc222b0c14d0146 0x26f618689318a16 0x185a529ca9b0c99 0x17743264a9b8146))) (q (q (w 0x494056816095bf 0x30ae2b2860a95e7 0x10ae2ea842b0bb1 0x1ec2625c3b90895) (w 0x118c58e4ca788c6 0x32a606a84d4963b 0x22a441381211009 0x32b6296855a9957)) (q (w 0x1122508c0d51421 0x30941ac4caf88c6 0x1402612c42b0baa 0x2f363298521179a) (w 0x8d611a86610d41 0xd6a658c28b0f81 0xdec41c4cb3829e 0xdec4434cb593ba)))) (q (q (q (w 0x279c4094cb7913e 0x32e60a6869493cf 0x194c28086fd0891 0x32ee0e982728dfb) (w 0x121c5544cbd83aa 0x33061b68a0c997f 0x330e1bf837d10fd 0xd52662c0091071)) (q (w 0xd62663c1d503ae 0x28746634cc983aa 0x22945b588aa998f 0x175c56384850bda) (w 0xfd420088a70476 0x118c0d986fd0aba 0x226c3d6851f0fe6 0x15c65b811b027e))) (q (q (w 0x32e40cd804500ba 0x20e400480d9135a 0x22b44548795115e 0x226445188a1106e) (w 0x194c015837b198e 0x17b666189e68baf 0x32f237ecc9b1975 0x8e437e4cbd8012)) (q (w 0x332e4108cbd198f 0x332c1bf8cc7193d 0xe342eb87190bda 0xcb4197838b0706) (w 0x12b22ebc3110652 0x1122256c5070976 0x119c2008b051326 0x208400486e09327))))) (q (q (q (q (w 0x2a96552863c999b 0xacc4148a551546 0x18f2667c82b0526 0x18544144cd194a6) (w 0xd74668861d1546 0x20b42ee8ccf06aa 0x333e41585a5104a 0x33424c9c6531325)) (q (w 0x16ea668c5dd0b4a 0x682669c615097a 0x11945e64cd58296 0x33660948cd78802) (w 0x8224a9c9530c7d 0x336e0cf820980ba 0x194c23284010f35 0x33765f083ce8f37))) (q (q (w 0x337e18780a510a5 0xd52670c56d0b41 0x29c30b42dd85ba 0x88c10e827299c7) (w 0x339e49f858c99cb 0x248c674c5210f35 0x33ae47c880b11ae 0x33b611c825b06b1)) (q (w 0x2edc446822b0b39 0x8e413783b90ad6 0x128c1ad8885047e 0xfd428b82590152) (w 0x194c2258449075a 0xb72677ca99008a 0x119457142dd85aa 0x147c290880a95c7)))) (q (q (q (w 0x1fcc66b889e99e3 0x534453889b0f5a 0x288a679c11b0296 0x20fc377883919ae) (w 0x46c679800b0df2 0x272e07589ca99e7 0x194c59a8ca70abd 0x8265bb8208994f)) (q (w 0x1c9c51a8bdf0895 0x1fbc43485210ab6 0x2f7e022865310da 0x33d63f781b10f99) (w 0x33de3e881b10fe5 0x53409f8cf517bd 0x2c0410285d7075a 0xc3c4e5821d0412))) (q (q (w 0x288405384e7014a 0x2c34580420981d6 0x66a4e5c0eb040a 0x8240758bdf871a) (w 0x194c23289f68413 0x33e62378b7493ef 0x21cc43b8cfb836a 0x33f643d87cd0f52)) (q (w 0x33fe41c837b176d 0x228a680c5210fe5 0x340e0048bb706f6 0x3416104837b0055) (w 0x229a683c0c91645 0x1b441fa8bad07fe 0x17bc32883690072 0x1b7c0f9841d0a52))))))) (q (q (q (q (q (q (w 0x77c366869f0da6 0x9f4346868b0cbe 0x16bc4558c73189e 0x3194315861f0c52) (w 0x285c4a28ab90c82 0x1cb4394872b14de 0x11bc4d988a50e4e 0x194c45488af19f2)) (q (w 0x228444c8a770622 0x22b42eb87d1106e 0xffe1048d0510fe 0x1a36332873903e5) (w 0x295a222c4010889 0x6d41ff46cd827e 0xffe68285d70fa2 0x20e2684c4a51601))) (q (q (w 0x70402b819f01ce 0x21fc3ca83ff0f5a 0x9d2104c2091a0a 0x2c14583ff83aa) (w 0x295a682c19f01ce 0x15c0054a578296 0x82452b8d051a17 0x34362318bcc9a0b)) (q (w 0x29e2682c38d1a09 0x183a53cca6f1502 0xfd423d85cb0ed2 0x157428c85130a22) (w 0x194c2b28a790e4e 0x128c542877e8ed3 0x1dfe11f814f03aa 0x288253cc61f13c1)))) (q (q (q (w 0x295c0ea4a8581d6 0x2aba687c209071a 0x33ca688c20914ae 0x50437781af1926) (w 0x34140338333029e 0x175c3e581d91a1e 0x82452b8d1100ba 0x66c285835a9a0b)) (q (w 0xe341048d0f1a0a 0x343e0c883589a0b 0x23e2688c14f06b1 0x33c667887fb0a5a) (w 0x247a689caf711a5 0x187c3e04d158c3e 0x194c4a94d178f8a 0x293a68dc61f1a33))) (q (q (w 0x8241c68a571a0a 0x2f1e3298bc68413 0x220a5aac65316a9 0x1c3c0dc4d1d8772) (w 0x347e32988790e1f 0x293a690c5651119 0xc6c3544d238296 0x1f3428c887b1a4b)) (q (w 0x293c05180d915c2 0x218c38c819b10f2 0x104c5584d2786ba 0x28c15b82590f06) (w 0x194c5e842598336 0x349c12c8a4e8f07 0x66c4c3887d0e32 0xdac66042598e32))))) (q (q (q (q (w 0x347c3cb86669563 0x148c43d831b19ea 0xac3f7887d0f9a 0x21b44c3858906ba) (w 0x30452b886b04b2 0x293c06c80a30a16 0x348c38c819b0e32 0xfdc54942598e32)) (q (w 0x2e4c44647978806 0x16942ed823f0baa 0x2c142fe85fb111e 0x11bc2ae872d14d6) (w 0x33062d1859a9727 0x295455188230c76 0x2d404e8bbb1052 0x347e2b1882b1042))) (q (q (w 0x8c3d181b30ab5 0x175c3298d1f021e 0x20a268fc82d0a5a 0x186c40d881d0372) (w 0x30405180dd0a2e 0x171c1fa85631a3e 0x29bc4f189450b92 0x1e143c7878b1416)) (q (w 0xd2c41285dd15fa 0x8bc4d881d5069e 0xd74329833304e6 0x19ba68fc82d0a5a) (w 0x2bf430d878514aa 0x8bc412856f0bba 0x28c050835b1736 0x14b40f08823013e)))) (q (q (q (w 0x2a1a691c827105a 0x8bc4128a550bba 0x2741ad8b9b0c2e 0x2fc3a086370132) (w 0x348c08b810f098a 0x347c100821f1046 0x209c4168ccd0a5a 0xe441ae836d06d6)) (q (w 0x2fe2eb87e904b2 0x17542b684851051 0x20942ed88231362 0x17f458285fb0b4a) (w 0x11bc2ae872d14d6 0x20ac416852d0366 0x9ec14588270f46 0x207c3f487c9017e))) (q (q (w 0x194c199880d102e 0x2e4c3d540bf84b2 0x1316329827b0516 0x2be404f8099021d) (w 0x176c2ea857103c2 0x220c15087aa8e83 0x29ac2fb8b7108de 0x16943a086510f1a)) (q (w 0x9cc64b821f111a 0x225c44a8891047e 0xe4464c835d04b2 0x16c01180868543) (w 0x118c23788830f56 0x1e3c4f1855d08ba 0x3264150888f15fa 0x14b4262839106ba)))))) (q (q (q (q (w 0x224444a8897034e 0xdfc3f887cf0bae 0x2fe12c8653017e 0x65a150caaf04b1) (w 0xa843a0c14b01b2 0x2e4e0eb835a950f 0x78465e4d1f84d6 0x347c1c8836d06d6)) (q (w 0x1be2693c84b1a47 0xd3c64981b319ae 0x46c41f81d90722 0x1be44c989de9a53) (w 0x9ec13586eb1926 0x349c0a78a231a52 0x342c37781d9107e 0x96402e80450bae))) (q (q (w 0x1f7a543ca87143a 0x14b40d98b9b092a 0x66c3f087e70142 0x349e0a5839106ba) (w 0x241b582ab06a5 0x34a61358283050e 0xd5a674c1b319d1 0x52c6948d270706)) (q (w 0x349e02b879f0fb6 0x52c693850b0335 0x2a1c3e382590f96 0x2a1c3e54d27817e) (w 0x2fc69389ad017e 0x2a1e35a8356817f 0x1f240a0836f0f96 0x349e05f87cf06fe)))) (q (q (q (w 0x349a695c3b913ed 0xdbc1c84d2d943a 0x9640a08d2d1a3e 0x34b669385d7017e) (w 0x34be4ee837f0dc1 0x34c6666837f176d 0x9ac699cc9b1a5d 0x964696836f0722)) (q (w 0x34b669385d7017e 0x5c40ba84370081 0x34c41558d2e9a6b 0xdbc1c88283050e) (w 0x2fc69382590bae 0xd5c0a28d2e9a4f 0x2e1405f836f1a4e 0xe4205fc0bf1a5a))) (q (q (w 0x3c40cd4b859a3e 0xdbc0ce8b850412 0x2fc07a82590282 0x347e11f8c92970b) (w 0x66c0788d051a45 0x2fc07a82591096 0x8fc2ec4d05833a 0x349e57d8aae9a47)) (q (w 0x324e11f81d91926 0x1be2546c61d1519 0x34140a782591926 0x10042338a7e9927) (w 0x14ff 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(4,1026919682631073939),(5,9799073808),(12,129659876868988179732037639),(15,31435539658194322999943185),(21,12215115830),(47,11677712446),(53,123615100291544634567647238),(58,95),(59,3468402267056396288026),(72,1094493471136735379),(74,63475320946320323218677814),(95,842273196614344728),(123,102816283861146),(220,12618090912057635037206),(222,716156463458951310),(233,1368210),(234,1400978),(235,1466514),(236,1859730),(239,14905419600110310195234),(240,1384594),(241,1417362),(242,1482898),(249,194621209362531),(251,13208413748962376736809),(253,1324087979945549830),(254,1324114368224616454),(259,1040455772025569454),(260,118209916428351),(261,126456052383911),(282,163425616233561760373040824326),(283,1342130966025822218),(286,8966176069101918019757),(288,102266259734699),(289,128654538801323),(290,128655344107691),(300,842273197554663487),(301,103915594293390),(335,11289668611578937106450),(336,6899902026670283014207),(337,11289920815357093109778),(348,837769598330101906),(349,1089973376620331187),(350,1089971177462849682),(351,1089973376486105234),(352,1089973376620322962),(356,1058459725644292241),(366,102816753819818),(373,4464634540575400001568),(377,106691504051670805771706423),(412,3468267142023601340442),(419,986403780672577695),(420,3468267141473241481242),(448,133048558034961),(461,12470512451469747757074),(462,990912325216346195),(478,100949106390483070995275783),(479,13208904680355966763078),(480,12027664488512367419398),(481,12027736546106405347334),(482,12027736550504451858438),(488,8486475169637500305608),(495,100067437584438),(511,96768768491662),(514,12618090912057635037254),(516,12175256455500821782538),(517,12175328513094859710474),(530,126034501605920164077453324),(533,129207784546474),(536,8560329705974331457736),(546,100949253964441708053258310),(551,571996609764109536384279568406),(574,940907879848905379600898433116),(578,480499473734255572127530993735287724851229),(583,12470404365078758055954),(584,2312442308819152052944432278290450),(585,113652309244507547402813512),(586,37783101309053561758547985),(588,118211795427475),(598,1089992620019769490),(603,15385107025613780828180),(606,133605831123122),(607,8966176092744169619654),(610,254561453984185894150204800084801248215072),(616,1094493471136465043),(632,14564376728),(633,62476231120297846563905718228315865154),(644,13651113095330338922551),(645,1466519),(646,12212194965348715659298),(665,2515266406971510306941989988876316),(669,14832844956),(670,8707921672962785788108),(688,986404327542382734),(691,194620672491619),(692,194621209395299),(693,16242262243),(695,15705358563),(696,16242229475),(697,15637995687),(708,102816283877533),(714,16443482301),(730,8117553776418780061841),(731,13282196222757367775272),(732,13282196226605859799080),(733,16443408569),(734,15638003880),(742,3547447),(747,12416393279),(757,13429788191944845393964),(758,102266796490815),(759,15906472108),(791,13724918087124272185396),(792,1094478076094660755),(794,16443654324),(795,16443408564),(810,28991799358),(811,14351864145614343323654),(812,806232304901079187),(813,14499438098204019736582),(814,14647012050793696149510),(815,14315123789751604543522),(816,14942159955973048975366),(817,15089733908562725388294),(818,15089887040847405711394),(819,4612231017760148652088),(820,1040432681274695830),(821,3514655),(822,3547451),(823,1860046026913366058),(824,14499591230488700059682),(826,3547409),(827,3547417),(830,3547421),(831,3383583),(834,2744607),(835,12081045628),(836,3547423),(837,14647165183078376472610),(838,282281160255261575416230772770),(839,1842006886103564318),(840,1801474489457229854),(841,122105197404643204859756578),(842,720663361889706131),(845,3350823),(846,247605539200120032794440384522),(849,3350827),(851,14564376781),(852,4612231017210392838200),(855,69823878784448976383066262),(856,3468267139824309649430),(857,3449143),(858,806232304901111955),(860,36573474310481806752948246),(863,3350841),(864,8412701704141543784598),(865,3468267142023601274906),(866,981902926938300506),(868,37783101309035967693430801),(870,968361891486474387),(872,128452353245149422426865676),(873,3187043),(874,3187015),(875,1196099),(876,13318999609771288756258),(877,13097638698481107927106),(878,3285319),(879,14942313105852063088706),(880,10604396574),(881,15436234854),(882,15052993570294320398402),(883,16241541234),(885,1196144),(887,10470178844),(888,851282596369686674),(889,118761685827751),(891,1196152),(892,15704670314),(893,826976288808761382545797021775),(894,846779546095444138),(895,3481935),(896,3514703),(897,32342234076958386819817534),(900,10551929453568162258970),(901,104575551798932479471476767),(903,34760085716187645504389142),(905,3514711),(907,1612380482799722594),(908,100067236364351),(911,3514715),(913,222108463186019),(914,508957340729950222),(919,1094495670428213395),(920,47833453879327),(922,2332704912893443004169322554933270),(925,1040450275608510671),(927,708130115142863265445177409553),(928,6899802946929194852494),(933,13651153631026661179442),(934,3416427),(936,3481963),(939,111225787617547597250273360),(943,837771247731761298),(944,1022601344229814079939884572759),(946,3121523),(947,3416435),(948,36390740160449585979688762501423775776),(949,3039575),(950,851280396406726710),(952,94905288935628472513347613),(955,134704738697353),(956,968376186144219199),(959,8080642281020750913695),(960,20106703344301110340738612848971055138),(961,3394592767814343589910),(963,95668317446172),(964,1053958323832209555),(968,1053944579131490446),(969,37783101309054662612598832),(970,102266258841655),(971,2028466291749516073564784185065478),(972,13577348635934461657136),(973,264946977058585755721895387150),(974,36574286111353832382849049),(979,69521315265630145689002184),(997,10201743384),(1014,86441553801710807428620317),(1031,133605831188693),(1048,10551947470165694996502),(1050,96218408689806),(1052,12483444794),(1053,121510062260368),(1055,13825622094),(1057,963869287847886934),(1059,14630928474),(1061,1876114),(1063,133603280773274),(1065,824246703410593939),(1067,556749474090266561228193417926154848944138),(1068,37782916783065480691146781),(1070,16617114724944771795730637837180223498),(1072,98967590600828),(1176,101167352037527),(1177,1504246261309063238),(1178,1504264403250921542),(1179,196819561537603),(1180,196819561537571),(1181,125359158403281),(1182,113813011112078),(1183,3383655),(1184,846779546229465235),(1185,932357836364963985),(1186,3449209),(1187,3088753),(1188,4464634545523806306352),(1189,119311240405144),(1190,1094503917638443206),(1191,1026940026482163865),(1192,2951758292564691861526),(1193,4464634535077707448352),(1194,7711284022144158908448),(1195,4464634535076902141984),(1196,1693419988130340967),(1197,8486484160886587252763),(1198,2892063),(1199,28723363902),(1200,23287545918),(1201,28413114347620815381717014),(1202,3468267126628559273998),(1203,27716730942),(1204,4464634545523806421054),(1205,1558314196654440474),(1206,232760535631337505000222089233),(1207,23690199102),(1208,51682415722528),(1209,4464580496828504932390),(1210,1630427866859126826),(1211,126453501706321),(1212,711647913545703454),(1213,86871082934302),(1214,2028448957264014187371642338213922),(1215,544999332894982200),(1216,3481959),(1217,1914086473058533414),(1218,7895931630504640978999),(1219,103366643630231),(1220,1058466873409683663),(1221,414378999843176470),(1222,1094495670428688586),(1223,1026940026280878283),(1224,8412692695292820635790),(1225,2535581007247460636867287574519822),(1226,4169450606599028211774),(1227,1026937277300465809),(1228,1094475876802961555),(1229,188574365286456),(1230,8486466158039662125198),(1231,1035945575932575886),(1232,1058448728514674830),(1233,1094477526137757846),(1234,1094478076094898346),(1235,119857237327965),(1236,544999332425220152),(1237,103370832354882263361699855),(1238,87971601735822),(1239,1094478076094701715),(1240,1058439931279917086),(1241,1585329197549821969),(1242,990912325216297107),(1243,708130115585585138057680773134),(1244,8412701700842472407194),(1245,16308986035),(1246,12349530278),(1247,14020088512500382261301),(1248,127008761233447),(1249,69519064159294926082064414),(1250,87421577265242),(1251,37783396483988588098682928),(1252,9003105606939157643476),(1253,532377693172998648643257163935),(1254,8523422700980246069390),(1255,1044962122311065775),(1256,103914385932346),(1257,209463274078240),(1258,968361891486441614),(1259,932341340871843994),(1260,14362493014),(1261,100065961238582),(1262,12215009334),(1263,1196156),(1264,36574286102342783025283097),(1265,3514721),(1266,119861130018911),(1267,837769596852756510),(1268,86322065391674),(1269,3383643),(1270,2892123),(1271,12802319643320634392602),(1272,3416379),(1273,2580767),(1274,3121499),(1275,2914900850256788987918),(1276,1040449725382910154),(1277,28186492990),(1278,117661569892447),(1279,262466865186225991416331452422),(1280,11585361456711785209882),(1281,2810167),(1282,3449175),(1283,2810143),(1284,28412966809694823701012506),(1285,3383639),(1286,98967724851368),(1287,10588710352276196573206),(1288,232759023588511171590498803726),(1289,1040432131183337622),(1290,2892119),(1291,3416445),(1292,932341891634380959),(1293,14315123807345938333762),(1294,842261101920067731),(1295,16309330098),(1296,12282151058),(1297,102815008776282),(1298,391857152744226838),(1299,1062978718233223343),(1300,932341340804694166),(1301,36573474423075646063656985),(1302,8412701699742960402574),(1303,1094504467595583658),(1304,986406526632845459),(1305,1585317652208418848),(1306,3383631),(1307,2892111),(1308,93694961032856553415655455),(1309,64987511112381206024683534),(1310,3416411),(1311,2842967),(1312,34760085716187645504700442),(1313,1094503917571162290),(1314,31435871762645741136560150),(1315,102266259619903),(1316,1044962120432017583),(1317,8929260079443331440723),(1318,13208413754460270542886),(1319,1425554),(1320,128655344099497),(1321,1697925786780926012),(1322,8929278060856559296542),(1323,968376734960574611),(1324,2028466290842674116885172300431366),(1325,8966135548799832473746),(1326,8634058125027915120782),(1327,16309330130),(1328,34760417766588171531444286),(1329,102816619602090),(1330,842274297670189203),(1331,842274297670213779),(1332,360331405865566240),(1333,3481969),(1334,14295900304),(1335,3383659),(1336,37783396492999086157127754),(1337,4464621029775578169392),(1338,68725584150560),(1339,101717040799896),(1340,309521584070553923360387235865),(1341,3449203),(1342,70730204160225930347012238),(1343,279807093823638639888784769041),(1344,3383667),(1345,1053962723422486682),(1346,118209782210706),(1347,6936818032816711483539),(1348,14020088509751536091181),(1349,3039601),(1350,133602609111123),(1351,226507516346424),(1352,837749802757709875),(1353,2028466291749516060052333485178886),(1354,113812742193233),(1355,100615985487958),(1356,102816753819802),(1357,1099011911687790739),(1358,2028448957264014187361744988487686),(1359,2028404384168011861222355525255174),(1360,6862832853051513225232),(1361,86869271273502),(1362,36574286205938771480215602),(1363,119308287082633),(1364,414381199000338458),(1365,121510196510876),(1366,128658095792295),(1367,11745247374),(1368,103916399607976),(1369,968361341260849176),(1370,5829855740959857762334),(1371,16443449524),(1372,1693419988129865753),(1373,87421510336535),(1374,3121467),(1375,1711436585663037469),(1376,1058466322848465038),(1377,8486488680436113522835),(1378,194071923327032),(1379,36574175471424533805924369),(1380,1693419987928932408),(1381,1094498968963571890),(1382,1094498968963571893),(1383,96216797241383),(1384,1058448728581857422),(1385,1657386792259026961),(1386,73450582456316567458594962),(1387,1040455773166624934),(1388,86441553675596823252877329),(1389,986406529451647123),(1390,950347492976967827),(1391,14020088509751939129404),(1392,990912328639144083),(1393,13825089553),(1394,96218677321870),(1395,94904919870141509616984090),(1396,125908511481958),(1397,8523413693780991590574),(1398,127558852591655),(1399,1040450275608486035),(1400,788222854663643278),(1401,703177750965524787600633831443),(1402,508958439100383249),(1403,927808051544481870),(1404,1094477525197996179),(1405,113810124980367),(1406,14020088508102268911676),(1407,95668250337422),(1408,1035946125889749142),(1409,1094495120404332698),(1410,13577366650333239574576),(1411,3449191),(1412,8412692696942356586638),(1413,1026942225639637192),(1414,936862535503962271),(1415,13651113095329265180727),(1416,118211594494102),(1417,120410617782426),(1418,299615645461909780388376682513),(1419,1094475876803010707),(1420,1540347077346385942),(1421,1914089222441615402),(1422,4169450606599028203552),(1423,1878064824006098994),(1424,932356186829086879),(1425,381132867843024945416319464148066944294922),(1426,16616688732438838669006218255830958086),(1427,1040449725315375251),(1428,1094477526070509718),(1429,120960976576539),(1430,102815948423322),(1431,8043744272225300602907),(1432,1094492920239800467),(1433,3468267126628559306774),(1434,1585329197549879313),(1435,3023201),(1436,1094495120471548054),(1437,1878069771875614780),(1438,1094498968963555482),(1439,1058466322915647686),(1440,102816485294234),(1441,2332724719933924086383570313297926),(1442,3121511),(1443,157786227572768),(1444,86441406115155582617075737),(1445,1094498968359362743),(1446,133056142303399),(1447,828762948898046099),(1448,4612231017210527072312),(1449,51683221028896),(1450,27808651550416137942679574),(1451,6775131975356348764950071230414920),(1452,562999986703908926),(1453,567652471836953652352421959925243681923154),(1454,8634067138824709456076),(1455,100616992186519),(1456,986391685037965471),(1457,93695994050526330485137446),(1458,129207784677578),(1459,13356005721448725102666),(1460,109413823348873),(1461,1094503917571113162),(1462,1058470171944542412),(1463,12617996332616565317657),(1464,1657386792527921231),(1465,86441664356061815668711446),(1466,36574175471425634928361504),(1467,1040449725517127830),(1468,4612208487667383894048),(1469,990912328102273183),(1470,20771479616325677961960456857401491490),(1471,13577366650333239771215),(1472,104576695506072249255059485),(1473,1657386792527913033),(1474,56523997402490106285277247),(1475,932347937874485393),(1476,986376289995956366),(1477,103366643630131),(1478,508958441114034238),(1479,1585318751183118368),(1480,972895731106177177),(1481,102815746965650),(1482,14020088509751939129436),(1483,27918057534),(1484,563001634628829213),(1485,1058448728716075162),(1486,12766097243746845032539),(1487,58654720914826119644473983964648112162),(1488,25569247294),(1489,4612208495364099768382),(1490,4612172458868217217053),(1491,73450951463264433928257740),(1492,1040456873416532166),(1493,1855551773738893372),(1494,1094504467595583690),(1495,114852565094406983399596124),(1496,202866204311632),(1497,1040450275608436886),(1498,4169450606599028310096),(1499,819754099772031030),(1500,28454928446),(1501,1094500068944937170),(1502,84625988077246846295220231),(1503,12322848430735546228806),(1504,8486331036855090659496),(1505,67963555842068352477073370509482319890),(1506,940945655644502052921225642029),(1507,309521584070549423609587621913),(1508,8966176092744169717970),(1509,2515308503280075497729613917339700),(1510,27506014208585616442236954),(1511,13208413754460270772294),(1512,3468402264857372786710),(1513,100617260703910),(1514,1044962122311065769),(1515,1589832797848731696),(1516,4169432586699873189905),(1517,6678442016945235722380),(1518,14020088505352482938909),(1519,101715497140374),(1520,127008761258150),(1521,16443408573),(1522,73450951463264434129682638),(1523,8929066404872709161106),(1524,12986931216839401005085),(1525,8929215044004330766538),(1526,828762947153215635),(1527,6369280803736156874078513518837819),(1528,833232459302420542),(1529,103367400792110192407535695),(1530,2974031),(1531,129205167038618),(1532,13577366650333038248013),(1533,916142128071780891859564265587),(1534,120960977158219),(1535,111838699131638170830815314),(1536,8634067138824441004186),(1537,1094477526137757862),(1538,12987070829527361126429),(1539,708130115438011183268981104654),(1540,1026942225773822109),(1541,423388947876921376),(1542,1044962122311327951),(1543,8560329705972183711912),(1544,245127845437653925773738852358),(1545,1044962121573064870),(1546,990912328638898323),(1547,8929070911221921120426),(1548,391857152744218649),(1549,4280162592940142247998),(1550,127006881423459),(1551,842273746773524627),(1552,87971601760283),(1553,37783101309060161110507599),(1554,1058470169796755610),(1555,282281160255261593010564563010),(1556,2974049),(1557,13651113095330943262770),(1558,282282369181081207639739269186),(1559,73450729886136926427529384),(1560,13097638680886774136866),(1561,282282369181081190045405478946),(1562,932332544577454225),(1563,8929282601847367581903),(1564,1058466873409659054),(1565,932333094467485841),(1566,1058466323519676623),(1567,8929215044004330725581),(1568,14020088512500852293692),(1569,846849518089057877544720253000),(1570,11252964273515818975266),(1571,2150183031385254387290908018622474),(1572,56825896815999337094086801),(1573,100949106390486919353589774),(1574,12987016786332637962257),(1575,4169450601098382671889),(1576,95668317331484),(1577,2434178864865468816033824912195636),(1578,4169432586702826373168),(1579,1026942225639629000),(1580,4612208487665236181021),(1581,4612208487665236156433),(1582,932333094467453073),(1583,824254400059138202),(1584,20771641895413477735266988153133924386),(1585,111611974123661),(1586,1693419987928424473),(1587,1657391190909722672),(1588,104575551798932480008347677),(1589,134706080940236),(1590,14161338519),(1591,500184299868763656465291255862),(1592,819742553893199926),(1593,20771641885508748347590385332159676450),(1594,819742553624731702),(1595,986391685037899933),(1596,409872648215175194),(1597,133605831155925),(1598,1058449279075868826),(1599,1094503917571219669),(1600,1035927981598785678),(1601,120960977551507),(1602,1044962122311000233),(1603,12214255646),(1604,231455318769768),(1605,936862535235526815),(1606,136128068501602596246709990553058151620614),(1607,3468402267056396386336),(1608,1094478076094881962),(1609,56523997402490105546752063),(1610,8117414157133615882380),(1611,1040428282691272873),(1612,851283146125410358),(1613,103366643761299),(1614,66498447071048940483936400),(1615,833265998165647414),(1616,86441553689108172293513230),(1617,8523422699330979070151),(1618,711654505246343185),(1619,12987435648587183677472),(1620,12617996332616565317663),(1621,837756402579406875),(1622,1585335794619645981),(1623,12322933999678222057486),(1624,1089968428347703312),(1625,986391134678106271),(1626,102266796392511),(1627,981886985562701887),(1628,986376289995923603),(1629,96768768688274),(1630,8412526042313250930856),(1631,4243165518152532754458),(1632,127008760971369),(1633,102266795712543),(1634,8412553066109837049914),(1635,846779546095444141),(1636,103366643630226),(1637,465521978694990563564387024926),(1638,810742502202261534),(1639,38884503164324103881536376620697714718),(1640,309521584107542001946609549368),(1641,133605830893746),(1642,842260551560224910),(1643,264946674384336919658903060497),(1644,264946674384336934502511386641),(1645,69520872336584250657857686),(1646,8523413693231168807078),(1647,6752256016487441154195),(1648,1094503917571063974),(1649,1099011911687823507),(1650,101716571013289),(1651,1860043827621675046),(1652,32342123337931752686624782),(1653,4746623651377054957788903254401038),(1654,842269349196808334),(1655,30511288865443790066832289321690312162374844932150),(1656,14631010397),(1657,4746593926611233867846533622743072),(1658,95667981844513),(1659,837755302798901281),(1660,36574175471425633317552145),(1661,36574175471425633317494801),(1662,8486285983814104367160),(1663,56221766037665589102788671),(1664,837755298839748666),(1665,56221766037665589102796863),(1666,56523997402490106083950655),(1667,3122240453370060352856836095339397995703648263),(1668,8966153565948462940307),(1669,788217355763310608),(1670,279801954855811039596225208346),(1671,6936818038314403881103),(1672,986391685037899935),(1673,1089984367642452046),(1674,8929278042715825545322),(1675,1089950282781990928),(1676,4464634533976249663520),(1677,37783396492987538331861024),(1678,7600878270131204579382),(1679,8670987648019868377263),(1680,8486321992267675230262),(1681,1058470170803527855),(1682,37783396492987538130526233),(1683,113811198828690),(1684,68915671597550781978534031),(1685,31133049944364534036832270),(1687,100066162524223),(1688,6715425585332479049791),(1689,6936818044912077619263),(1690,56825859922511189674983568)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457765,get4 s2457765 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457765 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x335a696c0cb1449 0x174685883f035e 0xa840a788470236 0x2e146828c930dde) (w 0x10c2150c0bf04b2 0x672218c3a30b02 0x2a0a5c2c2a10296 0x176c5134c9395ba)) (q (w 0x2a1e0a58a8699af 0x349450b847d123d 0x1e6c2ae89210e52 0x194c0da8ceb15c6) (w 0x1efc200872488fb 0x125223ec47d0f7a 0x1ec446b879b835e 0x11f446888cf0fee))) (q (q (w 0x23ca23eccf1008a 0x23c447c87b50f36 0x28c678847d0ff6 0x15c05f802b0336) (w 0x2a1c1a5836f06ba 0x2e1402e823f1926 0x11f6150814b04b2 0x52c23e86b506b5)) (q (w 0x2fd42e442a18542 0xd5a23ec653195e 0x20740a885170152 0x177423e83f50802) (w 0x326c117882d104a 0x28d40a88cee8d6b 0x157c2008727110e 0x223c44b85dd08fa)))) (q (q (q (w 0x118c35a837f0356 0x8bc1c880bf0ca6 0xa8412c8c9b047e 0xdfc413447d808a) (w 0x158c66046b59122 0x29bc53585c70bee 0x1c9c396888d0f37 0x1eac4d9846f19f2)) (q (w 0x225c44a85dd00b6 0xdfc0d5888f1106 0x1e6c396491f8ca6 0x33e44d988230e4e) (w 0x16c3d181b508de 0x20b441288190bba 0x9bc23e891f1056 0xe4418880bf0ca6))) (q (q (w 0x96464d823f045e 0x346223ec2a10d6a 0x1fa441481b11546 0x346c449479b9056) (w 0xdfc0d58897112a 0x54430b8cf10f36 0xb5416f8145014e 0x9dc10e8d311532)) (q (w 0xe441888a7708fa 0xa8405f80f504b2 0x129c5c0888688fb 0x185c1bf865308f6) (w 0x193c449861d1376 0x1ca44f58a171882 0xd74329855b0e4e 0x225c29680bf034a))))) (q (q (q (q (w 0x11f41b7837f0fe2 0x19020d2c37f112a 0x285c4a2865118e6 0x1ca439586290c56) (w 0x14b40d8855b1a32 0x20b43f4831b0d6a 0x203440b881f1056 0xd741b781a51026)) (q (w 0xa8405f865308fa 0x11f66718630834b 0x20923cdccd71049 0x6d4627891f8bba) (w 0x194c4168c9b047e 0xdac35a827b017e 0x1e8c14182871a62 0xa8412c81a50516))) (q (q (w 0x54467884c4950f 0x6a41ab8895028a 0x2a1c1bf88970f56 0x1ad4698836b0556) (w 0x6941458283050e 0x2fe15080bf04b2 0x2fe05f82a11a5d 0x138a0d2c1b5189d)) (q (w 0x1e6c2fd425981da 0x7b466542a1960a 0x1316131825f03ce 0x11d623a839f08ed) (w 0x30a423bc4630ab9 0x914672479b96ce 0x16942fc4a8783ce 0x2e1601281109703)))) (q (q (q (w 0x1c042244bf58392 0x30a62a5840112be 0x33065cb874d0b8d 0x144266bc4010a01) (w 0x8ec4084ce38292 0x26562ee899499d7 0x2532677c51f1039 0x2eea1f7c3ef07c6)) (q (w 0x33e62b68c7f1042 0x192c3c28a0b09a5 0x27940bc87e90a46 0x206c25380a7103a) (w 0x187431b82e108f6 0x1b84253809d1392 0x10d421c882d1776 0xe942078bad0bb6))) (q (q (w 0x1b82207c56d1042 0x5e43f44439893e 0x17bc42c826504c6 0x303a132c82d0bb6) (w 0x21660f3823b0b7a 0x8042cd822704ed 0x28bc42c8ccd0482 0xad4052881504ca)) (q (w 0xfd422886e11376 0x132c40e89e516d6 0x10e430989890c66 0x103c1d5880f097a) (w 0x15b441083cd0792 0x2ad431e4265875a 0x259c67c8773022a 0x187413288190a96)))))) (q (q (q (q (q (w 0x103e415856d0c26 0xf3c20786af1039 0x2f842d1822b045a 0x333412082010b36) (w 0x103e132856d1042 0x8ec60783e510b1 0x204c4f3840f03ce 0xad4052809b0142)) (q (w 0xf962b680a9055e 0x1b82207cceb1999 0xccc4d843e587ca 0x129437043e587ca) (w 0x132e25386e08873 0x10e41e7839f0a7a 0x15b42e783e50c36 0x132c20a43e584ca))) (q (q (w 0x99441083a11776 0x21662b683e50856 0x29405086af079d 0x12f4132849b0dc2) (w 0xf9421588590756 0x10ac20a856d1042 0xf96132856d07ca 0x10e45dd83a516d5)) (q (w 0xf3c1f2856d1042 0x129c5dd43e584ca 0x1e741858812882b 0x31b404e81150f92) (w 0x2eec2dd847b0152 0x1b8420a89c90c3a 0xf9c5f0881b13fa 0xf941d083e30796)))) (q (q (q (w 0x9942b688211056 0x16f41cf8b6a84cb 0x185405486e08797 0x173c1e543e58c26) (w 0x25342b685a10442 0x147c27e43cb84ca 0x1054644871a882b 0x132c252881d13ca)) (q (w 0x2eec416847b0dc2 0xf94415861d0c66 0x25342d1856d1042 0xf2c5d683f504ca) (w 0x15b42d08221081e 0xae21e5c265129a 0x20440f68205098a 0x16f41d086370c2a))) (q (q (w 0x9944a685a10442 0x175421585ef03da 0x12fa1f2c56d0796 0x20840548bbb0742) (w 0x9961f2856d04ca 0x99430a84bd18d5 0x15b41e585d50856 0xf2e209845684cb)) (q (w 0x10a1f2c05b08ad 0xf9c0438083038e 0x16c12d4083873e 0x15944c18bb8881f) (w 0xccc01585ec882b 0x74c4de443986f6 0x173e0728cde8997 0x248a42cc0a9057d))))) (q (q (q (q (w 0x1d642fb49838802 0x27963b2864c9363 0x102a4f3cb450b19 0x28415f440b8a1a) (w 0x3012286c30d0612 0x7143d187e908de 0x33324fec1a30392 0x20a255ac37706ea)) (q (w 0x88413b4b4584ca 0x39c5574227844e 0xe7c20c893c975b 0x14044f68a328833) (w 0x2c8422c83f508ba 0x2992602c54900ba 0x33540e94a6581ca 0x31ae1dc8a24981f))) (q (q (w 0x15fc2b782011979 0x14642888cf099bf 0x318418c864099d7 0x193c328846b0be2) (w 0x118c4414cf98aae 0xa3c5db4d059122 0x2fc6614bb7851a 0x12b605384ac9987)) (q (w 0x327a685c05b149d 0x1643704c9f8652 0x31d606f8c749a37 0x75a385c54d0e15) (w 0x15446544d258012 0x6e62a481b89953 0x1bea67fcd0319fd 0x154c39f46fb8a96)))) (q (q (q (w 0x15362a689b68aa7 0x301a39fc54b17e5 0x151458e49b78aa2 0x2fce0e88c10963b) (w 0x12425ddca5f1775 0x15f46294491872e 0x30461ca8c46980f 0x2c52530c54b14c1)) (q (w 0x73411a4b15836a 0x311e0d98cd8846b 0x1e9a629c14d1925 0x151461147a7873e) (w 0x2df62bd8b7c9847 0x3182639c57918e5 0x11b400f4c618af6 0x1e062bc8780803f))) (q (q (w 0x215a649c07519f9 0x150c5b748578aa2 0x15361be854c96df 0x26da202c5490809) (w 0x151465749b786fe 0x11de2a28476995f 0x2e3223ec2b708f9 0x152c3814b8d8a8a)) (q (w 0x29062a48a408e07 0x1e6a53ec05d14f9 0x6fc4fe479b8a8a 0x1d862a4876093fb) (w 0x336632e867300a9 0x331267ec1a71015 0x18dc30a4cc59146 0x187c4cd4d03897a))))))) (q (q (q (q (q (q (w 0x121c63c499b880a 0x2dc09f8d349a6f 0xeec2254d3586ea 0x2aea69cc653009a) (w 0x34ee4fb8a25008a 0x32fa69ec5190a21 0x15942c64d3f8252 0x350e2098a2c9a83)) (q (w 0x1f125d2c6531749 0x1fda6a2c8d708ca 0x2e926a3c7a108ca 0xc8c65e4d4986c6) (w 0x3945a74d4b864e 0x353e39c85689a9b 0x24fc5e1873f0b22 0x262c3938a351416))) (q (q (w 0x14f26a8c6530aae 0x14f62bf83a70b06 0xc2c51080a91601 0xc8c5064d538412) (w 0xee448d4d55864e 0x194c62c4d5791ae 0x356609f885298b3 0x356e23d85630c31)) (q (w 0xf4a6aec3b91a75 0x148469f4d5f8832 0xc2c0528a209a7f 0x194c5224d618412) (w 0x166c5f085bc948b 0x15ac15a81d49ac7 0x358c2bf8d4b0476 0x10e4186830f064e)))) (q (q (q (w 0x17744164d6584e6 0x359e3b98a6f0b8e 0x209c30b861d0c7e 0x15ac412837d1056) (w 0x33346b1823b0ac6 0x28c18883270646 0x142c0ea830901ca 0xdf4139822f1aca)) (q (w 0x352c4de4d658872 0x9cc2bf856f0476 0xc3c051861a9ad3 0x9cc0ea8d6b856a) (w 0x35a621c8d651ad2 0x20942d28d670c81 0x209c415882314aa 0x329a52ac31106fa))) (q (q (w 0xafc052819b0346 0x10e419183330602 0x135c1dc883e857f 0xc3c06080e5152e) (w 0x1df450589e3057e 0x194c2d286410ee6 0x2f7a15fc3110872 0x1b8c072830f014a)) (q (w 0x26ca15fc439057e 0xee42258a350e4e 0x246447387c308ce 0x194c15f87e511aa) (w 0xafe10485d7008a 0x2940cd81a313ed 0x245407283b9061e 0x1efc37588d111c6))))) (q (q (q (q (w 0x15c02e8209057e 0x359421c823b14aa 0x9cc1178277008a 0x33ec3dc42bf9ad2) (w 0x241447e890d00ae 0xafc6a58ccd0fb6 0xc442eb83270646 0x359421c837d0ca6)) (q (w 0x64c1c842bf84ee 0x143405082d70dc2 0x35a415f830d0612 0x9dc21c837d0666) (w 0x239c69587c28327 0x357447142bf91aa 0x68c21c818f01d6 0x1aec19049f788ca))) (q (q (w 0x8ec1334a558ce2 0x177455a803b104a 0x1e8c0d8882d0fd2 0x17dc2ed89b30abe) (w 0x1dec535865308c6 0x20ac2d2877d13c6 0x1f241028823104e 0x7fc1918ccd0bae)) (q (w 0x99e1be84390326 0x9d42ee823b1049 0x26cc3d1805b105a 0x17dc1be88270ca6) (w 0x1df44f1877b14d6 0xc8c66685d70f92 0x1904133881903fe 0x81441188270b4a)))) (q (q (q (w 0xdf441584390326 0x9d412b808497bf 0x11744d987a300b6 0x3334133881917be) (w 0x194c2eb83230f92 0x19043be89e303fe 0x208c413882b0b4a 0xdf421c8193040a)) (q (w 0x15a41eb86da84cf 0x1aa42ab8afd0c52 0x14b432885e70cce 0xd7455a882d0fd2) (w 0x16342c782670722 0x1df449f8a1713c6 0x194c32087730eea 0x207c40b81ff03ea))) (q (q (w 0x208c413882b0b4a 0xdf421c8193040a 0x214216804284cf 0x1e8c02d825b08ae) (w 0x1174231846f1032 0x8541678c308ccf 0x16342fe864f0ad2 0x17a449f8a6b142e)) (q (w 0x1cb439484850bba 0x199c2ab8bb50e4e 0x2ad441687e90a5a 0x99c188839106ba) (w 0x209c41588230b4a 0x194c40b880d103e 0x8140ff81f506fa 0x30ca133c4390326)))))) (q (q (q (q (q (w 0x25144ac8b9f059e 0x353400446678e56 0x246c2d2892e8d53 0x3945f688528db7) (w 0x2e7c0e98192973f 0x238a5efc43904ce 0x30c632988d11896 0xd8c32885af18c1)) (q (w 0x246c320863f18ca 0x245448c87dd1002 0xafa653c8b9109a 0xafe32981b116ea) (w 0x1e7c3f281b3158d 0x2b2440442bf857e 0x25146538c31057e 0x1ca43958a35142e))) (q (q (w 0x15c67885570e4e 0x67c0a6813f008a 0x82466d81d30336 0x2f7c18885d70606) (w 0x64c10281ff0ca6 0x26b215fc2670872 0x11943df8ac780ae 0x2e7c0e94bdf91a2)) (q (w 0x11bc56387b0994f 0x336c0e98bdf08c6 0x329c181820503fe 0x99c15f84390326) (w 0x53429087b484cf 0x3944f18a290ab6 0xeb42c781d30e86 0x1ec43d085a51916)))) (q (q (q (w 0x25dc231846f0f86 0x64c10281f50ca6 0x7040dd81a30872 0x2c5a15fc45d04ce) (w 0x34fc11d89251a96 0xf4c47188f30832 0x3945148d61029a 0x17464582750dd6)) (q (w 0x241440287bf15c6 0x64c102845d057e 0x7040dd81a30872 0xfd44ce42bf84ce) (w 0x23cc2908bcd180a 0x46c6b0814d11c6 0xc0e072805d1452 0x272c47183b91aa1))) (q (q (w 0x14845e6847b07ea 0x7d4623812918f2 0x81448a88bd10aa 0x11461847438872) (w 0x23cc0a681a11aa6 0xc0c23a88d10e86 0x81448a808b01ca 0x6ec40284390326)) (q (w 0x1c9c51a81c10f7e 0x194c13381a30abe 0x3532181c6eb057e 0x8ec23ac0091a96) (w 0x7fc1e983a30832 0x3940d08d61029a 0x81402e827503a6 0x11d220cc4390326))))) (q (q (q (q (w 0x109c23c823b0746 0x267c20c8c8b14fa 0x3940d08d61029a 0x7fc02e827503a6) (w 0x70421c8193040a 0x3946a943a384ce 0x53469d88cc8833 0x134c52687bb1496)) (q (w 0x157c393893f1416 0x187c62d44758ca6 0x246c3a1c65306c6 0x235a4cec7bb122e) (w 0xee43d888d30e86 0x34ea23ac475133a 0x24ac1dc873f138a 0x11d448c88d50f86))) (q (q (w 0x157c3938a0b0382 0x10e410283030746 0x99c0d1819303ea 0x2c5a23ac2bf0ca6) (w 0x99c21c8475071a 0x11241fd85ea88eb 0x239402487550aca 0x318458b8bf30cca)) (q (w 0x17dc188831d04a2 0xec41de858d0bfa 0x25642d28a4d16ea 0x231447387b318ca) (w 0x22cc46d87d711be 0x29ac4a284751082 0x1cb43958a35127e 0x22c20c855f0e4e)))) (q (q (q (w 0x64c10281f50ca6 0x7040df81a30872 0xe8c18182bf04ce 0x85463088d687f7) (w 0x17dc32083b50772 0x256449b89390bfa 0x352223ac5a5149a 0x246c1b18c5b18c2)) (q (w 0x17ae42688b90ca6 0x17ac2d783af003d 0x1f7446687bb18ca 0x24fc535894508ea) (w 0x157c393872d0e56 0xafc0d181f50ca6 0x99c0df81c10606 0x10e40c983a3040a))) (q (q (w 0x354a23ac3fb0dee 0xfec23a89d9152e 0xe8c21c8193040a 0xec4630880a87f7) (w 0xc7c393893f149a 0x2dd42af82eb163a 0x1f1c40087f70b4a 0xfec40487f50fd6)) (q (w 0x6fc15f83030746 0x8140fa86530376 0x99c0d184390326 0x854630882c857f) (w 0x29342fe86410762 0x1cac49f8a6b128a 0xbac58e87270e5a 0x68c0fa86530abe)))))))) (q (q (q (q (q (q (q (w 0x20ac2d2880d102e 0x10e40c982051046 0xafc413826708c6 0xdf415f881906fa) (w 0x1e8c02d84588607 0x157c59a83a388ba 0x25cc3be83ad13c6 0x68c1be86530c82)) (q (w 0xeb41d143fb8b4a 0x278c526855f166a 0x194c3b9877d127e 0x199c67343a386fa) (w 0x156c2ee85e90e4e 0x194c1b1852d1a92 0x25e42fe44758b4a 0x1cb43e48a6b0392))) (q (q (w 0x11d42ad8c65042a 0x68c32983a30a5a 0xdf440f880d102e 0x31821d1c3fb0b4a) (w 0x199a2f5c5f7076a 0x17dc13e85dd0c8a 0x24fc535858d0bfa 0xc7c17587270e5a)) (q (w 0x1e8c3e4846f1366 0xe8c3f481c7038a 0x203440b81a30ca6 0x20b42d2837d103e) (w 0x208c415826703ea 0x10e44138193040a 0xfec181837d057e 0x209c41588230606)))) (q (q (q (w 0x7d41028267057e 0x64e21c837d0326 0x164133cb5f033d 0x118c23788690f52) (w 0x194c2ad85570346 0x21dc1998a470872 0x30e443442bf8326 0x16d4436430390da)) (q (w 0x1464296851f0fde 0x50c06f819a8747 0x1fbc4368c930376 0xafc296851f0746) (w 0x1694320877d13c6 0xccc52384390b0e 0xfee0c9887b10ee 0x21b40dd814318bd))) (q (q (w 0x16d6296851f0fde 0x1fbc17f81bb0721 0xd741b1859b0c2a 0x318443c86510ada) (w 0x16c42d7861d0c3e 0x2514320863f0b46 0xafc394872b142e 0x21ec433882f10ee)) (q (w 0x291c2da83fb10e6 0x1d0e21c81930666 0x25142e38c650d19 0x1d56393872b14de) (w 0xec43480590109 0x155c3d4845d08c6 0x35543e687551366 0xcdc1b083910bae))))) (q (q (q (q (w 0x2ebc57e89bf06ba 0x21bc41784390ca6 0x6ec43b85dd10f6 0xcde1998193148e) (w 0x21a43d4805915fd 0x278c2ab846308de 0x194c0dd83370f1e 0xccc52385b510ee)) (q (w 0x293a19bc4390326 0x68c67a85d7173e 0x177419b87ef1a92 0xccc523874310ea) (w 0x10e40c983fb10ee 0x3fc0348164866f 0x64c19b887c80d3 0xedc34b81fa82cb))) (q (q (w 0x11d4338801f03f7 0xc7462c85e918c2 0x1ea41b18d49063e 0x6fc0e087ef0f9a) (w 0xdec32981a30376 0x21f4433886f105e 0x16941998a4702ca 0xc7e0c9887710f6)) (q (w 0x19c41df81fb0b19 0x20bc1bd8c610cce 0x21ec2d2886710de 0xb3c393893f0bd2) (w 0xafc3948a170c9e 0xe441ae88770bba 0xc442da8873063e 0x64c1998a4710fa)))) (q (q (q (w 0x30b20fdc1650872 0x84410a858d18ce 0x3104327862903f6 0x1ca449f8a6b142e) (w 0x177415f87270e5a 0x16d4433886f0bce 0x10e41998a4710fa 0xd7443b887b0b4a)) (q (w 0x64c439831f0722 0x10a0fdc1650622 0x214216816b04c2 0x1ea402c8457033a) (w 0x1174231846f10d2 0xc7c1c881fb176a 0x21dc32988730b4a 0x59418885b510f6))) (q (q (w 0x64c1998a4710fa 0x70457f40438872 0x11bc43487a900b2 0xeb400f41fb88c6) (w 0x1aec25f82810642 0x19c443c83d50d4a 0x854167861f18c2 0x17a443a85fd0c76)) (q (w 0x21c41bd8bb50bba 0x21ec433886f105e 0x1cac4a2872d14d6 0x21dc02181fb0aae) (w 0x194c21c887d0b6a 0x64c1998a4702ca 0xd8c3c38390803f 0x7c31c864f06ba)))))) (q (q (q (q (q (w 0x7ec2ab8729142e 0x594188887d0b6a 0x64c523887710f6 0x7e21c83330ca6) (w 0x21e451782530481 0x197c36985670c16 0x193c43a8335059a 0x20bc1998b050bd2)) (q (w 0x17ec2ed858710de 0x1b2021c01f04f6 0x10c43e4165809a 0x285c3938a810c72) (w 0x155c3968a6b0e52 0x21f2021c5b10ca6 0x16bc021863f18c2 0x2514433882f0b62))) (q (q (w 0x1cb453585fb0e56 0x7c13d86530aae 0x64e36c85b68087 0x21f2021c04310f5) (w 0xeb42cf42418746 0x21ac3e681b5144a 0xc34060877901be 0x7ec6aa82910436)) (q (w 0x10e400f8333148e 0x16d434342618f52 0x10c120826103da 0x291c00f843903f6) (w 0x10e43b85a30666 0x7c13d81fb0bf9 0x2ec40218333148e 0x21f443b85b503f6)))) (q (q (q (w 0xccc52384390ca6 0x9ec3298c548087 0x291c43e85b5003e 0x21ec2d284390666) (w 0x10e43b804310e6 0x118c4348afb04cd 0xe3c5cf88770086 0x10e41998a470716)) (q (w 0x2e7c2654043803e 0xe2c1c787a30483 0x7c21c837d0516 0x39455742618086) (w 0x986237826084cf 0xc1a148c6a90995 0x169441542bf8646 0x168c5248823063f))) (q (q (w 0x26cc3968a6b0bfa 0x9ec32980e30f92 0x10c14587a304c2 0xcd621c837d003e) (w 0xc8c18582a70dc1 0x10c1438283199a 0xcde21c837d003e 0x24fc26a8d5b0b19)) (q (w 0x17f440d87591416 0x208c1d685a5066a 0x3040fa82051386 0x194c154830b0612) (w 0x3334191826104f6 0x7c02182870506 0xdee1be882b0872 0x13542c686030c75))))) (q (q (q (q (w 0x1d74505893f128a 0xcd42fe881b0eb2 0x270c41183ad0b4a 0x10e432981f5040a) (w 0x984021801f04f6 0xcd6060837d1056 0xc24153837d0dc1 0xa0c6668323066a)) (q (w 0x10c00f82870872 0xcd619b837d1052 0x187410289491045 0xcd4154837b0612) (w 0xc8c130827b1056 0x10c1438283199a 0xcd621c837d003e 0x17ba19bcc890eb9))) (q (q (w 0x24aa1bdc5d50856 0x2aba1d1c9170b4a 0xa0c14383bf8012 0x9ec19b85fc87f7) (w 0x1b8a19bc261003e 0xa1c141842d8012 0x7c13d8a7288eb 0xc8c00444bf84c2)) (q (w 0x243400486f68ccf 0x88c14183230d4b 0x1aa666e85a08447 0x10c00f82230871) (w 0x28a40728bec8447 0x1b4e02e84cb04ce 0xcd421c890d0521 0x10c14382830446)))) (q (q (q (w 0x29b44a54223803e 0x9b40cf429189c6 0x10e41c5838f061a 0x1b6619a8043003e) (w 0x18643f189b30f81 0x37c2c685630c06 0x7c0fa828b066a 0x24fc21c83050086)) (q (w 0x135423d876313c6 0x1b6406087591416 0x88c19b861d0ca6 0x1eec4d987dc866f) (w 0xcd406f83370c07 0x10c00f82050516 0x1b643b189e30872 0x169430143378ca6))) (q (q (w 0x194c3b189e3066e 0xa2c19a80df0446 0x1b64021801f040a 0x169437143378872) (w 0x98413d83370bfa 0x81419a80e50446 0x1b6421c8043003e 0x1d8c4f189b2866f)) (q (w 0x1f5c46f85a50bfa 0x194c10283370f66 0x37c111826104f6 0xcd421c86d901d6) (w 0x98600f80430516 0xcde472861f11d1 0x180e373861f13bd 0xcd436c80e50995))))))) (q (q (q (q (q (q (w 0x10e411184bf0622 0x1b6407286e2897f 0x12fc2d28439066a 0x7646b142238446) (w 0x39414382610446 0x7c21c83350db2 0x199c4de42238086 0xa0c14389050dd6)) (q (w 0x10042e54261840a 0x7c1308438866b 0x1b4a130c2230086 0x241402e83fb0646) (w 0x10e400f80430446 0x6844fb819c897f 0x98448a828b0f7e 0x7c02184bf11a2))) (q (q (w 0xa9c15f46198446 0x1bac07282bf8012 0xa0c21c861904da 0x7c0218905050e) (w 0xafc37546198446 0xa1c141826d032a 0x148452042bf920a 0x23cc40289250772)) (q (w 0x53409f8b1711c6 0x98448a86eb0832 0xc8c08d84bf11a2 0x241430c82bf07f6) (w 0x10e400f80430446 0x7e1be8223104e 0x32f2021c23f0df9 0x298a111c36d06d6)))) (q (q (q (w 0xc2a130c1ed0486 0xacc66942bf81c6 0x340c101856e86fb 0x10e624386088833) (w 0x346225fc93b0a21 0x279c32646198a5a 0x77a333c5dd0aca 0x86c60146d386ce)) (q (w 0x15fc6a5421b985e 0x242430f89108db3 0x180c37b4743921a 0x762301c7430012) (w 0x34923b1c57f0012 0x240e942a5854a 0x24a430f89248ef3 0x182c54585f88f0f))) (q (q (w 0x1a724a4c5650b4a 0x1b2c1b449798496 0xdfc3f8468b8d16 0x313c3d146cb8fd2) (w 0x71c35a81a30ca6 0x1f3a4cec5ed017e 0x26741bf87ab034a 0xd9c36581c7038a)) (q (w 0x2fc329824f0bd2 0x26ca4cec6b50bda 0x189c0c949c38ca6 0x1da43068baf07aa) (w 0x224c23d85191812 0x9fc58185170a26 0x172458285f707ea 0x8fc149888f0bba))))) (q (q (q (q (w 0x5241ac8357045e 0x222441980bf0346 0x1a2a0c9c46f1116 0x2c14325827f05a2) (w 0x34ca313c01f0bba 0x1a2e313888f047e 0x1c640c988870a3e 0x11bc444883306ba)) (q (w 0x29ac3938a8114de 0x270c3948a170e5a 0x71c3d581c50f9e 0x1ad44ce86cb017e) (w 0x172444747698bda 0x1454117823f07ea 0x1924443814906b2 0x1a2c1ae85190a3e))) (q (q (w 0x221406384d508f6 0x29bc5358a170ed2 0x1c9c39687291416 0x1eac3e7846f1386) (w 0x194c40988331112 0x26741ae86b50e32 0x2fc36581c5038e 0xfd428046498bda)) (q (w 0x46c0a482a1103a 0x8fc021835904f6 0x29ac50b8627104a 0x1c9c396872913d6) (w 0x68c38c86530aba 0x207c406899d06ba 0x19241bf87a308de 0x17b405f86cb038e)))) (q (q (q (w 0x26c0ea42a18d6a 0x8e42898c6302f2 0x20740a4835906ae 0xdfc15085190a3e) (w 0x1c6436581c70c92 0x5e61ae85ed017e 0xa8640e837f110d 0x2252313c52d02f1)) (q (w 0x1a2e44986498c3e 0xdfc3b4caa31051 0x5541ac468b8d16 0xdfc40c41559936) (w 0xdfc44649c39106 0x169431e49c59046 0x1b7c1fc888e9397 0x18a444681df129a))) (q (q (w 0x22542d285b10d16 0x22040bc8365133a 0x192c1d688891066 0xf642d18729142e) (w 0x32bc1fa8c6f16e2 0x112c3968a6b0e32 0x11dc3938a350ca6 0x189c2f680bf0346)) (q (w 0x1eac02786b508c6 0x311414049e786fe 0x118c5b885fb042e 0x1774021888e8503) (w 0x279c033828b0502 0x1c641bf88331112 0x5e41b2899d06ba 0x68c23b872d14d6)))))) (q (q (q (q (q (w 0x1ad431385ed017e 0xd5464d81d68503 0x1c642ee8825047e 0xa0435a85ed06ba) (w 0x1e6c1fc86de93cf 0x7cc41286290b5e 0xc7c021882b1546 0x85c0ef86650e72)) (q (w 0x2dc42fd864b04f6 0x205c406881f13ce 0x1ca45358a170502 0x1c6423184770e5a) (w 0x1ad42f680bf0346 0x5e41b2899d06ba 0x11f469742818c4e 0xd7430e868b0bda))) (q (q (w 0x189c3948a170c96 0x2fc0d186530ab6 0x223a18fc6270bda 0x5521fcc82506fe) (w 0xfe411f8a270826 0x270c18f85db0bba 0xd740bc815b0502 0x5e635a87190bda)) (q (w 0x301a140cd330bd9 0x12d41c983d90b4a 0x16442c6864f05a6 0x19f44c0878502c2) (w 0x1404390871d13d6 0x34bc3008af90236 0x148c0fa89c50ae2 0x34c43658273192e)))) (q (q (q (w 0xdb41b5836f070a 0x194c20982a10502 0x179c0bc80bf0346 0x17542b18a2707ea) (w 0xfe42f685db047e 0x58638c86b50bba 0x46c0a88d0d0541 0x325c2b88d2f15f2)) (q (w 0xdbc1c28d310d96 0x2fc0d1836d06d6 0xfd411f85d50d6a 0x270c38c85ed144e) (w 0xb4e1c786fc8503 0xfe411f81610502 0x2fc38c85db0bba 0x2fa0b0c6b50bda))) (q (q (w 0x2fa140c5ed071e 0x1c6437e831f8712 0x8d2140c2810bda 0x1c33d447d8492) (w 0x1284309413d827a 0x47c08e8662896b 0x11bc1f287aa823b 0x15741fa89c308ba)) (q (w 0x29bc4f185c908ee 0x194c57e87850f1e 0x5e435a80bf0346 0x8fc1fc822f02c2) (w 0x189e38c85ed0502 0x1e145378bfd0b91 0x14540638b188cf7 0x17240c983f5110a))))) (q (q (q (q (w 0x282c5378a8114d6 0x313c393872d04fa 0x1f3c237867b0abe 0x71c0e281490f56) (w 0x147c36582a106de 0x194c31385190a5a 0x58435a80bf0346 0xa0411f83f9045e)) (q (w 0x64e40987190bda 0x270a313c1490a25 0x157423b845d07ca 0x2fc0d187190ca6) (w 0x15721f2c6b50bda 0xfd41f287a308de 0x2bf43c28a6f0b92 0x1ad405f81a30ca6))) (q (q (w 0xfe4117816102f2 0x1c642f68281047e 0x1e8a1f2c19306fe 0x68c32981c7166a) (w 0xdfc2f686b5017e 0x14b41f241938326 0x1b2a0c9c1930d96 0x147c29682a10c4e)) (q (w 0x172457e83f50a32 0x1c9c3948a6f142e 0x5840bc86b50326 0xa0411f83f9045e) (w 0x31320b0c7190bda 0xa3c15241798ca6 0x12142ad4193851a 0x358c66788228503)))) (q (q (q (w 0x269441383110ad6 0x33341b6835505fe 0xa8600f88150646 0x20421f2c48d0cad) (w 0x182c2b185d5098a 0x2a8c31f87731502 0xc441aa82930542 0xdb44d288291056)) (q (w 0x7c40a8323199a 0xa8411c88108543 0x7c40a8323199a 0xfe6329855a8543) (w 0x138c27383e31615 0xa8619382a0891b 0x2fa262c46f12ad 0x7c40a82a1071a))) (q (q (w 0x131632984c48543 0xd6a33dc1611059 0xac4150830b013e 0x1b8400f88150cf6) (w 0x1c762ee89488d17 0x199e30f85a50ccd 0x97e1bd825f0ba9 0xd44185809f0dc1)) (q (w 0x19ec150801f102a 0xfd428b43518d16 0x1e6e074830a8e43 0x7c40a835106ad) (w 0x33340ff881086a3 0xd4412a899d86d6 0x1a2c33d801f102a 0x1a2e23d8d3c86a3))))))))) (q (q (q (q (q (q (q (q (w 0x19ec15083510611 0xa8415886e08543 0xa8600f88150cf6 0xc2c18682030549) (w 0x270e3b28c4086a3 0x193a4e2cba11881 0x1e144f3c4ff151a 0x27de4af89670e3e)) (q (w 0xc9c184836d1339 0x26761b6836b199a 0x1d429689c51055 0xa844ce82b31052) (w 0x20b41b787e906ba 0x29061438c96933b 0x2062523c1511975 0x1e1467c4a498772))) (q (q (w 0x205c4b387270ee6 0x209c150881f101a 0x1fa4296882b1026 0x26741ae882d06de) (w 0x994412499d80ea 0x8fc52042659052 0x29ce14d82f694db 0xd424f2c9e50c15)) (q (w 0x80c2cd822b1262 0x7c05f87d094fb 0x2a3607287ca9517 0x2b1e3ed80090f95) (w 0x2bee48080090df1 0x340a57fc00903a9 0x2e861938b198ec6 0x2ec64658009107d)))) (q (q (q (w 0x2ed602f801f10c9 0x15625efc56511dd 0x156606581b9142a 0x2fb606a80c50fad) (w 0x2a5f9c07516a5 0x1e7a5fec6ef0366 0x2d8a602c1b30362 0x4cc3f44b63803e)) (q (w 0x31c44e4c078252 0x2212616c7d1102a 0x2fb65f687cf018e 0x1b9a216c8fd0859) (w 0xfd42e44c318012 0x1b0625086c09873 0xce2622c01f1771 0x142c2714339803e))) (q (q (w 0xc8c11e8ba0988f 0xe1c65d4c4d8706 0x193262ac23f06aa 0x1ce430e86650bd2) (w 0x316e2b185690c2a 0xd041a18033046d 0x2a6c1854c5f803e 0x142c54d4c67856a)) (q (w 0x84416781de9537 0x25040e94c6f8afa 0x5c401e85389283 0x121c5874c8982ea) (w 0xd5417f8272961f 0x7c05f889a9927 0x32ee05084e2994f 0x29942654ccf8152))))) (q (q (q (q (w 0x27be4f7850094cb 0x238259dcc611675 0x158c2ed85c10ba6 0x1e9c5b645c187ea) (w 0x238c22e8463118a 0x187c3158c328f4f 0x193c32882511867 0x336e29286de84a3)) (q (w 0x50466ec9870335 0x193c314849099cf 0x19144b44491938a 0x2d644b580930922) (w 0x1e9c2e088d90a3e 0x17f42fc846b08d2 0x1694470856311b6 0x2ee453588e911ce))) (q (q (w 0x2e5c50b895f0e3e 0x124647180750b0e 0x25a22e0c46917f1 0x23643d385f70c86) (w 0x158c42082510a3e 0x8545cb8a1711c2 0x25145dc8a6b0c82 0x1694474807513f6)) (q (w 0x236c2c388e711c6 0x30cc4b442518922 0x190410a8251049e 0x236c4fd89450922) (w 0x239c47185a51082 0x1bf2128c8e900ea 0x17541bd825f04c6 0x1e9e4358491847e)))) (q (q (q (w 0x2384128801f113a 0x95c12242518ac6 0x30ce32088e697f3 0x115c61cc22f1871) (w 0x21ac67ac05b04ea 0x23143d985f904f6 0x118c2378a6b0ea2 0x1d44ca8bb908ba)) (q (w 0x169412888e90bba 0x239a67cc8e311ce 0x271e47188e9138e 0x2d2c6018c6d1345) (w 0x5844c280be9697 0x22741888b4b110a 0x1eca686c8e9003e 0x11bc695c8c519ea))) (q (q (w 0x29ac2fb8b7108ba 0x30cc3b9877b14de 0x169468689c704f6 0x23a447185dd10d6) (w 0x9442b288e519f2 0x1b92128c56311ce 0xdea4e3c5290a4a 0x317c1a08247045e)) (q (w 0x2d2e1be8b4a98bf 0x276266dc52919b5 0x237c2b182051ad6 0x1d44b34cf984a2) (w 0x12cc30f8c269a1b 0x19342fc83db0846 0x309e2ee8b0515fa 0x1a3630f862b0d19)))))) (q (q (q (q (q (w 0x29466b18a5104e5 0x8146b181e714f9 0x34be155835694fb 0x30e41ac4d33828a) (w 0x7f261cc1490a26 0x33e419b40138026 0x158c4e785a30c7a 0x33e6473825111be)) (q (w 0x1743d981ad1035 0x89c6b14d3b80b6 0xd8433242278b36 0xa4c14a88e518b6) (w 0x166c0fa82f516c6 0x190439c85a30b62 0x237c2b188410ace 0x1dcc3c286550b9a))) (q (q (w 0x94447188e71a1a 0xa5603a88e911b6 0x1ecc67ac28b19e9 0x118c69ec46f118a) (w 0xa542ee8b0508ba 0x31143a88cf9110a 0x238c68687590ee6 0xa5643588e900ea)) (q (w 0x336c31c846b0bfd 0xd842f486510c9a 0xc6418a86648bff 0x24c649886689a7f) (w 0x22144358d49840a 0x1cdc39c85ff1a7e 0x210446d88b30ace 0x238c474825111be)))) (q (q (q (w 0x34343c2875911ce 0x2e8a2ffc2950622 0x18e40ef8d4d99b6 0x17e423583610b62) (w 0x17745828c27137e 0x1d643c282950bfe 0x210446d88b31a1a 0x238c474807504a2)) (q (w 0x1e9c470429591ce 0xa542ffc89d0ac6 0x1ecc67a886a852b 0x1174231846f118a) (w 0x2ee43ac8751160a 0x23a403a85dd12ce 0x155a14ac29511c6 0x19042d785f519b6))) (q (q (w 0x236c45985670e6e 0x238c474807504a2 0x1dcc393829511ce 0x18746a647a79a1a) (w 0x30cc39b86150b5e 0xbd447281f30526 0x227452881f516c6 0x237c2b188db1166)) (q (w 0xa5413d88e704a2 0x173447185dd0b7e 0x1d447487a70caa 0x34343b98cf9110a) (w 0x33c45f4881a8f4f 0x34cc66a81510ff2 0x8e413789d91086 0xa4c06086fd06ae))))) (q (q (q (q (w 0x80417a82fb0446 0x237467c88850f4e 0x238c2fa872704f6 0x30cc2d1859b03ea) (w 0x1dcc03a86550b9a 0x237c2b182951a1a 0xcda3d3c86b04a2 0x1934149829b18b6)) (q (w 0x34fc12785e918be 0x1954442866d062a 0x236c2488d49113a 0x1d446f85631082) (w 0x1e1447388e311d2 0x1e9c10a83111a1a 0x1ce435188e1052a 0x1a8e43582510ace))) (q (q (w 0x26545bf845d1a79 0x2ee43a888e30bba 0x1a4a528c07511d2 0x2e8c3268cdb049e) (w 0x1a4e10a85af0c72 0x17743498a5110d5 0x210446d88b30d46 0x239c47188e900ea)) (q (w 0x1e9c68687850eb2 0x7c2ff4295852a 0x29f443545ff852a 0x1f5c0d287b28d47) (w 0x58405f81bf0382 0x1a8c00f889d0ca6 0x94446f856311ba 0x177414a801f113a)))) (q (q (q (w 0x1a320d2c8e90bfe 0x1ecc262827f04fa 0x2fc0d189850382 0x210446d888502c2) (w 0x1a8c473801f113a 0x237c2b188dd034a 0xa5400f889d04a2 0x24c20d2c8e311d2)) (q (w 0x273c1028d630456 0xa5609f869484a3 0x11bc22c805b0f65 0xcdc28445ff88ba) (w 0x5243fc450991ca 0x1a8e2538ae08d2b 0xf3a3d3c0570339 0x9dc5f085a100b6))) (q (q (w 0x236439787f8879f 0x24c628c851f0a5a 0x148460549cf93b2 0x19be337877294fb) (w 0x2e5a5f0c35d0721 0x1d40d285090ece 0x30d440d4be991ce 0x27bc08d8b2f0266)) (q (w 0x2db411783f511b2 0x16c164827516d6 0x27be47489cf00ea 0x273c4f78b8d1189) (w 0x9444428be911d2 0x26c6248842939f 0xe4466982d5014a 0xd741b187f9038e))))))) (q (q (q (q (q (q (w 0x8044ec89cf11d2 0xf3c128888517d2 0x118c67a88c4939f 0x29ac3a88b0508ba) (w 0x273c47085dd188a 0x171a4f7c8e900ea 0x8bc6604b2f8ea2 0x88c47086fd0bba)) (q (w 0x8044f7889d0922 0x1d40d288dd079e 0x17fc46243cf91d2 0x17f45e78463075a) (w 0x16940d28a6b1302 0x17fe47380751772 0x34ec0d689ad1035 0x147c2ae49ef8346))) (q (q (w 0x23144f7855c96d7 0xfd44ec89351262 0x176c2cc85d3075a 0x17f42fd85090b46) (w 0x29ac37f876713c6 0x6945dc8b9712be 0x221447388e900ea 0xf3c3d9846f04a2)) (q (w 0x124444e85ff11be 0x1ecc237879311c2 0x237c4748075079e 0x1e4c47043cf8bfe) (w 0x1ecc134846f04be 0xf3c143828b1ac6 0x23a403a85ff11be 0x22145f88d48879f)))) (q (q (q (w 0x1d45cb87670a12 0x174e0d288e7066e 0x8fc53682230df9 0xf3c2b685d297d3) (w 0xf3e46e8be9113a 0x118c23787511a55 0x17743c98bb908ba 0x23a403a83cf11c2)) (q (w 0x174e2098c82879f 0x17ec63985250aad 0x257c53589e30bfa 0x1d442088b31772) (w 0x1ecc23788e711d2 0xa0c42182c30516 0x237a1e7c3cf050e 0x302a1e7c3cf0bfe))) (q (q (w 0x1d44ec89ef1262 0x24c45c645ff91d2 0x14242ff88c513b2 0x1ecc2378b970ece) (w 0x69412889cf110a 0x2fa444e88e700ea 0x23a446e83cf04f6 0x9cc11d8d4a8bff)) (q (w 0x221414982050612 0x2e5c3b385090c16 0x17fc2b688e5066e 0x69446e8be9113a) (w 0xf3c13d88e700ea 0x34433189c68a13 0x17469d881b1816 0x17fe42088db1166))))) (q (q (q (q (w 0x5433186ed0789 0x23c2ff88c50896 0x11444282f505f6 0x9cc13a81f5040a) (w 0x1a4c2d78037045e 0x29445b385c70bea 0x29ac37f8751142e 0x19545dc8b970b9a)) (q (w 0x22cc28488e10bba 0x1d40d2884111b6 0xf3c13d88e711d2 0x2cd43d943c58b0e) (w 0x278c03a8d3b00b6 0x16340fa827712be 0x169403a8bb91302 0xf1446f81a511ce))) (q (q (w 0x25a2284c3cf04f6 0x23145b883b118c2 0x2f3c2c6820f0a12 0x22cc5dc8a6b1302) (w 0x23a403a81a51082 0xf1446f85a5079e 0xc4431f43c591ce 0xfd465743cf8612)) (q (w 0x2bf429687f88a13 0x23622fac35d06de 0x17fe28f852d0d2a 0xf1647183c510d5) (w 0x268a169c38905a5 0x313462a8b9b013e 0xa0c3b146938566 0x1a4c2b88be914da)))) (q (q (q (w 0x124416980bf14c6 0x23744358693847e 0x1a561e2801f113a 0x6ec3d986c90ff1) (w 0x58405f81a30382 0x9ca364c01f113a 0x340c1c3836d19be 0x23161598a63134a)) (q (w 0x17d432885ff06ad 0x8bc2e38a6f0f0a 0x22740d282b3118a 0x238436485dd003e) (w 0x17d61e288e30d2a 0x199c4a281f5079d 0x279446f878b0526 0x15ac19b82510c9a))) (q (q (w 0x17740d285f511ca 0x239c34a88e10d92 0x2e920d2c3c511c6 0x69443543cf8362) (w 0x33ec30f8754834b 0x26cc262836706ca 0x1fe43eb822f0bba 0x238447188e70f66)) (q (w 0x6ec0df898505a6 0x2fc34981a30382 0x236c442886b02c2 0x2274329884111ba) (w 0x23a40d283c5003e 0x17d61c58d4a898b 0x17d4185809f13b1 0x23741aa83570472)))))) (q (q (q (q (q (w 0xd741e2801f113a 0x69626288e9034a 0x22740d282b103ad 0x21ac26283c5003e) (w 0x17745978c44834b 0x19442e18500878b 0x285c51e89e6898b 0x17d65358c448b87)) (q (w 0x195a2ffc46f16d5 0x278c2ad466781a2 0x48429683430d8e 0x151e2a3801f06c6) (w 0x259a349c25d02e1 0x14846344695803e 0x1b2623785fa8d8f 0x115a3ebc01f15cd))) (q (q (w 0x29f241dc93d1076 0xf642dc4841803e 0x2a7a2dcc58d0b22 0x221606680d10632) (w 0x182a333c0cd0ccd 0x1cdc0ef85670c46 0xae605482b88c47 0x170a462cbed1035)) (q (w 0xc2a2e1c51f0266 0x15b435448dd99a6 0x4cc50085c291d3 0x100438545c3803e) (w 0x26162b2860e9263 0x11524e7c22b17a9 0x1d342e5445587ea 0x14324f2c565172e)))) (q (q (q (w 0xfb4088450d83fe 0x201c30f880a93cf 0x24bc28f88f693df 0x197433c813a9403) (w 0xe4c1cb84d88277 0x7d413b805e94a3 0x1c22531c27b008a 0x193a507c0d5141e)) (q (w 0x11845124a7d8a3e 0x1144db4a9f875e 0x2dae6a3855e95cf 0x2dac2968d450abd) (w 0x118c3df4b6b8ab6 0x225a571cae30f62 0x19ee0b0867b06fe 0x2dc6296848502f1))) (q (q (w 0x231a5eac04f12c9 0x156c2af851f08ca 0x2fc6142827497d3 0x133c5f680cb0f91) (w 0x1fb42908b46984f 0x297e52f89088fdb 0x21ca5a3c9091861 0x21b443488790e7e)) (q (w 0x118c5eb84768e7f 0x1f1428f87b497af 0x30ce677882c9863 0x3156402812311e5) (w 0x149e29585270dc9 0x18ea295c2930671 0x221a62dc57d0af2 0x328262fc8d901aa))))) (q (q (q (q (w 0x107c2804c698cd6 0x14745cb8c0b147a 0x330601180809943 0x225a66ac0090015) (w 0x4cc43f4cef94ea 0x14d405d817299f3 0x34ee0a3883e9a57 0x34f619282a9057d)) (q (w 0x4e219cc29b0671 0x24c09cc65d0cf2 0x352e23085568cf3 0x35362808b4309fd) (w 0x354626084c90221 0xd5a2c8c3b90b21 0xdc46664d53855a 0x1774468437386e6))) (q (q (w 0x243774d5b919e 0x358600486ea9abb 0x359614d84870c1d 0x215448188bd12f9) (w 0x248c28f88f092fb 0x145628c85149acf 0x35a61498d3f0d61 0x13fa6b5c47f1539)) (q (w 0x5fe24381b902fe 0x22b26b6c1a70fe5 0x272e45288a91396 0x35be0d381ad0f41) (w 0x20b267eccfd1059 0x1e8a6b8c8af0a9a 0x2ed2652cd6f194a 0x35be38c81bf017e)))) (q (q (q (w 0x1fb26b9c1ad0f71 0x11bc2ab47ed834e 0x25bc4138c330f46 0x35d6004884692df) (w 0x6ac3cf828d158d 0x69c3e34d77835a 0x6c43f44d798356 0x35826bccd790f92)) (q (w 0xee448a4d61920a 0x23dc09988ac9af7 0x35d64768d749afb 0x1e8266ac7b919a9) (w 0x301660287c7036a 0x235a6bfc52d1011 0x35126c0c7f70a5a 0x360e2af855b0a3e))) (q (q (w 0x3616494852d1009 0x24ba6c3c28d1ac1 0x6d43e44d7f9afe 0x6ac3cf4d89835a) (w 0x235a6c5cd890f46 0x147c5c64d8d9ab6 0x1f540d887f69b1f 0x1f6428f87e69b23)) (q (w 0x20126c9cc31036a 0x23d26cac7e10362 0x23e442288f3090a 0x365e45a88f70ff6) (w 0x1ec44688cfb1199 0x19426ccc7d511aa 0x2f26cdc8d71ab6 0x2f60b881770992)))))))) (q (q (q (q (q (q (w 0x36760e3828d0721 0x26aa6cfc375168d 0x26ae4fd8965140a 0x2e8c6d0c5f10c75) (w 0x26aa6d1c9fb128a 0x35d26d2c97108ba 0x13ca6d3c37706ea 0x15b45a544f38966)) (q (w 0x2f060c98bc09b53 0x23e26d5c46312e1 0x156c6c18c3117d2 0x35c66b888f897d3) (w 0x360e1918d251741 0x139a6cec3771b39 0x4cc47c4dad8b2e 0x2ea42724daf915e))) (q (q (w 0xf3457486111b63 0x13926d9c58716ee 0x2da60148b6907e2 0x10660f4841917a5) (w 0x7625d0c3231741 0x151c4044bd381d2 0x23ca6dac8ad125e 0x2d444924db78a9a)) (q (w 0x118c6c04db99252 0x36c26ddc55b0abe 0x20026d8c3cd15d2 0x1cea6dec9ef12b2) (w 0xf345748ba918da 0x36c239dcd630b0e 0x36ac46a4ba98b0e 0x74c1864db1924e)))) (q (q (q (w 0x249a6dfc30b0562 0x345c4ac4db99b72 0x37063e189770f7e 0x370e1b781c70721) (w 0x2a3a6e2c3cd09c9 0xf8c27a4a8f92ce 0x2a3a6e3c4e309ce 0x33ec3d64dc98b4a)) (q (w 0x372e45688a51152 0x35826e6c3cd1321 0x227a6e7cbb11b56 0x71c0ba4d019a02) (w 0x2f061478bc09ba3 0x2e344b386431361 0x190e23185a512d2 0x257c4f18da30aad))) (q (q (w 0x11a423584f29363 0x25c45a989690ee6 0x752279c5a512ce 0xd541858da3813e) (w 0x374e159899d06ae 0x8f611e856f06f9 0xdf656383751af1 0x24a445485471009)) (q (w 0x2d3e06d8b4e9bab 0x36d26ebc27b0721 0x2e026dac809034e 0x1ef43df8dd98bba) (w 0x151c4004ddb8f8a 0x30aa6eec8a51236 0x377e492891d0f0e 0x2b7a68ac5dd1a29))))) (q (q (q (q (w 0x246c48b89130c3e 0x36145a94adf922a 0x36ee4b387271b76 0xd5a6f0c5dd1745) (w 0x25041844de393d2 0x36740c983511283 0x1eea0c9c36f0722 0x7542ec4de59bb6)) (q (w 0x35763ff8d5c9bcf 0x25c46e0846f1b09 0x37a64b3877316a6 0xe942088b6517d5) (w 0xdbc0e2839097d7 0x37b64bb8b049bd7 0x1b263e186c9124d 0x35166a2852d1a8d))) (q (q (w 0x37be3d0846f1009 0x2b8a6f8cafd11e5 0x24a26f9c45d08b2 0x37ba6fac7c515ea) (w 0x37de5a989710a5a 0x2e346c84df99bea 0x1f426c8cb531b2a 0x78c6c14dcb9b96)) (q (w 0xa2425c84b064e 0xa6040808507da 0x1bac2d2801f151d 0xfb637186f71072) (w 0x20e44ef801f16a1 0x18626c1c6e70dee 0x22ac45687f30c3e 0x7c67b801f115e)))) (q (q (q (w 0x2a5c387884699ef 0x2a5e07280c10dce 0x1b826fdc05d0dc1 0x3845594195832a) (w 0x2a3606f8a8c9567 0x34ca637c1cb18dd 0x6dc14a437186e2 0x309e1738c26852b)) (q (w 0xd0a699c28f1b0d 0x7c1a24343803e 0xd0600f8340868b 0x1a3a348c01f0d21) (w 0x7c3b8468f803e 0x11d647e84748ee3 0x11122a7c54f1895 0x150436344458a96))) (q (q (w 0x312e0f68d348d8f 0x17fa5c7c545171d 0xf8404145ff8a82 0x1a760e6869c8107) (w 0x18624bcc1cd12f1 0x74434646198362 0x28462a88a108d1b 0x283a626c2b31899)) (q (w 0x15445044a0f86fe 0x1fb62a087ec8aa3 0x15621a4c01f0691 0x69c2a345598a86) (w 0x28260e78b248a8f 0x1c3a361c01f0d85 0x7c679470f8a82 0x150e2a18b6a964b)))))) (q (q (q (q (q (w 0x2fba0bfc54902fd 0x23ac6cb4549803e 0x15062a085c296d7 0x27522e1c56d0c25) (w 0x6ec5c44bef837e 0x65604f819499e7 0x312a329c6531add 0x7c5394c4b8376)) (q (w 0x15162a28d4a94e7 0x335a51cc37f1471 0x15f43464cd78a96 0x152e2a58d4c8d1b) (w 0x75269ac4650891 0x377c48a40e581ca 0x11bc6e04d4b924e 0x12ec1d28c009a9b))) (q (q (w 0x66a255ca830956 0x32fc3734a97952e 0x46c0a58a2313b2 0x6c437749d9952e) (w 0x2a360cd8853151a 0x66c42980e51725 0x2c5c26540e5829e 0x1bbc0d887ca952f)) (q (w 0x33c44ec8a8d0296 0xc040cd49d981ca 0x2f62180c1410b12 0x7c6624a8d8b4a) (w 0x6d43e84b179b9e 0x21645804b938f5a 0x2e7c51048598616 0x1d9c5ad4a2181d6)))) (q (q (q (w 0x29244114b5b947a 0x2e7e1dc889a9493 0x1d825ecc0c716e5 0x2d4436d476188ba) (w 0xddc35246db951e 0xdb41b586a49803 0xdb41b58b46997f 0x361e1b78c769adf)) (q (w 0x23ba6cbc3750721 0x370626b81b90772 0x21b2528ca511165 0x25626e7ca0b0372) (w 0x25624a3cb81128e 0x1c7447e4a5394a6 0x1d0c4888909120a 0x251a38ec293054a))) (q (q (w 0x2402488c5dd0c3e 0x358a38ec2a50e3a 0x2a343d64947840a 0x37f600f88a9114a) (w 0x1dcc28f8d4d11e5 0x259c5a98df512e2 0x68c57189709beb 0x17742b2866e9bff)) (q (w 0x2a3c36d83a28cdf 0x22a448888a48747 0x1b6e45388af1156 0x20b43f381211691) (w 0x2e044b485dd066e 0xd8c56f4911803e 0x34544914e019236 0x38045c089691222))))) (q (q (w 0x209a488c01f1b7a 0x238c3f08cab1692 0x1dcc3c2866b1222 0x7c4b3895f0eb2) (w 0x48459946db8db6 0x30dc44d4911803e 0x6e426b889f0772 0x187c4ac87731416)) (w 0x22ac45488a5185a 0x15c4456889d115e 0x113b 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14794586003383372562438),(4,1026919682631073939),(5,9799073808),(9,1324114368224616471),(12,129659876868988179732037639),(15,516155),(20,53198934889711963091353740),(21,12215115830),(33,1058449279075877039),(47,11677712446),(52,386607293668168819817382511580898167783441),(53,123615100291544634567647238),(58,95),(59,3468402267056396288026),(65,7416487430725653635214),(72,1094493471136735379),(74,63475320946320323218677814),(94,465519862336850895076083253388),(95,102816552321087),(114,986391135013568671),(123,102816283861146),(142,123615100178952994481725446),(156,1338782645162543749576811622776838),(157,1825580289944514897476308764278790),(158,1825580289944514906483508019019782),(170,8043627195683057156252),(176,100066162352191),(178,673463562802440916150167601159),(188,12987016785231180177425),(191,856757874586225719177164103711),(201,571997213821474767381214765201),(202,85222285762590),(210,1753174),(220,1540294300586926102),(222,716156463458951310),(233,1368210),(234,1400978),(235,1466514),(236,1859730),(239,14905419600110310195234),(240,1384594),(241,1417362),(242,1482898),(249,194621209362531),(251,13208413748962376736809),(253,95668182851665),(254,1324114368224616454),(259,1040455772025569454),(260,118209916428351),(261,126456052383911),(269,73450729886136926427553966),(273,8412566580757278351528),(275,1040455770481934478),(282,19949416044135956002979846),(283,1342130966025822218),(286,73450729890642175456633005),(288,101167351988383),(289,128654538801323),(290,128655344107691),(296,127008761110703),(300,65289927304997658451706002),(301,103915594293390),(303,129207784317098),(304,1053945129424298158),(306,1040418382992457758),(307,824254949747777678),(320,1393961290683698279872097985435832641156022301),(328,7933045822526021877904),(330,87421711753363),(335,11289668611578937106450),(336,10603716638),(337,11289920815357093109778),(338,8412557571359201657000),(348,950361788171845811),(349,1089973376620331187),(350,1089971177462849682),(351,968375087236792473),(352,1089973376620322962),(356,1058459725644292241),(361,102816082641057),(366,102816753819818),(373,4464634540575400001568),(377,106691504051670805771706423),(384,6899915550114488508573),(385,1058466870388801614),(399,103916399673407),(410,13355924648408021327914),(411,1089988765688963158),(412,4243174508307478405146),(416,1414163272303001642),(417,1414163272303001626),(418,1414163272302936090),(419,986403780672577695),(420,423370803921633306),(424,69823878640316744065187990),(440,102816485187731),(441,6973711525362110013470),(445,129207784276138),(446,57128091413444193608278040),(448,133048558034961),(461,12470512451469747757074),(462,990912325216346195),(465,73148498133956655091007544),(478,100949106390483070995275783),(479,8412526041763293757582),(480,12027664488512367419398),(481,12027736546106405347334),(482,37783101309056862575353898),(485,1058466322915647630),(487,4612172441825786961945),(488,8486475169637500305608),(495,100067437584438),(498,963152110539021030930667094022),(502,1035930178675261496),(503,1094503917571219657),(508,193520221020192),(509,1026919682966675598),(511,96768768491662),(514,1540294300586926150),(516,12175256455500821782538),(517,17614299378252118969355661541422415882),(519,932349038459986065),(522,34760565381074805980643366),(524,1094503364593860777),(530,126034501605920164077453324),(533,129207784546474),(534,1035926881885814886),(536,1040457423172321486),(540,13651113095330339184727),(546,12322906976431257542726),(551,571996609764109536384279568406),(554,936862535235256395),(570,1035926882221416550),(571,1585329197416046624),(574,19949416066653954139832326),(578,480499473734255572127530993735287724851229),(582,8412710711340798935190),(583,12470404365078758055954),(584,129207784399023),(585,113652309244507547402813512),(586,37783101309053561758547985),(588,118211795427475),(597,73148646149317541103878290),(598,133055739748507),(602,1099011914909573335),(603,15385107025613780828180),(606,133605831123122),(607,8412701705241055862938),(610,63145347823023719496319548222385512474),(613,12349530258),(616,1094493471136465043),(632,14564376728),(633,20605488388512722794080813831317602336),(644,1504313883555913742),(645,1466519),(646,73146875104243433854066857),(650,986403780672307293),(659,15052993575241854238749),(661,806196014372839450),(665,2515266406971510306941989988876316),(669,14832844956),(670,129207985979598),(672,1032536902406527517464153514015),(673,12987435655186334015520),(674,193520221151305),(675,562982392370028573),(676,777500098112323837167787278395),(677,57491443542417847953778846112267059206),(678,10551947470165694996494),(679,12322888959833724805134),(680,3210048751038095417370),(681,86441110967250403264249873),(684,284754017687187878264692801561),(688,986404327542382734),(691,194620672491619),(692,194621209395299),(693,16242262243),(695,15705358563),(696,16242229475),(697,15637995687),(708,102816283877533),(712,13208332681419566997542),(714,16443482301),(730,824254399991750749),(731,13282196222757367775272),(732,891425031574052344718489354278),(733,16443408569),(734,15638003880),(736,1657393389933232205),(737,1099011915513651410),(742,3547447),(743,824250002012627091),(745,1058466873409659027),(747,12416393279),(757,33615931619901783123973475719641144025665392410658),(758,102266796490815),(759,15906472108),(762,24763940923),(767,12987070839973459787793),(769,1089970077414260853),(780,37783396497475194570645529),(785,549957784193497929607120731413282958934050),(787,990912328102273181),(791,13724918087124272185396),(792,1094478076094660755),(794,16443654324),(795,16443408564),(801,37783396483986388471636030),(804,819723859510845494),(809,100067236323391),(810,28991799358),(811,14351864145614343323654),(812,806232304901079187),(813,14499438098204019736582),(814,14647012050793696149510),(815,14315123789751604543522),(816,14942159955973048975366),(817,15089733908562725388294),(818,15089887040847405711394),(819,117570471175457090184601610),(820,1040432681274695830),(821,3514655),(822,3547451),(823,113945870702673313840029738),(824,14499591230488700059682),(826,3547409),(827,3547417),(828,1683603422718953213516427619811334),(829,12215107647),(830,3547421),(831,3383583),(834,2744607),(835,12081045628),(836,3547423),(837,120406858768467),(838,37783396502000237560561704),(839,224854356181022),(840,219906553856030),(841,56826044448500371395133588),(842,27716730939),(845,3350823),(846,30225285546889652440727562),(849,1094495670428459155),(850,98967590600824),(851,14564376781),(852,1040455773099507878),(855,69823878784448976383066262),(856,3468267139824309649430),(857,3449143),(858,100066162245695),(860,36573474310481806752948246),(863,3350841),(864,8966144560948835467414),(865,423371354281426970),(866,981902926938300506),(867,1558295504352665629),(868,1657403835763490864),(869,819742004069523484),(870,968361891486474387),(872,128452353245149422426865676),(873,1000293334364073782189368819741),(874,3187015),(875,1196099),(876,8375655076012326510764),(877,2698708711537289173560589373183190354482298912),(878,3285319),(879,14942313105852063088706),(880,10604396574),(881,15436234854),(882,15052993570294320398402),(883,16241541234),(885,1196144),(887,10470178844),(888,851282596369686674),(889,118761685827751),(891,1196152),(892,15704670314),(893,100949254004974105169363023),(894,846779546095444138),(895,3481935),(896,3514703),(897,3948017612972844769342),(900,10551929453568162258970),(901,12765561280205473407007),(903,4243165518152532754454),(905,3514711),(907,1612380482799722594),(908,100067236364351),(910,40213893525849901751875847478066487344),(911,3514715),(912,120410617364555),(913,222108463186019),(914,508957340729950222),(919,1094495670428213395),(920,47833453879327),(922,2332704912893443004169322554933270),(925,8523413693780991475863),(927,103372086837130244748853335),(928,6899802946929194852494),(929,16242221173),(933,13651153631026661179442),(934,3416427),(936,3481963),(938,32245729223885093587722448002847536974933002567705),(939,111225787617547597250273360),(943,837771247731761298),(944,124829228345221518832885841),(945,124806650757288),(946,3121523),(947,3416435),(948,133051511119902),(949,3039575),(950,851280396406726710),(952,11585118278274758623261),(955,134704738697353),(956,1026919682631073959),(959,8080642281020750913695),(960,2454431560583041301546289728946210),(961,3394592767814343589910),(963,133049028092016),(964,1053958323832209555),(968,1053944579131490446),(969,37783101309054662612598832),(970,102266258841655),(971,2028466291749516073564784185065478),(972,13577348635934461657136),(973,968375087236792467),(974,36574286111353832382849049),(979,788217906391629969),(997,10201743384),(1003,11585073225236054728730),(1014,409875398537764893),(1031,133605831188693),(1048,10551947470165694996502),(1050,96218408689806),(1052,12483444794),(1053,995409330659524750),(1055,13825622094),(1056,3468397757407911215133),(1057,963869287847886934),(1059,14630928474),(1061,133603079413906),(1063,133603280773274),(1065,824246703410593939),(1067,67962582269071984779177599206112215050),(1068,4908912641489139218137072927146134),(1070,16617114724944771795730637837180223498),(1072,98967590600828),(1090,164713282278461703394822068178980731805706),(1102,4908925025423299043385564944121914),(1122,7896026205551489368087),(1134,1094498966547349654),(1140,8966176092743230144678),(1160,3468253615829677219862),(1167,8633787863964255625246),(1176,104576031414278396255363103),(1177,1504246261309063238),(1178,1504264403250921542),(1179,196819561537603),(1180,196819561537571),(1181,125359158403281),(1182,113813011112078),(1183,3383655),(1184,6936818046012461826199),(1185,932357836364963985),(1186,3449209),(1187,1040455771018879144),(1188,2454458798891753094050231674617904),(1189,119311240405144),(1190,1094503917638443206),(1191,1026940026482163865),(1192,2951758292564691861526),(1193,4464634535077707448352),(1194,7711284022144158908448),(1195,4464634535076902141984),(1196,1693419988130340967),(1197,8486484160886587252763),(1198,2892063),(1199,28723363902),(1200,23287545918),(1201,28413114347620815381717014),(1202,3468267126628559273998),(1203,27716730942),(1204,4464634545523806421054),(1205,1558314196654440474),(1206,232760535631337505000222089233),(1207,8043492064049634983966),(1208,51682415722528),(1209,4464580496828504932390),(1210,1630427866859126826),(1211,126453501706321),(1212,30225396254380090508771338),(1213,86871082934302),(1214,33853022344527157685223464),(1215,544999332894982200),(1216,3481959),(1217,1053910488633172043),(1218,13651108587333000773682),(1219,103366643630231),(1220,1058466873409683663),(1221,414378999843176470),(1222,1094495670428688586),(1223,1026940026280878283),(1224,8412692695292820635790),(1225,2535581007247460636867287574519822),(1226,37783101309060161110409278),(1227,1026937277300465809),(1228,1094475876802961555),(1229,37783396492986990186774584),(1230,103916399476766),(1231,1035945575932575886),(1232,1058448728514674830),(1233,1094477526137757846),(1234,1094478076094898346),(1235,119857237327965),(1236,544999332425220152),(1237,515045621722262984529811857430),(1238,87971601735822),(1239,1094478076094701715),(1240,37783396497502684911992894),(1241,1585329197549821969),(1242,990912325216297107),(1243,10551929453568162258958),(1244,8412701700842472407194),(1245,16308986035),(1246,12349530278),(1247,14020088512500382261301),(1248,127008761233447),(1249,13688047119174080364604),(1250,37783396492988639789695036),(1251,15053106169082238533698),(1252,9003105606939157643476),(1253,13872987473606244515896),(1254,8523422700980246069390),(1255,1040455771153162409),(1256,103914385932346),(1257,209463274078240),(1258,968361891486441614),(1259,932341340871843994),(1260,4908873018944552681331145273704542),(1261,100065961238582),(1262,12215009334),(1263,1196156),(1264,36574286102342783025283097),(1265,3514721),(1266,34760565381074806249078826),(1267,65289705903524282327285908),(1268,86322065391674),(1269,3383643),(1270,2892123),(1271,1089956879851757596),(1272,3416379),(1273,2580767),(1274,3121499),(1275,4929066278123741773621262914387994),(1276,1040449725382910154),(1277,28186492990),(1278,106391412666798571898257438),(1279,262466865186225991416331452422),(1280,14630715485),(1281,2810167),(1282,3449175),(1283,2810143),(1284,2028404386284037923462673126735878),(1285,3383639),(1286,98967724851368),(1287,26296202859679909463449626),(1288,26296202859679909463449614),(1289,1040432131183337622),(1290,2892119),(1291,3416445),(1292,932341891634380959),(1293,14315123807345938333762),(1294,842261101920067731),(1295,16309330098),(1296,968375087236645023),(1297,102815008776282),(1298,391857152744226838),(1299,1062978718233223343),(1300,932341340804694166),(1301,36573474423075646063656985),(1302,8412701699742960402574),(1303,1094504467595583658),(1304,986406526632845459),(1305,1585317652208418848),(1306,3383631),(1307,2892111),(1308,11437373169657520209951),(1309,64987511112381206024683534),(1310,3416411),(1311,2842967),(1312,127005338452137),(1313,1094503917571162290),(1314,31435871731111197426368534),(1315,8080516174183870578843),(1316,8486430102296889712670),(1317,8929260079443331440723),(1318,13208413754460270542886),(1319,1425554),(1320,1540348726613663766),(1321,37783396497502685851607100),(1322,247605237042488134778759692312),(1323,968376734960574611),(1324,2028466290842674116885172300431366),(1325,8966135548799832473746),(1326,8634058125027915120782),(1327,15369650290),(1328,4243215057748434214974),(1329,423372453121941519),(1330,102816686727327),(1331,842274297670213779),(1332,360331405865566240),(1333,3481969),(1334,1058472918575866025),(1335,3383659),(1336,37783396492999086157127754),(1337,11437499272096421175318),(1338,68725584150560),(1339,101717040799896),(1340,309521584070553923360387235865),(1341,3449203),(1342,1711436585662898236),(1343,279807093823638639888784769041),(1344,3383667),(1345,1053962723422486682),(1346,118209782210706),(1347,1053944579802652841),(1348,14020088509751536091181),(1349,819743103312715800),(1350,36574175471425632780681233),(1351,544992735825215544),(1352,837749802757709875),(1353,2028466291749516060052333485178886),(1354,113812742193233),(1355,133603012305055),(1356,102816753819802),(1357,134156727279763),(1358,2028448957264014187361744988487686),(1359,391856603189739542),(1360,6862832853051513225232),(1361,86869271273502),(1362,36574286205938771480215602),(1363,119308287082633),(1364,414381199000338458),(1365,121510196510876),(1366,128658095792295),(1367,11745247374),(1368,103916399607976),(1369,118208171532312),(1370,851272699154243614),(1371,16443449524),(1372,1693419988129865753),(1373,87421510336535),(1374,3121467),(1375,1711436585663037469),(1376,1058466322848465038),(1377,8486488680436113522835),(1378,194071923327032),(1379,810742502202212376),(1380,1693419987928932408),(1381,1094498968963571890),(1382,1094498968963571893),(1383,96216797241383),(1384,1058448728581857422),(1385,1657386792259026961),(1386,73450582456316567458594962),(1387,1040455773166624934),(1388,86441553675596823252877329),(1389,986406529451647123),(1390,950347492976967827),(1391,114856882141490211782967356),(1392,990912328639144083),(1393,13825605713),(1394,96218677321870),(1395,10552181672741024563231),(1396,125908511481958),(1397,8523413693780991590574),(1398,127558852591655),(1399,1040450275608486035),(1400,788222854663643278),(1401,703177750965524787600633831443),(1402,508958439100383249),(1403,927808051544481870),(1404,1094477525197996179),(1405,1053941280395296874),(1406,14020088508102268911676),(1407,1026919682631098536),(1408,1035946125889749142),(1409,1094495120404332698),(1410,13577366650333239574576),(1411,3449191),(1412,8412692696942356586638),(1413,1026942225639637192),(1414,936862535503962271),(1415,111829918476942290041921591),(1416,118211594494102),(1417,120410617782426),(1418,36574175471424533738758161),(1419,62266542709691324652306464),(1420,1094473677444317352),(1421,1914089222441615402),(1422,508966138500735008),(1423,1878064824006098994),(1424,932356186829086879),(1425,381132867843024945416319464148066944294922),(1426,579418203932035384258610061344),(1427,1040449725315375251),(1428,1094477526070509718),(1429,120960976576539),(1430,102815948423322),(1431,1914089222441812010),(1432,1094492920239800467),(1433,3468267126628559306774),(1434,1585329197549879313),(1435,3023201),(1436,1094495120471548054),(1437,567611759666010865804776694124919514267682),(1438,1094498968963555482),(1439,1058466322915647686),(1440,102816485294234),(1441,2332724719933924086383570313297926),(1442,1058472916629209118),(1443,1089970077414260850),(1444,86441406115155582617075737),(1445,133605830910135),(1446,133056142303399),(1447,828762948898070675),(1448,4612231017210527072312),(1449,51683221028896),(1450,27808651550416137942679574),(1451,6775131975356348764950071230414920),(1452,562999986703908926),(1453,8458074324795659913752771180585042),(1454,8634067138824709456076),(1455,100616992186519),(1456,986391685037965471),(1457,11437499272096421175334),(1458,129207784677578),(1459,13356005721448725102666),(1460,7932933209995349246089),(1461,106696632786993186939289663),(1462,1058470171944542412),(1463,1540278906819895321),(1464,20771641890461717245930946389485002769),(1465,86441664356061815668711446),(1466,36574175471425634928361504),(1467,1040449725517127830),(1468,4612208487667383894048),(1469,990912328102273183),(1470,2535581007851665260734022372622370),(1471,13577366650333239771215),(1472,13577348635934797389872),(1473,1657386792527913033),(1474,65289410570967669760229521),(1475,932347937874485393),(1476,986376289995956366),(1477,103366643630131),(1478,62128581632062),(1479,193519348686880),(1480,972895731106177177),(1481,837753103238774817),(1482,14020088509751939129436),(1483,27918057534),(1484,563001634628829213),(1485,1058448728716075162),(1486,12766097243746845032539),(1487,7600896284529714061370),(1488,1094476426558980268),(1489,4612208495364099768382),(1490,4612172441825786986525),(1491,73450951463264433928257740),(1492,1040455773166624918),(1493,1855551773738893372),(1494,968370137823633550),(1495,114852565094406983399596124),(1496,927840490828922958),(1497,1040450275608436886),(1498,12483674206),(1499,819754100107386934),(1500,28454928446),(1501,133605831114962),(1502,84625988077246846295220231),(1503,12322848430735546228806),(1504,569521333742904006832557506705),(1505,67963555842068352477073370509482319890),(1506,940945655644502052921225642029),(1507,309521584070549423609587621913),(1508,8966176092744169717970),(1509,2515308503280075497729613917339700),(1510,27506014208585616442236954),(1511,13208413754460270772294),(1512,3468402264857372786710),(1513,124808999657623),(1514,28412671625748202878320657),(1515,4169432585602442068000),(1516,708130115437997659825648148505),(1517,6678442016945235722380),(1518,14020088505352482938909),(1519,8486484121854260568154),(1520,101166882226237),(1521,16443408573),(1522,73450951463264434129682638),(1523,8929066404872709161106),(1524,12987489725869653213216),(1525,8929282601847367581901),(1526,963870386016215063),(1527,118208171548814),(1528,788225053955334286),(1529,6174523424),(1530,7969898747490334834833),(1531,129205167038618),(1532,128655344099469),(1533,916142128071780891859564265587),(1534,85771706040353),(1535,111838699131638170830815314),(1536,851279296895099000),(1537,1094477526137757862),(1538,85772108693537),(1539,711654509138894875),(1540,1026942225773822109),(1541,423388947876921376),(1542,1044962122311327951),(1543,842264950210740366),(1544,262473514573395310948597170186),(1545,1044962121573064870),(1546,990912328638898323),(1547,8929070911221921120426),(1548,391857152744218649),(1549,4280162592940142247998),(1550,127006881423459),(1551,842273746773524627),(1552,87971601760283),(1553,4612194984016132931663),(1554,1058470169796755610),(1555,711652309847171095),(1556,3948013103325701980174),(1557,13651113095330943262770),(1559,73450729886136926427529384),(1560,119856431865872),(1561,119857371389982),(1562,932332544577454225),(1563,8929282601847367581903),(1564,896335087443214807461178212459),(1565,932333094467485841),(1566,1058466323519676623),(1567,8929215044004330725581),(1568,14020088512500852293692),(1569,846849518089057877544720253000),(1570,28454928443),(1571,118761685926067),(1572,56825896815999337094086801),(1573,815238954265763984),(1574,1094503914618167479),(1575,4169450601098382671889),(1576,95668317331484),(1577,8634062628074900676755),(1578,981870488190181403),(1579,1026942225639629000),(1580,4612208470622805950493),(1581,25233924197),(1582,932333094467453073),(1583,8043744286519219970071),(1584,2535600817311215543840439949131810),(1585,111611974123661),(1586,1693419987928424473),(1587,1099011912090706067),(1588,129660651740331165289259022),(1589,3800421136337515839510),(1590,14161338519),(1591,1819518574713471015),(1592,819742553893199926),(1593,2535600816102142132265419658395682),(1594,87421443301430),(1595,986391685037899933),(1596,409872648215175194),(1597,133605831155925),(1598,1058449279075868826),(1599,1094503917571219669),(1600,1035927981598785678),(1601,120960977551507),(1602,1044962122311000233),(1603,12214255646),(1604,539805937133561809179447034001),(1605,936862535235526815),(1606,136128068501602596246709990553058151620614),(1607,3468402267056396386336),(1608,1094478076094881962),(1609,56826413437437686773571754),(1610,8117414157133615882380),(1611,1040428282691272873),(1612,851283146125410358),(1613,103366643761299),(1614,66498447071048940483936400),(1615,101716369547318),(1616,3468397755758845100058),(1617,8523422699330979070151),(1618,86871888756769),(1619,927841589534507071),(1620,1540278906819895327),(1621,837756402579406875),(1622,1585335794619645981),(1623,1504264403250921486),(1624,1089968428347703312),(1625,986391134678106271),(1626,102266796392511),(1627,981886985562701887),(1628,986376289995923603),(1629,972895731106341011),(1630,8412526042313250930856),(1631,103916399558776),(1632,53198971783200660266270860),(1633,100066296061983),(1634,837768498281513018),(1635,846779546095444141),(1636,103366643630226),(1637,465521978694990563564387024926),(1638,810742502202261534),(1639,118761685672083),(1640,309521584107542001946609549368),(1641,133605830893746),(1642,810742502202146832),(1643,12765628834750780792858),(1644,193138594659002634868287946758),(1645,14942425704639981224002),(1646,846779545021571226),(1647,70730536080009972552138919),(1648,1094503917571063974),(1649,990912328639144093),(1650,101716571013289),(1651,846779545021571229),(1652,32342123337931752686624782),(1653,115459191160925),(1654,842269349196808334),(1655,819705164121686048),(1656,14631010397),(1657,120407194837134),(1658,109415461452999943349174379),(1659,8929061886978221924408),(1660,6863008500583537827867),(1661,36574175471425633317494801),(1662,86871888592929),(1663,6863008549519725232191),(1664,981886983817895994),(1665,133605830852786),(1666,113261912137782),(1667,3122240453370060352856836095339397995703648263),(1668,8966153565948462940307),(1669,113809252556943),(1670,3383358),(1671,6936818038314403881103),(1672,986391685037899935),(1673,1089984367642452046),(1675,1089950282781990928),(1676,4464634533976249663520),(1677,932325396946477086),(1678,7600878270131204579382),(1679,8670987648019868377263),(1680,8486321992267675230262),(1681,1058470170803527855),(1682,1026919683100868776),(1683,113811198828690),(1684,68915671597550781978534031),(1685,66196547657538609962229900),(1686,3210093795282249842713),(1687,846779546430816403),(1688,6715425585332479049791),(1689,98967925956720),(1690,12322848423038628798478),(1691,4243161012350191116314),(1692,100948516031621766676881415),(1693,986401578629161038),(1694,1094492919233421465),(1695,123617129618052973334986786),(1696,13208386729564038815782),(1697,8670996655768945770638),(1698,927827294809727057),(1699,927827294809628700),(1700,127005942538415),(1701,13651680614313188261938),(1702,13873041540992908271697),(1703,224308023345251),(1704,8154420235271450837128),(1705,1094478076094881946),(1706,101717107916972),(1707,1035941172315086919),(1708,824246703410618515),(1709,1053955570891857998),(1710,810742502202245148),(1711,70730646931632093518160014),(1712,98967590600816),(1713,127008760987814),(1714,111829881506892948957519927),(1715,128657491050589),(1716,67960412135434593772032554043584036886),(1717,156546505898354161178027518096747805097990),(1718,837755296490463263),(1719,1089975026223218802),(1720,86446239720618523787264014),(1721,125903745327135),(1722,981883686357368922),(1723,6641625096038660710431),(1724,86871888822305),(1725,1035889492785487943),(1726,981886981401468955),(1727,10469965917),(1728,113260167405646),(1729,1089973374203707448),(1730,10469900381),(1731,120409073991837),(1732,86871619411985),(1733,86871620321313),(1734,128656685768782),(1735,563012081935835198),(1736,7600761203479397761086),(1737,981868291314917409),(1738,85772108431393),(1739,828761849050955933),(1740,69520835371025860387258424),(1741,14020579451587936239676),(1742,101166680875153),(1743,8929075406574271570034),(1744,13872496542763753250897),(1745,11476885655),(1746,62565379544790171776180246),(1747,981888633891168346),(1748,1094503917570973879),(1749,508958440241479712),(1750,8523418197380820164758),(1751,981886981669904411),(1752,927807500244729888),(1753,8966158069548157657238),(1754,837755300651352095),(1755,86446239387297719362248718),(1756,1089932688783556664),(1757,927827291454029856),(1758,113647956303820502168641564),(1759,102816686727318),(1760,846820508149126330985944309782),(1761,842274297200484497),(1762,1040450275608486038),(1763,968390482211307670),(1764,4464621029226761928760),(1765,69520097501262912005029944),(1766,69823878775441777262977166),(1767,15237992485268086251542),(1768,8117414155484147122321),(1769,8965959894120512339998),(1770,6862891418537829859359),(1771,103366442352689),(1772,111225787635561995961163824),(1773,111229809129357253850562576),(1774,69520097519254217817325599),(1775,111834567592393714858516530),(1776,37783212016547850399481918),(1777,6936818042712181391418),(1778,111229809516679467396104208),(1779,129207784521874),(1780,73148498291599684479205408),(1781,842274297200484505),(1782,911193387461893028814661664816),(1783,85771571306524),(1784,114855996206814692429742140),(1785,108861315989585),(1786,73148498570822861376176160),(1787,5756032738069506932768),(1788,702640713015738400),(1789,932341339932188702),(1790,569508638435094287174758432800),(1791,927830043588804670)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457765 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35842968c591361 0xdb46ae860310c2 0x30b61ae836f06d6 0x22ac3f9861f18b1) (w 0xd7400f8c2d115e 0xdb411f837a985b 0x20b45ec87e69a2b 0x1dcc3358dbd1732)) (q (w 0x10b2700c96712be 0x19343c5894512b2 0x180c4308d610bba 0xd741b5836d15f6) (w 0x177430f8a528f17 0x22bc45588a9114a 0x2f643b44a53914e 0x9f433886bb0642))) (q (q (w 0x85419b8d17059e 0xe8c4b48c5b1b7a 0x257c33589670ee6 0x27ec58385a51272) (w 0x2f6440242cf803e 0x238c19bc7e1104e 0x1e143358adf059e 0x294c00f896712be)) (q (w 0xb3e1ae878b0db6 0x31c65f89111159 0x239c40487e51056 0x2ac45da42cf859e) (w 0x1aee3c58cbe8ce3 0x209a1d1c3a31b71 0x169456946db95b2 0x71c40047699bb6)))) (q (q (q (w 0x1e2e4b88b9912ee 0x1f744008bd91045 0x22a246fc8df114a 0x20aa19bc8e3066e) (w 0x1f94456880917b2 0x2e643f9491191ce 0x2cd43d64a53915e 0x68c3c5891a9563)) (q (w 0x2b7e1bb8cc48f17 0xc225ecc3751ac1 0x1d64149893f0e2e 0xdc16689788e2f) (w 0x171c326863d0422 0x285c4a2858d0b8a 0x1d6c3ae893f14de 0x159430f85f90eb2))) (q (q (w 0x21e443a85a50bba 0x21bc43d887d10e6 0x984681475b90ee 0x35823aec2b30ade) (w 0x9ec23a8afb1bb2 0x10b26dcc283050e 0x3584301863d0b4a 0x1a1c2fa8db89b7b)) (q (w 0x36e61418287198a 0x17744a487171701 0x229430f85650b4a 0x22bc45588a9114e) (w 0x1bb41e04717803e 0x12c035858d07b2 0x22a42b2841517aa 0x22f448e89150f7e))))) (q (q (q (q (w 0x25944fd8b07124a 0x177437c404b9666 0xdc34e49499702 0x17142e38b81041e) (w 0x24fc5378a6b0b1a 0x2a943b9877b058e 0x159466882471396 0x331430f85a50bba)) (q (w 0x22a445088a7114a 0x1dee00f88af1156 0x20b24e5c46f1861 0x1f9c06080eb15b2) (w 0x34f43e2830b11f2 0x36e414582a9159a 0x1b6a552c8af0ade 0x23cc3f080c101d6))) (q (q (w 0x2b3469e87bf0616 0x15bc6dc828b0552 0x9ec62740eb9152 0x249c3e1892f0bba) (w 0x169423782ea8db7 0x22ac45287ad0c3e 0x14360f4850c95b3 0x2b5c5d482210e75)) (q (w 0x4841a1473b981a 0x7fc1844ba986c6 0x1436193850c97ab 0x20ac41182a112d1) (w 0x37f44564cd1904e 0x2a344524dd9803e 0xd02546c8ad1152 0x9ca1a0c35d045e)))) (q (q (q (w 0x2ac44544245848a 0x1e7c06389aa9563 0x117457187b30f46 0x257c4f18971166a) (w 0x24446e488de8f67 0x27b466b49ab866e 0x27b6094852108ee 0x31426fec1f50f21)) (q (w 0x11bc4f187a9195a 0x187c31d82eb0efa 0x21cc43b88790b4a 0x31460d1887d10f6) (w 0x1f34701ca670995 0x293c158879a9c0b 0x1fbc2428a329c0f 0x68c0dd85b503f6))) (q (q (w 0x21dc433882f10de 0x1f341d68c189467 0x1fbc2d181c50b32 0x68c2378b7105d6) (w 0x219c417886f00be 0x14b41404c198c3e 0x6e41498de28503 0x158c5058a810c16)) (q (w 0x2cd460c80c70e4e 0x71c0e287a90f9a 0x28cc40882810fde 0x219c43b88790c3e) (w 0x21ec02f886f105e 0x68c199887d034a 0x132a519cc510712 0xe3460ccdbf01d2)))))) (q (q (q (q (q (w 0x368c1ab4a339466 0x28cc15989a3134a 0x21b2519c389071a 0x3942ab873f0ec2) (w 0x1cfe50588790b6a 0xa023b0c1ad1669 0x83c4bc4281834e 0x16342e38037058e)) (q (w 0x1594538864d0c16 0x21bc3ad88750bba 0x2a04537893f0b4a 0x25643ba8a170ee6) (w 0x21ec43c861f10e6 0x147c181420f90ee 0xbac2ad84630a32 0xca45e08dea858f))) (q (q (w 0x83c16381ab0f9a 0x1d843d482810fde 0x1df44f1873f1022 0x21cc2d289590ee6) (w 0x21bc0d28a330666 0x21dc433882f10e2 0x21ec43c861f00be 0x2d6c5ff420f90fa)) (q (w 0x1c9c39484871502 0x1a3c2ab886d0e72 0x5f42da81fb01ca 0x21dc0d2887d05ce) (w 0x3962c3805f10f2 0x255c62783111bad 0x378a0fdc1ad08de 0x31c17f8a0b0372)))) (q (q (q (w 0x18fc3e68d630ee6 0x64c1888329064e 0x21d42ee81fb0f52 0x187c43883330ad6) (w 0x21e414087ef06de 0x21bc417886710ee 0x31ca163c87b00be 0x31c18e84d508fe)) (q (w 0x1c9c1888a0b1c0a 0x1d840fd895705d6 0x219c41781ad08de 0x373a0fdc61f10ee) (w 0x2fdc3b980c70292 0xca46aa863f0f9a 0x7ec3d481930622 0xa043f7836f058e))) (q (q (w 0x187c10780e51022 0x20bc433887710f2 0x21ec02f886f10e2 0x396519887d034a) (w 0x21b20c9c2091441 0x2a0428c851f17f6 0x1f343b981ab1a32 0x381c18883290c7e)) (q (w 0x21bc14087ef06de 0x187c43b8867105e 0x64c408887d10f2 0x28cc072887b00be) (w 0x69c59d8ba481cb 0x1fbc1da873d0a5a 0xd741b78a450b1a 0x3046e981f5041a))))) (q (q (q (q (w 0x300c61785630722 0x169410d89a3152e 0x1d744398c4d1696 0x21dc433882f10f6) (w 0x1b7c234855683f7 0x18ac2d781df19b6 0x319431f86410c52 0xca44a289e30f9a)) (q (w 0xe443a787530622 0x91c11782530b8e 0x28342ee89a50ac6 0x98443a86711a06) (w 0x21dc0fd8da90832 0x17c437882f10ce 0x28cc43e81a510f6 0x268a0fdc0e50566))) (q (q (w 0x1d746268b4b17a6 0x74a107c1fb01ca 0x2f4c59485971662 0x83c6d482611a06) (w 0x39607282b303f6 0x2f3a0fdc28f0721 0x3945da420f875a 0x20a45518cd081cb)) (q (w 0x94e1c684ca8437 0x3bc130c09f130d 0xac4533830b058f 0xe241c68a6504a6) (w 0x90419489d884a7 0x94c120830104a6 0xa9438e890c85ff 0xb3c1588bd4854b)))) (q (q (q (w 0xb1e17382c701de 0x345411f825f0721 0x380c65282c6859f 0x15c412982cf05fe) (w 0x7fc35d42c781ca 0xb1c1458391137a 0x3942b88253059e 0x9a41aa42c79b7e)) (q (w 0xa0c14382a50612 0xb1c1b7839104f6 0x3941298571059e 0x21843378dbc84a7) (w 0x1a946b08afb085a 0x324c1178239168e 0xe2c19383830086 0x94c152c3110646))) (q (q (w 0xdb458c425381ca 0x300c0ff894106d6 0x2e82163c2b31346 0xacc1638383047a) (w 0x8f460c8252847b 0x8f4152425381ca 0xa96285830c847b 0x8f6072823d04a5)) (q (w 0xe0c36c82391925 0x8f41288d490716 0x1c5c456423d81ca 0x1d846f24251803e) (w 0x24842ee86c884a7 0x36243cf42b3925e 0x28426542c78356 0x352c12982b2859f))))))) (q (q (q (q (q (q (w 0x2ee44f1876714d6 0x86c128895f172e 0x9b4134819f06f6 0xa0c1c7827b061a) (w 0x15c411e80e50516 0x25c2167c293059e 0x1efc1d681ad1be6 0x278c389825309ae)) (q (w 0x94e5dc8a6b12be 0x86a159c2b3124d 0x29ac159825304ce 0x9a41bd82511772) (w 0xc2c18480c104da 0xa0c13d81a5059e 0x15c411e80e50516 0x246c6f6891284a7))) (q (q (w 0xbfe15982cf8ed2 0x2ee43b38a6b1a96 0xa92180c251172e 0xa4c180825f04d2) (w 0x12a152c57104f6 0x2ee40e78a6b05fe 0x9a41bd82510602 0x30410d82c703ea)) (q (w 0xa9418582bf0612 0x15c412984cf1442 0xa0c1c7827b047a 0x1a92025c0e50516) (w 0x94614382831b72 0x22bc45489491149 0x1c4c535895f003e 0xaca129c4d50e22)))) (q (q (q (w 0x28c12988ad0bea 0x237430d80c108f6 0x8f40d282510552 0x12c072828b04f6) (w 0x2e4c54642538ade 0x1da448942a58f5a 0x29ac0758aa5160a 0x9ec4af8bb90cd6)) (q (w 0x362436d40eb8516 0x7c07589210f86 0x137c1368df3054a 0x34f4185861b0612) (w 0x94c51082510552 0xe3c13d823d0ade 0x3ae02580e50516 0x31143dc8a6b15a5))) (q (q (w 0x1a946b08d250b4a 0x9ec1548cc508ea 0x946143828b0506 0xa940d680df0541) (w 0x37e00f8dd90f5a 0x5d40d6809f0015 0x14641338ca519a2 0x187417189710aae)) (q (w 0x11ec1d686171be6 0x1c4c4f184d509ae 0x37c06080e512be 0xc2c145838f04f6) (w 0x9a41bd876304da 0x8f402582510612 0x394143828301d6 0x74c18440df834a))))) (q (q (q (q (w 0x37c12880eb8f36 0x12e11e80e50096 0x22b44578ad91151 0x9460d1801f01bf) (w 0x1e2c6a68c371bbd 0x68c6ff89711bea 0x25145cb87670ae2 0x2cd43e1425393f6)) (q (w 0x257c4f18253124e 0x25c2129c2510346 0x99e4fd89451a9a 0x149418e824712f9) (w 0x1f846b085ad0b56 0x163c21181c51252 0x2d4c6fc878b04ce 0x7d41d683a312e2))) (q (q (w 0x2a4153830d09ce 0x2c1c28684cb0a16 0x94c06f801f13f6 0x12c1c881a30526) (w 0x249a129c23d01ca 0x37c00f825304ce 0x8f402583910346 0x22ac14087f284a7)) (q (w 0x22bc4508899106e 0x38045294269803e 0x1162140c1a504d2 0x2a46dd894b1a16) (w 0xeb427284e70972 0x9a44fd8b070b1e 0xa044de81f5060a 0x36d46ee8dd50b4a)))) (q (q (q (w 0x71c0e081c90436 0xe440d1829304a6 0x209a129c23d0096 0x37fc13381bb1b4a) (w 0x69412881a31bd2 0x8f4025839101d6 0x946129830b0182 0x1a2419b82811221)) (q (w 0x27c675855b0e66 0x86c07580ef0146 0x9440e381c10392 0x68c11e82530616) (w 0x2bd2128c04b0722 0x249c45687c3003e 0x9a615a81d684a7 0x29ac2f5428184a2))) (q (q (w 0x11bc3968a4505d6 0x1eb4558827f0b4a 0x22a444c8837114a 0xa9600f8dd9115e) (w 0x6ec3d18b35104d 0x257c6fc8da513c6 0x8f415281a31bfe 0x30402583910346)) (q (w 0xa0418481f50616 0x68c11e8253034a 0xa04075804b0722 0x24444ac833684a7) (w 0x1cac344894511be 0x1874675855b0e66 0x3bc63380a3013e 0x704134830b0392)))))) (q (q (q (q (q (w 0x68c1288253038e 0x3ac11e804b0722 0x32f2025c25104d2 0x30b4451837706ea) (w 0xddc5ec40eb803e 0xe1c0758de904ce 0x7c13340ef8a1a 0x3bc49388ad04a3)) (q (w 0xdd43dc8cbc81df 0x86c65281ad06ee 0x8f428680ef0482 0x39402583870712) (w 0x187463384ca81df 0x1eb42d2846f05d6 0x94e00f88a9114a 0x1ecc133c9990995))) (q (q (w 0x23cc39784ca8503 0x37dc5a98a750a32 0x8f412982811252 0x12c07783890482) (w 0x22b400f828084a7 0x90411e8253124e 0x94e025838901de 0x7fc55a8d731979)) (q (w 0x94c1338d8a8503 0x12c1c480ef0482 0x8f412880de81df 0x9461bb8cbc81bf) (w 0x1e6c14982d71baa 0x37c48288270996 0xe240778a21070e 0x39411e850d0096)))) (q (q (q (w 0x132c15a879a81bf 0x37e07780df04a7 0xdd407182810619 0x37c6528d8b06ee) (w 0xe1c07280ef1442 0xf4a06fc04b0712 0x16c12d84590106 0xddc1ba8b168107)) (q (w 0x25c422e80831b76 0x117404140e381d6 0x22b400f8db112e2 0xe1c11e850d01c6) (w 0x38e06f80e50096 0x316466283770fe5 0x132c633861d05c2 0x7fc1ae801f115e))) (q (q (w 0x9446dd40eb937a 0x319c041858505c2 0x7fc4b884cb08ba 0x38c0758387137a) (w 0x39411e804b01be 0x32f420788588107 0x132c074879b05ae 0x25a46b040e39146)) (q (w 0x96c075c603085a 0x1e6c16b885900b6 0x38c00f84cb01d2 0x37c04189bd03fe) (w 0x8f4072804b070e 0x1a941bb8db481bf 0x132c3cd829305ae 0x288411e80df1056))))) (q (q (q (q (w 0x20c4de81ff0712 0x20c12980e50096 0x1fcc5a78ade8107 0x2d3c07540df8fa2) (w 0x25a440240e386fa 0x38c1bb89ef1002 0x69c26580df003e 0xe24120821b0356)) (q (w 0x8f428680830096 0x2d3c60040df81ca 0x6ac0d387e51012 0x37c120821b0996) (w 0x12c1c4823d0a1a 0x35e206fc08301ca 0x26642c282e104a2 0x7fc265838718ce))) (q (q (w 0xe2406f8241137a 0x12e04180e50096 0x12e0258d4901c9 0x1dec67b8d591139) (w 0xc8c188823d003e 0x12c1938329071a 0xc4411e8d830746 0x2e7c4b940838096)) (q (w 0x22946e585a500b6 0x36da06fc01f1152 0x214c6c5896f0f66 0x19ac30b84a7014e) (w 0xc444bf895f0c3a 0xad40258329071a 0x7d406f80451b96 0x15bc11d827504e6)))) (q (q (q (w 0xe2c15a8ba119a6 0x12c1888329034a 0x26aa071c0e5047a 0x29c04e8c891af2) (w 0x19ac30b849f094e 0x15c4bf895f0c3a 0x9d40fa80df01c6 0x2e842b7823b04e6)) (q (w 0x20c42582b519a6 0xc4411e80e5034a 0xe0c194838d0716 0x7c41c40838096) (w 0x38e0ea837a81bf 0x222075c0df0745 0x169430f81ab12aa 0x33146e588150076))) (q (q (w 0x22a445288ab0fa2 0x7c0c98cf7115e 0x3ac0748b690746 0xe2c1918311047a) (w 0x12c1938329071a 0x212c02540eb8106 0x130c6e340ef81d6 0x24415a80e90c2e)) (q (w 0x3ac0778091894a 0x20e02583290106 0x1f9449389b30f85 0x259c393804b0652) (w 0x3ae11e88ad003e 0x15c6d881ab0435 0x22b400f87e500b6 0x9d412b802881df)))))))) (q (q (q (q (q (q (q (w 0x39407580ef0053 0xc8c352838d0716 0x8f40258329064e 0x118c2a740eb8106) (w 0x11402d88d501df 0x1c044d987c30052 0x6944b3895f0e4e 0x212a014c9190fca)) (q (w 0x7c07580290122 0x20c49388ad0d4a 0xe2c191823d01ca 0x12c1938329071a) (w 0x35e467589528053 0x25c54d81710c3a 0x173c18780a3013e 0xca41c68311056a))) (q (q (w 0x8ec2b582570706 0xe2c10282730db2 0xc9c0728029128e 0x8ec2b5884b0096) (w 0xe2c10282730db2 0xc9c0728029128e 0xf1449040838096 0x20c4978927115a)) (q (w 0x158c36c822f0476 0xa4102894704e6 0xc9c1c5823d01ca 0x15c0de40298096) (w 0x147c4e98a7c8097 0x17f42358c608107 0x24dc49c89691702 0x2c1c4b387590b4a)))) (q (q (q (w 0x118c222409193f6 0x64e290870e81d7 0x6f60a581410ddd 0x144c23d851917a1) (w 0x70c087421b8a2e 0x70c0b8423d8166 0x44c553810e8483 0x94e0a586f684a3)) (q (w 0x96e0e781d10c1d 0x2612133c25f04e9 0x187c5bc4281890e 0x294053861a854b) (w 0xaa64078538854f 0x155c4b5841f0f01 0x1c9c51e862b0c52 0x259c5cb897f151e))) (q (q (w 0x122c6b542b38a3e 0x104c4dc8b3e856b 0xb1e0748ac2857f 0x2bbc37981d915ad) (w 0x128c57042e3879a 0x1fdc5d4889a85d7 0x11ec3a542ff9032 0xc0e08d87d68603)) (q (w 0x341a182cc271189 0x53c66e40018002 0xc2e070804a8613 0xc361d2849b16b9) (w 0x38a187c0e709a1 0x7846b140e383c6 0xc9e0ec832383a6 0x3ea071c1d901c5))))) (q (q (q (q (w 0x7d45b140fb815e 0xcde0a586ea8653 0x248c46b8cd711f1 0xe366f888f086fb) (w 0xf4e03a813309fd 0x2bf2207c04f0f89 0x1e142e48cd7067a 0x257c4b387510e3e)) (q (w 0x1d42ee801f188a 0x23cc49888268833 0x113e18d844e88d3 0x1d400f852b13ed) (w 0x1d344ba8a5a893f 0x14e2265cb9708f6 0x2d621d0c39f0742 0x1d4199801f0996))) (q (q (w 0x15b421a82a88997 0x7c53a42a997ca 0x1066200841889a3 0x14361b18129093d) (w 0x1d7a295c30f107d 0x1ec41458391199e 0xccc26881a3035a 0x11ec30b8bb504d2)) (q (w 0x1874295881907a6 0x356c6cd8ba306ba 0x2e5c50b8a3d0666 0x1ae2134c075003e) (w 0x138c19f87e10182 0x224423d84cb1722 0x10643818cd7124e 0x7c5cb8a3d0802)))) (q (q (q (w 0x155a265c075061e 0xa4265891d08c6 0x1d400f895f13c6 0x106620c84688997) (w 0x132c20c8b8d1239 0x7c5cb8a3d04d2 0x23ca134c51900ea 0x9a4234c8c7171a)) (q (w 0x102a134c01f0a32 0x1514630440b907a 0x132a268c84d0997 0x102c26885a51272) (w 0xf4423d84fd072a 0x17a4315857b026e 0x62205c0750bce 0x1f5401083b703f2))) (q (q (w 0x233460889ff1106 0x102c3148b8d03b6 0x28f4328864f0af6 0x257c4f18b97142e) (w 0x4dc00f89fb160e 0x1d407080c1026a 0xd740f280bc8033 0x11407086eb0032)) (q (w 0x16fc0dd819d0336 0x13f427f811b0052 0x2e5c51e83d108f6 0x206200cc075003e) (w 0x6441388230c86 0xf4c29c841d086e 0xf4423d84a50976 0x28f41d0853b0a32)))))) (q (q (q (q (q (w 0x7c13482a9172e 0x2e34493401980ea 0x7c28c801911aa 0x231c00f86428033) (w 0x23cc13482a911de 0x6603a801911ee 0x17145bf83ad1839 0x28d45378a6b088a)) (q (w 0x177423187850f1a 0x335a010c40115fa 0x150205ecafd13ea 0x247c413413593e2) (w 0x9a618789de826f 0x9a441689610e15 0x146415489230802 0x6446b88f9003e))) (q (q (w 0x12944ef426980ea 0x6413483a107a2 0x15c4d68aae8033 0x258466b86f884d3) (w 0x4fc4238075107e 0x714070819b0236 0x185c3338d68861f 0x11ec2358a1b0dca)) (q (w 0x155c30e8629080e 0xd844d8870b07a6 0x127c4688a3d13c6 0x220c0998b9712be) (w 0x20f446a88cf1032 0x14e420e88c91162 0x130427a830f0052 0x7c00c853b0742)))) (q (q (q (w 0x24721dbc0750a32 0x2e5c5c68a3d0832 0xc3c1db8075003e 0x14ec1d084c109ea) (w 0x11a428c801f0032 0x66a187c01f0a32 0x1d40708b01173a 0x231c23188f2876f)) (q (w 0x278c1db85570817 0x1d45cb895f147a 0x9ec04888d0876f 0xacc18883190722) (w 0x7c24f835d06c2 0x1d4099883d1162 0x235440c88cd1106 0xacc442818c8123))) (q (q (w 0xd7c1b08403087e 0x224409985410e16 0x240c42a88bd122a 0x2445c68827124e) (w 0x19ac5cb8a3d13e2 0x7c4af89e30aae 0x7141db846900ea 0x1d400f84f50052)) (q (w 0x14ec1d0830f0552 0x6628c80190982 0x24a2048c40116cd 0x235c00f8519171a) (w 0x118c41340198032 0x1d45da42b39032 0xab411c8d24861f 0x1066232896c876f))))) (q (q (q (q (w 0x19e2234ccbb04b1 0x13f466b802d009a 0x1c9c51a89eb0892 0x1d420084650aba) (w 0x106603a8418893f 0xede1ac83b706ad 0x132e1b781bb19cd 0x118c3a989e30aad)) (q (w 0x5140ec44d180ea 0x14ae231891c89eb 0x235c4678d5b0b8d 0x5140ea83548a83) (w 0x14aa2a2c84f1376 0x1d4226844b0802 0x163e03a805e8a57 0x203c5dd84a51071))) (q (q (w 0x10042688b670ac6 0x226c45388af1152 0xdbc2a245ab8a32 0x17a2d5c5ab0b5b) (w 0x16aa02fc4cb0e32 0x227a2d5c53b0032 0x14ec00c85ab0b5a 0x10660d684188b57)) (q (w 0x38a2d6c32f1bd5 0x2c543e885b5852a 0x22a40dd82690f5a 0x173c0b08b8c8b9f) (w 0xa445488af10fe 0x14ec28c82a9114a 0x64456889b0b56 0x6603a8bb500ea)))) (q (q (q (w 0x58621a8429144d 0x14e425d84c107a1 0x16ac1d082a902c2 0x17c29d41618032) (w 0x39403a81610032 0x5c200cc07502c2 0x1d46cc405f8206 0x1de03a807682c3)) (q (w 0x3102154cd1311a9 0x254a1e8c343157a 0x1d40c3443580ea 0x62e03a818a830f) (w 0x157a269c07509a5 0x1d42ad453980ea 0x62603a81888a77 0x14020c6c0750319))) (q (q (w 0x1d427f450180ea 0x13f603a84fc89ff 0x155a2adc0750ab9 0x1d426b455780ea) (w 0x136603a84d889af 0x140a26ac07509a9 0x1d4224450380ea 0x112e03a844a8893)) (q (w 0x1132223c075088d 0x1d44b2444d80ea 0x157e03a8b348abb 0x2dca2d5c07516a1) (w 0x1d45ba45cf80ea 0x17d603a86b08bd7 0x25fa337c0751455 0x1d432a467180ea))))))) (q (q (q (q (q (q (w 0x19e603a89fa8cab 0x257a347c075172d 0x1d45dc46b180ea 0x1aee03a8b568d73) (w 0x2f0a364c0750f39 0x1d41a446d980ea 0x1b6e03a8b328693 0x2efa1dec0750779)) (q (w 0x1d434a46f380ea 0x1c0e03a8c4e8d2b 0x25c2385c0751885 0x1d44ca470f80ea) (w 0x105603a84148e23 0x255a38bc0751835 0x1d467d471d80ea 0x1cfe03a8c0a8e7b))) (q (q (w 0x27f23a7c07512d1 0x1d45d1475380ea 0x1d7603a89c48eb7 0xf123bac0751889) (w 0x1d426243c580ea 0x1dee03a8792898b 0x27923c5c0751081 0x1d4531478d80ea)) (q (w 0x1e6e03a8ca08f27 0xce2361c0750d85 0x1d4279433980ea 0xe8e03a83a289e7) (w 0x37823cec0751b91 0x1d432147b380ea 0x1ee603a8dc08c87 0xfb2408c0751a69)))) (q (q (q (w 0x1d465643ed80ea 0x212e03a8be89083 0x2e62427c075151d 0x1d46c8485380ea) (w 0x221603a8a5090b3 0xa92014c0750051 0x1d404142a580ea 0x227603a8daa8107)) (q (w 0x258a072c07501c9 0x1d410d48c580ea 0x1d8603a87608437 0x1ac203ac075191d) (w 0x1c7c35848dd98d2 0x244638984d691bf 0xc165f683051025 0x62a48fca0709b1))) (q (q (w 0x8fc0aa4931809e 0x24fe025858e926f 0x198a090c1210311 0x156c22489c7006a) (w 0x12bc0498a9c9283 0x25262518b76928f 0x1b9a4a5ca370ab5 0x25560cd8953827e)) (q (w 0x1ac44abc9e30aad 0x258606c86e692bf 0x21e24b1c28b10f1 0x1b9c04f819d00ae) (w 0x25843f181b50f82 0xa3c5a349618346 0x40c05c80811b3a 0xcb45a341018202))))) (q (q (q (q (w 0x259e6c788d292cb 0x1b9a4b2c32f12c9 0x9345044969813e 0x140432880310022) (w 0x285c0c68343068a 0x1ca4344866d13d6 0x155c4c587330e4e 0x239447a81330a3e)) (q (w 0x37422e88930a22 0x1b9c04380db0146 0x24b4106801f0046 0xd741ba816f168e) (w 0x241c6e183911156 0xec4b280c1117e 0x36e403882912c6 0xdd45a3828f1981))) (q (q (w 0x36c080817106ee 0x24ec08c40db900e 0x25c373410182e6 0xd0e48480890202) (w 0x63445fc66b0d61 0x144447a813312c7 0xd0c0b786e70146 0xdd400f8b470046)) (q (w 0x3046e183911156 0x2f6a1a1c965008a 0x1c41478b470172 0x17c6ce43438686) (w 0x36c1a1803b06ee 0x1f8c3e0880712d2 0x20a40d581ad034e 0x257a02fc1a312c2)))) (q (q (q (w 0x42404480db88ba 0x5dc0b885d70a32 0xa3401d83771b3a 0x11c44b388f48687) (w 0x24b41d589b9124a 0x22400f83e9131e 0x16b401188ab022e 0x2ec05c8b47051e)) (q (w 0x45e1a189651212 0x43c0b880231b3d 0x45e1a18965022e 0x5b40fdc1fb168d) (w 0x2d1a238c9650172 0x43c01180791b2e 0xd0c4b2811708e2 0x6b40d387c1100e))) (q (q (w 0x17c0d1819b1052 0xe4403c810e822f 0x2e320b3c16b02ce 0x115c07288d31986) (w 0x1cc03e851918ae 0xdd41c8817b0516 0x44c0118025168e 0x25944928909021e)) (q (w 0x5a405c81fa80fb 0x1f64b2816700fa 0x222072c0b30dcd 0x21e20b3c1111276) (w 0x234c06d808500b6 0x3940bd8519171a 0xddc6ce85d7124a 0x201c03e828d0076)))))) (q (q (q (q (q (w 0x68c0d681a70f82 0x21e203ec11700be 0x201c0d987c10096 0x45c03e882912a6) (w 0x2554403407d80be 0x1f8c0d581b11052 0x17e0d1805f00fa 0x63203ec07b02f5)) (q (w 0x285c34740db8236 0x45e11f8ae481cb 0x2cfa0b4c1bf0335 0x13520fdc3e907c6) (w 0xd0e3b9847b1416 0x2a0a1f1ca5d08b5 0x320222dc1510146 0xd7457e4471847e))) (q (q (w 0xd9410b89788dcf 0x156c51b88109213 0x121c03b481188ca 0x2556243850292a7) (w 0x163a4b0c23f0b1d 0xb7460b496580ba 0x259e514858e85bb 0x1a1622486850aa5)) (q (w 0x19e24b4caaf149d 0x148c286496d94f6 0x25be11d8bf08a1b 0x1a3a4b8c0d50db5) (w 0x7442e54973963e 0x104c28b4975839a 0x25fe58d86b892fb 0x10624c2c51f0a75)))) (q (q (q (w 0xdbc1ac44198802 0xdb414186fc931f 0x1d4435c49958472 0x17746868baa9333) (w 0x269610582729347 0x115c22c840d1945 0x11bc2ad49ab932e 0x26ce23185389363)) (q (w 0x1ac24dcc5210a01 0x10044bf49bd8e02 0x62c068811c92ff 0x29c254411d8312) (w 0x2102254c4bb0a0e 0x2fc43f44bb958a 0x107c2044507803e 0x1a1602786848813))) (q (q (w 0x2e6a37dc9bd0df5 0x28540dc49c58a16 0x14b439f49d38a72 0x26e609489b893b3) (w 0xee44f2c9110d61 0x27de00f870e93eb 0x197a4fdc61f0eb5 0x1a124fec36506ce)) (q (w 0x24744688ae30802 0x3a437546858f7e 0x281e38986b081d3 0x20724ccc9990b95) (w 0x282620284d718be 0x288647981331151 0xc7a513cb9b0b1d 0x28ae1ab831f8052))))) (q (q (q (q (w 0xd22519c61f0c15 0xc6c3e14a378536 0x27cc5d4479f8f3e 0x135c5018a72948b) (w 0xe642e288ba9407 0xdfc1504a51872a 0x1a86350823694a7 0x1e260a887891505)) (q (w 0x24f252ec1c31709 0xfc4585493d8826 0x5c21f8c10f0226 0x118c2f54a63828a) (w 0x1f603f807c8bd7 0x26da03fc5190869 0x235a48fc0d5123e 0x32e43f34a65995e))) (q (q (w 0x202c0d181b119fa 0x144c555851694cf 0x208c0d587dc94e3 0x209c5bf882c951b) (w 0x1352547c8251032 0x19e45028bf30d16 0x2a9611f85d4952f 0x1532553cb370ab5)) (q (w 0xb3c6a54aab917e 0x1ae433c8a6b14f6 0x2ac61fa8b66859f 0x258e0be8a5312c5) (w 0x2af651186c51451 0x1f6455e8d2d0349 0x227c05f81a3037e 0x2c841d682e7003e)))) (q (q (q (w 0x20e255ecb0d08ba 0x145c1a38ac3829a 0x10bc5384ac5803e 0x158406f8b7b029e) (w 0x1746798b0d158a 0x67c04f8aae958b 0x135a569c05d13ae 0xa440d24ad98196)) (q (w 0x11ec3e88a0b15b2 0x156c39389eb09fe 0x46c0c7801f08ba 0x2b1468081c1157a) (w 0x6fc0d18b0d0376 0x7c59083ad15a6 0x2af65d68a288523 0x282c56c81a50522))) (q (q (w 0x34043e8855b0e4e 0x2b4c0d181bb037e 0x2c841d6805d003e 0xa845628b0d08ba) (w 0x39c51281a48523 0xeb402e80c1155e 0xa8417380bf0346 0x6840a58aae958b)) (q (w 0x2c8402e8ac515bf 0xa441508b0d08ba 0x261e0c789868523 0x261a1ffc05d07fd) (w 0x9821ffc3ff070a 0xb9c05f83ff0712 0xb4e11f82d287ff 0xffe02e83ff15bd))))))))) (q (q (q (q (q (q (q (q (w 0x1744eb809f033d 0x5345e6889e930f 0x261a562c01f0236 0x22a256fc0df071e) (w 0x1b741e14aef88de 0xb2c151801b0d56 0xbe439e80fd0c0a 0x22b400f831b1572)) (q (w 0x2dbc454847907aa 0x17345058945084e 0x1c9c3958c8b0cee 0x289429c83ad0e66) (w 0x28a406080e7034a 0x1fcc3e88aef158a 0x7040dd81bf0f5a 0x37c04589870346))) (q (q (w 0xffc56f827703ea 0x7c02e829107ea 0x2a9c58242918542 0x2682151c8d71b02) (w 0x63e0c8818f181e 0x26545d8836b18fa 0xbe600f889b14da 0x9f437e822f0ea9)) (q (w 0x17745b8862b04f6 0x226c46488d70546 0x1fdc41e88b1003e 0x1c74468873d0a72) (w 0x68c46a87d50636 0xa8e46782e7194e 0xa8c46b8d810dcd 0x1ca450b82f9119e)))) (q (q (q (w 0x235418d853902c2 0x6ec0d188d115c6 0x6fc3ea81c10f62 0xa8414882e7194e) (w 0x21b42098b7a82c3 0x293a148c5190a42 0x21ec2428879135e 0xa444d8887d063e)) (q (w 0x21bc433882f10ee 0x1fbc0e087a90346 0x7c43280bf0376 0xdc5b3429185ce) (w 0xd9c3aa868d12f2 0x177458a84950b62 0x18ac30f84bb003e 0x1c9c537831b0c32))) (q (q (w 0x20bc43b852d07f2 0x68c32987cd10de 0x6ec3f781c10f52 0xb9c00f8865017e) (w 0x21ec43e829110ea 0x586150816110d2 0xa460b0802910c5 0xa40b0802b0541)) (q (w 0xa8e014867a82c3 0x173a0b0c16102fa 0xa2c2c742f9948a 0xf560b0858e8787) (w 0x18fa1fcc2610341 0x185430e861b0686 0x12846d6856e8687 0xcbc1c843ff9596))))) (q (q (q (q (w 0xa442c74427851e 0x109e0e484268523 0x48223ccd3902c1 0x33a40b04121803e) (w 0x12ee4088160892b 0x582355ca7f02c1 0x31ac0b046dd9326 0x1d5600f88c48dcf)) (q (w 0x472432c397128d 0x133c504411d86fe 0xad61cb82b486ff 0x3092000c0030001) (w 0x140004003847e 0x1628f80208003 0x692010c419093d 0x165428844198e12))) (q (q (w 0x165430b449f86ae 0x23161b08a8890d3 0x251e29681b10549 0x181e28186070669) (w 0x20b24bcc61d0ce1 0x2104377440f881e 0x35145f9499393be 0x29d441649a18e1e)) (q (w 0x3144434a09903a 0x7240134a458fb2 0x19c253fc1150226 0x4cc44d4a898636) (w 0x2692553c819118e 0xadc30d49a58476 0x30cc39f4ac5894a 0x260c47c4adf8cf6)))) (q (q (q (w 0x260e46b892914ca 0x8f2532c0110cad 0x147c46b4aef81ba 0x17ae18d85ea95eb) (w 0x231a585c0dd0155 0xee42694af595ea 0x17e42318d8c961b 0x10f44ff4b158bfa)) (q (w 0x23c00a841f006a 0x135427e84ff0e96 0x121c50589eb1502 0xb3436940158a3e) (w 0x107e6bd88d0811f 0x1b4e44680d51045 0x1f724ffc0cb1315 0x2c3426a888d0196))) (q (q (w 0x2c663d3858e962f 0x1b4a58dc4631151 0x13542698ca91a3a 0x22345c08894963f) (w 0x2c7c5244b219122 0x11844e34b1f89a6 0x3332594c53b0a72 0x43a142c2850512)) (q (w 0x28404d834b19ca 0x2cce4ce84269663 0xc442d585451051 0x68c6bc882b0722) (w 0x2ccc41682850542 0x2cd61b78d78850b 0xcc2142c1e90509 0x1b84014839106e2)))))) (q (q (q (q (q (w 0xa2c59a82850346 0xdc62e68654850b 0x332a142c2851af1 0x333259ac391065a) (w 0x2ccc59a836b06da 0x39457e4b338516 0x68c599828481cb 0x298e0598a62850b)) (q (w 0x163a599c0a10581 0x237c66b4b35954a 0x2d1e20084489677 0x2d2e1dc8565179d) (w 0xf525a7ccf9110d 0x2d2c47743d58876 0x236647b88f111b2 0x2d2e18d80290fe1))) (q (q (w 0x2d460dd81c11a8d 0x11f25a5cb4b0f8d 0x2c140088127024a 0x29ac2228cd70b92) (w 0x1cb451a89eb14de 0x2b8c2ee84770e4e 0x14b421d87af0f7e 0x28d45a3447d8802)) (q (w 0x11dc4f6872708fa 0x14b421d87bf15c6 0x11f24f6c1a308fb 0x2bf43df447d82ba) (w 0x285c66b852308fa 0x148c358868f0e3e 0x11f601489ed017e 0xd8c09480bd0f7d)))) (q (q (q (w 0x2f6291847d0f5a 0x11f610c82110b19 0x138a4f6c56d054d 0x311a5a9c49709d2) (w 0x12f624b84bd18f6 0x2d5e45385651149 0xeaa5adcd21111d 0x11325aecc3d03f6)) (q (w 0x281c26c4b698e02 0x22fe45f818896e3 0xbf25b9c9bb1735 0x354a1b8c1f506e2) (w 0xdac6484b7586d6 0x2c3e30f8b0e96f3 0xfbe63f83ef0755 0x30525bdc51f12bd))) (q (q (w 0x2b725c2c49d1812 0x6d43874add827e 0x10e446d4b9188ca 0x15f42bb88eb120e) (w 0x236e38984d48873 0x241e051809f12f9 0x1fda5cbc05b07a9 0x144c6784b9988b2)) (q (w 0xe6c35d4b9d8a32 0x24c33186ed0e0e 0x2e321cdc96b09fa 0x2cf45dd46bb8a4a) (w 0xf4a376c2a7094e 0x5a43f48ca9147e 0x1b245ba87c70fe6 0xa43f88d0319e2))))) (q (q (q (q (w 0x1bb43fd82a71012 0x12943fc80a308f6 0xf4e05486150c3a 0x33c45bd8da10eb5) (w 0x251440587fb1012 0x7c30e88050cf2 0x184c37682b70fe6 0x358a1e9c3d30c36)) (q (w 0x2e62115c59b0456 0x1bba309c45d08c6 0x8b42de43d387a6 0x320c678422d87e6) (w 0x33d46f743f38a32 0xfcc3f7855708ba 0x1d4435889e30bba 0x2d9c1fa86ef0d72))) (q (q (w 0x16f62b186b90ea2 0x17441f98ca50e7d 0x9cc377805d00b6 0x1d642fe827b04ee) (w 0x16c30945d19a1a 0x7d43f785d11bde 0x2c1c5e7858d075a 0x20242d285630cf2)) (q (w 0x16f4401856d1002 0x20022c6c3d30fee 0xf4c404856d0c86 0x18ac4d445bd8b1a) (w 0x263469f86650ff2 0x2d9c2e383f50492 0x1d4428c8cf1138e 0x1ae45c682170b5e)))) (q (q (q (w 0x200c2ee877b0e22 0x1fc42c684630b7a 0x1fd43f587fd0052 0x202c1e985631012) (w 0x2fc0df86ca87a7 0x163600f87f30052 0xc7c36589af0ddd 0xf4c00f87f30052)) (q (w 0x11ec4b943d3900a 0x68c01480be8b7b 0x1c722e8c01f0fe6 0x2fc36589ef16a2) (w 0x20241e98b4b0052 0x58421d801f0fe6 0x34fa2c6c58d0ba2 0x1aec4e38c73178a))) (q (q (w 0x1d6418a8463171a 0x1dcc31d85af0f0a 0x17c44fd45d19a1a 0x17c668687270aae) (w 0x1bbc6ae81511a5d 0x1fcc2fd8def084e 0x91c1ae8361049e 0x271c6398d3f0c9a)) (q (w 0x16bc2f88cf10a4a 0x1d643b987850c76 0x16ac6868b4b062a 0x1fc440589ef100a) (w 0xf4c403858d0052 0x1fd43f587fd1012 0xf4e51f84fe848f 0x16364168711104d))))))) (q (q (q (q (q (q (w 0x5a22fec6f110d1 0x314418461381c2 0xdd41bb80088d97 0x1b9431681de8eb7) (w 0x33122d3c5a70b52 0x1e54283423b8476 0x189425b45a9817e 0x2d0c0928a590162)) (q (w 0x11941de83b10a96 0x21dc2f5887a896f 0x194c3e6802910c6 0xa42d481a302c2) (w 0x18042b582068c4b 0x49c02683ad0736 0x100466b8b47088a 0x1c9c4f58a3510ea))) (q (q (w 0x156c3f7882f10ce 0x5840e087a908ca 0x68c27b81bb19e2 0x189443982a30b52) (w 0x2b1452742078052 0x21ec24288790ada 0x1894439820710ee 0x1ea4232855b034a)) (q (w 0x13dc67881610382 0x219c437830f0346 0x16a40dd87ef105e 0x21d2103c2a30052) (w 0x1b442ed85e3174e 0x49c549841d0072 0x21e44398797179a 0x2dbc2ac83b9075e)))) (q (q (q (w 0x1fbc103847915b2 0x218c437882f0f9a 0x1c9c3968a351416 0x33c43d484650ab6) (w 0x16a40d181bb0382 0x10ec15184f70ca6 0x28ba103c02902c2 0x176c1008aa50476)) (q (w 0xb6c1d6864b19c2 0x170c30d8ad90c3a 0x1ca423d8a0b142e 0x32c29d87830e4e) (w 0x8ee2b6801f0362 0x186c52d80d90cb1 0x31b40cb42db8ada 0xfd408d85d904de))) (q (q (w 0xb6c23d84fd09fe 0x27b40ab41978ada 0x66c06084d482af 0x1c6c23d8a0502ae) (w 0x6fc354819705b6 0x133c014801f0fa2 0x58421d84f70ada 0x58421d8d1e82af)) (q (w 0x8ec0ab41978ada 0x7c27b819710fe 0x147c10380290546 0x32c3c1415782b6) (w 0x3104456423b8362 0x2d54386815d142e 0x147c24381b90326 0x308469b415d803e))))) (q (q (q (q (w 0x30402587ad0366 0x1f440df820702ba 0xa443f84870476 0x22ac151801f0a3e) (w 0xe14111415d803e 0x64c0c783588327 0x2fc11f8a6d0a7a 0xa8c27b815702ba)) (q (w 0x81c01481610876 0x12ec0228ad082af 0xeec5bc879708ea 0x8ec54f8a251496) (w 0x1eec3ee84650196 0x8fc0d181c1037e 0x223445288fb017e 0x58400f84f702ae))) (q (q (w 0x147c10380290546 0xa416980be82af 0x27843e8415d840e 0xa443f81a3037e) (w 0x2a2c18d8cf6831f 0xb4e00f88ad10fe 0x1eb405381b31475 0xc2c0b48045196a)) (q (w 0x63c16980e117de 0x22b4454861f08c6 0xa8c0ad802902c2 0x147c103801f1156) (w 0x32d42528bc885a7 0x2294169856d097a 0x55c0d2815d1146 0x20da0abc029003e)))) (q (q (q (w 0x55e00f815702ba 0x1f1c0cb8559100d 0x6fc5a888010fe2 0x13dc05f81a30376) (w 0xa40b0843b0546 0x6e43b5874a832f 0xb4e24382ed05d2 0x1dcc3be801512ad)) (q (w 0x187c169863f1336 0x20dc0d2851f115a 0x5600f802910fe 0x290a169c01f1156) (w 0x4fc56e819b0a16 0x22940dd82d3196a 0x7c0d281970fe6 0x81c2df80290546))) (q (q (w 0x20e20cbc1570a3e 0x5743f981bb0d9a 0xa8c00f8157032e 0x6840538b0082af) (w 0xa8c07381610876 0x1f4408d816882bb 0x112c1d884b70a96 0x1ca451a89eb077a)) (q (w 0x6cc408855b0e4e 0x228441b851f0546 0x65e0b08465003e 0x1fcc169c1bb0d99) (w 0x1eb468488ab032e 0x39c0ae804500ae 0x10ec151801f01be 0x55c2c3820702c2)))))) (q (q (q (q (q (w 0x37c2df801481bf 0x15c0e089ac802b 0x28d436c873882bb 0xbcc4c587270ad2) (w 0x11940b083b90aae 0x22c00a815d0f5a 0x147c10385bf0546 0x7c43f8899106e)) (q (w 0x55c01480df034a 0x560148cb502c2 0xfec1338b790ae1 0x2dca06fc23f15a2) (w 0x37c68f85710322 0x161c00a80bf0a7a 0x10ec15184f702ae 0x56103802902c2))) (q (q (w 0x55e0b0851f1845 0x64600f8015114e 0x1a340c741978b46 0x141ae824b0722) (w 0x118c4528b670b92 0x16942d8851f09a2 0x58420082a30322 0x5445385dd115a)) (q (w 0x16641054005803e 0x158c143802904f2 0x29bc4998b67075a 0x1141178759146a) (w 0x119c36e86ab160a 0x1413d828b0f5a 0x100410385dd032e 0x58400f8015114e)))) (q (q (q (w 0x242002c01f1152 0xd0c2b1851f09a2 0xb545e388ab114e 0x5844548a870662) (w 0x21fc3e880cb0622 0x22b41518209034a 0x175c1038015003e 0x2a72002c0050052)) (q (w 0x3fc02480c30162 0x742d9806d01fa 0x4e2036c5790002 0x4401780931212) (w 0x29442e485fb0ca2 0x2d1c66b84fd12ea 0x29bc5358a17088a 0x1cb43948a3513d6))) (q (q (w 0x540be801f0e4e 0x2b8c27b81bb19e2 0x1405f843b0382 0x10042bc82a30052) (w 0x11dc048c5dd02c2 0x156c04881568163 0x6fc0d180150fbe 0x2b8c27b81bb19e2)) (q (w 0x2fc0b0843b0382 0x2461518029000a 0x32632b80c91779 0x33c40d180b102c1) (w 0xa400280bf0376 0x2992058c4f70546 0x1c9403a8093024e 0x1d60b08bcd14d2))))) (q (q (q (q (w 0x14ac317804d07c9 0x12c437283d90b5e 0x322026c76f0af2 0x13463c812502be) (w 0x199403a83f70806 0xd9c1b282170cbe 0x68c5d287030c96 0x2440b0843b15c6)) (q (w 0x22ec428888f0af2 0x1c9c51a87330cee 0x200c0bc8729142e 0x5405881c10f7a) (w 0x1405f81bb19e2 0x13627b82a30052 0x16da00dc01b02c9 0x3fc2d3862b07ba))) (q (q (w 0x27f418980af0106 0x198433187450cbe 0x1d62bc865b0cae 0x3e424183dd16f9) (w 0x2b406184ff06ca 0x2440d1812515e6 0x19dc45d8851111e 0x1c9c4f587330cfa)) (q (w 0x7043de880302f2 0x6ec67880150162 0xa8c0148005017e 0x2f32041c04d09ee) (w 0x24e0b08403024e 0x2144447808300e9 0x179c2f486771176 0x19d402685f30036)))) (q (q (q (w 0x13dc67881790e66 0x200c04980910f7a 0x2b8c00a81bb0162 0xa8c0b0843b0382) (w 0xa400280bf0346 0x6c18b806c8037 0x19dc02685e70be6 0x1ef40bc87330cea)) (q (w 0x223c42888bb1006 0x33c40d180150162 0x70457184f70376 0x1405f81610876) (w 0x6e04882a30052 0x197c4fe80af00d1 0x459180c30cae 0x418d89208003))) (q (q (w 0x179c13f86770cfa 0x24c5eb87330bd2 0x200c3de8179163a 0x223c42888bb11fe) (w 0x2b8c048801b02ae 0x68c00a81610876 0x2fc0dd8cf10382 0x13dc1518029000a)) (q (w 0x2aec18980fa8003 0x27f41e785e50cbe 0x46c09286571206 0x2d1c66b80450022) (w 0x584049891d088a 0xa8c0dd8cf1002a 0x1ccc33b800109ee 0x261439389eb146a)))))))) (q (q (q (q (q (q (w 0xa400280bf0346 0x58405e87bc8037 0x1405f81c1002a 0x2242026c2a30052) (w 0x13423280010036 0x214200dc02902c2 0x1a60e681d1066a 0x1b61c984451175)) (q (w 0x28d453780690036 0x134232855b0e4e 0x33c40d1801502c2 0xa400280bf0376) (w 0x200a00dc4f70546 0x1fac3fa87a10042 0x2aec18b80fc8043 0x46c09280070d22))) (q (q (w 0x2d1c66b80450022 0x76c0be8161088a 0x84049801d123a 0x1ccc33b801f0382) (w 0x156c39389eb146a 0x6ec678816108ca 0x2fc0d184f70546 0x1c9c51a806d0052)) (q (w 0x13400d84650ab6 0x540b0801f0042 0x6ec67881c10346 0xa8c0148005017e) (w 0x6fc3f0800109ee 0xa8c0148005017e 0x6e38780158002 0x760e681d10b8d)))) (q (q (q (w 0x2fcc387846b138d 0x35bc64d81d88043 0x12442b8823f14da 0x7c51588aa809b) (w 0x2f9c3bf84aa80d3 0x21e40268a830152 0xa8c00088f50052 0x58421d8069125a)) (q (w 0x24b2000c01f1156 0x294c0a788f5002a 0x22ac00080291126 0x3da000c925003e) (w 0xeb4576404d8292 0x32c18d8ad905f6 0x1b61dc84d680d3 0xfd428c894b0891))) (q (q (w 0x48203ac5170a22 0x2762041cba913e6 0xe04658409188c6 0x4387409390f2) (w 0x118c492405f80be 0x12a056c05f11a6 0x27943f188290182 0xf3447280690e62)) (q (w 0x15cc4928a4d122e 0x9dc22c81f5075a 0x2814359887900b6 0x11740008679160e) (w 0x24ac01488930126 0x1f02000c0ad00be 0x602f80010702 0x124411f8b4d04e5))))) (q (q (q (q (w 0x1a602e86a880bf 0x24e3f380150fb1 0x4056c4a10a91 0x2c61b1875c815f) (w 0x111205ec61f1345 0x13e44b940c3937a 0x187c14d875d0672 0x146c28e8a1a8193)) (q (w 0x15c559819e81f3 0x2b2c00040fb8f9a 0x28dc595897281fb 0xcc41c840ff8536) (w 0x49601481a31aee 0x49e1c8828b0f99 0x130c12c413985be 0x18dc0abc4a10e5e))) (q (q (w 0x3ec01481390c6a 0x55c31a41398346 0xa409c837517c6 0x49a09cc1a301f6) (w 0x4e429a85950b76 0x28407641398346 0x1284076c48d0c2e 0x371a0abc0290fb6)) (q (w 0x57e59982c10946 0xb9406083110be9 0x1f6c25180b7091a 0x2e343ea40b78a6e) (w 0x16f412c416583f6 0x1f4414d815f016e 0x30240b280010a6a 0x2de3e785190fb6)))) (q (q (q (w 0xd5c14985bd08d1 0x1f7c0b280b70292 0x55c000861f0f66 0x1f843f380fb1516) (w 0x302428c80290fca 0x49a05bc5370fb6 0x1f9c54585ab0622 0x55e00080290346)) (q (w 0x185c671875f024d 0x2dc0ab84a10e5e 0x68c09c80290fca 0x1cbc671875e816f) (w 0x49c29b80ec824f 0x3b63ed84a10c2e 0xc4407685ab0001 0x1f94092828f0722))) (q (q (w 0x1f9c0148a8b016e 0x4e40d180fb0f92 0x14dc050848c816f 0x128405686170bfa) (w 0x46c34540ad86ba 0xa6c19c875d0c1a 0x29ec05680010c3e 0x1f9432a86790cda)) (q (w 0x2dc1ae836f0fa2 0x2a2c3e787db0272 0x2b60d187e70052 0x362c05bca310f95) (w 0x35e2056c1a3015a 0x2b60d180ad016e 0x2de0d180fb1af1 0x2352076c1350001)))))) (q (q (q (q (w 0x1c3a092c7c3009e 0x6b43e141278542 0x32c44841359056 0x70462e41398fc2) (w 0x57e30d800082af 0xa40b2c0451901 0x46c358866b0312 0x52c415843b02c2)) (q (w 0x69c40441798b0e 0x52c4158179031f 0x25c444a4179828a 0x24645938a1311ce) (w 0x514415818f02f2 0x46c04f80a50296 0x20aa0bcc43b02c2 0x584022805d0316))) (q (q (w 0x32fc1ac41918876 0x65c0bc86f6832f 0x5e4694827283b7 0x81e57286f7121a) (w 0x253c5898a0117e5 0x1f9459881150346 0x243406a80c511ce 0x26c054843b02c2)) (q (w 0x6a408787e4822b 0x1adc33581910346 0x142c04d811505fa 0x58464d835b0526) (w 0x1744158ce50876 0x87c0fa805b0f86 0x225457286f702f2 0x4560ed820703fe)))) (q (q (q (w 0x2f8a0bcc28b0f85 0x30a447b41918986 0x26ec1ad41a99242 0x7fe64d86f683b7) (w 0xa0447381151601 0x246437b80a90a16 0x19e453d81db0002 0x2a0c47b42078526)) (q (w 0x1bdc0548921040e 0x19444974207822a 0xee447382eb0a32 0x1a9408b8045089a) (w 0x2a941fa85db04c6 0x1e141038d231a3e 0x23543588d0d0e02 0x76c2b881151232))) (w 0x7fc1ae86f70556 0x40f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1982578),(1,1058470169796796570),(2,102262970736703),(3,14794586003383372562438),(4,1026919682631073939),(5,9799073808),(9,1324114368224616471),(10,8389353535),(12,1094496220117393614),(13,68725584298016),(14,199018853261347),(15,516155),(16,123315045795672341111881760),(20,183),(21,12215115830),(33,1058449279075877039),(37,788217356233130129),(38,120409074057373),(47,8929282587001812811951),(52,69823804974932690222702735),(53,123615100291544634567647238),(54,1540287703248658454),(58,66196436950010233708871694),(59,414381199000584218),(62,66498631664601462463430801),(63,995362045887447072),(65,37781108803955435071840270),(71,1000293334364073784938147889181),(72,4612194968620151078941),(73,119856968491032),(74,63475320946320323218677814),(86,986406526094942232),(87,777500097263769103972054827067),(88,37783396492987538264776733),(91,7932802596809591758872),(94,37783396492999086156791868),(95,102816552321087),(97,3948013103325702045758),(100,309521584070549409865490980919),(109,10552235702191046967310),(111,8671005667914660831374),(113,1925266),(114,4612194984015327379516),(116,118209782145136),(117,12322934006825852985414),(118,126035128894303908177338399),(119,12322934004626561294350),(123,102816283861146),(124,14315123812294747291714),(125,7932820615056862617624),(126,1017933926738837618),(127,544759810254353795049513738282),(128,37887237359087562859652910133361606792),(138,932347938948333688),(139,1058448728514699406),(142,8296213649545309759541139105619982),(144,10551803340134145040398),(146,927820696128839695),(147,86866787565598),(154,86871083253793),(155,1053929182612791326),(156,819738702582046743),(157,1825580289944514897476308764278790),(158,1825580289944514906483508019019782),(170,8043627195683057156252),(171,113810125013137),(174,96217938944145),(175,124258908258418),(176,639039),(178,1035927981598785551),(179,37887480728195765903539943364824760456),(180,87421510426774),(188,97318524092432),(191,856757874586225719177164103711),(195,10551816850933027127318),(196,10551816850933027127310),(197,10551816850933027094542),(198,10551816850382935736334),(199,85769960300575),(200,16443449533),(201,8412566580757211185313),(202,85222285762590),(203,842266600082194552),(210,1753174),(212,70730203768347885136494606),(220,1540294300586926102),(222,102815008776220),(233,1368210),(234,1400978),(235,1466514),(236,1859730),(237,133603213525146),(239,14905419600110310195234),(240,1384594),(241,1417362),(242,1482898),(249,194621209362531),(251,13208413748962376736809),(253,1058466323519627465),(254,1324114368224616454),(255,103366643761272),(259,569508941958064512159148081214),(261,126456052383911),(263,13208765039629923311714),(269,8080583716077746520086),(273,8412566580757278351528),(275,1040455770481934478),(277,127008761127078),(278,1908873),(282,19949416044135956002979846),(283,1342130966025822218),(285,27808503953935104232103961),(286,55616380669045303061651592),(288,56825306493165181198278796),(289,128654538801323),(290,8633913992795529773222),(291,1277980),(296,55616786528941771532173456),(297,102815008776312),(301,203417369329699),(303,129207784317098),(304,103366643605651),(306,1040418382992457758),(308,96218006151313),(322,6899870500373311791134),(328,11677581342),(330,87421711753363),(335,11289668611578937106450),(336,10603716638),(337,1294399),(338,4612231017210392838176),(339,133605830647955),(340,133054732345422),(345,113260301525022),(346,2332724718724998253256490438705158),(348,950361788171845811),(349,1089973376620331187),(350,1089971177462849682),(351,71032804604059206840533146),(355,8486488680436113793171),(356,1058459725644292241),(359,599233709660722367635246170160),(361,118208171581587),(366,8929070911222122463402),(369,127008090284239),(380,37781108803955435071840278),(383,777488611213829415970521333810),(384,13651540942794041221170),(385,11585253399457786454071),(386,963870386419859479),(388,986391685037818015),(390,8966171583096624423118),(391,1523886),(399,12685107263),(401,15503999122),(403,1892498),(404,11437733490063571353655),(411,102815008776304),(412,517946946456313882),(416,1414234198319259698),(418,1414163272302936090),(419,986403780672577695),(420,32438948806682),(424,69823878640316744065187990),(440,752135226322731030),(441,6973711525362110013470),(445,129207784276138),(446,104580717454789896468922394),(447,103371201177208933120139334),(454,114856586921469712085499964),(462,990912325216346195),(464,14832845001),(465,1089997561781534776),(475,73450656103665879947215002),(479,8412526041763293757582),(480,12027664488512367419398),(481,11879456830),(482,4612194984015730008106),(485,1058466322915647630),(488,309521584070553912365539541018),(489,1544785255830536218),(490,1695918),(495,100067437584438),(497,1053962173465280654),(502,126456320639032),(503,8966176092744169758924),(504,564567458592767445992035500180),(505,111061144592477),(508,6936818032266620067982),(509,1026919682966675598),(511,73450877604221746274427030),(514,1540294300586926150),(516,12175256457150223441930),(517,119860592590929),(519,711647914283884559),(522,4243233078742872473638),(524,10552501410720838311962),(527,1035941171509780551),(530,126034501605920164077453324),(531,103365435662481),(533,129207784546474),(534,1035926881885814886),(536,1040457423172321486),(538,544999332760715296),(540,1666464917665529957),(547,12322785372643846045710),(548,1504246261309063182),(549,1504246261309030414),(551,571996609764109536384212213782),(554,936862535235256395),(557,8634062628076712550547),(568,8671005645374336917646),(571,1585329197416046624),(574,1612345298024603689),(582,8412710711340798935190),(583,12470404365078758055954),(584,129207784399023),(585,113652309244507547402813512),(586,3948013093976497332238),(588,118211795427475),(591,9039890999897346162842),(596,121510397894811),(597,73148646149317541103878290),(598,133055739748507),(602,1099011914909573335),(605,3394534210571746811918),(606,133605831139541),(607,8412701705241055862938),(610,7708172341677700124820318760296474),(613,12550660253),(617,188022327492678),(618,188022327492630),(619,188022327394326),(620,1540278906820018198),(632,14564376728),(633,2515318406800869481699316215562272),(634,124807120396443),(640,1558296054712582170),(641,1558295504352788506),(643,100066296062006),(644,1504313883555913742),(645,1466519),(646,1094443435035156509),(650,986403780672307293),(659,15052993575241854238749),(661,12323478933583866413070),(665,2515266406971510306941989988876316),(668,23622975520),(669,23623073824),(672,13356496664934795034666),(673,12987435655186334015520),(674,133603280773277),(675,562982392370028573),(678,10551947470165694996494),(679,12322888959833724805134),(680,3210048751038095417370),(681,86441110967250403264249873),(683,23623073872),(684,284754017687187878264692801561),(685,193520221159456),(686,279240771163570190),(687,193521630052369),(688,986404327542382734),(691,194620672491619),(693,16242262243),(695,15705358563),(696,16242229475),(708,102816283877533),(710,5829653069632320815134),(711,1425470),(712,13208332681419566997542),(714,16443482301),(724,100067236380735),(725,563016481592819768),(726,842269898684211353),(730,129203287859353),(732,891425031574052344718489354278),(733,16443408569),(736,1657393389933232205),(742,3547447),(743,10551803340134145040406),(744,170161290386944797282797612118718766571554),(745,1058466873409659027),(757,36574175471417386913234969),(758,102266796490815),(759,15906472108),(760,37783396492999086022819902),(762,279253966913945622),(767,12987070839973459787793),(769,1089970077414260853),(771,60154584807748857885839356254906302490),(777,118208171557017),(780,37783396497475194570645529),(785,549957784193497929607120731413282958934050),(787,990912328102273181),(792,1094478076094660755),(795,16443408564),(801,4612231016111619563582),(804,819723859510845494),(809,100067236323391),(810,3539006),(811,14351864145614343323654),(813,14499438098204019736582),(814,14647012050793696149510),(815,14315123789751604543522),(816,14942159955973048975366),(817,15089733908562725388294),(818,15089887040847405711394),(819,117570471175457090184601610),(820,1040432681274695830),(821,3514655),(822,3547451),(823,4464503913093844582425),(824,66528238616632),(828,3440702),(829,12215107647),(830,3547421),(831,3383583),(834,4746593922076138442537729568006170),(835,12081045628),(836,3547423),(837,120406858768467),(838,37783396502000237560561704),(839,3407934),(841,56826044448500371395133588),(842,3383355),(845,3350823),(846,30225285546889652440727562),(848,1819512526527094794),(849,1094495670428459155),(850,98967590600824),(851,14564376781),(852,1040455773099507878),(855,69823878784448976383066262),(856,3506238),(857,3449143),(858,100066162245695),(860,3473470),(861,563012081533182014),(863,3350841),(864,8966144560948835467414),(865,32989308600346),(866,981902926938300506),(867,1558295504352665629),(868,4464634531228745654297),(869,86441553675610017862246425),(870,968361891486474387),(873,8486322015906839584791),(874,3187015),(875,1196099),(877,279240771163602966),(879,14942313105852063088706),(880,10604396574),(881,15436234854),(882,15052993570294320398402),(883,3800421136336442097686),(885,1196144),(886,133605831172243),(887,10470178844),(888,851282596369686674),(889,1504253408134668358),(891,1196152),(892,15704670314),(893,32342566113845914806902846),(894,846779546095444138),(895,3481935),(896,3514703),(900,10551929453568162258970),(901,103375185313601849316196424),(903,5369217056),(904,4612194984016132833342),(905,3514711),(907,522480785270915134),(908,100067236364351),(910,544999331955408928),(911,3514715),(912,120410617364555),(913,222108463186019),(919,1094495670428213395),(920,47833453879327),(922,2332704912893443004169322554933270),(925,127008761372879),(926,4464621029224211488785),(927,50582904094752),(928,6899802946929194852494),(929,16242221173),(933,13651153631026661179442),(934,3416427),(935,544999334170386494),(936,3481963),(937,12987232991552560046110),(938,409860003831472150),(939,111225787617547597250273360),(941,1026924630164873363),(942,4612231017210392854588),(943,837771247731761298),(944,193521630044177),(945,124806650757288),(946,3121523),(947,3416435),(948,111229809129357254522101808),(950,851280396406726710),(952,11585118278274758623261),(954,3473467),(955,134704738697353),(956,1026919682631073959),(957,4612194984014522073136),(959,8080642281020750913695),(960,2454431560583041301546289728946210),(961,3394592767814343589910),(963,133049028092016),(964,8634062628076712738963),(965,409871550515511325),(966,4243233078743140909098),(968,1053944579131490446),(969,34088149114895),(971,2028466291749516073564784185065478),(972,13577348635934461657136),(973,409869901449396250),(974,544997684231520312),(975,684626312023171088),(979,788217906391629969),(985,4612208498113751253054),(988,103371644061172647355605014),(997,10201743384),(1003,11585073225236054728730),(1014,409875398537764893),(1031,133605831188693),(1050,96218408689806),(1052,12483444794),(1053,995409330659524750),(1055,13825622094),(1056,193522435358749),(1057,963869287847886934),(1059,14630928474),(1061,1585386929427447840),(1063,66527433310264),(1065,68723637747741),(1067,67962582269071984779177599206112215050),(1068,927827295346589758),(1070,16617114724944771795730637837180223498),(1072,98967590600828),(1074,2028471242300489109506482273075206),(1090,188030850195478),(1102,62127709077536),(1119,279240771163602958),(1122,14020088509751536082989),(1132,7261682063566961941832633420562511),(1133,235851083300886),(1134,3357586662186302021646),(1135,2842686),(1140,8966176092743230144678),(1155,1058466322848080019),(1160,235851083202582),(1167,26297162157928485549760526),(1176,86441110967250403264217105),(1178,1504264403250921542),(1179,71032435529555147406688412),(1180,196819561537571),(1181,125359158403281),(1182,1058466322848489614),(1183,716156463458951230),(1184,263428181326936631277573165434871483868691853077495814),(1185,932357836364963985),(1186,3449209),(1187,4612231017208245100569),(1188,8523382168583599734931),(1190,1094503917638443206),(1191,1026940026482163865),(1192,2951758292564691861526),(1193,4243165518152533000218),(1194,12765664862997775466522),(1196,1693419988130340967),(1197,8486484160886587252763),(1198,2892063),(1199,6174670910),(1200,129205167022142),(1201,247715023680618510),(1202,113810124955710),(1203,932332544376094782),(1204,1196174),(1205,1558314196654440474),(1206,3039294),(1207,1058442131310518414),(1208,3210012722241076453402),(1209,522480784197009458),(1211,126453501706321),(1212,134698295083064),(1213,86871082934302),(1214,1058466323049865370),(1215,3984978655114472964138),(1216,3481959),(1217,12323479003411378044942),(1218,193522435842080),(1219,932341340871843987),(1220,1058466873409683663),(1223,102815746990234),(1224,8412692695292820635790),(1225,193524516667424),(1226,12550791341),(1227,1026937277300465809),(1228,481939041164967978),(1230,103916399476766),(1231,1035945575932575886),(1232,927827294809473056),(1233,4612208498113751007292),(1234,71032878224385271357874344),(1235,119857237327965),(1237,69823878784447326914224270),(1238,87971601735822),(1239,1094478076094701715),(1240,1585329197415661585),(1241,193521630437408),(1242,990912325216297107),(1243,10551929453568162258958),(1244,1558295503815794717),(1245,16308986035),(1247,14020088512500382261301),(1248,127008761233447),(1249,13688047119174080364604),(1250,1058448728514576535),(1251,15053106169082238533698),(1252,9003105606939157643476),(1253,981863891188031569),(1254,8523422700980246069390),(1255,1040455771153162409),(1256,103914385932346),(1257,4243161012353412366358),(1258,968361891486441614),(1259,932341340871843994),(1260,562993938047434781),(1261,100065961238582),(1262,12215009334),(1263,1196156),(1265,3514721),(1266,47833453936662),(1267,65289705903524282327285908),(1268,86322065391674),(1269,3383643),(1270,1094503917570711699),(1272,3416379),(1274,463918595677077526),(1275,5369192480),(1276,1040449725382910154),(1277,4612231017211466842174),(1279,3394592766715301912601),(1280,14630715485),(1281,34759827362673827502284822),(1282,3449175),(1283,2809918),(1284,981871584346374174),(1285,3383639),(1286,98967724851368),(1287,26296202859679909463449626),(1288,26296202859679909463449614),(1289,1040432131183337622),(1290,2892119),(1291,3416445),(1292,932341891634380959),(1293,14315123807345938333762),(1294,842261101920067731),(1295,16309330098),(1296,981886980864598043),(1297,102815008776282),(1298,391857152744226838),(1299,1058448728715903038),(1300,932341340804694166),(1302,8412701699742960402574),(1304,986406526632845459),(1305,13651153631026661310514),(1306,3383631),(1307,517946396431958042),(1308,11437373169657520209951),(1310,3416411),(1312,127005338452137),(1313,1094503917571162290),(1314,8043600154838469697559),(1315,8080516174183870578843),(1316,8486430102296889712670),(1318,13208413754460270542886),(1321,10603716663),(1322,247605237042488134778759692312),(1323,968376734960574611),(1325,8966135548799832473746),(1326,65289410557456870878118033),(1327,15369650290),(1328,4243215057748434214974),(1329,56826413324833400894414988),(1331,986374090167124001),(1333,3481969),(1334,1058472918575866025),(1335,3383659),(1336,986400482137440410),(1337,11437499272096421175318),(1338,68725584150560),(1339,101717040799896),(1340,309521584070553923360387235865),(1341,3449203),(1342,1711436585662898236),(1343,65289373785574159936569492),(1344,3383667),(1345,1053962723422486682),(1346,118209782210706),(1348,544999330747441177),(1350,1035914785915191329),(1351,13577857593823336398878),(1352,837749802757709875),(1353,2028466291749516060052333485178886),(1354,113812742193233),(1355,8080367506460315484182),(1356,102816753819802),(1357,134156727279763),(1359,391856603189739542),(1360,6862832853051513225232),(1361,86869271273502),(1362,1062978719843836079),(1363,8043708259925788049435),(1364,414381199000338458),(1365,3357586677029776121870),(1366,128658095792295),(1367,11745247374),(1368,13356357008817132494946),(1369,118208171532312),(1370,851272699154243614),(1371,16443449524),(1372,1693419988129865753),(1373,87421510336535),(1374,7933032293035911889038),(1375,1711436585663037469),(1376,1058466322848465038),(1377,986390583647100986),(1378,1094498968694907027),(1379,810742502202212376),(1380,1693419987928932408),(1382,1094498968963571893),(1383,96216797241383),(1384,1058448728581857422),(1385,113811198836895),(1386,73450582456316567458594962),(1387,1040455773166624934),(1388,1540278906014588953),(1389,986406529451647123),(1390,950347492976992403),(1391,8043600158136333500446),(1392,990912328639144083),(1393,13825605713),(1394,96218677321870),(1395,10552181672741024563231),(1396,125908511481958),(1397,8523413693780991590574),(1399,64986551913254707258335368),(1400,788222854663643278),(1402,119860592615502),(1403,927808051544481870),(1404,1094477525197996179),(1405,1053941280395296874),(1406,14020088508102268911676),(1407,1026919682631098536),(1408,1035946125889749142),(1409,1094495120404332698),(1410,13577366650333239574576),(1411,3449191),(1412,8412692696942356586638),(1413,64987511238522682488291475),(1414,1540287703248683087),(1415,916113412467674390415538610231),(1416,118211594494102),(1417,120410617782426),(1418,13577857593820316500016),(1419,103371643899063401735405647),(1420,720663361889640510),(1421,102260017848378),(1422,508966138500735008),(1423,103371644007166290231484498),(1424,13577839566227331530800),(1426,579418203932035384258610061344),(1427,1040449725315375251),(1428,123323420671525001649209376),(1430,102815948423322),(1431,1914089222441812010),(1434,1062978719843835966),(1435,3023201),(1436,1094495120471548054),(1437,3948017612972643303450),(1438,1094498968963555482),(1439,1058466322915647686),(1440,102816485294234),(1442,1058472916629209118),(1444,86441406115155582617075737),(1447,8043618185727237677083),(1449,1094492921246458006),(1451,8634112156672665083962),(1452,562999986703908926),(1453,8634112154473641828406),(1454,8670996655769617293516),(1455,100616992186519),(1456,986391685037965471),(1457,11437499272096421175334),(1458,129207784677578),(1459,13356005721448725102666),(1460,1932087675817869326),(1461,106696632786993186939289663),(1462,1058470171944542412),(1463,1540278906819895321),(1464,391858252256100374),(1465,1094503914618085530),(1466,133603213615258),(1467,1040449725517127830),(1468,133603213615274),(1469,68725584298046),(1471,13577366650333239771215),(1472,13577348635934797389872),(1473,1657386792527913033),(1474,8412701703041361092755),(1475,932347937874485393),(1476,986376289995956366),(1477,103366643630131),(1478,62128581632062),(1479,193519348686880),(1480,43434870251537),(1481,837753103238774817),(1482,14020088509751939129436),(1483,13892722831),(1485,1058448728716075162),(1486,111061144649821),(1492,11585118260681968443421),(1495,114852565094406983399596124),(1496,927840490828922958),(1497,1040450275608436886),(1499,819754100107386934),(1501,133605831114962),(1508,8966176092744169717970),(1509,2515308503280075497729613917339700),(1511,13208413754460270772294),(1518,14020088505352482938909),(1519,8486484121854260568154),(1520,101166882226237),(1521,16443408573),(1523,8929066404872709161106),(1525,8929282601847367581901),(1529,6174523424),(1530,7969898747490334834833),(1531,129205167038618),(1532,128655344099469),(1534,85771706040353),(1538,85772108693537),(1539,711654509138894875),(1540,1026942225773822109),(1542,1044962122311327951),(1543,842264950210740366),(1544,262473514573395310948597170186),(1545,1044962121573064870),(1551,842273746773524627),(1557,13651113095330943262770),(1560,119856431865872),(1561,119857371389982),(1562,932332544577454225),(1563,8929282601847367581903),(1564,896335087443214807461178212459),(1565,932333094467485841),(1567,8929215044004330725581),(1568,14020088512500852293692),(1572,56825896815999337094086801),(1573,815238954265763984),(1577,8634062628074900676755),(1578,981870488190181403),(1579,1026942225639629000),(1581,25233924197),(1583,8043744286519219970071),(1584,2535600817311215543840439949131810),(1585,111611974123661),(1586,1693419987928424473),(1590,14161338519),(1591,1819518574713471015),(1592,819742553893199926),(1593,2535600816102142132265419658395682),(1594,87421443301430),(1595,986391685037899933),(1598,1058449279075868826),(1600,1035927981598785678),(1601,120960977551507),(1602,1044962122311000233),(1603,12214255646),(1604,539805937133561809179447034001),(1606,136128068501602596246709990553058151620614),(1610,8117414157133615882380),(1611,1040428282691272873),(1612,851283146125410358),(1613,103366643761299),(1614,66498447071048940483936400),(1615,101716369547318),(1618,86871888756769),(1620,1540278906819895327),(1621,837756402579406875),(1623,1504264403250921486),(1625,986391134678106271),(1626,102266796392511),(1627,981886985562701887),(1628,986376289995923603),(1630,8412526042313250930856),(1634,837768498281513018),(1635,846779546095444141),(1636,103366643630226),(1637,465521978694990563564387024926),(1638,810742502202261534),(1641,133605830893746),(1642,810742502202146832),(1644,193138594659002634868287946758),(1645,14942425704639981224002),(1647,70730536080009972552138919),(1649,990912328639144093),(1654,842269349196808334),(1655,819705164121686048),(1656,14631010397),(1657,120407194837134),(1658,109415461452999943349174379),(1662,86871888592929),(1663,6863008549519725232191),(1665,133605830852786),(1666,113261912137782),(1668,8966153565948462940307),(1670,3383358),(1671,6936818038314403881103),(1672,986391685037899935),(1675,1089950282781990928),(1677,932325396946477086),(1679,8670987648019868377263),(1682,1026919683100868776),(1683,113811198828690),(1685,66196547657538609962229900),(1688,6715425585332479049791),(1689,98967925956720),(1693,986401578629161038),(1695,123617129618052973334986786),(1696,13208386729564038815782),(1697,8670996655768945770638),(1701,13651680614313188261938),(1703,224308023345251),(1704,8154420235271450837128),(1707,1035941172315086919),(1710,810742502202245148),(1711,70730646931632093518160014),(1712,98967590600816),(1713,127008760987814),(1714,111829881506892948957519927),(1715,128657491050589),(1718,837755296490463263),(1720,86446239720618523787264014),(1722,981883686357368922),(1724,86871888822305),(1726,981886981401468955),(1727,10469965917),(1728,113260167405646),(1730,10469900381),(1731,120409073991837),(1733,86871620321313),(1734,128656685768782),(1737,981868291314917409),(1738,85772108431393),(1742,101166680875153),(1747,981888633891168346),(1751,981886981669904411),(1753,8966158069548157657238),(1761,842274297200484497),(1762,1040450275608486038),(1763,968390482211307670),(1766,69823878775441777262977166),(1768,8117414155484147122321),(1773,111229809129357253850562576),(1779,129207784521874),(1781,842274297200484505),(1783,85771571306524),(1785,108861315989585),(1789,932341339932188702),(1790,1053944579131293735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457765 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x194454185db1549 0x5439488f7142e 0xdbc6bf892f0a76 0xd7410380bf0346) (w 0x1bdc15880a903fe 0xd6c0ed8571022a 0x7fe02b81a083b7 0x76a0cbc23f032d)) (q (w 0x65e11f819714da 0x1ac433581a70311 0x11437b81451012 0x65c129882b0236) (w 0x65e0cb82530546 0x81e52980291129 0x128c4738d7f0475 0x125447b8a8308f6))) (q (q (w 0x6ec0df88090fca 0x1140148895017e 0x81c0b0843b1242 0x15c12986f70f86) (w 0x32ca103c197040e 0x249a104ca830152 0x68c387421788ce 0x1f0c10b81a918a6)) (q (w 0x17402b88d50dee 0x85e1038197008a 0x35440481a70ab9 0x128c05488e701ee) (w 0x2a0c014889502a2 0x20ac103804502a2 0x94e37b8197042e 0x249a12ccaf90001)))) (q (q (q (w 0x81c02281a908c6 0x6a60cb825311aa 0x982129cd090001 0x138427386170322) (w 0x249a0c8c2b7094a 0xd74490892f1346 0x3dc0c742618c3a 0x98430b847b123e)) (q (w 0x22541d68115069e 0x1b6a130c8e70052 0x18c42a2811b031e 0x20ac47380d504c2) (w 0x9860148895056e 0x9841e6856f1589 0x85c1038197008a 0x3da130c1a90dee))) (q (q (w 0x15744b1818f0236 0x20ac014889501aa 0x9840c888e7056e 0x1bdc10b8207008a) (w 0xcac1928afe831f 0x22543f282b1060e 0x30448680d5018e 0x24bc2ee8926818f)) (q (w 0x159435c87510b8e 0x2b5c48c82070002 0x8e437b80c711ce 0x15ac13782171056) (w 0x8bc0cb8921031e 0x1572063c1a9022a 0x16820c7c82b026a 0x31c0c7419188a2))))) (q (q (q (q (w 0x81c10b81a900b6 0x6d43e540c7808a 0x32dc00288ae831f 0x187403f4005803e) (w 0x65e250800080ff 0x20d4c2ad0001 0x18cc0004207855e 0x99e30a800084c3)) (q (w 0x213fc6170001 0x26ec00042818ada 0xabe300856a855b 0xaf215bc6110001) (w 0x125c00042bd8c02 0xb6e24d80008583 0x2174c4a70001 0x180415d42eb894a))) (q (q (w 0xbb64d780008577 0x15c2179cb030001 0x2cf400043078c02 0xc4e5dd80008617) (w 0x218bcbc90001 0x203c0004325929a 0xcd64e480008657 0x21a1c601186d)) (q (w 0x2b5400043658e5e 0xe6e56680008703 0x12b21d8c60117cd 0x18c400043bd8c02) (w 0xf766698000879f 0x21f2c6011a2d 0x12d400043f79a06 0x11163008742883b)))) (q (q (q (w 0x180a226c6010f0d 0x296c00044518c02 0x11d659c800088d3 0x223cc6c10001) (w 0x1a8c00044839536 0x12563008b6a890b 0x21d1c6010745 0x18046a544979b66)) (q (w 0x12863008bea8937 0x2153c2a70001 0x151400040198032 0xc361868000894b) (w 0x21dbc3b70001 0x180415444a78a1a 0x12ae30084aa8553 0x216ec60105b9))) (q (q (w 0x180461f44ad9486 0xffe1ff8000896b 0xb3a25bca1f0001 0x2b1400042cf8c02) (w 0x133e5ba80008987 0x2268cb790001 0xfbc00044e193da 0x10e6300843887df)) (q (w 0x227ccb730001 0x2d4c00044bd897a 0x13fe376800089fb 0x202fc60100bd) (w 0x1004303400191d2 0x52c0ec84908a1b 0x29b418384f88a7b 0x14f45a089950ec6)))))) (q (q (q (q (q (w 0x15262488545847e 0x225a2a5c3cf1991 0x152a2b4c887002a 0x17455e456b8712) (w 0x1dfc10483b08adb 0x260a104c5490052 0x85e022821714f2 0x39c362801513bd)) (q (w 0x1c9c51a82170342 0x2fcc2b480931096 0x15b4571820919e2 0x6ec0d185490052) (w 0x6862b581bf0382 0x2c41f8b911565 0x275c52b819b0f4e 0x68601481a1017e))) (q (q (w 0x82647880151245 0x85e00a85231675 0x288c0de811b13be 0x349c41f85490df2) (w 0x27720d0c1a10296 0x13141a2456b950a 0x4a6094852306c6 0x17d2262c4a31505)) (q (w 0x1594597456d8536 0x233446785718d72 0x2f7c2e3457382c2 0x15e635c875112fe) (w 0x21f42c7801510d9 0x229c20a88a48b4f 0x209c4bd85fa8b67 0x32540ac81768b6f)))) (q (q (q (w 0x170e2d28d408b7b 0x226a2ebc0451529 0x20922edc8a9113a 0x9fa2f1c803034e) (w 0x14645f945e792f2 0x17f60d888528be7 0x23a300c02b0cf5 0x16bc298852f0dbe)) (q (w 0x224410c8b95017a 0x22044198889111e 0x32641aa408f912e 0xc1c3058a6d0526) (w 0x23c11f84910ac6 0x1dcc3c28a7b0c76 0x19242d58d0d0cf2 0x225430087f1112e))) (q (q (w 0x2662047c6010b1e 0x2274448452f845e 0x2c629680b08a63 0x23c43f8895112e) (w 0x6e2047c6010fe2 0x14646714603940e 0x224431d847b0be2 0x225c14986490e96)) (q (w 0x1dcc0478895009a 0x141c33c8a7b1a1a 0x184628f88968c0f 0x225c32485f10c75) (w 0x225428388910c22 0x221c2838d0d0ee6 0xd7c52a45f18c0e 0x1d7431d821906c2))))) (q (q (q (q (w 0x20cc44486490b56 0x1dcc0d58897112a 0x1464303cd0d17e6 0x17c443f88130a0e) (w 0x181e28386068c23 0xd8432685e91121 0x1c3c1ed86e50cca 0x20cc44481ab063a)) (q (w 0x18ec10c87851102 0x188a18ecd0d0ee6 0x7744df82970bba 0x1b9436f86bf0642) (w 0xc74448874f0b5e 0x14a4292863b0432 0x181c44b86490b56 0x225444088331112))) (q (q (w 0x29ec68687850ee6 0x21fc40985070cf2 0x6ac64342978be2 0xa2402b8276863b) (w 0x6b464345e98402 0x181e39385568be3 0x1fc401581a71025 0xe9426483f08c2b)) (q (w 0x186e05c8bb68c2f 0x188e0d183df010d 0x18540d1816d0721 0xe440b584be8c4b) (w 0xeac5bd84b9110e 0x222c312811907d2 0x117444b81a30a0e 0x1ee03d86150866)))) (q (q (q (w 0x1f41f4c375176d 0x68c44581191276 0x1ec040861b0c2a 0x1f630a81a30c46) (w 0x1854219c0b313b9 0x4044ed810e8973 0x68c445807b0972 0xfa4120407b8c2a)) (q (w 0xfa630a81a30112 0x141c14b80ed0d1d 0x221c40988970346 0xd740b7887f0a22) (w 0xfa403883911b86 0x31d44ee80a3013e 0x68c087807b0c2a 0x1c630a843300fa))) (q (q (w 0x2edc3b6816702f5 0x68c445832d065e 0x1ee08581070c2a 0x1ea03ec0a504fd) (w 0x1c430a8c9f0076 0x185401d8c9e80f7 0x276c0b843e980e2 0x18540d1832f0eda)) (q (w 0x1c61f480710206 0x1ec03884330221 0x5c2038c6150346 0x1db430a81a30866) (w 0x131c31b407b8c2a 0x27ac0bf83e984fe 0x69431f87731416 0xcb428c84e3012a))))))) (q (q (q (q (q (q (w 0x5ec4438311021a 0x51c052876d0722 0x2774059809f014e 0x225403d8c711026) (w 0x8c30a88970346 0x1be038806f00e6 0x1c4011876d0c29 0x31c463a819880f7)) (q (w 0x25603786150346 0x68c08283df0721 0x1842082c07100f6 0x1d7a04ac1a3012a) (w 0xcac13f84f5014a 0x21421783ab098e 0x68c4458c9f051a 0x185c276417f8c2a))) (q (q (w 0x222c254817f14fe 0x5fe0d1861502e2 0xeac4cb842908ad 0x2540bf801909fa) (w 0x302403d806f0046 0x1c4012888b0c2a 0x327c1f8406f820a 0x222c037803d0076)) (q (w 0x1be08286150346 0x2e40848bb70721 0xe4204ac6150346 0x5ec01d8079193e) (w 0x1c403d809500de 0x1eaa037c6150346 0x9fa037c06f0be2 0xc743e740718526)))) (q (q (q (w 0x3714182406f80de 0x11ec18940798182 0x256140849080f7 0xbd2082c11b0671) (w 0x22009c2f70026 0x5fe1f8832d065e 0x1eb20ccc1ad0015 0x6e217ac7f30366)) (q (w 0x11e20dcc48707a6 0xe0407e82a70142 0x1c630e8070854f 0x118c43f806f13ed) (w 0x12cc38b431d9122 0xed42c5432b88fe 0x231414f438187b6 0x18ec162848b0f02))) (q (q (w 0x16ac35687170c16 0xe0429986df0c92 0x22244468b5b0656 0x23c0ad88811066) (w 0x1bc3878bf30846 0x19e453d8b07128a 0x223c44a868f142e 0x2f41668320853f)) (q (w 0x1b7c35e87470926 0x16ac31d83db0432 0x220444485250c92 0x1c2a10cc8950846) (w 0x3d427842c5890e 0x223c1578c0d0432 0x221c31d8b5d0b46 0x222c2c38a750c92))))) (q (q (q (q (w 0x1bc3878bf31106 0x58444a8679128a 0x15a467740f5912e 0xb360378219910e) (w 0x71c3d5846f1121 0x1bc387808f052e 0x3d45ae829e852f 0xb3427b888b0876)) (q (w 0xa7e298888281eb 0x222c4a781a501ea 0xb4c2b540f580de 0x23c14b80f509e2) (w 0x68427740f58c02 0x141c43f82a3036e 0xe941cf808f003e 0xac14b886301ea))) (q (q (w 0xb6404d82bc8057 0xaea047c35702ea 0x1d040e940f585ae 0xa5e30f86c8836f) (w 0x1f9a14fc06f053d 0x16aa15ec7d916f6 0x180c47c88f70636 0x270c58742cd8196)) (q (w 0xb662438b6e85af 0xfe2034c069044d 0xcae0a58c9b04de 0x255437c8401107d) (w 0x237c08d814b1446 0x52c1c483f8873f 0xed602e8d27130e 0xa405f839f0349)))) (q (q (q (w 0xe3c0ce853d033a 0xcac078438f876a 0xcae0148277181e 0xcac0dbc1bf036d) (w 0x1564563432b84ee 0x7045718cf11aea 0xdbc1b58c990346 0x52c22d832b033a)) (q (w 0x303c10081b701e2 0xed401481a504ee 0x1a2078c38f15a2 0x1a65368201055e) (w 0x1a465e87630861 0x2bea034c36b076a 0x2fc24884670ef6 0x2ec43b18cd51ac2))) (q (q (w 0x9ec14383850d0e 0xa41da836b00d2 0xaba0dbc0f100ae 0xb741c8432b8a8a) (w 0x9b468782dd8052 0x6dc19586a904de 0x25ca078c3b501e2 0xa41d841b7890e)) (q (w 0xa4421d82430f12 0x3c42d3814f02fa 0x273c60f81d884db 0xd4454c8a0d0406) (w 0x182a101c87116be 0x159c1ae86451716 0xe439c8163084a 0x12415a8663027a)))))) (q (q (q (q (q (w 0x28d454083bb0892 0x28941fa848b0cfa 0x8ec39987270e52 0x14b442084650436) (w 0x1fbc3d480cb153e 0x132c0d181c10f9a 0x80c43185a90ca6 0x13dc0a7826d0b7e)) (q (w 0x219c417886f10fa 0x163c148886b0b4e 0x161c0be833301e2 0x2e4c25d87ac8073) (w 0x6ec67987a7008a 0x14641fa86190fe6 0xa5c23d85110a2e 0x22b430f87d10636))) (q (q (w 0x32e441c4049803e 0x2cd4480413d837e 0x80e2ee857082c7 0x7c425b82b914bd) (w 0x232c1d680ea8437 0x15fc47e8ae90b32 0x1b3c1b440eb8b02 0xff4091824f0dbe)) (q (w 0x1dc6668b811706 0x11ec0d080eb16b2 0x18ac3148a5f066a 0x147c3d980e5175e) (w 0xea42c2857f11da 0x243419988b70aea 0x1bfc68687850eb2 0x7ac43085dd0d72)))) (q (q (q (w 0x2082075c1f103de 0x14ec65481a30612 0x297c20e847b1086 0x15fc0728baf06ba) (w 0x2184014888b0b0a 0x24340f881ef03d6 0x281468687850e4e 0xdbc61c426d8cf2)) (q (w 0x9b428c852d0ffe 0x21842ee868f0e9a 0x9b60f881ef03d6 0x58c13680eb0b1d) (w 0x3ae48285830afe 0x2a940a7841714e1 0x10ec43888ed0376 0x5846988015017e))) (q (q (w 0xa42c183a70afe 0x7c40f781eb10c2 0x16bc4e340eb81d6 0x2ebc462863b1a7e) (w 0x15d448684450b56 0x218444588b71092 0x7ac0f881ef19fe 0x228c34a87850ee6)) (q (w 0xa4075821b120a 0x24143a78ae882c7 0x86c222890d19fe 0x7bc0f5802901d6) (w 0x6dc421426d83e2 0x15fc5b688ed04da 0x7c40f78cff074e 0x228c445829b03d6))))) (q (q (q (q (w 0x86c22281631202 0x16aa0b1c02901d6 0x22dc42485750ba2 0x7bc67f88611116) (w 0x111448681eb03e2 0x232c01480eb0436 0x652075c90502c6 0x36e02280c101b6)) (q (w 0x163a0b1cdfb07a9 0x32746524195955e 0x209c237858c836f 0x6da0f5c8250f46) (w 0x28c07941b78346 0x6b43da40f38052 0x7c605180e283df 0x1b8210dc1c502e5))) (q (q (w 0x6ac3e8426d8332 0x7642ec426f902a 0xec4548429183aa 0x277437185650c1e) (w 0x11ec06d86f903aa 0x75413c40db8146 0x19ac53d80db0b1e 0x10ec0b086b10cf2)) (q (w 0xabc6368ad70146 0x3cc0cb802903e2 0x30cc3d9882c81b7 0xae605186e0852f) (w 0x5842ae804507c5 0x28c06081990876 0xae40f880db09be 0x16c1f142b981e6)))) (q (q (q (w 0x7c406d82b907aa 0x163a06dc0f309be 0x28c21d81611a4e 0x2cdc2ff40db81b6) (w 0x2642079c46f160a 0x7c607584dd09d2 0x253a15cc0eb0755 0x3ac18b430981d6)) (q (w 0x260758008862f 0x3022195c0eb1275 0x3ac4e6433581d6 0xda60758a2c86a3) (w 0x1aba1c7c0eb1a49 0x3ac584439f81d6 0xea60758c56874f 0xfea1d5c0eb1979))) (q (q (w 0x3ac11143b581d6 0xf4e075848c8447 0x2bfa1eac0eb08f1 0x3ac6e643df81d6) (w 0xafe07582be87f3 0x59a1dbc0eb076d 0x3ac1df416781d6 0x4060758100877f)) (q (w 0x265a1f8c0eb07e1 0x3ac3bc43fb81d6 0x109607589aa883b 0xfba218c0eb1a85) (w 0x3ac0c943ef81d6 0x10ce075875a8327 0x2e1206fc0eb01bd 0x3ac5ae444581d6)))))))) (q (q (q (q (q (q (q (w 0x5fe075817e88b7 0xf72075c0eb054d 0x2e40b842a785aa 0x11fe1748a8288f3) (w 0x1e5c21e80d709ad 0x155423080770a02 0x35e358871f0e26 0x16942b18c851045)) (q (w 0x4dc54785c70b46 0x1d64412882d104e 0xa84347874d1a1a 0x331c66686fd045e) (w 0xeda021c99d0086 0xdcc0a4824f017a 0x30cc66d87e903be 0x2e342d785b10a5a))) (q (q (w 0xa8440687110ef6 0x20944168817103e 0x206402182c303d2 0x2212021c2b3104e) (w 0x9fa150c8b301aa 0x51c0ba42c38b2a 0x14b411d4373866a 0x22cc46187d30fea)) (q (w 0x294c0d081bf0376 0x2f3c460443d872e 0xe641c98679160e 0x123645e88b90917) (w 0x22f445c801f0915 0x10f405f448b9132 0x123421ec86705ce 0x10f444c448b8916)))) (q (q (q (w 0x1236358843d803e 0x1ae43a88b671185 0x25b430744939176 0x53428188b48967) (w 0x205c0608a290236 0xe5c1ca82a1110a 0x123438f871310ce 0x205c0d586ca8543)) (q (w 0x39c3e988b51132 0xd440f88ac1138a 0xb8c246866b10ce 0x122c1508b27079a) (w 0x205c3b087ae8543 0x22f4150805d00b6 0xa8624689e310ce 0x1b5a1cbc9351161))) (q (q (w 0xe541c983970542 0x124c2468701117a 0x10f445e8399072a 0xa8401488808543) (w 0xb8c19589f88543 0x14409881888727 0x144c6418152872b 0xe5e28283d282a7)) (q (w 0xbca0cac0450329 0xb4c37b42f38826 0x138c2608dc685a7 0x10f60f389a48733) (w 0x29d45f989cb1251 0x122e68687270a72 0xa8428e851b1795 0xf3439881a4891b))))) (q (q (q (q (w 0x6ac41643cd875a 0xae41f78bb28927 0x1c3c290840a896f 0x12f418b44b997e6) (w 0x138a18bc28105d6 0xb061f784b70582 0xb04215831703a9 0x117422a42c18502)) (q (w 0x11f417b43178a02 0x93411a869d01a2 0x181427d89990b8a 0x1acc347874d0aca) (w 0x4b40988679160e 0xa435a424d8542 0xe404a84168857 0x53c1a389951626))) (q (q (w 0x2dbc479841f08f6 0x2b8c3f0801b15b2 0x7040df88e31252 0x21dc05f81a10346) (w 0x10ac00f88a91122 0x1f321a3c1610876 0x29e443d442b8ca6 0x218c3f7887d0a5a)) (q (w 0x2b8c0dd81a30856 0x16a40e081610876 0xa8a22ac0290e32 0x32d223ec4550342) (w 0xa42f681bf1972 0x68c1348b92896f 0x118c30f831b0e3a 0x22bc25b87d1115a)))) (q (q (q (w 0x11f4454887f0bda 0xa40b0801f08aa 0x11f6014800504d3 0x11f415181a10b4d) (w 0x7c561426984d2 0x22bc187804908fb 0x9a40d282a3000a 0x4f4014801f10fe)) (q (w 0xa8c014801f000a 0x2a41c48b608093 0x58421d8a830956 0xa4024814f017e) (w 0x1a21c4c2690546 0x31f45fb8307070a 0xa405f83890922 0x12413482a3029e))) (q (q (w 0x125429c406988aa 0x24c67880cb13a6 0x6ec57180690ad2 0x2fc0d181c1037e) (w 0x9a415181a50092 0x12601481610876 0x1a60c98b25076d 0x10ec2cc85a10442)) (q (w 0x6ec0e081a302c2 0xa405f8049012a 0x1f142ef8c8c8327 0x217c487898311f2) (w 0x88621d8b7f163a 0x58421d820100d1 0x2540dd81c10346 0x1a601480bf0092)))))) (q (q (q (q (q (w 0x15a40498cf113fd 0xc7c15b8b6084d3 0x9a4151c14f1506 0x6fc2cd859f075a) (w 0x58421d8ae30376 0x2540d081a50382 0x1a401480bf0092 0x10ec2c986a8856f)) (q (w 0xa8c0c9438582c2 0x25403482b7070a 0x1240d081610876 0x29ac110834680d3) (w 0xeec3c18a351416 0x32c393872d075e 0x33c4104853904d2 0x168c03485690126))) (q (q (w 0x68c0248095056e 0x10ec57181bb037e 0x69405f81c102c2 0x2a0a034c0290342) (w 0x8ec477847b029e 0x20043ee80150a5a 0x10ec1dc8d57111a 0x2fc0dd81bf02c2)) (q (w 0x1a401481a1034a 0x14e450a8b16802b 0x53c541847b02c2 0x6fc0d1801504d2) (w 0x58421d8ae30376 0x6840d280bf0382 0x19ec2a480690052 0x17ac43140158052)))) (q (q (q (w 0x21dc0d1887310f6 0xa405f81610856 0x38c43a4069802a 0x8bc1b3868d0b8e) (w 0x14b46308d110ca2 0x169c43e831f05da 0x2ae418d86410b5e 0x319443187ef105e)) (q (w 0x1cac5378a17128a 0x21ec29c87270e52 0x6ec57180690b0e 0x1c6443b842b0382) (w 0x10ec05f81a3002a 0xa84024802902c2 0xa0427f8838802b 0x1a600a8049003e))) (q (q (w 0x7c54182e91071 0x11f402481610876 0xa400a85ed00d2 0x7c629883880d3) (w 0x542f681610876 0x2b8c37340938052 0x32c04981a30382 0x3ac0d2813d0fa2)) (q (w 0x1240b0843b0ade 0x1a445285ed10fe 0x7c00a8029000a 0x1eb418d873c8093) (w 0x38c09e815d0fa2 0x1a4452887f1152 0x17b41878049115a 0x7c00a8029000a))))) (q (q (q (q (w 0x7442c8884c800b 0x142c740158396 0x126002870e803f 0x1a629683630549) (w 0x11841ca866701f1 0x1ac43878bf30cd6 0x2172049c0050542 0x159429740958542)) (q (w 0x2fe00283cf1936 0x4f64688ae30a9d 0x1baa0b0c005144d 0x151c494419382a2) (w 0x22a414d8805104e 0x22440a68151028e 0xf2a110c0290413 0x15bc22d8989085e))) (q (q (w 0x27c07e847504a6 0x238a07ec0a7014a 0x46c02280fd12e2 0xa4448814d104e) (w 0x46c45f80050442 0x3f6002814d104e 0x88640281a7104d 0x3f60a3814d01fa)) (q (w 0x29404f8a130411 0x2342104c58f01fa 0x3542a988e3164e 0x46c35886db0cd6) (w 0x51c11080fd104e 0x140148891029a 0xffc41a858e8477 0x35409088e3008a)))) (q (q (q (w 0x46c35886db0cd6 0x5444548827013e 0x5340a38221100a 0x8ec3df80291122) (w 0x1405280fd09c2 0x249a07ec0050412 0x249c18d8519086a 0x6ac41342098fc2)) (q (w 0x9fc30e82090477 0x39c06e80a10fc2 0xba407e851107aa 0x9a600289668413) (w 0x46405085bb04fd 0x9405981c714ba 0x358401d81668547 0xcb419781071a66))) (q (q (w 0x2adc13f4107838e 0xdd41e18390854b 0x41c1f880a1054a 0x71c05980250546) (w 0x8ec54b4107800a 0x8ee002882701aa 0x41c3df81ad152d 0x14d419a823b0fc2)) (q (w 0xba407e85111626 0x824471882701aa 0x257429d4107800a 0x201411085cf0547) (w 0x3f42888519020e 0x209c06a88a905d2 0x1442083c20911c6 0x1417480fd0be6))))))) (q (q (q (q (q (q (w 0x249c17485e68413 0x2843f0831b000a 0x3f4493819b1972 0x224410481a3020e) (w 0x127c13f41078052 0xba407e8107055a 0x2794220870e820f 0x20c4944209800a)) (q (w 0x20140b48827009e 0x68c3df88d11152 0x20e07e8251038a 0x68c0e182f91009) (w 0x201411082f88387 0x43c0128373056f 0x142c04d82930386 0x209c06a8929104e))) (q (q (w 0x26c14980830096 0x3d444888a90a16 0x41c15d82d503d2 0x1447180290b1e) (w 0x238c3378926804b 0x2244041c0050fc2 0x9601480250526 0x2c0207ac39f058d)) (q (w 0x142c01280fd073e 0xf4c28840258152 0x2a407e850b1626 0x31bc0fc86608387) (w 0xa8406a8a3905fa 0xa444842c7800a 0x28a441382c705db 0x1d9c359858f0c16)))) (q (q (q (w 0x1a3c33c82330462 0x22c48a878d0aca 0x22a4285829310aa 0x238c083897d123a) (w 0x3f4054851707ea 0x814115408b800a 0x142c782058cd2 0x1f840e283f0861f)) (q (w 0x209a11dc8e30476 0x2c4c454823b056e 0x224441380d50a22 0x28a449488e3061e) (w 0xc3c15d82d50b1e 0x142c04d82930116 0x3f4012897d055e 0x140e181070152))) (q (q (w 0x8040c88276804b 0x2fc48a408b850e 0x22e48e83f50116 0x26042dc811d0e91) (w 0x1ac435c875d0cd6 0x1140fa89150aca 0x9cc64b88050442 0xd741a5836f04ea)) (q (w 0x358410682870116 0x7c5148995104e 0x146428588551252 0x145c158889115c2) (w 0xabc48e80250556 0x41c05480fd12fa 0x2a0a045c0050542 0x1407e80a912c2))))) (q (q (q (q (w 0x17545368306817f 0x35842f780bf003e 0x2c4c155810717ee 0x22c07e80a91506) (w 0x13411040bf804a 0x70e23d8ca88323 0x175c4db420d91c6 0x278c33581910ab6)) (q (w 0x135a11dc519104e 0x834570823b075a 0x8e401c882701aa 0x238c08380fd06b6) (w 0x163c05f87131122 0x167448a4039800a 0xac628283688477 0x15940fa83eb0475))) (q (q (w 0xeb430782fd08b2 0x19e45b887670d66 0x238c23d80d50d1e 0x28c51488270946) (w 0x3f421882af123a 0x12ca11dc005020e 0x224410289150aca 0x2474051847b0476)) (q (w 0x41c07e8431055e 0x1424e840d0572 0x1c9c0db8538840b 0x83422c8a0b08ba) (w 0x1e3448a84250792 0xa6c454835b045e 0xae410280291122 0x127425183f5081a)))) (q (q (q (w 0x28a441380a9013a 0x10c448e82b10146 0x1408380fd008a 0x3f402282b10a26) (w 0xac410285128477 0x6dc4db420581fa 0x109410687150d12 0xfd4117878d122a)) (q (w 0x22a428984b506b6 0x2a404e849d0536 0x28a441384a311c6 0x2474158823b0146) (w 0x81408380fd0862 0x15720dbc2ed000a 0x16c3df823b035a 0xa444880d5036e))) (q (q (w 0x28c07e8a29104e 0x163c00284a311c6 0xdc43c841b7800a 0x25f4514805d0182) (w 0xa6c00f80fd036e 0x81600281071152 0x41a106c0050d1d 0x1f8406288a90ada)) (q (w 0x6dc01280ab0166 0x14102882701fa 0xac618d89268477 0x2ac05987e10476) (w 0x9601281b701fa 0x1d7211dc2b10fc1 0x318a15bc00506ba 0x5c41c8825d0516)))))) (q (q (q (q (q (w 0x14444938519056e 0xc4411d81c50a2e 0x6dc494801f020e 0x15b4012809701fa) (w 0x22a408380250182 0x5940904025800a 0x1ac41a4866b045e 0xbe44944165800a)) (q (w 0x59439d88e301aa 0xa6c173897d055e 0x88465588051152 0x6dc1028827004a) (w 0xbb400f810701fa 0x94045804c804b 0x594589853e82cb 0x9407e81b715c2))) (q (q (w 0x1f844a38926840b 0x1e3c62089268443 0x24743c689150072 0x14644be8029020e) (w 0x6dc28b83f515c2 0x24a41ad822f06ba 0x9407e808b06ae 0x3741104039800a)) (q (w 0x81426480ab0072 0x22c1ab835d1252 0x2b840838165100a 0x9601280fd036e) (w 0x2a400f8c7d1505 0x3f41ab80fd004a 0x163c5cd8a828073 0x22e00280fd004a)))) (q (q (q (w 0xe41b6836b1ac1 0x1efc1008af08157 0x1574498858f008a 0x354358866b11a2) (w 0x2ac0c88005104e 0x224406a84d9083e 0x238c23d88270052 0x1ac4389808b0946)) (q (w 0x1f82055c005004a 0x4f448a41659722 0x238c083806301e2 0x9435887010946) (w 0x9540458561008a 0x1401c80ab1966 0xe40ff858e8073 0x3f404580a30156))) (q (q (w 0x247201cc0bf000a 0x8242ae40638aca 0xd041c8408b800a 0x163c14580ab84e6) (w 0x22c0d181ad0f7e 0x1acc18882fd03ea 0x1a3c33c85f513e2 0x22a414d802511a2)) (q (w 0x238c06a81070072 0x358209ec005104e 0xbb20c8c32f065a 0x3a407a413d827a) (w 0x4f4251802501fa 0x31415885f481d3 0x224414d88270fc2 0x2ea449440f5800a))))) (q (q (q (q (w 0x3d458580b3100a 0x27c407488910536 0xe445480fd0d1e 0x128c05f8827020e) (w 0x5a205fc005027a 0x3f405f80e981b2 0x20e518808281eb 0x224414d80f50376)) (q (w 0x41c01c88a90052 0x3d4041413d817e 0x22a401488910536 0x20e05f81070072) (w 0xa444880f50475 0x2b8c251807482d3 0x4e455d88e3008a 0x234407e816914e6))) (q (q (w 0x19e435988a9004a 0x224407a81070072 0x70400280bf0052 0x1efa012c0bf0106) (w 0x940d181af0f4e 0x2fc07e813d100a 0x142c780f50fc2 0x23cc2918928804b)) (q (w 0x3a409f8805004a 0x20e002893e80eb 0x2fca05fc987003d 0x6fc05f40f5800a) (w 0x3f60028952817f 0x12e468680d70c0d 0x46c479890310aa 0x35e00288d1100a)))) (q (q (q (w 0x1ac41d687010a55 0x23cc12984e709c2 0x144688025014e 0x6cc0348926820f) (w 0x163c02587bf1252 0x11406b88e3020e 0x22a406c81bf033e 0x4fc4028025066e)) (q (w 0x1d4014889101d2 0xb02034c005017e 0x365429d407581ce 0x261c2c740bf934e) (w 0x3a6002896481af 0x35a083c22f146d 0x1a405f80050376 0x140128d0d0e4e))) (q (q (w 0x1409f8b18817f 0x1efc002816481af 0x2fc468806901ae 0x1425c40d78376) (w 0x35c4028d950273 0x2fe0348025017e 0xa9206bc0050ce1 0x8f408c80a30142)) (q (w 0x7a40e280b30046 0x1c9c4c28928827b 0x1efc0d687090cfe 0x44c353877682cb) (w 0x984644809f047a 0x10cc6b0820705ca 0x7140598165027a 0x9447987ed100a))))))))) (q (q (q (q (q (q (q (q (w 0x209c47180291122 0x27c3494165817e 0x36741bb82510722 0x714059816503ce) (w 0x9447987ed100a 0x209c47180291122 0xb2c2464165817e 0x1c9c31f853b130a)) (q (w 0x1a0c33f83d7128a 0x1c242a88951141e 0xfa20b4c00501aa 0x5ec0b880a5014e) (w 0x5a40d687bf0076 0xcbc19681910866 0x240c0e281650622 0x1fb440280b3124e))) (q (q (w 0xa4448802511e6 0x59605f882711c6 0x1f840d5831b02d1 0x240c471892702ca) (w 0x2fc413802511e6 0x24a20b2c0291122 0x5a647980f50a3e 0x250c2c741af804a)) (q (w 0x2c4464a80190752 0x6b43df803d004a 0xbac06e84e30612 0x20140d587e102ca) (w 0x68c05f8827034e 0x4f20b2c005035e 0x5941bb84330322 0x69c3f087bf100a)))) (q (q (q (w 0x209c0d781ab035a 0x140c340bf817e 0x596002818a827b 0x6320c3c0050311) (w 0x1417b4189800a 0x63600282fa8317 0x15720c8c00505f9 0x145a441af800a)) (q (w 0x81600285aa836f 0x17d2104c00514e9 0x146864221800a 0x94e0028b8c8477) (w 0x19e212ec0050ca9 0x143584261800a 0xac600286b8854b 0x1a15bc2a10cb9))) (q (q (w 0xa8433040078542 0xb2e15086628577 0xb9600282a110ad 0x286a173c2a10dbd) (w 0xa8437242ed8542 0xbe6150865685ef 0x1b6a17dc2a10cb5 0x1453042fd800a)) (q (w 0xc7e1508c72861f 0x1aa19bc2a118c1 0xa8411a406b8542 0xd060028414846b) (w 0x1d3a1a3c0050e7d 0xa8466d4349800a 0xda6002875c86cf 0x199a1b8c2a1138d))))) (q (q (q (q (w 0x143c643858542 0xe7e15085268713 0x1e4a09dc2a10275 0x143cd43b7800a) (w 0xa8400284f28787 0xe8e00283a2879f 0x1eca1e9c0050f39 0x1432143eb800a)) (q (w 0x1056002884e87ff 0x216220fc00510a5 0x1444e442b800a 0x113e002844e88ab) (w 0x257a03bc00500ed 0xa844a0445b800a 0x11f6002868488eb 0x27ea08ec2a10239))) (q (q (w 0x144fa448d800a 0x127e00288dc892b 0x2662259c0051345 0x144bf44b5800a) (w 0x12e600289d8896f 0x2a5a25dc0050df5 0x144f244bd800a 0x131e1508cd8897f)) (q (w 0x25ca26cc0051341 0x1416744dd800a 0x137e0028a88859f 0x2822274c0051555) (w 0xa8459444ed800a 0x13c600286ba89df 0x1742279c00516f5 0x82281c0050542)))) (q (q (q (w 0x242010c2a1000a 0x140644091800a 0x3e615080f88193 0x30a07fc00501fd) (w 0x1405e40c3800a 0x7ae00281ea817b 0x80a058c0050161 0x1414b4203800a)) (q (w 0xa8600285fc852f 0x2dc215ec0050579 0x142b64505800a 0x147600285da8a0f) (w 0x15c2072c00501c9 0x142bc4521800a 0x149e00285b28a4b 0xa7a009c0050025))) (q (q (w 0x14166429f800a 0xe560028394859b 0x122a0cac0050329 0x14301448b800a) (w 0x16002824c8a57 0x209c126c1a1003d 0x14c607b8c548a5f 0xab404f8025017e)) (q (w 0x14ce12688270dd6 0x14c20c9c19307a9 0x1bac15680bf0236 0x2fe29785330326) (w 0x9fc2e682930315 0xbf20c5c61d0e66 0x1c411041938236 0xa43b6407181ae)))))) (q (q (q (q (q (w 0x3c60d080f08a5f 0x14c63f484b91059 0x320c0ec85d31bcd 0x14f606081648a67) (w 0xbb229fc1970a21 0x130c07542ed85f2 0x277c0a38cfc8a8b 0x2f8c03e454787aa)) (q (w 0x1526059817b0436 0x642148943003d 0x6b43e2803d0a92 0xbac58882b919fa) (w 0x1f9c27e882d0346 0x10a62a389df0926 0x1140c0810704e9 0xeb402f844b115e))) (q (q (w 0x8c2198c9480bf 0x1f9c0d1808113be 0x6b43e2803d0356 0x86a040ccfd105a) (w 0x14644ef80b3014e 0xa2c02f84e704a6 0x1bfc231803d003e 0x6ac3f389290562)) (q (w 0x33f441681ad0f8a 0xc0c4e8405f8852 0x2cc64a821b06ba 0x41c29b8982820f) (w 0x225c01e804513be 0x41e12e866d0052 0x68c042842f0101 0x20b40d687c5007a)))) (q (q (q (w 0x33f40d1810719fa 0x6b43e281ab0fce 0x225c02f82b10dfe 0x10a446b882d0052) (w 0x206145801e80bf 0x20b40d687c500be 0x4341de84e280bf 0x10cc64a839102e2)) (q (w 0x22401189df0166 0x10a40d183fb0102 0x1f9c67e803d074a 0x20b40d687c50356) (w 0x2744ef405f80be 0xae424c89de810b 0x33f4271808514ba 0x124c3f3805f0612))) (q (q (w 0x17c0d687c480bf 0x8fc00f405f905a 0xa9430288da810b 0xc6c06584df0442) (w 0xf5c2118864820f 0x8fe13c801e8437 0x1f520c7c18f0015 0x1f8213cc8d50636)) (q (w 0x1f643f3851f04a6 0xe9620985328607 0x30145638c4b03c9 0xa2c14382831b16) (w 0x10a614083dc877b 0xe4418882d5040a 0x9dc6bc820b06ea 0x1f9c0f48029135a))))) (q (q (q (q (w 0x82e3f287cb0346 0x82c02e805b1b15 0x1743d8420b8faa 0x6b4413442f80ae) (w 0xdd466a444b8f7e 0x364025449986ee 0xa04234404b803e 0x29462480088a6f)) (q (w 0x46c0c34547840e 0xee45b482a48a93 0x166c2d184148aa3 0x154e157818d03ea) (w 0x154c2acc5cd04b9 0xca445745538636 0x20b42d181a10b36 0x3142ac8205082a))) (q (q (w 0x69418d82af0aa6 0xe1407c41a1820e 0x19ac4f18395171e 0xca628f885f121e) (w 0x117c2248421068d 0x12321cac2a50e02 0x35b440a44498a3e 0x1f940d5882a88bf)) (q (w 0xc6c10284928aa7 0x2052249c02900de 0x2bc00f827b0086 0x191c61985fb168a) (w 0x18ac18f8a8d0a32 0x13c43ac866d0c3a 0x137c20a83ff04a6 0x203440c823b04ba)))) (q (q (q (w 0x209c03785530636 0x124c0d5882d0566 0x1052021c0290aa6 0x10aa057c7c30f3e) (w 0x94c375431f99e2 0x211a1ffc6cd107e 0xffc36689df0a3e 0xc7e02181a3063e)) (q (w 0xa426581d901d5 0x68c51886ef1462 0xc7e02181b1063e 0xb4c4ef861f09bd) (w 0xa403781a30d9a 0x7a021c31f0086 0x81440543ff80ae 0xc7c02188090636))) (q (q (w 0x10e014806f0362 0x30140ab80e70ddd 0x39e02181b11af2 0x36c18d850700e1) (w 0x55c16988390182 0x1b3400586cd170e 0xa403781b50346 0x128c0a3897c8017)) (q (w 0xbac102882c85a7 0x209c1e98a8d16ee 0x2c2a9831b0356 0xa4037804301ce) (w 0x124e1e98826863f 0xc7c68d83511046 0x154c18d81ab1b16 0x1bc02180e70016))))))) (q (q (q (q (q (q (w 0x7d4609431f8052 0x17342d18a8d031a 0x30412e84150926 0x154c18d81ab063e) (w 0x1bc02180e70016 0x29dc6ce400b8052 0x3b410640438052 0xe443e8835d0fce)) (q (w 0x39e3ec828f1b86 0xdd4076c0810721 0x2b43e480e7158e 0x35e46c580430346) (w 0x2ab41f140438016 0xb7c16a820b04ce 0x16c13b821d0662 0xa421d801f0516))) (q (q (w 0x10c6c5800b015a 0x39e18187d48087 0x10e00580ad0086 0x4cc14d851f07a1) (w 0xd741b787d10fce 0x362c0d180ec8417 0x1bc6bc87c90416 0x8143f3420b8052)) (q (w 0x1f94021820b0622 0x10e00580ad0fb2 0x63a056c0b71809 0x10c05686cd01f6) (w 0x1ba2005c1a30016 0x2bbc0f0404385f6 0x2b60058023065e 0x5dc196803b10c1)))) (q (q (q (w 0xddc43040b78722 0x37402f40fb86ea 0x2b407d80b702b2 0x16f205bc1a30016) (w 0xe441968d750076 0x2c05b851f1b4e 0x2de28c80ad0346 0x1074188822b07d9)) (q (w 0xe4419681e30ec6 0x9c400f4159828e 0x2dc0568158831f 0x1920acc00b0346) (w 0xf841e3808704e6 0xf7c20e82b909ca 0x2ec08581090206 0x5dc6e8803d0076))) (q (q (w 0x2c1c8832d02b2 0x19628c80ad0346 0x11ec14d845109b9 0x21c0828510810f) (w 0xddc3b18cc501d6 0x2dc032835d06ea 0x2b4014806f0a32 0x3ac1b486a480cb)) (q (w 0xdd41bb80fb0ec6 0x194056802906ba 0x2de1d5801e810f 0x21c1c8832d015a) (w 0x2ee0f1800b0346 0x2cc1b984eb17e9 0x2c04380bb01ba 0x43427140878346))))) (q (q (q (q (w 0x16f41208167014e 0x37405980090076 0x2ec0f180b68177 0x68c0058391065a) (w 0x1a9205bc087015a 0xfdc099829b07a2 0x1bc407d8cc50ec6 0xddc55a84331b4e)) (q (w 0x21c05b835d06ea 0x2b4014806f00ca 0xe3c16e83dc80cb 0x7a043c76307be) (w 0xcb4043836f198e 0x2c0328deb06de 0x19604080ad0346 0x21e6ae81a71999))) (q (q (w 0x194056c1a7048d 0x2094132843c816f 0x117c1b180b101ca 0x7c3f4852d1996) (w 0x20ac014882719fa 0x109c04380b7051a 0x182a043c0650016 0x20ac5518c410eca)) (q (w 0x158c2ea8824816f 0xa6c41380b701ca 0x29406e83d4816f 0x65c30e827f0de2) (w 0x129c3c2881d0c9e 0x2dc05dc35d0476 0x98c67e845f0a5a 0xa4037836d04aa)))) (q (q (q (w 0x1fa4043835d0016 0x26741bc40b780ca 0x2b40438065016e 0x14b4246408780ca) (w 0x14b405880ba816f 0x2b43f488151056 0xe4467e800b0052 0xcb40d1801f0516)) (q (w 0x196032800b010e 0xcb4032836b01d9 0x19600581a3010e 0x21e1a881f105c5) (w 0x7a412880dd03c9 0x68c05c832d0163 0x2ee0328ca50016 0x5d4072c14704d9))) (q (q (w 0x75207dcca50346 0x9cc12280610ba6 0x43c143821f04ee 0x9b2081c1a304a2) (w 0x416032800b01ba 0x4141c1836f0205 0x329400580fb06ee 0x4cc36140fb80ca)) (q (w 0x40e0d687ad0f6a 0x40c4bd8c3308b5 0xe44139835d045e 0x43c143821f0b5a) (w 0x329400581a304a2 0x138a081c10500ca 0x24053803f0612 0xe0c0ba817b04da)))))) (q (q (q (q (q (w 0x68c0828103065e 0x2ec0328ca50016 0x8941c8403f81f6 0x7a053c32f021e) (w 0x394652403f807e 0x4441f384e48177 0x68c19a84eb020a 0xfc0328ca50016)) (q (w 0xcbc081801e81cb 0x19400583a1004e 0x9fa07dc0e5007e 0x9b426d80a50746) (w 0xcac188839308a6 0x13ac2dd81350752 0xc2421b81711aa2 0xe0c652803f0222))) (q (q (w 0x19408280fb021e 0x17a081c1a30016 0x3940818019040a 0x43c01f81350622) (w 0x1940d1810501f6 0x6b441640198016 0x2cc136403f8f8a 0x194652800b0032)) (q (w 0x17e1b381de8033 0xfda032c2eb00f9 0x19403ec1d903ae 0x38427e86130c6e) (w 0xe42072c00b0032 0x43c05882e100e6 0xcb40f2809900ca 0x184c0d189d501ca)))) (q (q (q (w 0x196005801901c2 0x91c12981b3085d 0x28c414a806919e2 0x275400f83ab03c6) (w 0x2c19781a30032 0x20c12840698716 0x1ce30980e10132 0x358c30f83490859)) (q (w 0x74c0f186f70dd6 0x1ce03981d913be 0xa5404c8379014d 0x3840f381e114ae) (w 0x19403480730c26 0x1960d1800b0032 0x79404c80830161 0x68c0708065065a))) (q (q (w 0x2e00580190c26 0x7a00cc273003d 0xfec22b40658512 0x1ce08b801e80d3) (w 0x1f204cc285003d 0xe9c27340a783ca 0x93c32840b189ca 0x17dc2fc81df0aaa)) (q (w 0x18a42e0833705ce 0x11ac3ab845a81c3 0xc6418a863b01c2 0x105450b87590ee6) (w 0x402070c20d0476 0x1be4059823d013e 0xcbc14780230112 0x68c1bb837515f6))))) (q (q (q (q (w 0x23c46b382d68113 0x284051851104fe 0x43c4908ab70df2 0x5bc0b6816b0232) (w 0x2bec19780230112 0xdd41bb88a71246 0x6940d1835d06de 0x8e014888f0016)) (q (w 0xec57d832d01d9 0xee01184270346 0xc44196873507d1 0x12a428c8029111e) (w 0x44a044c2410236 0x35404483f10d4e 0x29404f882511e2 0x904453813f028e))) (q (q (w 0x1be40598a63192a 0x6940d180230076 0x8e014888f0016 0x14640b980970335) (w 0x233c0d1891d04a6 0x6ac412813f186a 0xee37c80230fbe 0x94c28c850f1acd)) (q (w 0x30d44678417123a 0xec01e86f9027e 0xa943898b6f08f6 0x8c3ef81ab104a) (w 0x2c014888f034a 0x1f7c14a86f88047 0x1ef40d68825036a 0x12c37c40238046)))) (q (q (q (w 0x1ef40d887df0077 0x8c40185e30366 0x124237891c8047 0xee01d87bd0046) (w 0x1a8201ec0dd0df1 0x824491404b8576 0x25e18c863c8113 0x1cec052c455119d)) (q (w 0x3761578023123a 0x24741a4861f1245 0x37649080dd1226 0x200c07581490a7d) (w 0x3d420f85191ace 0xa42b789230046 0x153447840e581ba 0x27e41848045081a))) (q (q (w 0x117446782e3010e 0x2094011804908aa 0x19ac45380e50076 0x292076c91d054a) (w 0x8c0cb803d16ee 0xf607280dd123a 0x29648e80230149 0x46c09180f71005)) (q (w 0x2ddc24b847b1552 0x1ccc344853d0046 0x21c0228d670a76 0x3b401e88f1014a) (w 0x209401180dd01ca 0xeb41f1403d8076 0x26dc26b8087808a 0x1ccc39386891416)))))))) (q (q (q (q (q (q (w 0x23c40118923130a 0x223c01e88e101aa 0x37601d88250052 0x359c48e8463068d) (w 0x37601180dd119e 0x1e12072c2a30e11 0x3c15d40ed8476 0xd842e681df0322)) (q (w 0xc6418a8c410e66 0x26dc07689210a76 0x394095812f0546 0x354453829b1246) (w 0xec412803d11c2 0x23fc0118029111e 0x278c29d40e590a2 0x8c0728a390d6e))) (q (q (w 0xa444788a70536 0xf4470803b104a 0xf5c008886481cb 0x280c65480ed8a72) (w 0x283c508802d01aa 0x28e435b89e30e26 0x8c47f88510536 0x2094014888f114e)) (q (w 0x14a401e88e10076 0x233a07dc92301ca 0xeb4220845d08b2 0x281439384d70a72) (w 0x11401186830cfe 0x32a407684d68203 0x4bc152871313c6 0x35401181010e12)))) (q (q (q (w 0xec412803d11c2 0x223c45388ff10a2 0x248c07285290052 0x135c1eb853881db) (w 0x5c26b410186e2 0x223c01e88e101aa 0x40e01d88250052 0x1f5c1b0835f0cc9)) (q (w 0x844080810300d6 0x1acc50287270322 0x1a04341867f13e2 0x39407d80ed136e) (w 0x2144453829b1246 0x238406a802311fe 0x2094014888f007a 0x146429d40e58076))) (q (q (w 0x7141b78149011e 0x37407280290046 0x3b4420880281db 0x8c384867f0e4e) (w 0x2094014888f11c2 0x3b601e89230076 0x23a07dc02301e9 0x14b440181c506de)) (q (w 0x3b408d80fb0a32 0x23e01480e51246 0x2bec12182870b59 0x6a41ac817704ae) (w 0x714026836f0292 0xcbc143839081cb 0x3b40f18afa81db 0x2e4059801f038a))))) (q (q (q (q (w 0x14b440181c502ea 0x1bc41fb40b98a32 0xa1c122836519be 0xddc1ba8afb003e) (w 0x200c07280290172 0x37404785190a5a 0x238406a80230326 0x2094014888f007a)) (q (w 0x12f2047c9230076 0x1a2438480b98236 0x8c29d80dd0e66 0xa444780d5011e) (w 0xf4470803b104a 0xf6029806a8077 0x17340228dfd0321 0x120a047c25d035e))) (q (q (w 0x2c9c4a4853f00fe 0x233c48981a10df2 0x8c48e845507a6 0xec3ef89210636) (w 0x10d203fc029111e 0x200a06ec53b0316 0x37428c852d06ca 0x41c49186f905d2)) (q (w 0x32c490831b0046 0xec3ef807f11c2 0x22201dc029111e 0x7c01d88f10046) (w 0x1fe09682fc8077 0x22600780110681 0xce01980350969 0x7a06ec29b0321)))) (q (q (q (w 0x265400f40e599da 0x3ee11c801e81db 0x1e5c1658d4f0701 0x40e28182048203) (w 0x124464883d0435 0xb4008808b01ea 0x1c4c26a82fd035e 0x9d400f408b854a)) (q (w 0x41e100801e820b 0xa94389808b09ad 0xb1436a80f88117 0x124389840507ae) (w 0x207207cc2a501ea 0x206c4118819061e 0x42e28c80f48213 0x4360458a49097d))) (q (q (w 0x43e29587b9118d 0x45e01482830879 0xd42a84119803e 0x2c3415a8051030e) (w 0x281437f86f308c2 0x3d402480d30d12 0x125412e82610562 0xaec34c41238772)) (q (w 0x4fe007812d83fa 0xbec028812f12c5 0x64418c81fd0d2e 0x9742e6829b14e6) (w 0x37606a80dc82b3 0x59e44f8209115d 0x35441981231105 0x43608680d51112)))))) (q (q (q (q (q (w 0x592091c46b0091 0x10e407c416b8d12 0x3e60d2820d0ece 0x1ed20b6c00904d9) (w 0x22520b7c8f30abe 0x5c64468889079e 0x12ea0b9c5a501c1 0x249c48c892108c6)) (q (w 0xbf20bac8d511ee 0xacc298417781aa 0x35418e888282f7 0x64e23d815e8317) (w 0x242a0d0c5050526 0x10fc28041b198b6 0x24c43f41b5868e 0xca444b40939142))) (q (q (w 0x61c17e81b50a3e 0x36ba0dac2a50cd6 0x10fc27941e1930a 0xb040d241e392d6) (w 0x2b5a0f2c0c101aa 0xecc22341e783a6 0xaec1b3805308c2 0xfd430785670e6e)) (q (w 0x1464288851308f6 0x11cc22941e98b7e 0x119402441f18792 0x2d8c109801283fb) (w 0x13bc34d8d3f0c7a 0x4e14d861f118a 0x14fa105c9c101b9 0x3d417e85190236)))) (q (q (q (w 0xd940ec83128427 0xf540d2421b861a 0x2e605c82fc843b 0x2e210fcb2703b1) (w 0xf417e422581aa 0x334165403d835e 0x69211cc03d01a2 0x16c212423d844a)) (q (w 0x90e29285728483 0x6d2122c051030d 0x6d6152871f0266 0x171a127c2d31071) (w 0x1442128c2310bca 0x193428c833b0602 0x95608d861f091a 0x87606080d50439))) (q (q (w 0x95e29d85190749 0x1252131c1770349 0x2c0d285510306 0x153a138c40104db) (w 0x100c0c180d30202 0x1c0400a8271092a 0x12241308b07054a 0x2c34136800b034a)) (q (w 0x1c4c00581a5061e 0xc5c22d4015854a 0x60e2b183128203 0x226a136c47d11e5) (w 0x2d9428942719636 0x21441e2885e84e7 0x4b20e8c1cd03a2 0x102a096c2110396))))) (q (q (w 0x23e2108c539130a 0x8ec01e872709de 0x231c3aa88eb108a 0x1c9c0f0403d8eaa) (w 0xf444f823b05fa 0x8e40358244807b 0x211447588f909de 0x19ac11d8727036a)) (w 0x34401481e1854a 0x48b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8671010163818981802098),(1,1058470169796796570),(2,1304750141783338864900972575304476807391338523),(3,1805962143481282566),(4,98967590600851),(5,1761313),(9,2329674610875849718434203522758523196179899132097599914016),(10,69517035107530357531222047),(12,11812552870),(13,68725584298016),(14,199018853261347),(15,174),(16,1837537375028019232),(17,15704342561),(18,14698045552),(20,183),(21,119309226369078),(25,58830448975883),(28,120409073803376),(29,1917034),(30,8043708259917331947542),(31,86871083286561),(33,1472695771055865862),(36,655392),(37,32038157726939636452900870),(38,120409074057373),(47,309515236398254119927551426594),(49,1053905542240329827),(50,11879653521),(52,954876934013198478),(53,15089702383366206349318),(54,1540287703248658454),(55,12214255649),(56,7748177509188844838934),(57,129205167005838),(58,8671010164365583343730),(59,50583642456090),(60,69823436008529866393845783),(61,124259041951827),(62,12080791666),(63,409845160357314579),(64,1450129),(65,87421443293329),(66,15772115115),(67,1053962173464240143),(68,517972787932028935),(69,927789354141868054),(71,579412159892778200177200848918),(72,563012081130143773),(73,3772978823959487820298184087035927),(74,2028456387322359838346022978994186),(75,13872496542763148828713),(76,842260001467932702),(82,15705161834),(83,1196146),(85,777481961752963220729441509426),(86,10469253151),(87,684626315177287696),(88,968387732626915470),(91,563016481593196573),(92,986336149297684502),(93,986375190215786529),(94,4612231017211802509372),(95,118210050277488),(97,481935193277063238),(99,102816082419832),(100,37783396492986988374745143),(107,8121122872),(109,14161666199),(110,93695994163116321102151711),(111,1058472368820052110),(112,309521583996821001256193769505),(113,1925266),(114,102815948292238),(115,119860593098776),(116,13892837519),(117,8338914727845095194738),(118,1532077),(119,12322934004626561294350),(120,8523238031402942586995),(121,37783101309053011197427729),(122,753696),(123,102816283861146),(124,65894352893430876057747488),(125,12550774955),(126,517964540790104090),(127,66499000275189672045895722),(128,104579721240502737086144538),(129,2535600817009057893942870038470690),(130,11812552846),(131,15503532199),(132,69521278372140895469199390),(133,1810464),(134,4665464295148024255744633737576479),(135,103371644061222677013782550),(138,932347938948333688),(139,129208052736173),(140,15772467373),(142,1012721392360838498943123038222),(144,10551803340134145040398),(145,7583899680),(146,927820696128839695),(147,86866787565598),(148,940939013525403961419945697309),(150,3763392517657193431046),(154,86871083253793),(155,1053929182612791326),(156,119860592115741),(157,222846737750257574251306500102),(158,1288047087694594070),(159,30829084315358019092340746),(169,8117553791813754798236),(170,8043627195683057156252),(171,113810125013137),(172,164715775311175016414308909852840652062726),(174,96217938944145),(175,124258908258418),(176,129205167079578),(177,113809252540446),(178,1288047087694561294),(179,119859250151456),(180,14630649888),(181,1950076232918024206),(182,6641602578040927420449),(183,1585386925266255904),(184,69519949801193041362862112),(185,309521583996816497656566399009),(186,8634112174270958207063),(187,391843406298734618),(188,97318524092432),(189,927828395126161438),(191,547231158927339049012495024275),(193,116562326339683),(195,1288047087694594062),(196,1288046537603203086),(197,7600896327960423030807),(198,1396146674501730326),(199,96768433111182),(200,1396146124410372118),(201,124256760250451),(202,1196047),(203,120410953375858),(204,80274012774431),(208,8338441779507691413526),(210,1753174),(212,102816485367922),(215,17594266599438),(216,3080293),(218,6715024713831036485663),(219,10551929440923711389721),(220,4243165518152532705302),(222,102815008776220),(225,1540347076876361759),(232,128650444234787),(233,1368210),(234,1400978),(235,1466514),(236,1859730),(237,8486344543255389225080),(239,14905419600110310195234),(240,539796866168069571746308808710),(241,12765709898993511907343),(242,8671010108833265868823),(243,1040455773166624914),(244,18582268726655054913111449876323181347141698665880384218218506),(245,1053929183887818782),(247,981863889644036127),(248,1040445326933696657),(249,194621209362531),(251,13208413748962376736809),(253,1058466323519627465),(254,5301862417),(255,788217356300238993),(257,4612203994514123972650),(258,68727597850680),(259,99517816004722),(260,8389353504),(261,6288118973741781913952178510684191),(262,416),(263,13208765039629923311714),(264,1585386929427292192),(265,8080642240878978785302),(267,4612167953620597448730),(268,119858981683232),(269,70730278001252019863789682),(270,8080367521303252688919),(271,1040456322922438811),(272,30790016974870),(273,851283145722814632),(274,986336150841196575),(275,1040455770481934478),(277,127008761127078),(278,1908873),(282,2140020494574620327942),(283,1342130966025822218),(284,1012658830597341971164761939978),(285,413),(286,986405969829560351),(287,11409866894),(288,8523382166934332498065),(289,579425459663894030720105799722),(290,65889372020303552863002647),(291,1277980),(294,14429937823),(295,71032472544651480619262010),(296,13356005718149585920045),(297,7584055375),(298,7708231791210006797421539622346779),(299,1585396276149215264),(300,842266599142613106),(301,203417369329699),(302,432),(303,129207784317098),(304,420),(305,963800558974787610),(306,1040418382992457758),(307,134155586650226),(308,113810125045910),(310,579421832443434104232287133722),(311,837756402310529057),(312,113262180573242),(313,1058470171944501402),(316,927825091356991543),(320,129208120270962),(328,15772237970),(330,87421711753363),(331,8043492048657747632158),(335,13825916982),(336,8388845593),(338,428),(339,124257230561394),(340,113257550340174),(342,12550824050),(343,15705333875),(344,424),(345,113260301525022),(346,2332724718724998253256490438705158),(347,1787947744971800582),(348,14228750536),(349,1823976541990764550),(350,119856968630296),(351,8670956116774760267930),(353,995410979054829682),(355,421969577030705656456758333513648002187274),(356,1058459725644292241),(357,1841990940500246534),(358,981847946524287001),(359,70730646598314587626815536),(364,12618090910408098897945),(365,120410819158130),(366,6936818041613542752371),(369,127008090284239),(370,1012721393541430119660534218762),(372,120410684416114),(373,118211661160562),(374,247613398103517339262421909510),(377,8670956121173276180594),(378,837755302262030369),(379,1837523629186318408),(380,1751918947952836614),(381,1769933346462318598),(382,17594266632214),(383,777488611213829415970521333810),(386,963870386419859479),(387,15436898419),(388,119311441690777),(389,1017933926604423282),(393,124259042738290),(401,15503999122),(402,1058473471284658290),(403,1892498),(404,1062180664589825552016178667543),(410,121510733349021),(412,517946946456313882),(417,8670987648570161225843),(418,1414163272302936090),(419,6174670880),(424,1040449725315334286),(434,990912325082046578),(435,1824026575273435208),(440,1837537374155546696),(441,66196068168295132548989075),(445,129207784276138),(446,104580717454789896468922394),(447,103371201177208933120139334),(450,14351814606019314769930),(452,517972787932512298),(454,114856586921469712085499964),(455,98968060395688),(458,43435876941838),(459,8154447287109207810198),(460,995413729242972310),(461,1017933926738862194),(462,990912325216346195),(463,1837523629790265373),(465,126451958308920),(469,810744701695393960),(472,6899902032168378056819),(474,98967926202510),(475,3288653839),(478,797233351512825880),(479,810744151738220686),(480,12027664488512367419398),(481,50032946708506),(482,4612194984015730008106),(485,1058466322915647630),(486,1040445326731173919),(487,37481165033591828967620640),(489,66528037625912),(490,986406526230118514),(495,98967590625448),(497,1053962173465280654),(498,648584874647511056),(501,563013732679901276),(503,1058472920589369458),(505,111061144592477),(507,124256894992498),(508,8523373161384681005198),(509,116562259992721),(511,10671497359),(516,12175256457150223441930),(519,711647914283884559),(524,10552501410720838311962),(527,8388870173),(531,103365435662481),(532,1058472918441672818),(533,113260167888988),(536,1058466322848104590),(546,986405429805555859),(548,563016481593196635),(549,86871083188257),(550,66528306159728),(551,69823804902845401920643094),(554,7583948832),(557,753744),(559,837756402578964513),(564,8338874179505261527154),(568,8671005645374336917646),(570,32156760415885819247750630545068359802523874344966),(571,1585329197416046624),(572,56826191963904516446953612),(575,8634062628074497925234),(578,990912327095312498),(581,119856431849504),(582,563016481593196636),(583,12470404365078758055954),(584,129207784399023),(585,711635268490690590),(586,56630687948822),(588,851272699087028240),(589,13651644583309428523058),(591,409845160357371918),(592,8670987648570161209459),(594,103366643654770),(595,563012631691485213),(597,70730241085243671794827379),(598,1058472920119394418),(601,563013732679901244),(602,58830449360938),(603,486447589735653418),(604,68724845707293),(606,986372986628210710),(607,5839044630),(609,1017931725836279922),(610,8634062633025789968531),(611,23575307942155871548686342),(613,12550660253),(615,102816485163122),(616,102816485294194),(617,188022327492678),(618,188022327492630),(620,113260167823392),(624,1058472916428152946),(628,409860003831472142),(630,119857370890270),(631,15054128499942016802848),(633,8389353552),(634,124807120396443),(636,1058448728514576498),(638,968391028141899890),(639,124259511984242),(644,1504313883555913742),(645,1466519),(646,7343088965789655503642497999257626),(650,986403780672307293),(654,113262180384800),(656,517973337956999210),(659,70730646787462470421659686),(661,63228026216470),(663,103915124400182),(664,711654508400476190),(665,1058466873409659082),(667,71032915243979706371031154),(669,23623073824),(671,990912328974418034),(672,13356496664934795034666),(673,12987435655186334015520),(674,8338914727844826472562),(675,3813536238801366294905024746233970),(676,1288114707726852110),(677,103366643630194),(679,12322888959833724805134),(683,23623073872),(687,193521630052369),(691,194620672491619),(695,15705358563),(708,102816283877533),(726,842269898684211353),(730,129203287859353),(731,13577515286163439878174),(737,108203325485551235583762470),(747,113812741693455),(756,1040427732532715665),(767,12987070839973459787793),(787,990912328102273181),(804,819723859510845494),(815,14315123789751604543522),(821,3514655),(822,3547451),(836,3547423),(837,120406858768467),(842,3383355),(851,14564376781),(857,3449143),(863,3350841),(865,32989308600346),(867,1558295504352665629),(873,8486322015906839584791),(880,10604396574),(881,15436234854),(885,1196144),(891,1196152),(896,3514703),(900,10551929453568162258970),(905,3514711),(911,3514715),(912,120410617364555),(913,222108463186019),(920,47833453879327),(925,127008761372879),(933,13651153631026661179442),(934,3416427),(936,3481963),(937,12987232991552560046110),(944,193521630044177),(945,124806650757288),(948,111229809129357254522101808),(952,11585118278274758623261),(954,3473467),(965,409871550515511325),(968,1053944579131490446),(972,13577348635934461657136),(979,788217906391629969),(1050,96218408689806),(1052,12483444794),(1053,995409330659524750),(1055,13825622094),(1056,193522435358749),(1059,14630928474),(1061,1585386929427447840),(1074,2028471242300489109506482273075206),(1122,14020088509751536082989),(1132,7261682063566961941832633420562511),(1155,1058466322848080019),(1160,235851083202582),(1179,71032435529555147406688412),(1180,196819561537571),(1182,1058466322848489614),(1188,8523382168583599734931),(1194,12765664862997775466522),(1196,1693419988130340967),(1197,8486484160886587252763),(1201,247715023680618510),(1204,1196174),(1205,1558314196654440474),(1207,1058442131310518414),(1211,126453501706321),(1213,86871082934302),(1214,1058466323049865370),(1216,3481959),(1218,193522435842080),(1220,1058466873409683663),(1223,102815746990234),(1225,193524516667424),(1230,103916399476766),(1231,1035945575932575886),(1238,87971601735822),(1240,1585329197415661585),(1241,193521630437408),(1242,990912325216297107),(1243,10551929453568162258958),(1244,1558295503815794717),(1247,14020088512500382261301),(1253,981863891188031569),(1259,932341340871843994),(1262,12215009334),(1263,1196156),(1265,3514721),(1267,65289705903524282327285908),(1268,86322065391674),(1280,14630715485),(1282,3449175),(1292,932341891634380959),(1294,842261101920067731),(1296,981886980864598043),(1297,102815008776282),(1305,13651153631026661310514),(1307,517946396431958042),(1310,3416411),(1312,127005338452137),(1314,8043600154838469697559),(1315,8080516174183870578843),(1318,13208413754460270542886),(1331,986374090167124001),(1333,3481969),(1337,11437499272096421175318),(1341,3449203),(1342,1711436585662898236),(1345,1053962723422486682),(1350,1035914785915191329),(1351,13577857593823336398878),(1353,2028466291749516060052333485178886),(1360,6862832853051513225232),(1361,86869271273502),(1363,8043708259925788049435),(1367,11745247374),(1368,13356357008817132494946),(1375,1711436585663037469),(1377,986390583647100986),(1380,1693419987928932408),(1383,96216797241383),(1385,113811198836895),(1388,1540278906014588953),(1389,986406529451647123),(1390,950347492976992403),(1391,8043600158136333500446),(1393,13825605713),(1394,96218677321870),(1395,10552181672741024563231),(1397,8523413693780991590574),(1402,119860592615502),(1403,927808051544481870),(1406,14020088508102268911676),(1408,1035946125889749142),(1410,13577366650333239574576),(1411,3449191),(1417,120410617782426),(1418,13577857593820316500016),(1419,103371643899063401735405647),(1423,103371644007166290231484498),(1424,13577839566227331530800),(1430,102815948423322),(1439,1058466322915647686),(1440,102816485294234),(1442,1058472916629209118),(1447,8043618185727237677083),(1451,8634112156672665083962),(1453,8634112154473641828406),(1459,13356005721448725102666),(1463,1540278906819895321),(1467,1040449725517127830),(1473,1657386792527913033),(1476,986376289995956366),(1479,193519348686880),(1481,837753103238774817),(1483,13892722831),(1486,111061144649821),(1495,114852565094406983399596124),(1511,13208413754460270772294),(1518,14020088505352482938909),(1520,101166882226237),(1532,128655344099469),(1534,85771706040353),(1538,85772108693537),(1539,711654509138894875),(1544,262473514573395310948597170186),(1557,13651113095330943262770),(1560,119856431865872),(1565,932333094467485841),(1577,8634062628074900676755),(1583,8043744286519219970071),(1590,14161338519),(1591,1819518574713471015),(1595,986391685037899933),(1600,1035927981598785678),(1602,1044962122311000233),(1603,12214255646),(1611,1040428282691272873),(1618,86871888756769),(1620,1540278906819895327),(1623,1504264403250921486),(1628,986376289995923603),(1656,14631010397),(1658,109415461452999943349174379),(1666,113261912137782),(1679,8670987648019868377263),(1685,66196547657538609962229900),(1693,986401578629161038),(1695,123617129618052973334986786),(1696,13208386729564038815782),(1707,1035941172315086919),(1711,70730646931632093518160014),(1713,127008760987814),(1714,111829881506892948957519927),(1720,86446239720618523787264014),(1724,86871888822305),(1726,981886981401468955),(1727,10469965917),(1728,113260167405646),(1730,10469900381),(1731,120409073991837),(1733,86871620321313),(1734,128656685768782),(1737,981868291314917409),(1751,981886981669904411),(1761,842274297200484497),(1768,8117414155484147122321),(1773,111229809129357253850562576),(1783,85771571306524),(1785,108861315989585),(1790,1053944579131293735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457765 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x914463820911ad 0x24c44d4245807a 0xf41228837113e 0x6d443f403d8052) (w 0xa401e88871106 0x103c3db8012807b 0x1a7c1458237024a 0xbc02282b704ea)) (q (w 0x61c0e6822f0496 0x3340be8a370672 0x1e143b9872701a2 0x1acc152866b0d2a) (w 0x24ba009c01f04c2 0xdc417b860d0c42 0x118442a806b10ca 0x115402480f50362))) (q (q (w 0x4c0978185072a 0x7f414d80d10b0e 0x98453d86950ee6 0x61c13884748027) (w 0x22bc27782cb00a2 0x1c045c788371142 0x8ec15287270cd6 0x4e00980d1019a)) (q (w 0x72c13b815902f1 0x4ac00f819103ea 0x1acc022804f00a6 0xa6c13081af05fa) (w 0x13bc45740938b0e 0x7d40c8829d0596 0x7c3d6828b04ee 0x114028804f00a6)))) (q (q (q (w 0x9840d787270d66 0x24c41b88a10476 0x34ec58940138026 0x1d2c23d84e30612) (w 0xa6c46a88d705fe 0x19b41308a7b1136 0x3140d287d504ba 0xf40be80c101aa)) (q (w 0xc6409f404f8026 0x8840c8802d0256 0x1acc02781af05fa 0x226c41e829b04c2) (w 0x4e2c3801311aa 0x115428c821b1b09 0xf40f2819701ea 0x13e06a81a50026))) (q (q (w 0x13c69d8d8101e9 0x30406a81a507aa 0x692027c03d0026 0x4c02780b90426) (w 0x4b40c84013807a 0xf614d8a730256 0x4e0098029053d 0xa6c30785630e75)) (q (w 0x29ec0608b7708f6 0x11b4176404f84c2 0x227c3d681310a36 0x344066805b009e) (w 0x11ec1308a7b04b6 0x12407a842316ee 0x114152866b030e 0x3540d280c106a2))))) (q (q (q (q (w 0x187c6b8404f8026 0x13c57585630c12 0x29ec0d881871afa 0xa9413087730cd6) (w 0x11ec0be80290476 0x6941a8804516ee 0x13e00980c101aa 0x13c4a481d903cd)) (q (w 0x4c06080d5034a 0x6bc2eb8048809f 0x4c049c3cd00a7 0x221a027c04f018b) (w 0x1eaa07cc02901f2 0x44c15a81c9008e 0x18fc31d831107b6 0x127405a84cd0c3a))) (q (q (w 0xeb41e482b909a6 0x115c22c89dd081a 0xac4198889008a 0x14ba023c45d0052) (w 0x2cc1b98113065e 0xa422c89dd0792 0x1d8444840b5838a 0x2d400f805b0f56)) (q (w 0x108c02381210fe2 0x12429d845d0a32 0x304069807901f2 0x1c9c21d858702fa) (w 0x19ac43f86950ee6 0xb8c0d282a50e26 0xa444a80130056 0xeb40294047809e)))) (q (q (q (w 0xb8c0d28047097e 0xa402780130056 0x1fc442088968057 0x14644ee8365008f) (w 0xa411d87270a76 0x13c0148218809f 0x2e45a7404f8056 0x312029c1a505fa)) (q (w 0x1e602781a501aa 0xfe4399804502d5 0x14fc28c84c10a76 0x2ddc06082e3043e) (w 0xa403c80eb032e 0x211a05ac02b0026 0x2ddc02282eb09d2 0xac04980c106a2))) (q (q (w 0x4c03c80b5009e 0x4c05a81668027 0x23e430f88f68027 0xf24013402b8c16) (w 0x10a41c183250a8e 0x444089822d0452 0xfba013c0b3038a 0x142c0af404f8d4e)) (q (w 0xeb4227407981b6 0x1bc1e685a08127 0x227a059c0290026 0x27a415f40b58a56) (w 0x6b43d683cd03e2 0x13dc037817d08be 0x1acc10540c58826 0x1bc00581a504c2)))))) (q (q (q (q (q (w 0x20d207cc0290026 0x11ec4be80bb00b6 0x2cc2b182af0c1e 0x1acc53d80dd03ea) (w 0x1bc0be829b04c2 0x4c00581a50052 0x2fe413a40b3803e 0x904145805b1a56)) (q (w 0x117c0d687ad13d2 0xa405980c504de 0x7c00981a302fa 0x2744f340b389ee) (w 0x7c44be8b3f1b16 0xcd40a383c903f6 0x27648384130346 0x25bc12084c902fd))) (q (q (w 0x35e4652805b0592 0x14cc0ec8907013a 0x3160d182af0826 0x3e42b18d650055) (w 0xf3453d80b50536 0xa403780d504c2 0x2cc009800b034a 0x32a421088648057)) (q (w 0x1cc412983af0776 0xd601a82a50e26 0x4d401f85631465 0x2ac143828b1ac6) (w 0x19b418880dd03ea 0x97411086b314f6 0x68c0be829b04c2 0x694014806f01aa)))) (q (q (q (w 0x187c08140b38016 0x226c45488ad115e 0x1bc05988a1106e 0x7c01580290026) (w 0x2abc29a83648057 0xac00f805b0482 0x2b605680128167 0x145c2b18ab10f79)) (q (w 0xba427f8365013a 0x2ec0cc81ad0896 0x1d3405680b3007e 0xac009817d041a) (w 0x2b609981ee813b 0x6441d685970341 0xa2c13b81f507c6 0x2ce13086b300b6))) (q (q (w 0x13cc02283cd1be5 0x2b401f87b512c6 0x3540be81ad0166 0x2c0d2802900de) (w 0x274015801f0026 0xe441708266813b 0x8041d582a7040e 0x16c145827712de)) (q (w 0x9c65240ad8502 0x1e402780ad1b16 0x7c04e828101c6 0x4c00581a302fa) (w 0x70c23440278056 0x2c0d2806f09fe 0xc440fa80aa809f 0x98435982210322))))) (q (q (q (q (w 0x145a03cc25d0cda 0xcfc2e583f50386 0x8343a682a50e26 0x2c14225409d8236) (w 0x9ec1458ae3007e 0x13c2b1809c807f 0x69415287130046 0x2f82027c06f0016)) (q (w 0x6341a2809d8622 0x9dc13a81f5045e 0x3540d18963008a 0x97433682610d66) (w 0xa4037800b034a 0x35402780788157 0x1d6401f80ab0346 0x1bc00581a50476))) (q (q (w 0x5f4013802b0052 0x13e009801f0046 0x23ac01ac035195d 0x4cc0278a21154e) (w 0x1e40e780ab0302 0xa943ac8701007e 0x68c0be80230476 0x694014806f01aa)) (q (w 0x7c01380130016 0xa4c0e184ac807f 0x98438986b30322 0xfc00081f5054a) (w 0x694014806f01aa 0x9c01580130016 0x18e423d8070804f 0x35445680e11952)))) (q (q (q (w 0xa9438988371142 0x35a01fc00b034a 0x229c01f84b3013a 0xa2c014806f0346) (w 0x22b4457802b1152 0x9c0d687ad003e 0x9c4279403f8026 0x20e427f80ad113e)) (q (w 0x7c457803f0502 0x68c01381ad0f5a 0x1452009c02b0026 0xfd43078afd08f6) (w 0x80c5b3833f067a 0x9e08d888d16b6 0x14c0c282e50041 0x4bc01380eb034a))) (q (q (w 0x224441988890076 0xa94335823b0f0a 0x8343a6826114f6 0xa444b80130ade) (w 0x80c1178c80804f 0x2244446801f0076 0xae02280130052 0x8410a86bf0641)) (q (w 0x225459083d3137e 0xac07581a5036e 0x225c2ee8027030e 0x2244444888d0076) (w 0x19ac11d87850eb2 0x4c014856f054a 0x2462013c0290432 0x4c48d85dd04aa))))))) (q (q (q (q (q (q (w 0x98453d823b0f0a 0x182c258848e8057 0xac2b2803f8c1e 0x354068806b0e0e) (w 0x4ac099826114f6 0x1482015c1d10536 0x182c63785e10462 0x3c15d803d0aca)) (q (w 0xac0d78a730322 0x98453d86b303a2 0x126c14d812b025e 0x4c1308a7b0536) (w 0x69406a84bc801f 0x15bc014800f01d6 0x46c00980270076 0xcf420485c8801f))) (q (q (w 0xdc41c6834708ee 0x8ec3c287270dea 0x1774475820d0e9a 0x445268d7c8057) (w 0x1ac06881f9035e 0x21142ee8b830056 0x3c4ad8a211b5e 0x1d6401d8133025e)) (q (w 0x9c1308b070476 0x16c404b400f8026 0xd7c32f89190c3e 0x159448a88fb1236) (w 0xbe40038705007e 0x28dc12581cd0466 0x13dc07583390536 0x29ec11d87730052)))) (q (q (q (w 0x246a015c1a504c2 0x3d201ec8ef0412 0xb4432f81f71402 0x8cc30583850afa) (w 0xa6c51b85650496 0x98453d8b070672 0x26c402a404f85fa 0xb2c339837108ee)) (q (w 0xbc2e44053856e 0x2e0c47580530062 0x1d6439385dd0412 0x61c106874d0476) (w 0x24ba029c2a50cd6 0x14c02ac90f079e 0x33401d81d1009e 0xf40b482fd01a2))) (q (q (w 0xbf406680d10056 0xec2b7800f0e12 0x4c01382a50cd6 0xa4c0c98ca8801f) (w 0xa2c48c807904aa 0x246c48a87bb0bba 0x68c01d856f11de 0x69406a801f035a)) (q (w 0x1c4c11d878500de 0x2c1308a7b054a 0x4cc0098029001e 0x8c41fa8388804f) (w 0x72c23d82c70a2e 0x159406e860f0c16 0x1bc00581a50536 0x4ac097811b0052))))) (q (q (q (q (w 0x32a4185807a8057 0xa4037800b034a 0x1c4c01d856f0056 0x98453d86b3054a) (w 0x9c08d8013001e 0x23ac0b98d7c8057 0x13e5108daf108a 0x3c03780270056)) (q (w 0x2aa013c1330052 0x372015c7bb0516 0x9843598a37159e 0x1ee06a8963008a) (w 0x9ec1458ddb0f85 0xac11d87590156 0x7c0078027035a 0x7a423b400f8026))) (q (q (w 0xa6c1398413119a 0x4ac097811b060e 0x1c9c48a884d11f6 0x29ec15287010476) (w 0x2332013c91b04c2 0x1c9c11e82f31366 0x4c014888d0476 0x223448a811b004e)) (q (w 0x3c009895b0052 0x32bc15480fe804f 0x1c040608185072e 0x492015c3f5054a) (w 0xedc41a8ae30f32 0x6bc0c8804503ea 0x1acc34a87590056 0xae117829b04c2)))) (q (q (q (w 0x5f4015810d0349 0x45c1bd8029004e 0x46c13984110826 0xae0078013060e) (w 0x24a4468823909dd 0x104c01588551206 0x4bc08d800f04e6 0x4c34a8727060e)) (q (w 0x169430f863a8057 0x1a543b980271afa 0xae0158daf1442 0x2d3c1398413053d) (w 0x4c01483070056 0x14fa015c11b001e 0x8204bc23d0216 0x4cc475884500d6))) (q (q (w 0x6bc0088a4c8043 0x98458380d103f2 0x36bc6be80210023 0x9c08d80971442) (w 0x95c14f40218056 0x8ec3938021169e 0x12a010c00f0052 0x3340e6802f0496)) (q (w 0x9e0068339146e 0xa444a864912b1 0x223434a8773112e 0x19ac0c380271122) (w 0x8400982fd054a 0x9e014800f0b7e 0x3d428c89891601 0x95c0c5402b832e)))))) (q (q (q (q (q (w 0x1c9c060802b034a 0xa4013823b05fa 0xae00780210026 0xeb417581830b15) (w 0x13f42d280b1108e 0x30452288f7118e 0xbc1048054805f 0x11417e8261160e)) (q (w 0xf4152866b030e 0x3540d281e102d2 0x19ac0c3800d0056 0xa401382fd054a) (w 0xa410c80210026 0x11e2010c01f0056 0x329424c816d0082 0x68c143828b077a))) (q (q (w 0xa403781a300f2 0x46c03d4027822e 0x3540be84a1004e 0x6ac0d6800b034a) (w 0xa4037829b060e 0xd44664027803e 0xae47d884d122a 0xbe2d280e111ad)) (q (w 0x3bc41e88c911aa 0xa4037800b034a 0x234201ac2a50e02 0x3540158035092a) (w 0xa94380806f034a 0xae0c080290016 0x25f402d82e90331 0xae08d802b0862)))) (q (q (q (w 0x12bc14c85290129 0x1cc426a80791236 0x1eec12980510516 0x23ec4268915119a) (w 0x1bc0d280d50346 0x2c1528713035a 0xee448840358052 0x2c0d280d511aa)) (q (w 0x106152802900de 0x6942d280e11aad 0x2344014800b00de 0x1b439881b1107a) (w 0x8ec3b980350082 0x3544b182a50e26 0xa4037800b034a 0xd4209899e806b))) (q (q (w 0x3540158963008a 0xa4037800b034a 0x3c0098021004e 0x13c4ad400f803e) (w 0x84007806f0266 0x402013c0130052 0x246c398851f075a 0x114152871f11de)) (q (w 0x2c0d280d512c6 0x632015c02900de 0x8bc0fa86c3013a 0x984359827504ee) (w 0x1f140b9844a8083 0xa2c3db87a5026a 0x5f401a802b0082 0x258c02281ad0346))))) (q (q (q (q (w 0x1bc00581a501aa 0x4c013801f0052 0xf02007c021001e 0x22942938d4107b2) (w 0x8d425a4021914e 0xfc00284fb03ba 0x84178860b0c1e 0x1c14374851d0876)) (q (w 0x344066800705f6 0x229441b88a101aa 0x98453d8b0710fe 0x164538b570066) (w 0xe7a003c00f0a39 0x149c6a089b107b2 0x7d426382cb0276 0x13dc0478791053a))) (q (q (w 0x8ec39388371142 0x2d5c0198261160e 0x229c0d78089008a 0x131a010c43b114a) (w 0x227c03f80278ec2 0x224003843b0042 0x2d5c0198005035e 0x229c43f88a5106e)) (q (w 0x4c014823b0e4e 0x59a002c00f1152 0xa443f821d001e 0x86002811b001e) (w 0xa407580b90349 0x840b380130ade 0x2c2002c00f000a 0x37f42938021875a)))) (q (q (q (w 0x69417e80c1000e 0x61c022887f0e12 0x3c152866b000a 0x22ba003c0130052) (w 0x69400380eb00a6 0xbf438480d1019a 0x21fc4528837000a 0xa9433588a70ade)) (q (w 0x3c45480130052 0x33402183c0800b 0x7a003c0d501a2 0x2a4c03b4005800a) (w 0x25ac28f8b8307fa 0x1c7c11d87590bba 0x5cc457402b854a 0x22a40028035915a))) (q (q (w 0x21fc45288371142 0x16009800f0052 0x20dc45080351151 0xa443f8013114a) (w 0x48c0038a4c806b 0x1fca003c261160e 0x4c408f889f049e 0x20dc21d88ad000e)) (q (w 0x6944548013114a 0x3c014887f01aa 0x1e007851d000a 0x229445680211499) (w 0x3041308b071152 0x11443f80d5034a 0xa943358007030e 0x14740098029001e)))))))) (q (q (q (q (q (q (q (w 0xf4c4564007801e 0xbbc00988a9114a 0xa4007887f000e 0x131c00888ac800f) (w 0x229441b88af0bfe 0x10c444f807f0e4e 0x10ec00280450236 0x8ec0d782fd005a)) (q (w 0x3c43f80131152 0x3c28e80070052 0x2b22002c00f006a 0x234446688d504f2) (w 0x2054550819c800f 0x95c276400f800a 0x1fa41b286e08023 0x95429d88410a32))) (q (q (w 0x8ec3c282a513c6 0x4e415826114f6 0x4dc00989851039 0x3c61d882d0022) (w 0x278c21d80050236 0x14c2007c067054a 0x1a40e9845d088a 0xa2c13b83cb127a)) (q (w 0x104c002801f00b6 0x55c48380e28023 0x1427640118022 0x261445740138022) (w 0xa2c0204021913e 0x278c010802d803e 0x440078021854a 0x4c0ab80c100b2)))) (q (q (q (w 0xb6c2b184688023 0x28dc1e28531088a 0x8bc22e847307f6 0x16c145827519ea) (w 0x2054106874d0052 0x7c002882d104e 0x3c002882d026e 0x2b0a008c0110076)) (q (w 0x16461d80c1005a 0x46007801102ae 0x55c02c80c10041 0x14007801109da) (w 0x14644bd8346801f 0x158c307847b1312 0xa6c51b822f0bb2 0x104c40a826114f6))) (q (q (w 0x4e569801e8023 0xa944f1848b02dd 0x22bc2ff88a88043 0x49a01ac89f0f5a) (w 0x14007801312f6 0x1f142af8928801f 0x209c2ff882c807f 0x321a020c81d0f46)) (q (w 0x3e0028029001e 0x10e40c8455104d 0x1154003404b800a 0x8ec3b98cb9004a) (w 0x13e007804b01c6 0x14601482b315bd 0x5745574055800a 0x13c02a802100ae))))) (q (q (q (q (w 0x182a010c01f001e 0x20b455183670e46 0x984091834714f6 0x205441382b30536) (w 0x13e2c38005103e 0x1560cd814d01c5 0x15402bc9b501c5 0xa944f1853b0a32)) (q (w 0x3c01085bf009e 0x15665c80e2809f 0x277c4c9839d0e95 0x1154494405b8dee) (w 0x19e29d8af50422 0x59c03386950e4d 0x812027c00f009e 0xd842b387391a7e))) (q (q (w 0x161c30f80c90c16 0x1a61308a7b0536 0x233446a8af71855 0x16a035c49b08aa) (w 0x19c629853b0a32 0x1428e829b0086 0x98453d82a513c6 0x12a027c04f001e)) (q (w 0x31b4256405b801e 0x1384000819b0a16 0x84140832300ea 0x602d804f001e) (w 0x20fa010c4630dd5 0x122027c00f18a6 0x10c629804f0042 0x6000800f000a)))) (q (q (q (w 0x8615289e300cd 0x82021c287003d 0xa4643800f0002 0x71c0084001800a) (w 0x1428981530236 0x3e000810b0826 0x11ac01b84811821 0x26e43638a370786)) (q (w 0x207c3f48c070f16 0x1e8a008c2a50e3e 0x4401bc1c70abe 0x10ec00082a513c6) (w 0x207441388150b7e 0xfa007c00f000a 0x4615289e3083e 0x104c02e883b0a65))) (q (q (w 0x400781c1003e 0x1f143b887b4807f 0x24a43b888f2809f 0xd414d804f08de) (w 0xd1c4f1866d1bde 0xfc67882a504ba 0x400781bb0382 0xd62968bdc801f)) (q (w 0x4dc01a80370fd1 0x8ec4f18785105a 0x1440a8827054a 0xfe0078001006f) (w 0x12e201ac5dd0069 0x22bc3d687f308de 0xd43e2404f9152 0xa84494405b88de)))))) (q (q (q (q (q (w 0x37bc02d87e100bb 0x8ec3c2804f0092 0x6fc007803b009f 0x401f81bb0382) (w 0x136201fc04b001f 0x401f81c10376 0xc6c249400f801e 0x2d1441587c91046)) (q (w 0x20b415289e30ea6 0x140078001104e 0x1f0c2d280ae807f 0x12e024897708de) (w 0x12c3f0805d1009 0xfc0df81c10376 0x44123403f8002 0xfc5a281c10376))) (q (q (w 0x3e002800f0002 0x6fc0e081bb009d 0x3c01d8001006e 0x1f9c16c88f88003) (w 0x11ec39084b4801f 0x461308a7b0c1e 0x1f143d081290f69 0x2dbc58b87d4806f)) (q (w 0x23e423380c2807f 0x24a43e288d71aae 0x13e13b801e8097 0x7a02dc26b003d) (w 0x325c00f405d95ca 0x1d668f801e80cf 0x7a03bc3b5003d 0x33d400f40798446)))) (q (q (q (w 0x1fe523801e80f7 0x7a044c7a7003d 0x24dc00f408f877e 0xe001801e812b) (w 0x7a04bca19003d 0x321400f409d93ae 0x2b60ae801e8157 0x7a057c4f9003d)) (q (w 0x37c00f40b18922 0x2d60ed801e8167 0x7a05cc0c7003d 0x7fc00f40bb822a) (w 0x31e113801e8187 0x7a064c5e9003d 0x11c400f40d781e2 0x37e520801e81bb))) (q (q (w 0x7a062c0c5003d 0x2c0d2401f8482 0x3c60b9882c81d7 0x208c413881f101a) (w 0x3e600080051056 0x3fe00081a30025 0xa5441c410181f2 0x67c04f89688207)) (q (w 0x68c2a78045033a 0x2b4071409f81d6 0x27c003410b81f2 0x8ec15287730e02) (w 0x43657181a300aa 0x66c28880a30dc5 0x146429688010286 0x245448d88cd04a6))))) (q (q (q (q (w 0x235441e802e8223 0x13ca017c8c911a2 0x23bc48d88cd08c6 0x42c0864113922a) (w 0x44408080f90002 0x40407c80010346 0x42c571809e821b 0xa9438080f9005e)) (q (w 0x43408981010002 0x13cc4ef402f8202 0x116c6788295108e 0x114561819c813f) (w 0x2294454889b01de 0x67c060802c81df 0xb604483ff0236 0x2ff40a184ab014d))) (q (q (w 0xa9438080ef005a 0x4c075800b18a6 0x40d180f9005e 0x23bc0b988f281df) (w 0x12c57184f3108a 0x2b40ea81048097 0x6c4025808107fe 0x3bc11d877302ea)) (q (w 0x407581a30026 0xbe017803b01f2 0x12e5c9810305e9 0xd0a056cd930aad) (w 0x2c01d8265018a 0x7c2398444818b 0x17c22d401f80f6 0x1e8c4bd85b704fa)))) (q (q (q (w 0x17e413881f101a 0x209c2ee801f0dc1 0x17c01a87e9105a 0x16bc2d88785137e) (w 0x38411d8a6b0ea2 0x203406285dd0eea 0x20ac4168827103e 0x159c14d8a32803f)) (q (w 0x7ca01ac58704ca 0x77c12888c51546 0x1cdc01a85dd137e 0x16c43c28a7b06ce) (w 0x8ec13087510b5e 0x2064129877501c2 0x209c40f880d0b0e 0x99201ac82b105a))) (q (q (w 0x207c406881500d2 0x117403d897a80bf 0x17743ba84f30ea2 0xd400f881d00be) (w 0x2054413882b105a 0x7e0178001000a 0x91c0a180570335 0x30ea01ac5190a5a)) (q (w 0x40d1804b1586 0x14242894057803e 0x91c5c48143008a 0x226c12985190a5a) (w 0x68c152870100ae 0x22bc4548001003e 0x38431c807080af 0x6e429b803b07d6))))))) (q (q (q (q (q (q (w 0x26b408d80c101b6 0x12c02c8c3b02ae 0x227c28f82531136 0x22b445488af00ae) (w 0x68c01488371142 0x7c017800101d6 0x15e07f801e8097 0x235c26a868b04a5)) (q (w 0x9e410240599252 0x2b7412984ad11aa 0xd4071850b1972 0x3041308a0500b2) (w 0x38c01281430336 0xc9a012c0eb0346 0x154215403594ce 0x9412380350a5a))) (q (q (w 0xbc000803b0346 0xc9a012c057003e 0x940d185bf18a6 0x4017801f00ae) (w 0x32c0498ad8804b 0x3e00787e70502 0x1ed43e183e5094d 0x3c2da8cf0806b)) (q (w 0x24bc49488d704a6 0x68c016400f940a 0xaf414a832680ab 0xa540564059859a) (w 0x1545718059014e 0x15c025801f005e 0x4075823b0e4e 0x20c01a4055804a)))) (q (q (q (w 0xd8c215864f01b2 0x1541238cf10366 0x9843c2800f01c6 0xbc00080eb0476) (w 0x15c012804b003e 0xb401b400f8076 0x68c02a82470366 0x8ec3c2804b003e)) (q (w 0x83451e825d0cda 0x60008025001e 0x40148005190d 0x1603189148003) (w 0x43a007cd5f07c5 0x200fc2a50e26 0x152437040258666 0x2c2016c0010762))) (q (q (w 0x2ba017c001060e 0x13443b1804300fe 0x4058808501da 0x4741cf4035805e) (w 0x189a01bc4770886 0x12342e4851907ea 0x159448c891b0bba 0x134149849b0022)) (q (w 0x29ec15887510292 0x752008c00104c2 0x159425a83f515b6 0x2da025c001045e) (w 0x12e025891b0bba 0x13648c8203125d 0x210444b82251059 0x1c9c026804b034a))))) (q (q (q (q (w 0x24a2025c22f0476 0x91c02580559082 0x8ec393803b0022 0x69c04c404b845e) (w 0x44652824700af 0x4117804b0046 0x20b442f80368023 0x12d45e7857b112e)) (q (w 0x159429082030a82 0x974344823b0e4e 0x48c15887511302 0x246c04888cc806f) (w 0x47201bc0370097 0x13bc25c84b5087e 0x23444138929000a 0xdc44888551206))) (q (q (w 0x974344823b0e4e 0xde0268926800b 0x1da2026c0571949 0x8fc00c8b9704f6) (w 0x91a00cc5c303ea 0x2f455f835d18ee 0x6448d85dd0c3e 0x1baa02bc0010176)) (q (w 0x1e143ac80570072 0x415889810476 0x15e6c380008073 0x6bc04680330469) (w 0x9240c78045030e 0x2c540fa801704f6 0x16942e18bcf151e 0x1a2411d87590aca)))) (q (q (q (w 0x94158898104ba 0x200bc0050096 0x5c02a4025809a 0x11da00bc23b0e4e) (w 0x5c46a89271afe 0xe402b8247004a 0x4411d87270076 0x1dc0824011806a)) (q (w 0xe615580008067 0x2025c1a90001 0x214000404d86d6 0x15e156800080ab) (w 0x202cc1510001 0x53c000405f8292 0x1a61a6800080c7 0x2038c1410001))) (q (q (w 0xdbc00040778296 0x1fe0a2800080f7 0x2042c3550001 0xd5c000408d86b2) (w 0x24e1ad80008123 0x204cc3530001 0xd2c00040ad81f6 0x3161a78000816f)) (q (w 0x2065ca1d0001 0x162400040d99446 0x38612c800081b7 0x2077cb2d0001) (w 0x394000407580ea 0x3e60aa800081cb 0x203cc0790001 0x121400040fb933a)))))) (q (q (q (q (q (w 0x4066e1800081ff 0x2081c1bd0001 0x13d4000410b894a 0x43e2d68000821b) (w 0x2088c4cb0001 0x5840004095812a 0xe00180008227 0x208ac98f0001)) (q (w 0x1cc00040f781ee 0x3b6076800080e7 0x208bc3b10001 0x133c000411d8986) (w 0x4862688000823f 0x2057c0af0001 0x2cc00040b18162 0x2d605a80008167))) (q (q (w 0x2091cb410001 0x2ec00040b98172 0x49616e80008177 0x2093c54b0001) (w 0x35c0004129849a 0x37606e800081af 0x23a000c0bf0001 0x48c072805d80ba)) (q (w 0x1c244db811b008a 0x2fe03d810a811f 0xd42b784ff03a9 0xe6c03e40e58022) (w 0x484019407d8a8a 0x3fc4ee808f02c6 0x1f40d2853b0a32 0x8ec12e87270d12)))) (q (q (q (w 0x39400880350ade 0xd42b7807c8067 0x35404540358022 0x5ea03ec08d01f6) (w 0x1f408d805f0e12 0x69412e829f0d12 0xce0728033006a 0x2fc01ac025048d)) (q (w 0x3292008c0330022 0x56c0124033972e 0x460148010804b 0x182202fcb1f0349) (w 0x1f65ad88970c92 0x1ec045ccf101e9 0xc4408089ca811b 0xdc1d1804901ea))) (q (q (w 0x124678853a8093 0x8bc01d823b0e4e 0x29ec04882930936 0x12618380b104c2) (w 0x12413d8081059d 0xdc04680910526 0x2c411780110076 0x2ebc3e24049860e)) (q (w 0x3cc48d408f9862 0x23e3b4808f11de 0x23bc48d85dd0891 0x16c03d8390817f) (w 0xdfc18883ad07c6 0x9401b82470746 0x1240d180eb0046 0x8bc00882a50e26))))) (q (q (q (q (w 0x1aa024c3070162 0x212a02dc26114f6 0xa4c048406b838e 0x14123807b00b6) (w 0x1601b83070162 0x121c0848c5f003d 0x39600580eb00be 0xa94389803b000a)) (q (w 0x8bc02483070162 0x6405f40058022 0xa4c1ae80988033 0x113424d892914fa) (w 0x2c401d801911e6 0x98453d80b5060e 0x1d643c282b11302 0x45412340498476))) (q (q (w 0x2d418380b1002e 0xa94389803b01ca 0x1402483070162 0x2b9c02340058022) (w 0x3ec08e81a5001e 0x4409381d500f6 0x1a2400280550ade 0x11e11d872704ba)) (q (w 0x49c007807b0065 0x44023800b00aa 0x75c0494033800a 0x14019804781c2) (w 0x221c00d88968067 0x4740ea401b9a0a 0xcc00880208093 0x10c08782468133)))) (q (q (q (w 0xc140368006816b 0x1bc075800b151a 0x47c05a83de800f 0x2640128007015a) (w 0x8ec15287730e26 0x140238033000a 0x159410783e2800b 0x1a240c3803d008a)) (q (w 0xce158898104ba 0x5a40198aa3052d 0x154117803b006e 0xce002811b0022) (w 0x1240d280d502e1 0x11e02a856f05fa 0x644880010831 0x101c2bb802b0da5))) (q (q (w 0x17242e381a518be 0x342ee8049003a 0x8bc0c382fd008e 0x1d4412e86890ade) (w 0x4427680550562 0xec01980050236 0x4413400d80aa 0x1a24019800d0003)) (q (w 0x36002811b04ba 0x35439880870311 0x5cc413402b80aa 0xac4068823105a) (w 0x1dcc12e86890362 0x3a015c0eb0476 0x15408d802b0172 0x44006806f0016))))))))) (q (q (q (q (q (q (w 0x640b4400d800a 0x8ec3ac80bb0076 0x3401782b11302 0x61c020402b8022) (w 0x3b402e8045172e 0x15c042402f8242 0x1a24393802e8067 0x44015825d0476)) (q (w 0xae00680050236 0x260404080190895 0x8ec15881250eb2 0x2c4123803b00f6) (w 0x2ec01281a3060e 0x2e5c0868ca48033 0xfda017c0b10166 0x15bc01980690242))) (q (q (w 0x340158019005e 0x23ca006c0050022 0xf4178850d0b86 0x90c17e8d8d00b6) (w 0xec02880370036 0xa9438f80050236 0x4415887511302 0x6602a822f001a)) (q (w 0x9ec040808f04d9 0x91c03d806b024a 0x1e143ac8727002e 0x280423b40178476) (w 0x14400b892711aa 0x8ec393811b0076 0x3418380750032 0x2ca00bc011000a)))) (q (q (q (w 0x1a240288187008a 0x1408d801104ba 0xca41be4019801a 0x24e402988f911ae) (w 0x2604152871f0b4a 0xbf406880cd0562 0x216c029892e8057 0xbf406880cd0056)) (q (w 0x14400d803d014a 0x6412e86890002 0x1408d8011002e 0x23644794001801a) (w 0xc1c2438075118e 0x1d8c05a8006802f 0x15403a81190242 0x5c11d8773004a))) (q (q (w 0x2604152871300be 0x1e00580eb0562 0x5cc47781e31199 0x258c6ab85dd003a) (w 0xa9438f80d50e62 0x2e07582b10ea2 0x2c40680f11045 0x23cc00a88d08017)) (q (w 0x6c40058915104e 0x1dcc003802302ea 0x1bc075811b0476 0x14008800d0002) (w 0x1c7c4aa8c5e8003 0x160d282a505fa 0x34c41980271121 0x1c240c38031019e))))) (q (q (q (q (w 0x1a240d28005027a 0x1611d872704ba 0x2003c30700e9 0x18c00140018052) (w 0x30403184bc8007 0x4a403181a504d2 0xa5401f400b8002 0x1c9c061807d0a86)) (q (w 0x11ec0518a0514f6 0x2a0c25582610476 0xc03181a50016 0x2e00083070252) (w 0x68c04e8c530955 0xc1c03180030016 0x25a001c0010252 0xc1c02a800704be))) (q (q (w 0x2e074800e800f 0x40948003000e 0x2a006c0030042 0x1c45fe400b8252) (w 0x30404180cb0336 0x1bc166801f01ce 0x1c0d1800b034a 0x4001800d0252)) (q (w 0xc4c17480a68007 0x18c057856f0616 0x2ca003c0030002 0x1d2006c00101d2) (w 0x2bc03b800d03b2 0x2c00380030002 0x1c0108001000e 0x2b8c04f8c048017)))) (q (q (q (w 0x274044805701b6 0x2c0d180070006 0x85c41f40038002 0x1dc08d810301b2) (w 0x46c152871f06fa 0x374011807119e2 0x1dc5fe83ff0026 0x68c003800300e2)) (q (w 0x601480010016 0xe02a84c503a9 0x19ac0b2849f1489 0x4dc25b4007854a) (w 0x20944168819103a 0x225c05e88908017 0x13a006c895111e 0x26dc0838043008a))) (q (q (w 0x13407d800d07be 0x244006c35d015a 0xabc39d81a50cd6 0x91a007c2a50226) (w 0x3c008c02501ee 0xba4161400f8002 0x24407b808b01fe 0x3e00781d50022)) (q (w 0x340d280030119 0xa9433580910002 0xe0088113001e 0x278c1fa8b9d0a75) (w 0x158c01282a5096a 0x3dc1fb82470076 0x8bc0018113023e 0x26dc0f540038126)))))) (q (q (q (q (q (w 0x31c2d18045172e 0xe41ef81070156 0x694056800303aa 0x19ac15780010e76) (w 0x221a006c055054a 0x146423d84870a22 0x223c44b8baf0e96 0x1e1453d88951122)) (q (w 0xa4c11d8261001a 0x439d81a50006 0x91a006c055055e 0xc1400383991ba2) (w 0x11403081af084e 0x2c0838043009e 0xe40508a8307be 0x340ea80a90136))) (q (q (w 0x2dc0568055045e 0xc02b80010006 0x10c1158390800f 0x75401c83df020e) (w 0x2e05b80ad0002 0x68c00582af00ad 0x1e0018055000e 0x48c08b80ed0011)) (q (w 0x1c004c00101be 0x3600380ee8017 0x12c00680df071d 0x4003800b0006) (w 0x37c1c380788007 0x20b429180fc800f 0x91c002800b903a 0x75403f80590876)))) (q (q (q (w 0xabc000873b034a 0x16001811b00aa 0x36001805903a9 0x75403f8139048d) (w 0x1600680050006 0x140ea807f0069 0x16404540058006 0xc06281d50216)) (q (w 0x314085400d800a 0x1400680350006 0x104c02c8290800b 0x3e03f80e2801b) (w 0x3400780070129 0x3600280030002 0xc02c83270001 0x19403080728023))) (q (q (w 0x1343b1401380ce 0x4c008807501da 0x3e40008005001a 0xc0088005001e) (w 0x277413186e0801b 0xb2007c2af0e76 0x164152866b032a 0x3a008c0050006)) (q (w 0x1232007c11b00fe 0x225c44385dd0a46 0x2c0bb8891111e 0x1cec0d2800f048e) (w 0xc08d80010176 0x4400682af000a 0x278c040884a8017 0x1fc193400f854a))))) (q (q (q (w 0x3c08240138002 0xc08d8187008a 0xa943358011000a 0x4c3f4400f8016) (w 0x207440c882d042e 0x44005800f104a 0x2e001811b001a 0xc00580130069)) (q (w 0x1c1c780848007 0x406f812101da 0xa40028003000f 0x116a002c1110007) (w 0x75423f841b07e6 0x10c02780e915c6 0x35c1ef80c9020e 0xc0008055015a))) (q (w 0x240034005800a 0x35c08f4005800a 0xc000800503da 0x1403b8326800b) (w 0x1480030002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  intro h23 h44 h48 h55 h59 h61 h67 h69 h95 h96 h97 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457765 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3955,(R u1 Z8 1),(R u1 Z8 1)⟩,Z950,Z1866,Z2912⟩,⟨⟨Z400,Z4036,Z400,Z400⟩,(R (R Z1203 u23 23) u32 32),Z2070,Z3462⟩,⟨⟨Z593,Z4144,Z593,Z593⟩,Z1370,(R Z2300 u61 61),Z3686⟩,⟨Z726,(R (R Z1574 u23 23) u32 32),(R u98 (R u82 Z2583 82) 98),Z3866⟩⟩,⟨⟨⟨Z161,Z3974,Z161,Z161⟩,(R u82 Z1000 82),(R u34 Z1910 34),Z2968⟩,⟨⟨(R u65 Z446 65),Z4057,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1259,Z2102,Z3524⟩,⟨⟨Z621,(R Z4160 u124 124),Z621,Z621⟩,(R Z1415 u32 32),(R u48 Z2333 48),Z3741⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1736 98),(R (R Z2646 u119 119) u123 123),Z3896⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3995,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R Z1070 u69 69),Z1965,(R (R (R Z3096 u44 44) u59 59) u64 64)⟩,⟨⟨Z512,(R Z4099 u124 124),Z512,Z512⟩,Z1287,(R u98 Z2154 98),Z3589⟩,⟨Z647,(R Z1469 u61 61),(R u63 (R u48 Z2385 48) 63),Z3789⟩,⟨(R u96 Z811 96),Z1768,Z2706,Z3915⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z4016 u126 126),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R u82 Z1119 82),(R u48 Z2016 48),Z3325⟩,⟨⟨Z545,Z4119,Z545,Z545⟩,(R u82 Z1332 82),(R (R Z2217 u111 111) u123 123),Z3637⟩,⟨Z694,Z1509,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3830⟩,⟨(R u82 Z901 82),(R u98 Z1826 98),Z2757,(R Z3936 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3959 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z966 u67 67),Z1874,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z405,Z4042,Z405,Z405⟩,Z1214,Z2077,Z3467⟩,⟨⟨Z605,Z4148,Z605,Z605⟩,(R (R Z1389 u95 95) u123 123),Z2311,Z3708⟩,⟨Z748,(R u128 (R u96 Z1648 96) 128),Z2604,Z3875⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3978,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u82 Z1010 82),(R u98 Z1936 98),Z2977⟩,⟨⟨(R u65 Z452 65),(R Z4061 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1265,(R Z2112 u97 97),Z3553⟩,⟨⟨Z628,(R (R Z4164 u120 120) u126 126),Z628,Z628⟩,(R u96 Z1426 96),(R u48 Z2343 48),Z3759⟩,⟨Z782,(R u98 Z1742 98),Z2654,(R Z3900 u23 23)⟩⟩,⟨⟨⟨Z304,Z4002,Z304,Z304⟩,(R u18 Z1077 18),(R Z1982 u55 55),Z3197⟩,⟨⟨Z520,Z4106,Z520,Z520⟩,(R u18 Z1296 18),(R u98 Z2161 98),Z3596⟩,⟨Z654,(R Z1473 u61 61),(R u63 Z2394 63),Z3800⟩,⟨(R u96 Z820 96),Z1778,(R (R Z2724 u55 55) u61 61),Z3919⟩⟩,⟨⟨⟨Z365,(R Z4022 u23 23),Z365,Z365⟩,Z1156,(R u48 Z2025 48),Z3335⟩,⟨⟨Z554,(R Z4123 u126 126),Z554,Z554⟩,Z1342,Z2253,Z3644⟩,⟨Z703,(R Z1521 u32 32),Z2512,Z3837⟩,⟨(R u82 Z907 82),(R u98 Z1836 98),Z2768,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3963 u23 23),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z972 18),Z1886,Z2958⟩,⟨⟨(R u1 Z421 1),(R Z4046 u120 120),(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1231 u120 120),Z2088,Z3493⟩,⟨⟨Z613,(R Z4152 u126 126),Z613,Z613⟩,Z1394,(R (R Z2325 u111 111) u125 125),Z3721⟩,⟨Z752,(R u96 (R Z1653 u95 95) 96),(R (R Z2620 u55 55) u59 59),Z3880⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z3982 u23 23),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1032,(R u98 Z1943 98),Z2990⟩,⟨⟨Z472,Z4079,Z472,Z472⟩,Z1273,(R u34 Z2125 34),Z3574⟩,⟨Z633,(R Z1444 u124 124),Z2349,Z3763⟩,⟨(R u48 Z790 48),Z1752,Z2665,Z3906⟩⟩,⟨⟨⟨Z315,Z4007,Z315,Z315⟩,(R u18 Z1089 18),Z1997,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z529,(R Z4110 u120 120),Z529,Z529⟩,(R u18 Z1306 18),Z2185,Z3608⟩,⟨Z663,Z1490,(R u63 Z2401 63),Z3806⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1795 u67 67) u97 97),Z2745,Z3924⟩⟩,⟨⟨⟨Z382,(R Z4027 u23 23),Z382,Z382⟩,(R Z1176 u95 95),Z2041,Z3347⟩,⟨⟨(R Z562 u67 67),Z4128,(R Z562 u67 67),(R Z562 u67 67)⟩,Z1355,(R (R Z2272 u112 112) u124 124),Z3661⟩,⟨Z718,Z1532,(R Z2538 u97 97),Z3854⟩,⟨(R u82 Z914 82),(R u98 Z1840 98),Z2871,Z3944⟩⟩⟩,⟨⟨⟨⟨Z113,Z3969,Z113,Z113⟩,(R u18 Z985 18),(R (R Z1903 u69 69) u97 97),(R Z2962 u123 123)⟩,⟨⟨(R u65 Z437 65),Z4051,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1247,Z2094,Z3505⟩,⟨⟨Z617,(R Z4156 u124 124),Z617,Z617⟩,Z1403,Z2329,Z3735⟩,⟨(R Z772 u111 111),(R u34 (R u1 Z1669 1) 34),(R (R Z2641 u119 119) u123 123),Z3884⟩⟩,⟨⟨⟨Z262,Z3986,Z262,Z262⟩,Z1051,(R u98 Z1950 98),Z3086⟩,⟨⟨Z497,Z4091,Z497,Z497⟩,Z1282,(R u98 Z2145 98),Z3579⟩,⟨Z639,Z1450,(R (R Z2376 u112 112) u126 126),Z3774⟩,⟨Z805,Z1763,Z2673,Z3911⟩⟩,⟨⟨⟨Z335,Z4012,Z335,Z335⟩,(R u82 Z1109 82),(R (R Z2009 u111 111) u119 119),Z3318⟩,⟨⟨Z539,Z4114,Z539,Z539⟩,(R u82 Z1322 82),(R Z2196 u59 59),Z3620⟩,⟨(R Z670 u69 69),(R (R Z1497 u95 95) u125 125),(R u48 (R Z2457 u44 44) 48),Z3826⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1802 34),(R (R Z2752 u119 119) u125 125),Z3930⟩⟩,⟨⟨⟨Z391,(R Z4031 u23 23),Z391,Z391⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2063 u112 112) u120 120),Z3445⟩,⟨⟨(R Z587 u44 44),(R Z4132 u126 126),(R Z587 u44 44),(R Z587 u44 44)⟩,(R Z1365 u59 59),Z2283,Z3675⟩,⟨Z722,(R Z1551 u126 126),(R u34 (R u18 Z2557 18) 34),Z3861⟩,⟨Z937,Z1855,(R (R Z2881 u55 55) u64 64),Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3956,(R u1 Z10 1),(R u1 Z10 1)⟩,Z952,Z1867,Z2920⟩,⟨⟨Z402,Z4038,Z402,Z402⟩,(R u96 Z1210 96),Z2071,Z3463⟩,⟨⟨Z594,(R Z4145 u120 120),Z594,Z594⟩,Z1375,(R Z2302 u61 61),Z3697⟩,⟨Z729,(R u128 (R u96 Z1645 96) 128),(R u98 (R u82 Z2586 82) 98),Z3868⟩⟩,⟨⟨⟨Z184,Z3975,Z184,Z184⟩,(R u82 Z1007 82),(R u34 Z1916 34),Z2969⟩,⟨⟨(R u65 Z447 65),Z4058,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1260,Z2103,Z3525⟩,⟨⟨Z622,(R Z4161 u126 126),Z622,Z622⟩,(R u96 Z1421 96),Z2339,Z3745⟩,⟨Z777,(R u98 Z1737 98),Z2647,Z3897⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3996,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R Z1072 u69 69),Z1971,Z3194⟩,⟨⟨Z515,(R Z4101 u126 126),Z515,Z515⟩,Z1288,(R u98 Z2157 98),Z3591⟩,⟨Z648,(R Z1470 u61 61),(R u63 (R u48 Z2388 48) 63),Z3791⟩,⟨Z814,Z1769,Z2710,(R Z3916 u124 124)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z4017 u23 23),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u82 Z1120 82),(R u48 Z2019 48),Z3327⟩,⟨⟨Z548,(R Z4120 u120 120),Z548,Z548⟩,(R u82 Z1334 82),(R (R Z2219 u111 111) u123 123),Z3639⟩,⟨Z695,Z1510,Z2488,Z3831⟩,⟨(R u82 Z902 82),(R u98 Z1827 98),Z2761,Z3937⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R Z3960 u126 126),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,(R Z967 u67 67),Z1875,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z406,Z4043,Z406,Z406⟩,(R u96 Z1216 96),Z2080,Z3488⟩,⟨⟨Z607,(R Z4149 u124 124),Z607,Z607⟩,(R (R Z1390 u95 95) u123 123),Z2320,Z3716⟩,⟨Z749,(R u128 (R u96 Z1650 96) 128),(R (R Z2615 u55 55) u59 59),Z3876⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z3979 u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1011 82),(R u98 Z1937 98),Z2978⟩,⟨⟨Z455,Z4062,Z455,Z455⟩,Z1267,(R Z2114 u97 97),Z3559⟩,⟨⟨Z630,(R Z4165 u124 124),Z630,Z630⟩,Z1428,(R u48 Z2344 48),Z3760⟩,⟨(R u48 Z784 48),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2655,Z3901⟩⟩,⟨⟨⟨Z305,Z4004,Z305,Z305⟩,(R u18 Z1081 18),(R Z1983 u55 55),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z522,Z4107,Z522,Z522⟩,(R u18 Z1297 18),(R u98 Z2163 98),Z3601⟩,⟨Z656,Z1478,(R u63 Z2396 63),Z3801⟩,⟨(R u18 (R u1 Z833 1) 18),Z1780,(R (R Z2726 u55 55) u61 61),Z3921⟩⟩,⟨⟨⟨Z377,(R Z4023 u23 23),Z377,Z377⟩,Z1158,(R u48 Z2028 48),Z3337⟩,⟨⟨Z557,Z4125,Z557,Z557⟩,Z1346,Z2258,Z3647⟩,⟨Z705,(R u96 Z1527 96),Z2513,Z3840⟩,⟨(R u82 Z909 82),(R u98 Z1837 98),Z2778,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3964,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z974 18),Z1892,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u1 Z424 1),Z4047,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1235,Z2089,Z3495⟩,⟨⟨Z614,Z4153,Z614,Z614⟩,Z1397,(R (R Z2326 u111 111) u125 125),Z3722⟩,⟨Z755,(R u34 (R u1 Z1663 1) 34),Z2623,Z3881⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3983,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1043,(R u98 Z1944 98),Z3001⟩,⟨⟨Z486,Z4081,Z486,Z486⟩,Z1274,(R u34 Z2134 34),Z3575⟩,⟨Z634,Z1447,Z2354,Z3764⟩,⟨(R u48 Z792 48),Z1753,Z2666,Z3907⟩⟩,⟨⟨⟨Z318,Z4008,Z318,Z318⟩,(R u82 Z1103 82),(R (R Z2005 u111 111) u119 119),(R u63 Z3246 63)⟩,⟨⟨Z530,Z4111,Z530,Z530⟩,(R u18 Z1308 18),(R (R Z2191 u44 44) u59 59),Z3610⟩,⟨(R Z665 u69 69),(R Z1494 u95 95),(R u63 Z2402 63),Z3808⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1796 u67 67) u97 97),(R (R Z2747 u119 119) u125 125),Z3926⟩⟩,⟨⟨⟨Z385,(R Z4028 u23 23),Z385,Z385⟩,(R (R Z1177 u95 95) u119 119),Z2044,Z3385⟩,⟨⟨(R Z564 u67 67),(R Z4129 u120 120),(R Z564 u67 67),(R Z564 u67 67)⟩,Z1358,(R (R Z2274 u112 112) u124 124),Z3665⟩,⟨Z719,Z1534,(R Z2539 u97 97),Z3858⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1841 98),Z2872,Z3945⟩⟩⟩,⟨⟨⟨⟨Z146,Z3970,Z146,Z146⟩,(R u82 Z997 82),(R (R Z1904 u69 69) u97 97),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z440 65),Z4053,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1248,Z2096,Z3506⟩,⟨⟨Z618,(R Z4157 u126 126),Z618,Z618⟩,Z1404,(R u48 Z2330 48),Z3737⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1720 34),(R (R Z2642 u119 119) u123 123),Z3885⟩⟩,⟨⟨⟨Z287,Z3991,Z287,Z287⟩,Z1053,Z1958,(R (R (R Z3092 u44 44) u59 59) u64 64)⟩,⟨⟨Z498,Z4093,Z498,Z498⟩,Z1283,(R u98 Z2148 98),Z3582⟩,⟨Z643,Z1453,(R (R Z2378 u112 112) u126 126),Z3784⟩,⟨(R u96 Z806 96),Z1764,(R Z2697 u124 124),Z3912⟩⟩,⟨⟨⟨Z336,(R Z4013 u124 124),Z336,Z336⟩,(R u82 Z1113 82),(R (R Z2010 u111 111) u119 119),Z3319⟩,⟨⟨Z541,Z4116,Z541,Z541⟩,(R u82 Z1323 82),Z2198,Z3632⟩,⟨Z671,(R (R Z1499 u95 95) u125 125),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3827⟩,⟨(R u18 Z885 18),(R u34 Z1811 34),Z2753,Z3933⟩⟩,⟨⟨⟨Z395,(R (R Z4032 u23 23) u124 124),Z395,Z395⟩,Z1182,Z2064,Z3446⟩,⟨⟨(R Z588 u44 44),Z4141,(R Z588 u44 44),(R Z588 u44 44)⟩,(R Z1366 u59 59),Z2294,Z3680⟩,⟨Z723,(R u63 Z1566 63),(R u34 (R u18 Z2560 18) 34),Z3862⟩,⟨(R Z938 u23 23),Z1856,(R (R Z2883 u55 55) u64 64),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3957 u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,Z961,Z1868,Z2922⟩,⟨⟨Z403,Z4039,Z403,Z403⟩,Z1211,Z2074,Z3464⟩,⟨⟨Z599,(R Z4146 u120 120),Z599,Z599⟩,Z1381,Z2307,Z3703⟩,⟨Z735,(R u96 Z1646 96),(R u98 (R u82 Z2587 82) 98),Z3873⟩⟩,⟨⟨⟨Z185,Z3976,Z185,Z185⟩,(R u82 Z1008 82),Z1929,Z2971⟩,⟨⟨(R u65 Z449 65),Z4059,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1262,Z2106,Z3546⟩,⟨⟨Z625,(R Z4162 u120 120),Z625,Z625⟩,Z1423,(R u48 Z2341 48),Z3756⟩,⟨Z778,(R u98 Z1739 98),Z2652,Z3898⟩⟩,⟨⟨⟨Z300,Z3997,Z300,Z300⟩,(R Z1074 u69 69),(R Z1979 u55 55),Z3195⟩,⟨⟨Z518,Z4103,Z518,Z518⟩,(R u18 Z1290 18),(R u98 Z2158 98),Z3594⟩,⟨Z650,(R Z1471 u61 61),(R u63 (R u48 Z2390 48) 63),Z3794⟩,⟨(R u96 Z815 96),Z1770,(R (R Z2721 u55 55) u61 61),(R Z3917 u126 126)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z4018 u23 23),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u82 Z1121 82),(R u48 Z2020 48),Z3328⟩,⟨⟨Z550,Z4121,Z550,Z550⟩,Z1337,(R (R Z2221 u111 111) u123 123),Z3641⟩,⟨Z697,Z1519,Z2499,Z3833⟩,⟨(R u82 Z903 82),(R u98 Z1828 98),Z2762,(R Z3938 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3961,(R u1 Z99 1),(R u1 Z99 1)⟩,Z970,Z1880,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z417 1),Z4044,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u96 Z1222 96),Z2083,Z3489⟩,⟨⟨Z611,(R Z4150 u124 124),Z611,Z611⟩,(R (R Z1392 u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3718⟩,⟨Z750,(R u128 (R u96 Z1651 96) 128),(R (R Z2616 u55 55) u59 59),Z3877⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3980 u126 126),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1012 82),(R u98 Z1938 98),Z2984⟩,⟨⟨Z460,(R Z4063 u124 124),Z460,Z460⟩,Z1268,(R Z2115 u97 97),Z3560⟩,⟨⟨Z631,(R Z4166 u126 126),Z631,Z631⟩,(R u96 Z1432 96),(R u48 Z2345 48),Z3761⟩,⟨(R u48 Z786 48),Z1746,Z2656,Z3902⟩⟩,⟨⟨⟨Z307,Z4005,Z307,Z307⟩,(R u18 Z1083 18),(R Z1984 u55 55),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z524,Z4108,Z524,Z524⟩,(R u18 Z1299 18),Z2166,Z3602⟩,⟨Z657,Z1479,(R u63 Z2398 63),Z3803⟩,⟨(R u18 (R u1 Z836 1) 18),Z1789,Z2732,(R Z3922 u23 23)⟩⟩,⟨⟨⟨Z378,(R Z4024 u23 23),Z378,Z378⟩,Z1161,(R u48 Z2029 48),Z3339⟩,⟨⟨(R Z559 u67 67),Z4126,(R Z559 u67 67),(R Z559 u67 67)⟩,Z1347,(R (R Z2270 u112 112) u124 124),Z3651⟩,⟨Z714,(R u96 Z1528 96),Z2525,Z3848⟩,⟨(R u82 Z910 82),(R u98 Z1838 98),Z2789,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3965,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z981 18),(R (R Z1900 u69 69) u97 97),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z426 1),(R Z4048 u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1236,Z2091,Z3496⟩,⟨⟨Z615,(R Z4154 u120 120),Z615,Z615⟩,Z1398,(R Z2327 u125 125),Z3724⟩,⟨Z761,(R u34 (R u1 Z1666 1) 34),Z2630,Z3882⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3984,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1044 u23 23),(R u98 Z1948 98),(R (R Z3013 u124 124) u126 126)⟩,⟨⟨Z489,Z4083,Z489,Z489⟩,Z1277,(R u34 Z2137 34),Z3577⟩,⟨Z637,Z1448,Z2362,Z3765⟩,⟨(R u48 Z795 48),Z1754,Z2670,Z3908⟩⟩,⟨⟨⟨(R Z323 u23 23),(R Z4009 u120 120),(R Z323 u23 23),(R Z323 u23 23)⟩,(R u82 Z1107 82),(R Z2006 u111 111),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z531,(R Z4112 u124 124),Z531,Z531⟩,(R u82 Z1316 82),(R (R Z2193 u44 44) u59 59),Z3612⟩,⟨(R Z666 u69 69),(R (R Z1495 u95 95) u125 125),(R u48 Z2450 48),Z3817⟩,⟨(R u82 (R u65 Z862 65) 82),Z1799,(R (R Z2748 u119 119) u125 125),Z3928⟩⟩,⟨⟨⟨Z386,(R Z4029 u23 23),Z386,Z386⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2061 u112 112) u120 120),Z3399⟩,⟨⟨Z565,Z4130,Z565,Z565⟩,(R Z1363 u59 59),(R (R Z2275 u112 112) u124 124),Z3670⟩,⟨Z720,(R u96 Z1538 96),Z2541,Z3859⟩,⟨Z917,Z1852,Z2878,Z3947⟩⟩⟩,⟨⟨⟨⟨Z158,Z3971,Z158,Z158⟩,(R u82 Z998 82),Z1905,Z2965⟩,⟨⟨(R u65 Z441 65),Z4054,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1251,Z2097,Z3517⟩,⟨⟨Z619,(R Z4158 u120 120),Z619,Z619⟩,Z1410,(R u48 Z2331 48),Z3738⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),(R Z2643 u119 119),Z3886⟩⟩,⟨⟨⟨Z288,Z3993,Z288,Z288⟩,Z1058,Z1959,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R Z509 u66 66),(R Z4095 u120 120),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1285,(R u98 Z2151 98),Z3586⟩,⟨Z644,Z1455,(R (R Z2379 u112 112) u126 126),Z3786⟩,⟨Z808,Z1765,(R (R Z2699 u120 120) u124 124),Z3913⟩⟩,⟨⟨⟨Z346,(R Z4014 u124 124),Z346,Z346⟩,(R u82 Z1114 82),Z2011,Z3321⟩,⟨⟨Z542,Z4117,Z542,Z542⟩,(R u82 Z1325 82),Z2205,Z3633⟩,⟨Z674,Z1500,(R (R u48 Z2459 48) u64 64),Z3828⟩,⟨(R u18 Z894 18),(R u34 Z1815 34),Z2755,Z3934⟩⟩,⟨⟨⟨Z398,(R (R Z4033 u23 23) u126 126),Z398,Z398⟩,Z1198,Z2065,Z3458⟩,⟨⟨(R Z590 u44 44),Z4142,(R Z590 u44 44),(R Z590 u44 44)⟩,(R Z1367 u59 59),(R Z2297 u61 61),Z3682⟩,⟨Z724,(R u63 Z1569 63),(R u34 (R u18 Z2561 18) 34),Z3863⟩,⟨(R Z940 u23 23),Z1860,(R (R Z2884 u55 55) u64 64),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3958,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z964 u67 67),Z1872,Z2932⟩,⟨⟨Z404,Z4040,Z404,Z404⟩,(R u96 Z1213 96),Z2076,Z3465⟩,⟨⟨Z601,Z4147,Z601,Z601⟩,(R Z1388 u95 95),Z2309,Z3706⟩,⟨Z747,(R u128 (R u96 Z1647 96) 128),Z2594,Z3874⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z3977 u120 120),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u82 Z1009 82),(R u98 Z1932 98),Z2972⟩,⟨⟨(R u65 Z450 65),Z4060,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1264,Z2109,Z3551⟩,⟨⟨Z627,(R (R Z4163 u120 120) u124 124),Z627,Z627⟩,(R u96 Z1425 96),(R u48 Z2342 48),Z3758⟩,⟨(R u48 Z781 48),(R u98 Z1740 98),Z2653,Z3899⟩⟩,⟨⟨⟨Z302,Z3998,Z302,Z302⟩,Z1076,Z1980,Z3196⟩,⟨⟨Z519,Z4104,Z519,Z519⟩,(R u18 Z1293 18),(R u98 Z2160 98),Z3595⟩,⟨Z651,(R Z1472 u61 61),(R u63 (R u48 Z2392 48) 63),Z3799⟩,⟨(R u96 Z817 96),Z1777,(R (R Z2722 u55 55) u61 61),Z3918⟩⟩,⟨⟨⟨Z353,(R Z4020 u23 23),Z353,Z353⟩,Z1126,Z2021,Z3333⟩,⟨⟨Z551,(R Z4122 u124 124),Z551,Z551⟩,Z1341,(R (R Z2222 u111 111) u123 123),Z3642⟩,⟨Z702,Z1520,Z2511,Z3835⟩,⟨(R u82 Z906 82),(R u98 Z1829 98),Z2767,(R Z3939 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3962,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z971 18),Z1881,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z420 1),Z4045,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u96 Z1225 96),Z2086,Z3491⟩,⟨⟨Z612,(R Z4151 u126 126),Z612,Z612⟩,(R (R Z1393 u95 95) u123 123),(R Z2324 u111 111),Z3719⟩,⟨Z751,(R u128 (R u96 Z1652 96) 128),(R (R Z2619 u55 55) u59 59),Z3878⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3981 u23 23),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1023,(R u98 Z1942 98),Z2989⟩,⟨⟨Z471,(R Z4064 u126 126),Z471,Z471⟩,Z1271,(R u34 Z2122 34),Z3572⟩,⟨⟨Z632,(R (R Z4167 u124 124) u126 126),Z632,Z632⟩,(R u96 Z1437 96),Z2348,Z3762⟩,⟨Z788,Z1751,Z2664,Z3904⟩⟩,⟨⟨⟨Z309,Z4006,Z309,Z309⟩,(R u18 Z1087 18),Z1985,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z525,Z4109,Z525,Z525⟩,(R u18 Z1303 18),Z2170,Z3603⟩,⟨Z660,Z1481,(R u63 Z2399 63),Z3805⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1794 u67 67) u97 97),Z2736,Z3923⟩⟩,⟨⟨⟨Z380,(R Z4026 u23 23),Z380,Z380⟩,Z1167,(R u48 Z2031 48),Z3341⟩,⟨⟨(R Z560 u67 67),Z4127,(R Z560 u67 67),(R Z560 u67 67)⟩,Z1349,(R Z2271 u112 112),Z3654⟩,⟨Z717,(R u96 Z1529 96),(R Z2537 u97 97),Z3849⟩,⟨(R u82 Z912 82),(R u98 Z1839 98),(R (R Z2805 u120 120) u126 126),(R Z3943 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3967,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z983 18),(R (R Z1901 u69 69) u97 97),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z434 65),(R Z4049 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1242,Z2093,Z3500⟩,⟨⟨Z616,Z4155,Z616,Z616⟩,Z1402,(R (R Z2328 u111 111) u125 125),Z3733⟩,⟨(R Z771 u95 95),(R u34 (R u1 Z1668 1) 34),Z2636,Z3883⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3985,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1046 u23 23),(R u98 Z1949 98),(R (R Z3017 u124 124) u126 126)⟩,⟨⟨Z491,Z4088,Z491,Z491⟩,Z1280,(R Z2140 u44 44),Z3578⟩,⟨Z638,Z1449,Z2364,Z3773⟩,⟨Z804,Z1756,Z2671,Z3910⟩⟩,⟨⟨⟨Z334,(R Z4010 u120 120),Z334,Z334⟩,(R u82 Z1108 82),(R (R Z2008 u111 111) u119 119),Z3317⟩,⟨⟨Z532,(R Z4113 u126 126),Z532,Z532⟩,(R u82 Z1319 82),(R (R Z2195 u44 44) u59 59),Z3613⟩,⟨(R Z669 u69 69),(R (R Z1496 u95 95) u125 125),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3823⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1800 34),(R (R Z2750 u119 119) u125 125),Z3929⟩⟩,⟨⟨⟨Z388,(R (R Z4030 u23 23) u120 120),Z388,Z388⟩,(R (R Z1180 u95 95) u119 119),(R (R Z2062 u112 112) u120 120),Z3439⟩,⟨⟨Z571,(R Z4131 u124 124),Z571,Z571⟩,(R Z1364 u59 59),Z2276,Z3672⟩,⟨Z721,(R u96 Z1540 96),(R u34 (R u18 Z2551 18) 34),Z3860⟩,⟨Z926,Z1854,(R (R Z2880 u55 55) u64 64),Z3949⟩⟩⟩,⟨⟨⟨⟨Z159,Z3973,Z159,Z159⟩,(R u82 Z999 82),(R u34 Z1906 34),Z2966⟩,⟨⟨(R u65 Z443 65),Z4055,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1256,Z2100,Z3521⟩,⟨⟨Z620,Z4159,Z620,Z620⟩,Z1414,(R u48 Z2332 48),Z3739⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1735 98),(R (R Z2645 u119 119) u123 123),Z3895⟩⟩,⟨⟨⟨Z293,Z3994,Z293,Z293⟩,Z1064,Z1962,(R (R (R Z3094 u44 44) u59 59) u64 64)⟩,⟨⟨(R Z510 u66 66),Z4097,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1286,(R u98 Z2152 98),Z3587⟩,⟨Z645,Z1464,(R (R Z2381 u112 112) u126 126),Z3787⟩,⟨(R u96 Z809 96),Z1766,Z2700,(R Z3914 u120 120)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z4015 u126 126),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R u82 Z1115 82),(R u48 Z2013 48),Z3323⟩,⟨⟨Z544,Z4118,Z544,Z544⟩,(R u82 Z1329 82),Z2211,Z3635⟩,⟨Z677,Z1507,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3829⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1824 u44 44),Z2756,Z3935⟩⟩,⟨⟨⟨Z399,Z4034,Z399,Z399⟩,Z1201,Z2067,Z3460⟩,⟨⟨(R Z591 u44 44),Z4143,(R Z591 u44 44),(R Z591 u44 44)⟩,Z1369,(R Z2299 u61 61),Z3684⟩,⟨Z725,(R u63 Z1572 63),(R u98 (R u82 Z2577 82) 98),Z3864⟩,⟨Z948,Z1862,(R Z2885 u64 64),Z3954⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
