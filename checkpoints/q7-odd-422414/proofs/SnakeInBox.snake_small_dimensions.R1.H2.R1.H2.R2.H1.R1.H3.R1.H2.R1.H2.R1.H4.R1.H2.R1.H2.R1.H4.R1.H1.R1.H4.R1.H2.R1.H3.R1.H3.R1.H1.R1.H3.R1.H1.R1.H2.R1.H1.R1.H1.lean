import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2084689 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 113259898847256) (lf 155655) (lf 155655)) (lf 123705863938201) (lf 56630687883271) (lf 15168258218)) (node (node (lf 95117487743115) (lf 131955757547606) (lf 95117487743115) (lf 95117487743115)) (lf 11745452171) (lf 114912858300559) (lf 2039929)) (node (lf 1812127763) (lf 11289920815357093109778) (lf 1761367) (lf 3359007)) (node (lf 119309428072601) (lf 136901614280857) (lf 1761487) (lf 3539287))) (node (node (node (lf 11208302727) (lf 136349911810076) (lf 11208302727) (lf 11208302727)) (lf 56628540137479) (lf 7047028807) (lf 1135039063399170220)) (node (node (lf 43432789794823) (lf 136354877866086) (lf 43432789794823) (lf 43432789794823)) (lf 12685025453) (lf 53331750363153) (lf 1024059)) (node (lf 86321931657363) (lf 7852171315) (lf 53332287348821) (lf 3244331)) (node (lf 102814874558611) (lf 103916399648939) (lf 1013430876934635680) (lf 3506535))) (node (node (node (lf 110512261111943) (lf 123156980039726) (lf 110512261111943) (lf 110512261111943)) (lf 1035927981128999046) (lf 181424519471114) (lf 1990771)) (node (lf 113811198697607) (lf 96768768688294) (lf 8265082710607389065360) (lf 139104597410012)) (node (lf 47830836371463) (lf 31339772698647) (lf 136903762043033) (lf 3522871)) (node (lf 88521223397525) (lf 4094009373) (lf 1044962122311188646) (lf 3342709))) (node (node (node (lf 5033517067) (lf 126456320278586) (lf 5033517067) (lf 5033517067)) (lf 15637815465) (lf 13758980237) (lf 13724918087124272185396)) (node (lf 114908697043081) (lf 97318524493969) (lf 5973385299) (lf 3547567)) (node (lf 7896026205551489900690) (lf 3825655861) (lf 68725987057693) (lf 3342661)) (node (lf 1302559) (lf 21475328056) (lf 136905372803273) (lf 86871082516496)))) (node (node (node (node (lf 1204363) (lf 126454038577176) (lf 1204363) (lf 1204363)) (lf 1008894837821505680) (lf 113812943986823) (lf 1639371844329504812)) (node (node (lf 112710479126669) (lf 1884262) (lf 112710479126669) (lf 112710479126669)) (lf 4094009387) (lf 13893165199) (lf 1693419988130136120)) (node (lf 5570453523) (lf 133603213615283) (lf 1540278906820018198) (lf 3490079)) (node (lf 7969822186296669536392) (lf 1116994424628740248) (lf 1843297) (lf 3375457))) (node (node (node (lf 13355835527) (lf 113260301500446) (lf 13355835527) (lf 13355835527)) (lf 96218610196615) (lf 14027399367) (lf 1657386792527921232)) (node (node (lf 96216999387275) (lf 138554572243056) (lf 96216999387275) (lf 96216999387275)) (lf 15906349229) (lf 132505178595529) (lf 8389566573)) (node (lf 117108525703317) (lf 12416622771) (lf 53332287348761) (lf 3408175)) (node (lf 711654513434574986) (lf 103366643826858) (lf 16242229475) (lf 3342697))) (node (node (node (lf 110512261243017) (lf 113261912113206) (lf 110512261243017) (lf 110512261243017)) (lf 3825541159) (lf 113263389532298) (lf 7718199347)) (node (lf 7600842263877932630150) (lf 1450033) (lf 8855446076609772716176) (lf 3162371)) (node (lf 118207768879251) (lf 1396146674501828630) (lf 136904298930377) (lf 3350935)) (node (lf 121506572230805) (lf 103916399665309) (lf 66528037642343) (lf 3449251))) (node (node (node (lf 13624254603) (lf 138550948364346) (lf 13624254603) (lf 13624254603)) (lf 8560118009301034123400) (lf 15906611405) (lf 136905641320629)) (node (lf 114909770817673) (lf 132503030800529) (lf 7852433429) (lf 3293453)) (node (lf 10330573028832560988180) (lf 66524279136281) (lf 139103322218701) (lf 3342667)) (node (lf 88521357615255) (lf 178126521466952) (lf 1117024664621465768) (lf 113259361976336)))) (node (node (node (node (lf 4764803079) (lf 100066027552796) (lf 4764803079) (lf 4764803079)) (lf 1417385) (lf 127007486173319) (lf 16175177901)) (node (node (lf 1171471) (lf 2064508) (lf 1171471) (lf 1171471)) (lf 7315267629) (lf 62127843434573) (lf 136905641107641)) (node (lf 14161191059) (lf 133602945163411) (lf 14564384967) (lf 3227941)) (node (lf 17044376608787) (lf 4094124083) (lf 193520556802128) (lf 3514795))) (node (node (node (lf 7305658333200028598407) (lf 126454441230366) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 127004935774343) (lf 14564335817) (lf 132507057856721)) (node (lf 113809185431687) (lf 26941189316623) (lf 132505178595473) (lf 8389500989)) (node (lf 17044108140563) (lf 12685090997) (lf 66526963769417) (lf 3522863)) (node (lf 1286173) (lf 102816283967642) (lf 1612345848116068390) (lf 3285391))) (node (node (node (lf 1138699) (lf 126456051843126) (lf 1138699) (lf 1138699)) (lf 3825541129) (lf 6241787981) (lf 133605898215603)) (node (lf 1187857) (lf 7583703087) (lf 63227757748243) (lf 3260675)) (node (lf 118207768879239) (lf 101717107957911) (lf 9150593986187843240136) (lf 3506497)) (node (lf 121508719763613) (lf 139100906021021) (lf 13282196222757367775272) (lf 3187075))) (node (node (node (lf 11476885643) (lf 126457662455886) (lf 11476885643) (lf 11476885643)) (lf 102816082665643) (lf 1695823) (lf 139104933028053)) (node (lf 7674638247921714299016) (lf 1080961229026295952) (lf 14295916693) (lf 3375385)) (node (lf 119307817394327) (lf 8120639529) (lf 139103053652125) (lf 3490127)) (node (lf 87421577519247) (lf 14228750536) (lf 15906660555) (lf 126453501706256)))) (node (node (node (node (lf 4764917767) (lf 1277980) (lf 4764917767) (lf 4764917767)) (lf 1368103) (lf 1035945575462789254) (lf 139104396091597)) (node (node (lf 43433863553039) (lf 136354475212896) (lf 43433863553039) (lf 43433863553039)) (lf 11879686315) (lf 62127843434513) (lf 136905573990584)) (node (lf 12013756563) (lf 1089973376486105234) (lf 14430134423) (lf 3211559)) (node (lf 32437673615371) (lf 3959840811) (lf 15101304993) (lf 3342691))) (node (node (node (lf 92918464454791) (lf 138549069316126) (lf 92918464454791) (lf 92918464454791)) (lf 127005875298439) (lf 14564270217) (lf 132506990739664)) (node (lf 113810124955787) (lf 1360113478899384334) (lf 132506252353737) (lf 139104664527069)) (node (lf 47832447000599) (lf 16443220149) (lf 119311441764505) (lf 3359031)) (node (lf 51131384569883) (lf 4094124061) (lf 128108608413863) (lf 3482023))) (node (node (node (lf 2885804043) (lf 138550679928886) (lf 2885804043) (lf 2885804043)) (lf 11342766217) (lf 7315496973) (lf 133605831098546)) (node (lf 114908697059469) (lf 7583703081) (lf 133605092909203) (lf 3350935)) (node (lf 100615985488007) (lf 101167352135830) (lf 68725987057749) (lf 3195205)) (node (lf 8117414157133615939732) (lf 1135011022429913260) (lf 132506789404841) (lf 3391869))) (node (node (node (lf 1155085) (lf 138552290541646) (lf 1155085) (lf 1155085)) (lf 12550774955) (lf 1504246261309030414) (lf 1135043461982863540)) (node (lf 1204243) (lf 30240126951443) (lf 16443482325) (lf 3244315)) (node (lf 101715094446217) (lf 136901614297269) (lf 1135030266232406172) (lf 3342675)) (node (lf 720663361889681550) (lf 56630687899719) (lf 15839543498) (lf 138548129792016))))) (node (node (node (node (node (lf 141838208024582) (lf 117657945423896) (lf 141838208024582) (lf 141838208024582)) (lf 123705863938193) (lf 12027736546106405347334) (lf 1941613)) (node (node (lf 95118293049483) (lf 136353804124246) (lf 95118293049483) (lf 95118293049483)) (lf 12550758539) (lf 14027448519) (lf 66527500640313)) (node (lf 5570224147) (lf 102816619602099) (lf 1540279456911474758) (lf 3408159)) (node (lf 6789122479188201341064) (lf 136901614182553) (lf 1761439) (lf 3277145))) (node (node (node (lf 13355786375) (lf 138548935098396) (lf 13355786375) (lf 13355786375)) (lf 10847144907794660253702) (lf 7047094345) (lf 1974385)) (node (node (lf 43433863667727) (lf 138553901154406) (lf 43433863667727) (lf 43433863667727)) (lf 11879686285) (lf 62128917192721) (lf 942139)) (node (lf 99516071190675) (lf 4094107701) (lf 66526426882133) (lf 3309867)) (node (lf 102814874558603) (lf 103916399648923) (lf 1859683) (lf 3539303))) (node (node (node (lf 92919001391241) (lf 131953073193006) (lf 92919001391241) (lf 92919001391241)) (lf 1035927981531652230) (lf 13893214411) (lf 7852679219)) (node (lf 113811198828687) (lf 96768768688270) (lf 8855378520966094717072) (lf 139104597409980)) (node (lf 47832447049751) (lf 30239992635415) (lf 136904298930389) (lf 3211577)) (node (lf 103914654638235) (lf 8389107757) (lf 127558852591782) (lf 3252619))) (node (node (node (lf 9597722763) (lf 131953878499386) (lf 9597722763) (lf 9597722763)) (lf 12416524425) (lf 14832771277) (lf 13724936101522781667380)) (node (lf 114909770817677) (lf 132503030849705) (lf 6241820755) (lf 3383707)) (node (lf 7896026205551489900678) (lf 3825655849) (lf 12839492372788570325020) (lf 3211591)) (node (lf 157232243359766) (lf 21475328048) (lf 136905372803241) (lf 95667175669776)))) (node (node (node (node (lf 9799024774) (lf 131951596797976) (lf 9799024774) (lf 9799024774)) (lf 1008894837821472912) (lf 127008023060679) (lf 1639378441399271468)) (node (node (lf 112711552966797) (lf 1966192) (lf 112711552966797) (lf 112711552966797)) (lf 7315234859) (lf 936862535504150670) (lf 1693419987324829752)) (node (lf 10134659219) (lf 133602810945683) (lf 14564384979) (lf 3522847)) (node (lf 7969822190145161576584) (lf 1116994424628641944) (lf 53332555800657) (lf 3440993))) (node (node (node (lf 11208417415) (lf 117658348077086) (lf 11208417415) (lf 11208417415)) (lf 127005338443943) (lf 14564270279) (lf 1657386792527921200)) (node (node (lf 113809185431691) (lf 136355683172466) (lf 113809185431691) (lf 113809185431691)) (lf 15906218125) (lf 114912858284177) (lf 8389566557)) (node (lf 954862087250813074) (lf 12685058227) (lf 66526426882121) (lf 3440943)) (node (lf 837756402579759250) (lf 103366643826842) (lf 1892455) (lf 3244397))) (node (node (node (lf 756688309946753158) (lf 117659958689846) (lf 756688309946753158) (lf 756688309946753158)) (lf 7046766631) (lf 1679437) (lf 134706483716307)) (node (lf 7600842271574581174410) (lf 3288719405) (lf 1728595) (lf 3187075)) (node (lf 87421443301511) (lf 1396146674501730326) (lf 123709622395033) (lf 3375425)) (node (lf 103914386186381) (lf 139100906021045) (lf 66528037642313) (lf 3473785))) (node (node (node (lf 10403045515) (lf 117661569302606) (lf 10403045515) (lf 10403045515)) (lf 1400875) (lf 14832738445) (lf 139104664576213)) (node (lf 114910844690577) (lf 797232803100295312) (lf 14564368595) (lf 3244303)) (node (lf 10330573028832560988168) (lf 3825639449) (lf 123709890863261) (lf 3359055)) (node (lf 10805829787) (lf 1679561) (lf 1080992019110232232) (lf 117657408552976)))) (node (node (node (node (lf 1543626759) (lf 102265050841116) (lf 1543626759) (lf 1543626759)) (lf 1482921) (lf 127008023044231) (lf 16980484301)) (node (node (lf 17043571204107) (lf 126458870415456) (lf 17043571204107) (lf 17043571204107)) (lf 4094009357) (lf 53331750412361) (lf 136904835801273)) (node (lf 10403111059) (lf 133603213598867) (lf 14564384919) (lf 3260709)) (node (lf 17044376608779) (lf 33539064422427) (lf 193520556769360) (lf 3539297))) (node (node (node (lf 1122313) (lf 131951999451166) (lf 1122313) (lf 1122313)) (lf 100617059360903) (lf 15638077641) (lf 132507057856689)) (node (lf 96217938927759) (lf 11142049619144025096206) (lf 132506252353741) (lf 8389369917)) (node (lf 17044108140551) (lf 12416622741) (lf 66526963769369) (lf 3277107)) (node (lf 33537051025429) (lf 1548349) (lf 1612345298024710182) (lf 3375473))) (node (node (node (lf 1006739467) (lf 131953610063926) (lf 1006739467) (lf 1006739467)) (lf 7046897705) (lf 7315529805) (lf 134156727894226)) (node (lf 10035244958226898321416) (lf 62125695688721) (lf 1522279351851835410) (lf 3285391)) (node (lf 118209782161559) (lf 100617327796375) (lf 8265118743802991411352) (lf 3522881)) (node (lf 121508719730837) (lf 139100905971869) (lf 13282196226605859799080) (lf 3219847))) (node (node (node (lf 13624369291) (lf 131955220676686) (lf 13624369291) (lf 13624369291)) (lf 96218878664843) (lf 44535523106831) (lf 139104933028021)) (node (lf 7674638256168252850316) (lf 1080961228892078224) (lf 14832836821) (lf 3424537)) (node (lf 101715094462601) (lf 8120639513) (lf 1135030266232471756) (lf 3539279)) (node (lf 10671579287) (lf 1630279) (lf 15906660523) (lf 131951059927056)))) (node (node (node (node (lf 4765048839) (lf 123155772080156) (lf 4765048839) (lf 4765048839)) (lf 30239724216359) (lf 1035945575865442438) (lf 139104396091565)) (node (node (lf 25840603750411) (lf 138553498501216) (lf 25840603750411) (lf 25840603750411)) (lf 12684992683) (lf 62128917192781) (lf 136904768684216)) (node (lf 14161240211) (lf 1482805) (lf 14430036119) (lf 3309863)) (node (lf 10404224881745549475850) (lf 3959840795) (lf 15101272273) (lf 3359079))) (node (node (node (lf 110510650499207) (lf 100067235512366) (lf 110510650499207) (lf 110510650499207)) (lf 819750800968704134) (lf 15638012041) (lf 132506990739632)) (node (lf 113811198697611) (lf 1360112928808026126) (lf 123709085524113) (lf 139104664527037)) (node (lf 30238650327059) (lf 16443154581) (lf 136904298930391) (lf 3424567)) (node (lf 10478020865789331144716) (lf 8389107771) (lf 127008828350631) (lf 3506545))) (node (node (node (lf 5033287691) (lf 113262180548666) (lf 5033287691) (lf 5033287691)) (lf 15637749927) (lf 14027432139) (lf 2007157)) (node (lf 88520417992841) (lf 7583703057) (lf 117661972979858) (lf 3449251)) (node (lf 118209782145159) (lf 101167352037526) (lf 53332555767837) (lf 3227973)) (node (lf 8117414157133615939724) (lf 1135011022027194524) (lf 136904835915977) (lf 3416479))) (node (node (node (lf 9887797121270329483274) (lf 1753174) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 11611234443) (lf 1504245711217672206) (lf 1117027414004367540)) (node (lf 1543675923) (lf 63225610018867) (lf 14832803989) (lf 3326235)) (node (lf 119307280490633) (lf 101717107875993) (lf 1843415) (lf 3359063)) (node (lf 88521357631641) (lf 56630687948871) (lf 15839543466) (lf 86871619387416))))) (node (node (node (node (node (lf 1138823) (lf 1245208) (lf 1138823) (lf 1138823)) (lf 123705863905425) (lf 12027736550504451858438) (lf 68727060930637)) (node (node (lf 112710479093899) (lf 138552827412566) (lf 112710479093899) (lf 112710479093899)) (lf 837765199746654346) (lf 14027448463) (lf 1693419988130267224)) (node (lf 3422773267) (lf 133602945179827) (lf 1540279456911474710) (lf 3440927)) (node (lf 7969714099905612644488) (lf 833265998702641304) (lf 1695903) (lf 3244381))) (node (node (node (lf 10134610055) (lf 100066161770526) (lf 10134610055) (lf 10134610055)) (lf 10847144912192706764806) (lf 7047159881) (lf 62129722499121)) (node (node (lf 81605370723237347941498886) (lf 133057014022256) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 15906250925) (lf 132505178595533) (lf 207816020082746)) (node (lf 99516339626131) (lf 7852204085) (lf 53332287348809) (lf 3326251)) (node (lf 102815008776339) (lf 103916399583387) (lf 23757471843) (lf 3211625))) (node (node (node (lf 110511187435657) (lf 138550143057966) (lf 110511187435657) (lf 110511187435657)) (lf 1384489) (lf 13758980235) (lf 64329148424243)) (node (lf 6420178585566483398790) (lf 96768768655502) (lf 8855446076609906966672) (lf 139104597278908)) (node (lf 87421443301523) (lf 11437233557518980268054) (lf 123709622493337) (lf 3391803)) (node (lf 121506840682651) (lf 8389107741) (lf 127008761233574) (lf 3375481))) (node (node (node (lf 10403029131) (lf 133053390143546) (lf 10403029131) (lf 10403029131)) (lf 15637881001) (lf 15906513101) (lf 139104933028083)) (node (lf 114910844559501) (lf 132503030849681) (lf 6241853525) (lf 3211529)) (node (lf 7896026205551422750854) (lf 3825655833) (lf 139103322218709) (lf 3342663)) (node (lf 157232243359758) (lf 21475295280) (lf 132506789159081) (lf 100065222246416)))) (node (node (node (node (lf 1105927) (lf 136349643374616) (lf 1105927) (lf 1105927)) (lf 368681) (lf 118210990497927) (lf 16980517101)) (node (node (lf 918828891648401546) (lf 1982578) (lf 918828891648401546) (lf 918828891648401546)) (lf 4094042157) (lf 1712209) (lf 136905641238745)) (node (lf 10403094675) (lf 102816619585683) (lf 119311441748167) (lf 3178789)) (node (lf 7969822190145161560200) (lf 1116994424494424216) (lf 1585320401323098192) (lf 3473761))) (node (node (node (lf 13355901063) (lf 1294366) (lf 13355901063) (lf 13355901063)) (lf 100616656707719) (lf 15638012103) (lf 1657386792527724592)) (node (node (lf 87420906365063) (lf 138554706460786) (lf 87420906365063) (lf 87420906365063)) (lf 8707709976289488486540) (lf 132506252353743) (lf 8389566525)) (node (lf 954862087519248530) (lf 12148170901) (lf 66526426882073) (lf 3457327)) (node (lf 837756402579759242) (lf 103366643761306) (lf 1612345848116297798) (lf 3309933))) (node (node (node (lf 900812294115631238) (lf 1490998) (lf 900812294115631238) (lf 900812294115631238)) (lf 3825606697) (lf 6241755211) (lf 134706483716275)) (node (lf 7600842271574581174406) (lf 3288719401) (lf 63227757764691) (lf 3195139)) (node (lf 100615985504407) (lf 1396146124410372118) (lf 136904298930329) (lf 3440961)) (node (lf 121506572230797) (lf 103916399599773) (lf 66528037642281) (lf 3506553))) (node (node (node (lf 11476787339) (lf 1687630) (lf 11476787339) (lf 11476787339)) (lf 32438747488267) (lf 15906480269) (lf 139104664576181)) (node (lf 6493974569610265067656) (lf 1080961229026328744) (lf 14832804051) (lf 3457297)) (node (lf 119307280507029) (lf 8120639541) (lf 139103322218653) (lf 3440975)) (node (lf 10805829783) (lf 1745097) (lf 1117020816129196200) (lf 1179664)))) (node (node (node (node (lf 2617368583) (lf 113260167282716) (lf 2617368583) (lf 2617368583)) (lf 1482925) (lf 963883583378350214) (lf 16980484269)) (node (node (lf 25840603766799) (lf 131956428636256) (lf 25840603766799) (lf 25840603766799)) (lf 7315365933) (lf 62128917192783) (lf 136905574121688)) (node (lf 12013723795) (lf 837769598330101906) (lf 119311441649815) (lf 3309861)) (node (lf 32437673631771) (lf 4094124075) (lf 15101305049) (lf 3162467))) (node (node (node (lf 9740205152083657170950) (lf 133051511095326) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 127005875364007) (lf 14027399305) (lf 132507057660081)) (node (lf 113811198713999) (lf 1360113478899417126) (lf 123709085556881) (lf 68727329235005)) (node (lf 30238650343447) (lf 16443187381) (lf 103972048106303450790821912) (lf 3309875)) (node (lf 51129237069845) (lf 4094124085) (lf 128108608643271) (lf 3441009))) (node (node (node (lf 5033271307) (lf 133053121708086) (lf 5033271307) (lf 5033271307)) (lf 11879653543) (lf 7315628109) (lf 134156727894194)) (node (lf 10035389090457605750796) (lf 7583703085) (lf 133605092925651) (lf 3293443)) (node (lf 100615985488019) (lf 828762948696850582) (lf 9150593986187708924056) (lf 3547567)) (node (lf 6936696433977169445004) (lf 139100905906333) (lf 136905372803303) (lf 3244411))) (node (node (node (lf 13624500363) (lf 133054732320846) (lf 13624500363) (lf 13624500363)) (lf 11745468587) (lf 1504246261309063238) (lf 136905641074869)) (node (lf 7674638256168252850312) (lf 1466419) (lf 16443449557) (lf 3490073)) (node (lf 101715631349909) (lf 94300641405253634983526424) (lf 1008927826794610844) (lf 3162451)) (node (lf 10671579279) (lf 47834058006599) (lf 15906463915) (lf 133050571571216)))) (node (node (node (node (lf 9597689991) (lf 131951865233436) (lf 9597689991) (lf 9597689991)) (lf 30239724199943) (lf 5436416071) (lf 132507057627309)) (node (node (lf 43432789794827) (lf 131956831289446) (lf 43432789794827) (lf 43432789794827)) (lf 11611234445) (lf 53331750395921) (lf 1121530463204868280)) (node (lf 14161436819) (lf 3825639475) (lf 972895731106496662) (lf 3326247)) (node (lf 87421711769747) (lf 3959775259) (lf 15101272225) (lf 3424615))) (node (node (node (lf 92919001325703) (lf 113261375242286) (lf 92919001325703) (lf 92919001325703)) (lf 1035927981531660455) (lf 8560262142083443769480) (lf 132506990543024)) (node (lf 96217938911367) (lf 97318524510375) (lf 132505178546321) (lf 139104664395965)) (node (lf 47830836371475) (lf 9002857885867424759956) (lf 136903762043081) (lf 3473719)) (node (lf 10478164998020038606868) (lf 4094074909) (lf 127558852821190) (lf 3539313))) (node (node (node (lf 2885902347) (lf 1523770) (lf 2885902347) (lf 2885902347)) (lf 12416589993) (lf 14832738507) (lf 68727597867123)) (node (lf 97316511015049) (lf 97318524526737) (lf 133055135768722) (lf 3482023)) (node (lf 6715326495144419672198) (lf 100617260679318) (lf 68725987057741) (lf 3260741)) (node (lf 8117414155484147122316) (lf 4094107697) (lf 136904835915945) (lf 3383707))) (node (node (node (lf 9887797121271134789642) (lf 123159664394326) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 102816082649227) (lf 114912858300615) (lf 1135041812513849524)) (node (lf 1812111379) (lf 32439284424723) (lf 16443416725) (lf 3391773)) (node (lf 101715631349897) (lf 136901614297257) (lf 1843407) (lf 3424599)) (node (lf 88521357598865) (lf 47834057990151) (lf 15839346858) (lf 100065759117336))))) (node (node (node (node (node (lf 1204359) (lf 123155503644696) (lf 1204359) (lf 1204359)) (lf 1008894837821505688) (lf 127007486189767) (lf 68727060930605)) (node (node (lf 95118293082253) (lf 1835104) (lf 95118293082253) (lf 95118293082253)) (lf 1417261) (lf 13893197967) (lf 1693419988130267192)) (node (lf 5570256915) (lf 102816485367955) (lf 1540279456911376406) (lf 3473695)) (node (lf 7969822190145161576596) (lf 1116994424628740264) (lf 123159665295518) (lf 3318163))) (node (node (node (lf 11208351879) (lf 102265185058846) (lf 11208351879) (lf 11208351879)) (lf 100617059377319) (lf 5973286921) (lf 62129454063665)) (node (node (lf 87420906365067) (lf 136355548954736) (lf 87420906365067) (lf 87420906365067)) (lf 12684992653) (lf 114912858316945) (lf 2072701)) (node (lf 99516339658901) (lf 7852236853) (lf 66526963769431) (lf 3359023)) (node (lf 102815008776331) (lf 102816351084699) (lf 16309346531) (lf 3309929))) (node (node (node (lf 110512261177481) (lf 102266795671606) (lf 110512261177481) (lf 110512261177481)) (lf 3288670247) (lf 13893197963) (lf 7718330419)) (node (lf 7600770206283894702214) (lf 96218677297294) (lf 8855446076609906933904) (lf 139104060407996)) (node (lf 100615582834835) (lf 1396146674501828646) (lf 136903762026649) (lf 3277117)) (node (lf 86322065875085) (lf 95509714816837451367415836) (lf 1908841) (lf 3424633))) (node (node (node (lf 11476770955) (lf 136351925076026) (lf 11476770955) (lf 11476770955)) (lf 15637749897) (lf 14027432077) (lf 136905641320661)) (node (lf 97317584773257) (lf 132503030833297) (lf 7852499029) (lf 3260681)) (node (lf 1253401) (lf 8120639543) (lf 123709890928797) (lf 3162443)) (node (lf 157232243326990) (lf 696397) (lf 136904835670185) (lf 102264245534736)))) (node (node (node (node (lf 1006706695) (lf 86871887822876) (lf 1006706695) (lf 1006706695)) (lf 160532187676712) (lf 127008023109831) (lf 16175177933)) (node (node (lf 918828892453707914) (lf 2031736) (lf 918828892453707914) (lf 918828892453707914)) (lf 3288702989) (lf 53331750412365) (lf 136905641238713)) (node (lf 12013707411) (lf 133603213631667) (lf 119311441748119) (lf 3195173)) (node (lf 1269787) (lf 1531963) (lf 193520556802136) (lf 3490145))) (node (node (node (lf 13356032135) (lf 123155906297886) (lf 13356032135) (lf 13356032135)) (lf 127005875314855) (lf 13490512009) (lf 1657386792259289136)) (node (node (lf 96216999387271) (lf 138555109113976) (lf 96216999387271) (lf 96216999387271)) (lf 1433647) (lf 123709085573265) (lf 8389501021)) (node (lf 1237015) (lf 16443154611) (lf 66526963769429) (lf 3506479)) (node (lf 837756402512576650) (lf 846779546229620890) (lf 1612345848116297766) (lf 3342701))) (node (node (node (lf 900812294652502150) (lf 123157516910646) (lf 900812294652502150) (lf 900812294652502150)) (lf 7046832169) (lf 7315497035) (lf 134706483585203)) (node (lf 7600842271574514024582) (lf 3288719377) (lf 47834460741651) (lf 3227907)) (node (lf 100615582834823) (lf 101717107957927) (lf 136903761928345) (lf 3473729)) (node (lf 103914654638229) (lf 139100906021037) (lf 13282160193960348811304) (lf 3539321))) (node (node (node (lf 13624270987) (lf 123159127523406) (lf 13624270987) (lf 13624270987)) (lf 1342104577746755594) (lf 8707854109071898132620) (lf 134706483601589)) (node (lf 7674566190327676371080) (lf 1080961229026328720) (lf 16443416787) (lf 3490065)) (node (lf 101715631349911) (lf 3825541145) (lf 139103053717661) (lf 3457359)) (node (lf 10805829775) (lf 1745101) (lf 1117024664621220008) (lf 123154966773776)))) (node (node (node (node (lf 2617434119) (lf 117658213859356) (lf 2617434119) (lf 2617434119)) (lf 12081004712) (lf 1035941177416278150) (lf 15906480301)) (node (node (lf 43432789811215) (lf 133055940280416) (lf 43432789811215) (lf 43432789811215)) (lf 7315234829) (lf 53331750412305) (lf 136905574121656)) (node (lf 14161207443) (lf 1089971177462849682) (lf 14430134471) (lf 3326245)) (node (lf 32437673615379) (lf 4094124059) (lf 15101305041) (lf 3309923))) (node (node (node (lf 84122371432583) (lf 136350046027806) (lf 84122371432583) (lf 84122371432583)) (lf 127005338427527) (lf 15638143177) (lf 132506789224625)) (node (lf 96217938911371) (lf 1360113478899417102) (lf 132505178579089) (lf 14020088509751603462204)) (node (lf 47830836387863) (lf 12685058197) (lf 136903762043093) (lf 3326259)) (node (lf 33537051025421) (lf 4094124077) (lf 128108608643239) (lf 3457393))) (node (node (node (lf 1812062219) (lf 136351656640566) (lf 1812062219) (lf 1812062219)) (lf 12416524455) (lf 6241755149) (lf 134156727763122)) (node (lf 10035389090457605750792) (lf 3288670225) (lf 133604958691475) (lf 3326211)) (node (lf 118209782145171) (lf 101167352135846) (lf 1810525) (lf 3178821)) (node (lf 8117288054694580748428) (lf 851282596235411612) (lf 132506789404873) (lf 3342715))) (node (node (node (lf 7453250302387237781643) (lf 136353267253326) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 102815948431499) (lf 1504246261309063182) (lf 139104664330421)) (node (lf 7674638256168252833928) (lf 32439284441139) (lf 14564368533) (lf 3522841)) (node (lf 119307817394325) (lf 101717107974297) (lf 1135030266232471708) (lf 3227987)) (node (lf 10671546511) (lf 56630151028807) (lf 15235375275) (lf 136349106503696)))) (node (node (node (node (lf 10134560903) (lf 133051376877596) (lf 10134560903) (lf 10134560903)) (lf 56628540203047) (lf 5973286983) (lf 139104127393965)) (node (node (lf 25840603750407) (lf 133056342933606) (lf 25840603750407) (lf 25840603750407)) (lf 15906218155) (lf 62128917192777) (lf 1024115)) (node (lf 7748434236364146507923) (lf 4094074931) (lf 1777753) (lf 3162411)) (node (lf 102815008792731) (lf 11584825526706189451290) (lf 15101206689) (lf 3457383))) (node (node (node (lf 110511187370119) (lf 1425454) (lf 110511187370119) (lf 110511187370119)) (lf 1035923583082487942) (lf 1663051) (lf 132506722107568)) (node (lf 113810124955783) (lf 792729753094504590) (lf 132506252353681) (lf 139104127525053)) (node (lf 30238650327047) (lf 1499191) (lf 119311441666201) (lf 3506487)) (node (lf 10478164998020038606860) (lf 8389107765) (lf 127558852821158) (lf 3309941))) (node (node (node (lf 5033385995) (lf 123157785346106) (lf 5033385995) (lf 5033385995)) (lf 11879653513) (lf 15906480331) (lf 68727597867061)) (node (lf 114909770817679) (lf 132503030849709) (lf 1744981) (lf 3514795)) (node (lf 7895918115861830975622) (lf 1515577) (lf 53332555702301) (lf 3293509)) (node (lf 8117414157133615890572) (lf 175925887434800) (lf 128108608430249) (lf 85771570872336))) (node (node (node (lf 86321394720907) (lf 126458199326806) (lf 86321394720907) (lf 86321394720907)) (lf 12550791339) (lf 14027448523) (lf 1135043461982617780)) (node (lf 3422724115) (lf 63225610002451) (lf 9003002018649834406036) (lf 3522845)) (node (lf 119307817394313) (lf 136901614297241) (lf 1843359) (lf 3490135)) (node (lf 88521223381137) (lf 56630151012359) (lf 129757540335786) (lf 102264782405656))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f8e16d82d10fc5 0xfc2458c49508e9 0x1f743cd48b38862 0x1c0245bc74b116b) (w 0x22ee3a588b98fba 0x1f2439548bd83c6 0x172444c48bf8f3a 0x1f743a548c19126)) (q (w 0x78c45d83e29187 0x2254299880a918b 0x1b406248c7914e 0x232e08983aa9193) (w 0xf943a9c6e10ea5 0x1e743e48704919b 0xf9436f8750919f 0x63c1d548d18e12))) (q (q (w 0x23563e487c691a7 0xf9434388d78e9a 0x1f1c3e487b491b3 0x16f246ec62f11b7) (w 0x14fc1f848df8b4e 0x238e3ee872691c3 0x1f1c472c7c90f15 0x1a24474c59311cf)) (q (w 0x23b62e4868491d7 0x79c477c8b90f11 0x23ce3ee87c491e3 0x1f1e36d87c70d11) (w 0x1c5247ac8b50f89 0xfa4107875f0f0e 0x23e612b835891ef 0x230c39348fb86ba)))) (q (q (q (w 0x23ce47987389187 0x22ca47ec25b0bdd 0x1f743d948ff88b6 0x129c25583f09203) (w 0x241647386889207 0x241e24084350061 0x794385c6e10e15 0x1bbe3c886ee9213)) (q (w 0xad2485c27f058d 0x9ac1d6490d843e 0x1c9c0f282b7031e 0x23b2380c6e30e02) (w 0x172416d84a311ba 0x53c119835a91bb 0x244632585f8921f 0xf92489c8e30f65))) (q (q (w 0x1ee4383491585a2 0xee440c49178e5a 0x51c1ac491987c2 0x164c293887a9237) (w 0x164c341862e923b 0x1d2c3c487b307ca 0x247e189800a8d07 0x248643d840f1111)) (q (w 0x19fa491c367068d 0x102c11f4925866a 0x24043cd4927805e 0x18aa494c6290f37) (w 0xfc246dc68b11b6 0x24ae2148417094a 0x24b6161806f0bf9 0x24be13a82df0c22))))) (q (q (q (q (w 0xaec498c91703c9 0x234a499c395072e 0xf840f288d38766 0x1b8c36e874b0e0e) (w 0xc52371c7270e5a 0xa7c36147278652 0x183431c49358536 0x24e611a85be926f)) (q (w 0x195a49dc5410d35 0x22ec0f3493d8cca 0x1e443c7493f87c6 0x16444a1c7511283) (w 0x251e3dc876e928b 0x1cbc3b8c7910ee1 0x1cee36d873a9293 0x1d124a5c8ef0b21))) (q (q (w 0x68c00547458fb6 0x253e42e894d8342 0xfc24a8c94507c5 0x23824a9c5690aca) (w 0x8d416048e18a72 0x255e2be886c92ab 0x256641f80c310d9 0x2e600580b910d9)) (q (w 0xae4396c6dd0e59 0x240d5495b8e9e 0x1f7439c41ab835a 0x1ce646b8688835b) (w 0xd2c4aec1ad0e95 0xd2c36f873e92bf 0x1f243be49618e12 0x141c4b2c70512c7)))) (q (q (q (w 0x1dee3ee877a92cf 0x5924b4c73b0e09 0x1cac15c496b8226 0x1b86370873092db) (w 0x11e428389630ed9 0x212c1b388828e63 0x25c611a835c92df 0x1f624b9c77b0f11)) (q (w 0x1b7c38447d98fb6 0x25d62a086988e13 0x22624bbc25b042d 0x1c3a4bcc84f06ce) (w 0x1d0e10787430fa6 0x1b7e36f878f0b21 0x1c4c18086d30e65 0x25ee3ab83e88da7))) (q (q (w 0x1b6610786d90e2d 0x2c38bc06b058d 0xeb41d48119069e 0x199434c497d84e2) (w 0x1a6c334897692ff 0x1c41d449818d32 0x238c3c449838756 0xf8a4c3c2b9130b)) (q (w 0x69400549899286 0xb024c6c1a71317 0x9fc2fe498f84fe 0x264e33286549323) (w 0xf8a4cac5a70bf5 0x1f743b5499792b6 0x11e44ccc7890fbb 0x228c2ea88a89337)))))) (q (q (q (q (q (w 0x267e3ce85b0933b 0x1c1a4d0c6650d29 0x1b6c4cf49a3928e 0x22042ea887e933f) (w 0x269630c863c90ff 0x269e11585d90b85 0xcdc27d81d30259 0x26a64b381e683a7)) (q (w 0x20a24d5c7c90ed9 0x208a398c82b0e62 0x21924d6c3bb0772 0x79a40fc81f0772) (w 0x11e4435486591a2 0x1b743be876f0a0e 0x79c38287070db6 0x1d0c1ba46db8e62))) (q (q (w 0x9f438b83ac86eb 0x13ec0e4812c8e2f 0xcb40964731821a 0x2ec13e82c28e87) (w 0xae448b81e691a3 0x24ae495863e935f 0x18f431d84330bd9 0x51c18683589363)) (q (w 0x10c421b863e9367 0x26de36e87b6936b 0x17f24dcc0730bf9 0x18824ddc29b0552) (w 0xfbc26449bd88ca 0x84c1c444c987da 0xb3c1f243898716 0x26fe489862a8717)))) (q (q (q (w 0x2706033806d01d9 0x8f24e1c25d05d5 0x87c44449c584ae 0xbd41d449c7909a) (w 0xecc4e5c26b1393 0xca419883aa939b 0x274613882c2939f 0x1c344e9c7d10d91)) (q (w 0x1a1a4eac20f0006 0x2b43f649d78b8e 0x4b24edc98d13b3 0x10e402649dd89ee) (w 0xadc46183e293bf 0x1b2c364800293c3 0xd2c479868a8d93 0x23ce1d983e08d97))) (q (q (w 0x20324f1c3ab0e96 0xfc24f2c36506ce 0xda434449e78952 0x27ae10f85b293d3) (w 0x18024f6c6dd0e79 0x18024f7c07100e6 0x248a4f8c06d00de 0xf924f9c3e512ba)) (q (w 0x18342fd49f586ce 0x1dae480876a93ef 0x15d236ec6dd0e9d 0x9fc161490189f2) (w 0x1b7636e87b693f3 0xecc36249fb87ca 0x128c31749fd8cb6 0x280630686c093ff))))) (q (q (q (q (w 0xada501c091056d 0x13d433d49bf937e 0x281e4ae8348940b 0x196c3624a0987c2) (w 0xce43604a0b8aae 0xa841614a0d8d8e 0x9541614a0f8536 0x1e7e4f6879e9423)) (q (w 0x1b1a4f6c65b0d85 0x9a2509c3b30c06 0x175c31c4a158872 0x244e48982b6942f) (w 0x1dd250cc4f90d8d 0x1f443b347758fa2 0x10bc21682688ecf 0x210c16787f2885f))) (q (q (w 0x287615782d11437 0x16f23f1c7e31435 0x1f243ce4a1b880e 0x288627983f0943f) (w 0x18e431e82610bd9 0x289615083d69447 0xe322a4c54907e1 0x13b41f84a278422)) (q (w 0x1a6c19a867c9453 0x14b43444a2b8d2a 0xbc410882ee945b 0xbc617a83b085df) (w 0x1e7e2d8879f0695 0x17aa517c3290709 0x28c634a869904ca 0xada489c9130c59)))) (q (q (q (w 0x95c11f4a338e5a 0xd7451bc359146b 0xc4e987569473 0x12e41f8475787d2) (w 0x28ee2d1865493a7 0xec251ec30f06b9 0x13d43604a3f861e 0x290e02383f09483)) (q (w 0x15e24c4c9890b1d 0x164a2bbc57707de 0x1e443dd45798946 0x291627c86528f77) (w 0x1a52523c5290b1d 0x1a62524c5e70a7a 0xf92525c69504ca 0x2543f24a4d92ba))) (q (q (w 0x1b4c107483b9076 0x190e19086430da7 0x293e0f189650a09 0x1962528c13703c5) (w 0x169c3294a53861e 0x295e4b481e694ab 0xf141f04a598692 0xcbc327867a94b7)) (q (w 0x1ce639c83e094bb 0x164a52fc5d50c7d 0x298e2838a6192e6 0x15162a5854507e1) (w 0x274a2a4c5430a91 0xce41d4454b8966 0x23bc2c949d3865e 0x125c533c1e514cb))))))) (q (q (q (q (q (q (w 0x6540f14a69812e 0x14cc474868a94d7 0x7402748e98b92 0xb1a536c0f701e6) (w 0x1eec3c74a119422 0x1eee18786548f1f 0x29be05381fd03f1 0x298a4b4c9690691)) (q (w 0x23942c74a71892e 0x29940f1477d8efa 0x299624a862891cb 0x50c4b3c96703c5) (w 0x29d61418a3e94e7 0x8bc53bc5d90b7d 0x29ee249859294f3 0x1ce253ec4170a39))) (q (q (w 0xdec1ad4a7f86be 0x1d841f44a81845a 0x29da541c48f0ec3 0x29de10b86210462) (w 0x3b2542c5a30c01 0x24a42d6417382e6 0x2a1e31886949253 0x1dfa544c13914c5)) (q (w 0xa0c48f477f8f22 0x1e4c3a98a5a9517 0x1d063aa8740951b 0xd32546ca8d0b1d) (w 0x12543164a8f8e82 0x160420c848a9523 0x2a5628f858e9527 0xd6454bc02b047d)))) (q (q (q (w 0x84c54b4a9986ae 0x164a54bc35706b2 0x1ede3db87b90f1a 0x50c0f14a9b8c52) (w 0x2a7e2e485ac953b 0x1412550c25d06b5 0xd62551c78b12c6 0x95c34d4aa5822e)) (q (w 0x16fa553c5dd0b7e 0xc1432a4aa9845e 0x1420a4aab8cd2 0x1d6c1f44aad8892) (w 0x16fc01784148eb7 0x1712558c5bd155f 0x23f42e24ab38822 0x175434a48fd8b7a))) (q (q (w 0x2ade33286c0956b 0x195a55cc25b0bd5 0x163255dc669060a 0xfa255ec50712e6) (w 0xcbc33f475f8ebe 0xf8255fc6530cb2 0x239c3424ac186e6 0x2b1625b863c9587)) (q (w 0x16b42d9824b0ba5 0x1ee438381e48497 0x25c23c876f8ede 0x266e4cd8592958f) (w 0x13fa564c1430691 0x1d42244acb8252 0x1e72566c5fb0bf2 0x1594360479d9356))))) (q (q (q (q (w 0x254c36049ab8cd6 0x2b461fd88b0959f 0x2b4e1d0829b0509 0x18e256ac48d0b25) (w 0xdcc39c4ad78baa 0x2b6e04b81e495b3 0xd5a56ec36507c9 0x112256fc3590056)) (q (w 0x43c3a14ae180e6 0x2a060a78a808e87 0x2a22483c409120d 0x1b540014a898a52) (w 0x1b5e36b80028dab 0xa366c6cd0005 0x1b4400146cf8d9e 0x1b46386820e8007))) (q (q (w 0x83a386c70f041d 0x1c4c107470f8e22 0x83e38a820e8e23 0xfa2389c75907d1) (w 0x1f5435243e98eba 0x1a963eb86a48e2b 0x1bca37ec7db0df9 0x1ee437646f38f92)) (q (w 0x1bd63c886f48ddb 0x1bfa37bc7550ded 0x1f443ca46ff8eaa 0x1c7e3e8871e8eab) (w 0x1c32366c7d30d99 0x1f4c389470d8fa6 0x1d663e187768e27 0x1c3a367c7c30d9d)))) (q (q (q (w 0x1f0c3ad470f8f86 0x1b9e3d886e68eb7 0x1c42001c7b10005 0x1ec41f447118f62) (w 0x1ba63c386e887d3 0x1d7a36ac7870da9 0x1d2437d475d8f0e 0x1c763a4871c8df7)) (q (w 0x1cda392c7490e49 0x1d2436b47378e92 0x1d262778a5c8daf 0x85a3afc0711371) (w 0xd4439347778536 0x1e46010823e8f0f 0xf823cac029082d 0x11a431e47b18772))) (q (q (w 0x1c08b8a388f73 0x1f2614d83da8f87 0x1f461f186dd0c59 0x288a39ac6d50e69) (w 0x13b452247d38c32 0x195427786588fab 0x1f6e0cf83aa8faf 0x1b5a522c06703ad)) (q (w 0x29760f38141027a 0x2ad2571c3c30db1 0x5540054ae58cce 0x26dc3164ae782b2) (w 0x136a575c49915d3 0x47426d4aed822e 0x2bc636b879895df 0xf94579c8d70d15)))))) (q (q (q (q (q (w 0x18e416485c715eb 0x1b5c3bc4af78c7a 0xbd4265865695f3 0x1dbe3b7847695f7) (w 0xd6251dc2f51475 0xd5a57ec31102aa 0x9541ab4aff8b6e 0x2c0e09b8a4e9603)) (q (w 0xf82572c54315c9 0xa7c3104b058ea6 0x4e42824b078c02 0x2c2e013800a9613) (w 0x1a22586c60d1599 0x1eb2587c3e113fa 0x173a588c6090eba 0x1f1a2e7c70d0f4a))) (q (q (w 0x8bc02647a58a5a 0x268c56d47c78312 0x2c561af8a5a9627 0x2a7258bc18f03c5) (w 0x1b743174b19831e 0x4743e14b1b87ca 0x2c7619c86c68f87 0x4aa58fc3390cf5)) (q (w 0x2c860ef81db021a 0x2c7e3608b1f0d8d 0x2b34591c45d0bf1 0x2c9e1508216964b) (w 0x2ca62b7857107e1 0x13545654b2b8d8e 0x13cc5204acb8cd6 0x18263d586089483)))) (q (q (q (w 0x2cb620585d70b79 0x16f2597c32f0755 0x169c5964b318816 0x10b42148638965b) (w 0x18f4219863a9667 0x2cde1e1820e966b 0x17e259cc5a7157d 0xc943314b3b8b4e)) (q (w 0x135432943258d16 0xc943424b3d8cd6 0x2cfe20585c2864b 0xd6a5a0c66d0ca9) (w 0x4c36b4b43845e 0x2d1623c847500b6 0x140c283810309a5 0x134c5a28778968f))) (q (q (w 0x40e28185070206 0x158a5a4c3f311bd 0x11022b1c75b0f0a 0x1d6e23c847500b6) (w 0x1ea23c2c46101dd 0x250c2c74b4b8db2 0x2c143c94b4d87c2 0x1d6c5a28768969f)) (q (w 0x2d4621f8476968b 0x16fa5a9c5c711bd 0x163a5aac5c5085a 0x249454b4aa39546) (w 0xee44c44a978cfe 0x2d6619c867e96af 0x28025adc6ab0b1d 0x2b32488c60d1222))))) (q (q (q (q (w 0x2d762d38b3b08ba 0xfc25afc32b062d 0x252c0f14b61881a 0x10c421b893696c7) (w 0x19b4184865496cb 0x2da632586c296cf 0xa0c5b5c1a30759 0x2da65b48acc96db)) (q (w 0x141a5b7c3fb0a05 0x9e41d64b7187f6 0x1816302862896e7 0x4b25bac30f06ad) (w 0x42e0c5818d0216 0x18ba4fec9fd07c1 0xd7c1f04b5396a6 0x1d6c3b3897a96ef))) (q (q (w 0x16f4017823a8eb7 0x4f428447678b7e 0x183c2fc4b7989a2 0x2df62f083f096f7) (w 0x2dfe29e853707e1 0x2cc25c0c5db0b79 0x10ac5584b318bb6 0x151c1f84b838b7a)) (q (w 0x118c4594b858a9e 0x183c31c48b389e6 0x2e261988216970f 0x2e2e30a89bb0d8d) (w 0xf825c6c61307e1 0xf3c3634b8f8776 0xf2c3624b918c2a 0x46418b4b938ce6)))) (q (q (q (w 0x2e5e1d48b95875a 0xd725ccc6d70ed1 0x123452f4b9b861a 0x13bc2dc851c973b) (w 0x54c34d869906b6 0xde434c4b9f86fe 0xf2418183aa9743 0x18541ea86c69747)) (q (w 0x2e9e1be869a974b 0x97434d4ba98bba 0x2eae30685e30c76 0x19f25d6c5c7126d) (w 0x24da5d7c5eb0426 0x123436f4bb18a96 0x2ece246863e8dbf 0x18f25c3c54b170d))) (q (q (w 0x19a45d04bb5891a 0x2ede13c83a89743 0x164a5dccaa70ecd 0xaa43624bbb9286) (w 0x2efe3c78590977b 0xeaa5e0c9410b25 0xc2432b4bc3861e 0x2bec2824bc58cd2)) (q (w 0x1d2c0d6877b0692 0x2e642204afb87c2 0x16c00983e7099e 0x22c423c81030a06) (w 0x2af43c487dd0ef6 0x15d2009c4950b1a 0x199455b86c307a2 0x22c630d86c280b7)))))))) (q (q (q (q (q (q (q (w 0x2af63298aef0ca9 0xfc2577c30f1531 0x110c1f84b998c1e 0x2f2614f8284978f) (w 0x2f2e1f686711461 0x2f3605880ab0015 0x2f3e30882e70c79 0x2ee2584c5291611)) (q (w 0x29725dcc69b06fe 0xeaa5e8c1e50326 0x18b25e9c32f0672 0x184c58f4bd58f1e) (w 0x29042a84bd787e2 0x2dea5ecc60d16ca 0x14c4ea4b7b8886 0x239c2c74053851e))) (q (q (w 0x239e1f68574851f 0x2f6e16a82d90db1 0x79a5eec18f03c9 0x11745104bdf8286) (w 0x2f862e385c29443 0x13545f1c6670ca5 0x129625289e697cb 0x18345b28a4107e1)) (q (w 0x2336466879293cf 0x132520c25d0c7d 0x175c50d4b658042 0x2f9e18983b09437) (w 0x195a5f4cb6d123d 0x11745144beb8616 0x2fb61f985069453 0x2ee62d385d51771)))) (q (q (q (w 0x170a3dfc75d0f7d 0x164a5f7c2390822 0x186458f4ac39586 0xe0c34d4b1f87de) (w 0x2e025f9c5dd17e3 0xa2436c4b81880e 0x2fde3c7862e97eb 0x1ce25fcc4a30af2)) (q (w 0x247c1d54bfb8cba 0x2f5e4a98bd697fb 0x29625ffc6730d31 0x19b43614c01826a) (w 0x30163a0834a9807 0x15e2603c4f50cf9 0x2325eac4a317aa 0x169c47e4c0988c2))) (q (q (w 0x25e64bc86869817 0x1c7e368871f04dd 0x17f2606c2830759 0x15845464c0f8502) (w 0xf142b089889823 0x30561b988569827 0xec260bc7930b21 0x169c3004c1984fe)) (q (w 0x30764a085789837 0x2d3260fc2830761 0xada610c53306e6 0x66436b4c239186) (w 0xefc1f04c25832e 0xb343684c2786da 0x159c1f84c298596 0x12dc4d24c2b8ad6))))) (q (q (q (q (w 0xb2c166820e934b 0xeb419583b0985b 0x13d42758652985f 0x30ce05782c49863) (w 0xb0a61ac27f0759 0x30de13f89910c6a 0xb0a61cc5a71861 0x13ac26d4c3b85be)) (q (w 0x284412082c6987b 0x310619586c4987f 0x15224d4c1371351 0x16fa621c543170e) (w 0x13ac5764c458456 0x17ec22f844895db 0x266423b4c478c02 0xc963df83249333))) (q (q (w 0x7623dfc3130755 0x2bd2092c1250342 0x16c257ac2d10b92 0x77a624c68b11ea) (w 0x29b2625c1db021a 0x313607b82670876 0x2c1a627c25b0481 0xb02583cb3b0b4e)) (q (w 0x4641d44c518456 0xa8431e4c53875a 0x764153808c98ab 0x113c3144c5783ae) (w 0x1e843b8849108ea 0x225a314c8b50f66 0x1a8434f885f061e 0x316610c82b8912f)))) (q (q (q (w 0x28c262dca1f0b5d 0xc5a5d7ca2b175e 0x1e6c2d74c5d865e 0x171c10c86ca8f37) (w 0x26c262fc5bd0b8a 0xada630c21105be 0x116c2604c638dc2 0xa8419583da98cb)) (q (w 0x31a61a983b098cf 0x2a4afc95f07c9 0xcbc18a4c6b822a 0x1a1a636c6590ca6) (w 0xa244ea4c6f91aa 0x31ce11a835a98e3 0x8ea4afc36512bd 0x31d62de85c504b6))) (q (q (w 0xb3c44584b10fd9 0xee41f14c7785a2 0x31ee2058c7498f3 0xae263ec4130b89) (w 0x2f242fc4c7f843e 0x8c0c54bc98c02 0x320e1f985b29903 0x1b0c642c4690ae9)) (q (w 0x9ac1784c878d8a 0x238c0d682b5069a 0x3226168895e85e3 0xad256ec2d115b9) (w 0x6b41a34c8b9186 0xaa43104c8d8e96 0x9c01485c4991f 0x324e1d989e09923)))))) (q (q (q (q (q (w 0xd6c1ab815918d5 0x325610f889282b3 0x325e0a2814b0015 0x2e6264cc61f0d8d) (w 0x16e411f4b99936a 0x106621584189937 0xc5264ecb7f1579 0x117419585ff0742)) (q (w 0x327430986c10d86 0x199432a8653023a 0xf3c36145ff9862 0x1c9c19482170c2a) (w 0x4742ff86991496 0x17fe33286550ca6 0x117e2fd845f0c01 0x327643186a11151))) (q (q (w 0x2af264fc6a110f1 0xb444df4ca18a16 0x26405187e0937f 0x20a404a87e89947) (w 0x30c46504ca39946 0xfec23c4ca18ca6 0x329e24c862e994b 0x213a54dc4951535)) (q (w 0x26642c94c95992a 0xfec4d44999892a 0x32ae0a185049953 0x18aa656c4950b25) (w 0x4d44324caf936e 0x32ce30885fa9963 0x214c43f8a9d1065 0x1d3c45c89b70c56)))) (q (q (q (w 0x171c3f183e50e96 0x171401080f106be 0x11fc20885850586 0x1cc00584491922) (w 0x180c30083ad031e 0x17ec15282ab0552 0x2f946598a310b56 0x85c13c845f07e2)) (q (w 0x1a643938a4b0652 0x328434a8655023a 0x50c52c487f8ca6 0xeb42c08ae0996b) (w 0xaa443f83ed157a 0x9e422f86010bf6 0x1a6419482170e4e 0x194c08e8ca11496))) (q (q (w 0x125423b487f8caa 0x3286168862a95c3 0x117c2fd8c8f0759 0x1db64cf876c991f) (w 0xb0c160806b1615 0x2c2e0d383ac933f 0x32de1d68c53133d 0x32ee10b8cb984e2)) (q (w 0x32f636184f90cf5 0xd7265fc2df133d 0x2492660c233029e 0x2a661c6550fae) (w 0xb041628273017a 0xa3c344427385be 0xec414d83aa998b 0xca41a78386998f))))) (q (q (q (q (w 0x10440184cc984ae 0x33365aa84149997 0x16fa667c5a70b89 0xcc41d44cd18b4e) (w 0x97412b82c099a7 0x185465e8b9099ab 0x13b426d4cbd879e 0x19ea66cc65719af)) (q (w 0xfc0c24a199432 0x2ef65de86c0807f 0x17ea66dc61b18c1 0x337e13a8cdd8c2a) (w 0x33861388a0f0759 0x334a5a8c7dd16a1 0x95c15f4cd38652 0x286433c4ce384ba))) (q (q (w 0x125c25188728cf3 0x339630889b09433 0x339e44785331009 0x23a2674c54b0c7d) (w 0x183431d4ceb8946 0x33be119835c99db 0x33c628f84970b25 0x33ce40c85611121)) (q (w 0x1fd63fc865d0fe9 0x23a67ac6650d85 0x33de07680f508ce 0x27760c589dd0305) (w 0x7e20a5c14b007a 0x311a67cc1a5028a 0x9fc3004cfb84fe 0x285621b8a1499fb)))) (q (q (q (w 0x335267fccf3110d 0x46c32b4d0184fe 0x15ec26d4d038f7e 0x324411b82c49a0b) (w 0x30ce1148c329a0f 0xb8411480af057d 0x12d425d83f0857f 0x9401582c49a13)) (q (w 0xd5c686cc6b1a17 0x254c2ba4d0f86b6 0x344627c8b2908c6 0x344e3508279104d) (w 0x2ae268ac2751965 0x345e34b8699086e 0x131626283eb098d 0xeaa263c3ef0981))) (q (q (w 0xcbc19c89d300e2 0xa7c15282c09a33 0x347624a85909a37 0xb4468fc5c90c55) (w 0xb9c17482169a43 0x349632685a89a47 0x18b2693c0450309 0x1d4c4db83e31426)) (q (w 0x284e2c987930f1a 0x11e421380110069 0x34a624b80d70b26 0x2c763068b1d1401) (w 0x34463618d110d8d 0x1b0a695c5d50c75 0x1834696c6730796 0x2336466858e9a5f))))))) (q (q (q (q (q (q (w 0x1b0a698c51306b5 0x18c43604d338c1a 0x34de25e83f09a6b 0x237a69cc3d30d89) (w 0x136a215c4370856 0xae269dc415000e 0x1a8441c4d3d9292 0x183c2eb83f09a7f)) (q (w 0x350e2ab86c69a83 0x209a6a2c073035d 0x14b44034d479a7e 0x14a444c4d498a4e) (w 0x200a6a5cd49101a 0xc626a6c87d0a66 0x353e197864f023a 0x35461f683ef0985))) (q (q (w 0x352e6a58d4d1105 0xc626a9c06d0581 0x35561ad8357022a 0xf601e81510315) (w 0xb12496c2811259 0x11b40464d539aa6 0x7640ef86c700ca 0x1a5c27a8b989aaf)) (q (w 0x96c1624b998d36 0xc1c1d54d5984c2 0x274a6aec1a51ab7 0x1a40474d5f84fe) (w 0x358e33a83f09ac3 0x6326b2c01f0099 0xee44a84d67824e 0x2e141c08d669ad3)))) (q (q (q (w 0x10dc21d818c9acf 0xfbc2a94d6b8bda 0x143e2878aec9adb 0x3532576c0691811) (w 0xf240924c099a92 0x33be0ad8cee824b 0x32f229cc5391595 0x84c0a54acb842a)) (q (w 0x2e7e29b8b9e8297 0x32e06580050199 0x3360b0800702c5 0x340a0b0c56f0a71) (w 0x1c0a541638626 0x125c04c84788297 0x1bac052453987f6 0x19fc32a40a58d9e))) (q (q (w 0x133c3ae46eb8fae 0x340e3068852997b 0x2abe46f85a7155d 0x352601785b9189d) (w 0x353643c84970ff1 0x16c26b7c37906b1 0x116c2244d7187f6 0x35b66b684c09ae7)) (q (w 0x35d618c8007047d 0x35de43c83fb1145 0x5560aa831106b9 0x35e62df8b550bdd) (w 0x35ee45185c9115d 0xa126bec7d51579 0x35fe2fd85f900ea 0x2cec03a82990509))))) (q (q (q (q (w 0x2d2c2e84d81932a 0x2d2e27e812a8ba3 0x1a5a6c1c2330015 0x12644374d858672) (w 0x2ec0054d878fde 0x18826c5c0c11b13 0x17126c6c5fb08be 0x9fc65b4ccd999a)) (q (w 0xa3e147868a9b1f 0xd626c8c1130351 0x17cc31d4d9382a6 0x365e1878cc29b2b) (w 0x22c26ccc61b0d8d 0xea26cdc61b0cf2 0x9545ba4d9d853e 0xc0c10b4d9f95de))) (q (q (w 0x1d1e38887469b43 0xcf627884ef0679 0x314c1d680730351 0x36962e486869b47) (w 0x369e0c981910dad 0xb0a6d4c5a90bf5 0xf346d04dab85ca 0xb1a6d6c3b1075a)) (q (w 0xc3c1d44daf815e 0x36ce016835a9b63 0xc3c5ba802b06b1 0x8b46d083589b6b) (w 0x19e43614db78056 0x36e62c7882e8cf3 0x36ee013802506b5 0x36f621984310d35)))) (q (q (q (w 0x19f2204c4090915 0x283a6dfc30f0606 0x37061d483b100d6 0xd626e1c2a11aa5) (w 0xc341d44dc58226 0x37264f8890a9b8f 0x372e6c682a50bf5 0x36826e6c2d30fc1)) (q (w 0x8cc6dd83571ab2 0x37460ab83589b9f 0xd641ad822f1b41 0x37561178ccc9ba7) (w 0x40a6ebc3fb1051 0x2a5434d410387f6 0x14b409c86ca952b 0x335410b46cb86d2))) (q (q (w 0xdf410b4dd999a6 0xf2c1d54ddb86f2 0x377e1c286989bbb 0x23da6f0c95b07bd) (w 0xa4c12884270a42 0xf942c9859108ae 0x1e2406a80d707c6 0x1c1c45c86ed0e96)) (q (w 0xdec113835a8527 0x23de1388c52884f 0xd641988257042d 0x16044364de386ba) (w 0x18fc30c84c09bcb 0x87c4244de78c76 0x1aec31d4de990e2 0x22fc15c4deb8d2e)))))) (q (q (q (q (q (w 0x37b60ca8818917f 0x199434b4def83ca 0x50c09a88029be3 0x1e7e10f879e9007) (w 0x77c0ec80650119 0x1ff409b884a9be7 0x261415b48039006 0x25410f89ae930b)) (q (w 0x1f9c4308827026a 0x252423b4df58ffe 0x87c4504949856e 0x12c431f48a190ae) (w 0x37e605188f09bef 0x28c23d4dfb9a3a 0xd2a6ffc3fb1bfb 0x1646384e018286))) (q (q (w 0x3482701c2b9056a 0x28ea4fdc2d113f6 0x1a1c49185af0cb6 0x28ee46a873b143e) (w 0x36c266ec27919b9 0x22ec54e4e0584f2 0x382613582b49c0f 0xf8a703ce0707c5)) (q (w 0xd941f04e0b85a2 0x383e6db835a9c1b 0x2a708c46d0c41 0x38560a48e1382a2) (w 0xce468c88cb0015 0xcd41ab83590056 0x28c4d74e17865e 0x75404485729c33)))) (q (q (q (w 0x1d047004e1b83b2 0xb3c04a88649c3b 0x1cde39b87c09c3f 0xc52710c25d05d9) (w 0x97c1764e238012 0xb02712c0f301de 0x85a713c3a9069e 0x38ae1c08e298706)) (q (w 0x2b72716c30f0cad 0x36aa503c365140e 0x8545134dab8166 0x1bc645c86f0944f) (w 0x3ca717c8b903c5 0x1d72718c2ab054a 0xefc5714e338ab2 0x1a2c46b83de95c7))) (q (q (w 0x181624d860491af 0x9ba5edcbdb0f81 0x1f0c26d405980b2 0xb7417082169c6b) (w 0x15742ac87609c6f 0xad402c82b89c73 0x29ee2988a7a80b3 0xd6a719c55d1c65)) (q (w 0x2aca71dc239029e 0x541124ab3846e 0x356a71ec2b5056e 0xa2c3054d5b8342) (w 0x16fc6ac8d789c7f 0x370613e8dc09c83 0xfc2721c1a10015 0x87c2d74e4596aa))))) (q (q (q (q (w 0x18b435785909c8f 0x1d444a0874f136e 0x1eb471f8e3c9c93 0x11543b0875d0e3a) (w 0x16442e685cb0a5e 0x2504317862d0b26 0x172e3a78751136e 0x173610b83cf1305)) (q (w 0xb0a38ec2810585 0x324466647ad8176 0x38fe05181e49c7b 0x392e06082330589) (w 0x1a62726c5d50d2d 0x1c3c3044e4f8a9a 0x39466a0863c8c13 0x18f2729c4bf0c79))) (q (q (w 0x110c2fe4e55894a 0x329a72cc60f1caf 0x6740fc4e5b85b6 0x1f5c26d4145828a) (w 0x954120419d8cb2 0x397e04882c49cbb 0x1052730c2190581 0x4fc3644e638852)) (q (w 0x399e2ec8cec9ccb 0x2ca2734c94507c9 0x39ae30d86c7166a 0x39b616284890b89) (w 0x18b42c886031a85 0x1d3c3a889b71282 0x275e32d89d69cdf 0x39c621d84350c7d)))) (q (q (q (w 0x1d82739c5a716a9 0x844ef4e758a5e 0xcc419b81870306 0x39e62a5863c9cef) (w 0x79273dc027189d 0xe6c0f14e7d9172 0x1d2c7064e7f9172 0x3a0e3098b849d03)) (q (w 0x1d2c0d68e7f0691 0x18346954e7f87ca 0x3a1e5c2869a9d0b 0x3a261c186190bc6) (w 0x15343388d090b41 0x3a3633286c49d17 0x26d459a86b90d29 0x9946764e8f8bc2))) (q (q (w 0x3a4e24a88e89d23 0x2b3274ac58510d5 0x10842e94e97896e 0xfc2210c5af0b66) (w 0x3a6631e89b508d2 0x16ba74dc34103cd 0x1e6436885a5049e 0x26c04f86d70d92)) (q (w 0x1b4610f82b50576 0x16ba732c13b1cc9 0x87c1a64e9d8b4a 0x1b4416582b49d3f) (w 0x248c17b82fd0732 0x1d2c47181ad116a 0xbde10f83e10d46 0xfc217ec74b07bd))))))))) (q (q (q (q (q (q (q (q (w 0x19c425243998c32 0x3a862d385fe8da3 0x16c42d2801915e1 0x26c36a40198b5e) (w 0x47418a45b1813e 0x3a8e306863c95e3 0x39162d3866b1c89 0x3a62752c8031055)) (q (w 0x245c15b4e9989e6 0x330e66183589d4f 0x17f2666c5a71999 0x2df2754c299054a) (w 0x187631e863f0c3a 0x18745bec4b71a6d 0x238c62c835a9a6f 0xf8c49f874b025e))) (q (q (w 0x3aae173821698b3 0x3432756c08701e5 0x8d463983571aa6 0x3abe19886c29a1b) (w 0x3aba748c2e31d21 0x354c6874eaf866a 0x18f459a8d109a1f 0x84c1eb8d109d63)) (q (w 0x3a3421b8b289d67 0x2aa275ac97f1be2 0xc145a04aa984ca 0x285a75cc5a71d6f) (w 0x4bc0c44a17897a 0x39163098e449d77 0x175e2eb84bd0c7d 0x18ac2ab8603156d)))) (q (q (q (w 0x37c428f85c71312 0xa6c4ca4ebd92fe 0x285e50b8b2a9d7f 0xdfc2ed854f0d35) (w 0xcac19883569657 0x3b0e132863a9d83 0xf62762c5e507e1 0x5ec0ef4ec7824e)) (q (w 0x5ee71280ef0542 0xada5cccb990c75 0x3b2643c82cf0132 0x3b2440c82cf1825) (w 0x9ac13f8ec9907e 0x1e4c3708585075a 0xd9c1f04ecb8b1e 0x20fc16789889d9b))) (q (q (w 0x3b2e76583b313f2 0x30d41ed832b1831 0xeb2768cce11d9f 0x3b2413583b118ce) (w 0x1e4c3708ecb1da2 0x223a764c5850b1e 0x33fc7648ecb8a4e 0x3b4634f888c9d93)) (q (w 0x3b561878ed39122 0x7ac7644ed786b2 0xc02764c20903de 0x1aac39c47358e6a) (w 0xf8435a86889db3 0x840c44edb8f8a 0xf841d98d8e9dbb 0xbd44f14edf86ce))))) (q (q (q (q (w 0xd9c5ef8cb51172 0x278e048884d105a 0x278c0d08d8b0b0d 0x7ec4fc8501111e) (w 0x2f7c41649e39d92 0x27d26c5c74b1172 0x3b866c589f5859e 0x3b8677080951059)) (q (w 0x20fc771c88f109a 0x3b240fd89e31dcb 0x1bec083819a93c7 0x1d840498a9d1956) (w 0x139c2ae84a1105a 0x2504344858f0b26 0x362c45c877b11aa 0xf943a5874d0ea2))) (q (q (w 0x6c41c7884d06ce 0x3b2c44788910592 0x24e76481fb13c6 0x109c6d682711b41) (w 0x79c0c7812f06b2 0x346c6e749e383ca 0x2c31e863f0466 0x15e42c9888b091a)) (q (w 0x23444f188b90f12 0x86415949e39366 0x4bc1d6835b04d6 0x7940f383b3031e) (w 0x1d4c370870b07c6 0x171c35586848567 0x164c445848d0c7e 0x1e4c3e7858f0af2)))) (q (q (q (w 0x278c41f82cf0566 0x23446c182c493c7 0x278c0488095107e 0x26cc2808587105a) (w 0x36b2468c891111e 0x33041ab894f057a 0x222c16f82e31b42 0x2daa4f1c38f0af2)) (q (w 0x26cc0058b6b84fa 0xecc1f14d1b921e 0x278c3c987531a36 0x36d476849e38592) (w 0x309c1b88b369a37 0x22e43a583e507c6 0x346c005805114ba 0x26cc4478e391c66))) (q (q (w 0xa646d64a5d8592 0x128452e42eb85d6 0xacc3c9858f0b26 0x20b441f82c9012a) (w 0x234644888d113c6 0x3b240fd80931d96 0xf8435a858e93c7 0x1d2c3c486b58d12)) (q (w 0x297638288b911aa 0x25043a587c50d69 0x2a3235ac73f035a 0x1fe40fd87df19fe) (w 0x1ce432f83008fbf 0xc1d9873317f6 0x5417a81050756 0x38041a4818f00ae)))))) (q (q (q (q (q (w 0x1f840a18bdf153a 0xd9c52e86b50fbe 0x149c3fc838f0fca 0x197e4f187ec8007) (w 0x24c001c0030fed 0xeac1e68de28127 0x9c410b47df869e 0x1f7e3ef82c113c7)) (q (w 0x28f410b82df1149 0xaf44a783b0951b 0x1974546834f0466 0x23544a086890af2) (w 0xb241f2874d0ea2 0x32ea32ec35f071e 0x197632e87df0386 0x23544a08b5b0d11))) (q (q (w 0xb3c1f2874d0ea2 0x8241af865d107e 0x9c41e68e268cbb 0x30743a847df842e) (w 0xb2416f83e51152 0x18fa3efc35f0fbe 0x171c454848d05d6 0x1a2c2bc8593031e)) (q (w 0x22e446a894103ca 0xf943a5874d0ea2 0x1f7c41f82cf012a 0x149c32e8839042e) (w 0x161a32ec20906be 0x25f411982c70182 0x7723efc3cd04e2 0x2a366d6897d853a)))) (q (q (q (w 0x1d2c45c81e5031e 0x20fc167809507ca 0x20dc10b83cd0fbe 0x8241af85010cba) (w 0x2a361e68a8c8fbf 0x1644293849710ed 0x1d4c1c54b378b1e 0x338441f8b370f26)) (q (w 0x7ec0f58cff042e 0xd7c3ef81ef0b0a 0xddc1bd817502de 0x24e3f6865f0126) (w 0x314c15f80a90015 0xafe170827f0586 0x2a742c781b907c1 0x6b438489410e96))) (q (q (w 0xf6c15f465f8e7e 0x161a15fc2130422 0x9c416187df816a 0xc2460c4b3785ba) (w 0x50409e805296b7 0x63c0f281e3037e 0x1bfc34f885516b6 0x304c2c787930e16)) (q (w 0x20444128561078a 0xc6c293836706e2 0x2d6c5fd885480a7 0x242a42ac811078a) (w 0x2f7c70080910432 0x149c35a8a5d10aa 0x304440788111632 0x2cdc10b805314ba))))) (q (q (q (q (w 0xec2029c5270a02 0x22a23e4c3ab0f92 0x171c31382c90c7e 0x23543a5868b07ca) (w 0x239438288b9091a 0x14c448485583c6 0x7f40ff888f057e 0x1be40cd40538126)) (q (w 0x26c08282bf8d9e 0xd240f381e3043a 0x297435a8c111c02 0x149c42683670286) (w 0x203c1b38c10843b 0x2244293821d104a 0x6442d8421d871e 0x30b43858bdf153a))) (q (q (w 0x30442c783610f26 0x198235ac5611826 0x1f0422986b70d3e 0xd8461686d90eba) (w 0x223a330c2cb06c6 0x7fc029883f043a 0x2622029c09303fa 0x36841d483b319fe)) (q (w 0xb0c11382c905ba 0x2c13e80a9058e 0x87648789b30a4e 0xec445c812f162d) (w 0xf8c6d0874b06b2 0xb0c11382c905ba 0xf1413e80a9058e 0x22bc41088370016)))) (q (q (q (w 0x8764d9890f043a 0x1b3e0f389170575 0xec410c812f04d6 0x2a37cc35706b2) (w 0x2a041ed8917981a 0x11fc2c34a5d8422 0x184413c85fd0c7a 0xc0c4528a5d1b42)) (q (w 0x2a52ec9b3061e 0xd641d8814f0506 0x29764d9850114ba 0x27c09e86d51859) (w 0x20b40f281e30136 0x1c2c34f8a5d031e 0xb24168836d0f26 0x15846098c110b1e))) (q (q (w 0x149c10e883f1032 0x29762658e2c843b 0xaa458bc29f0759 0x26ec22385869633) (w 0x2cde14183ad07b6 0x22aa10ec21d1121 0x87444748ab8d3e 0x24c02981fd03fe)) (q (w 0xf84356868880a7 0x1e4c3c5875311aa 0x33fc2c7421d86be 0x876293821d16b7) (w 0x63c17a89cf0f91 0x50c32f88550692 0x2fee411852706be 0x1d4c1f083b316e5))))))) (q (q (q (q (q (q (w 0x2112606cb5b0f26 0x24410785b113a2 0x1a2c1de82c9049e 0x23541f083e503ca) (w 0x1e4c3c587530e16 0x215409e8b5b050e 0xddc10b8c0d031e 0x20e45fd885906f6)) (q (w 0xd7c293821d1046 0x7fc0fe8053111e 0x2544d740538126 0x87645d81e48127) (w 0x1de2029c053110d 0x41c269819b0df6 0x1bee719820e8337 0xf8a411c27f107d))) (q (q (w 0xb1441f48459c92 0xb2404882190562 0x1cd608287348563 0x20fc41d82cf13c1) (w 0x20ee13587e504fe 0x208c42ac0950fd9 0x2d6e41d8bdf13a3 0x10747198c2d1045)) (q (w 0x50c2c785070b26 0x2fee1f183e106c2 0xa4431284531621 0x208a148c6b70b22) (w 0xa4471c86d90596 0x149429086990cb6 0x9341b08bfb0a3e 0x1d2c3c483e307c2)))) (q (q (q (w 0x1c1445c87d912c6 0xecc41d8b5b0e06 0x18fa126c3b10756 0xb043f186258bc6) (w 0xb242c98bfb091a 0x263c3f1482387c6 0x208c28f869b0bc6 0xd341f182190592)) (q (w 0x1cec4b1874b0f12 0x208e0a187051172 0x24442a8a11107d 0x85c4118b5b17be) (w 0xf345b9482385ea 0x93442688231077 0x2d6e184888c9623 0x178c5fdc62b1115))) (q (q (w 0xf7428f869b0b8e 0x26dc3c483490b1e 0x1c1438388b90e76 0x21340a18bdf181b) (w 0x309e7538bde983b 0x9e410b4cbb859e 0xeb44e88c1d1a37 0x2c441d986b30d62)) (q (w 0x93417a869f16b6 0x1dec5f6848a849b 0xf8c49f874b0122 0x14c0ff824c96b7) (w 0x87c16782b8849b 0x274413f8889107e 0x1fb40ce83a90b4e 0x1acc3588c0c97db))))) (q (q (q (q (w 0xbd40a182171046 0xb3c4cf883e9047 0x12743b04c0d8592 0x163c2c885250a42) (w 0x1b6460683e30d66 0x208c1248361050e 0xbd41d3834d0692 0x1a7c3f6888d17da)) (q (w 0x1cb439d81a10a02 0x22e43c4874b0e0e 0x50c0c78a9d0e0a 0x164c2508e389047) (w 0xb5c1f24c0d8b1e 0xc245f642d786c6 0x1cb4411869f111a 0x7fc2808a9d0e0e))) (q (q (w 0x21340e181a1031e 0x7ec4168053049a 0x50c4b48a9c849b 0x1d2c1c5883e9047) (w 0x2a7410b88b904e2 0x1fb441189c9109a 0x25a60c781c3109a 0x85a5f6c3cd042d)) (q (w 0x2fb41d681dd053a 0x25f41d6496992d2 0x5d44b4882c92fb 0x9341af83810706) (w 0x9360ff81fb00a6 0x309a1e3c747078d 0x20fc3a3c2cf012a 0x934448496984fe)))) (q (q (q (w 0x2fb61878ed0849b 0x2fb41ac814f129d 0x36825f6c37f071e 0x5dc1ad825b151a) (w 0xdfc34c869702e2 0x2a04546821682ef 0xeb403381dc951b 0x1f8c42a893e984f)) (q (w 0xd6c09782c1107e 0x368412d82610bc6 0x309c1d983cd0742 0x4a434d8a8d0016) (w 0xc0c0bb8dbf180e 0xdfc4d981ff061e 0x5c44bb869a82ef 0xd641ab83c9079a))) (q (q (w 0xdfc5f681770756 0x7ec416824d00a6 0x93604a893e82ef 0x17f20bbc1771121) (w 0x4640d449778c2e 0x1cec74f883e951b 0x306c3828c3f1112 0xbd44268143153a)) (q (w 0x372a5f6c317000a 0x122c0788e4d0b6a 0x5fc5c284a71526 0xcbc34c86970a9e) (w 0x1cc032858717da 0x464546800500d6 0x8240c78501074e 0x5fe02981eb02ee)))))) (q (q (q (q (q (w 0x121c1f8804501e1 0x199c2fe844308fe 0x192c34c4a8d8cae 0x14040ce8a8d187a) (w 0x46c5464bed9da2 0x14042c38ed117da 0xf6c15382a90542 0x147c0c44a8d8752)) (q (w 0x20fc10b86b50086 0x2064426827f04f2 0x1c40d48113021a 0x27ae1fd89ea97db) (w 0x30f2546cbed1519 0x3b445e28bed8236 0x309e28089d30d32 0x6a408d8bc51da1))) (q (q (w 0x1982613cc2700e2 0x309c5464d838a42 0x5dc104805302fe 0x20620bfc89103d6) (w 0x2a7445c874b14b6 0x228a546c18f109a 0xb4410f88a91a56 0xea4138829f107e)) (q (w 0xf941f082c90766 0xbd439d874b1c02 0x2a7441187051172 0xe0c5468859042e) (w 0x14c0bf835f0702 0xf6a0bfc177031e 0x2a361d485fd0552 0x20b241ac69f1069)))) (q (q (q (w 0xf8a0bfc1eb02fe 0x196c40c83c50522 0x147c29285210d32 0x1f643a587890b1e) (w 0x33fc54e87031172 0x132c28f8aa2984f 0x2a8e3348bc50d32 0x179c6c5c44b07e1)) (q (w 0x1a6434d897b0cce 0x1ad428f85250a42 0x85c1d6827f107e 0x1b54107828707b6) (w 0x341b183610d92 0x64c0c8800b1412 0xc4c40c8b37078a 0x140455187c905ea))) (q (q (w 0x309c67f814303c2 0xf74519400d9da2 0x196c14846c98e0e 0x147c29285210d32) (w 0x1d2c3c483e30b1e 0xa4638188b90fb2 0x3259bc27f1b5d 0x309e029817702fe)) (q (w 0x36b6327865110fd 0x85a613cc271099 0x373e1d98daf96e6 0xd240d6874b07c2) (w 0x1f2442682f50286 0x309c1af83810706 0x5fe0bf817700a6 0xb2416789f9107d))))) (q (q (q (q (w 0x16443c9875307c6 0x16143f6886d092e 0x1a62613c20903de 0x179c34d4e27970a) (w 0x7f44164e9f87e2 0x20641e28c271d93 0x20620bfc17f02ee 0x5fe0bb817f0ac2)) (q (w 0x309e15482a11a55 0x28c52c86c917bd 0x124c53146c98286 0x2242773c3f50a4a) (w 0x5c45d0417f82fe 0xdfc18787c906b2 0x3bae02e82ba9dd3 0xd64546812f1545))) (q (q (w 0x22340388073061e 0x26cc0f58cff0352 0x2232546c69f06fe 0x224434f8a8d1dd2) (w 0x2a8e13c8976951b 0x14c0bb8a8d02fd 0x5de4778bde80a7 0x9320bfc0c1058d)) (q (w 0x14c443424d859e 0x23be293858e80a7 0x222a546c5270fed 0x1fca774c8891772) (w 0x286650c87e9092a 0x2a776cd19042d 0x9ac5424eef94ea 0x37fc15d85b3087e)))) (q (q (q (w 0x3072542c21f07f6 0xbd410b8b110d62 0xc2476949d193a2 0x27462ab827913a2) (w 0x274442c89690ff1 0x7440e283ad04d6 0x2f7a4b4c0530412 0x3b2c2c749d18562)) (q (w 0xeb413f8ee49623 0x25a410481d1038a 0xe4b4800300a6 0xc4b4c1ff0aed) (w 0x15da001c82d00a6 0x7141d54c1d83f6 0x3bc62bb8ee583a2 0xe0298c1d0006))) (q (q (w 0x8240e881c51b5d 0xe0c1c08053183a 0x25a602989690006 0x20fc2c780951519) (w 0x24439f82c51282 0x2a360a18cb50692 0x1f94771898f107d 0x30742ab81ff151a)) (q (w 0x332417a835f00a6 0x25a4194838704ba 0x25a602985770006 0x20fc3c987531dbd) (w 0x20dc2938ee10b1e 0x344c10b838304ba 0x7fc0e283ad0fc2 0x15dc41c855703a2)))))))) (q (q (q (q (q (q (q (w 0x3bc41948969104a 0xe0298c1d0006 0x36824b4c4f91b7d 0x5c41ad825b04f2) (w 0x25a41bf86990d2e 0x7140e883ad0006 0x23443f6496980a6 0x7fc0018053183a)) (q (w 0xc3c4554a8d9d96 0x163c3fa89049157 0x155c45585270cba 0x14c0ff8303183a) (w 0x2a341bd816f06be 0x1fd60018969061e 0x1fd43fc865d115d 0x25a4546816f06f6))) (q (q (w 0xc0c0298c1d03fe 0x3bc402985770006 0x1d1c420400380a6 0xeb43f7826b04fe) (w 0x20bc0e881ff038a 0x19760298c1d0006 0x197632e857700a5 0x226c32e8897109d)) (q (w 0xe0298ef10006 0x2222029c46d0bf1 0x1d2c3ee886d0a72 0x14e641f82cf07c6) (w 0x19761b281391411 0x1d1e2c9849710d9 0x13cc3fac4370aa5 0x1a6a420c6990d2e)))) (q (q (q (w 0x179c1f848978aa6 0x222c72688889137 0x178c174863e9157 0xb7416149058962) (w 0x250c48e496984e2 0x279460a87fc951b 0x200c09c87fa8ffb 0x9e46594c158a02)) (q (w 0x344e08382be983b 0x4dc76fc0a303cd 0xb8411382c49dc3 0x89c55082c49dc7) (w 0x2e4c74683169de3 0x3bce1e881a1038a 0x21343f688551975 0x1a6265dc83f105a))) (q (q (w 0x20ca77ac6730702 0x1d4c48a88531046 0x3c424685910f26 0x5f410b88b1054a) (w 0x194525855706be 0x3a344bf8cf50156 0xc5c10481a90cca 0x63c1d181191de6)) (q (w 0xc77a82f50b0a 0x774309808c9def 0xc5c14f80090242 0x32ea77cce8d0d8e) (w 0xf440ff83ad04d6 0x1d0c08a81889977 0x292c4bf8671062e 0x3bee77a80430706))))) (q (q (q (q (w 0x32ee2c28ef31975 0x85c1e78ef71b5d 0x20fc65d82091df6 0x147c0018ef50b0a) (w 0x2134539882c9977 0x2e14253848b07e6 0x6a41048da30156 0xe8c08c8ef31dee)) (q (w 0xc2c2818f074e 0x163c27185629def 0x1e24250849d1956 0x1c1445c829312c6) (w 0x9345ef8cb50646 0x1fb442a8143059e 0x199455e4efd909a 0x6c40ff8efc9dff))) (q (q (w 0x3bf617a86a7107e 0x3bee77a8efb042d 0x3c067468c8519e9 0x83c2c785b102ed) (w 0x1b1c1e083bd0aae 0x129c221861316b6 0xb4418b80f9170a 0x85c12289051116)) (q (w 0x5de4268143107e 0x5dc5c98c851a59 0x9e477d85471e02 0x1d820bbc819075a) (w 0x22e424f8a9d1b4e 0x157c04f874b1426 0x24fc1f185570ab6 0x241444582d11312)))) (q (q (q (w 0xf3c1e58c85842e 0x20640a181770766 0x395a0bbc83f109a 0x3c0e5c28e578c26) (w 0xc77e81770411 0x161441f8cbb1dee 0x32ee4438585105a 0x2e1474fc3831d3d)) (q (w 0xa7c33882170c26 0xea45c986c70d8a 0x62277bc3d11dca 0x346c77ec0430706) (w 0x260c0d48113021a 0x3bd42c283ab0752 0x85a782c51f1a37 0x3c263328f079496))) (q (q (w 0x622785cbc70bf1 0x179c7854f0d825a 0x1a6c33886bb0b52 0x85c1c18a4b17e6) (w 0x3bd478283cf1e12 0x2a744264f058a3e 0x155c2c787930e16 0x2e1444386130d8e)) (q (w 0x20b41d5818f1a36 0x50c6424d1b8b0a 0x321641f884d1032 0xf2c1e78f098766) (w 0x346c4438585105a 0x3bdc2c282091e0a 0x2fea65dc0031976 0x2fee36386030c36)))))) (q (q (q (q (q (w 0x1234251863d1115 0x71435c859105d6 0xf441088bfb0aae 0x27fc44542eb8fda) (w 0x1ef41758da10bc6 0x215416782b30f26 0x171c34c883f0fda 0xbae1bf81ff0d36)) (q (w 0x221c2c2851f105a 0x18fa4ffccbb0006 0x186c3468da104aa 0x123444586c70d8a) (w 0x163c2c985790aae 0x215416782b30f26 0xbac0b8835b0fda 0x7fc1e8837f107e))) (q (q (w 0x32ec00189ff110e 0x2a175c585105a 0x2fee56f89ff9306 0x26cc00183d105d6) (w 0x17f2175ccbb06fe 0x161413c86151b46 0xa0c30985fc9a37 0x179c00583f10886)) (q (w 0x26cc68d8da11502 0xdfc34d86990ce2 0x36845d48da89def 0x3bdc1e783a10d76) (w 0x3bde187837f0d32 0x3c2a68dc3cf1a35 0xc3c6e985a91d06 0xdfc77b85470a9e)))) (q (q (q (w 0xc77b81711a36 0x2a175ccbb05d6 0x3bd434d825b0b9a 0xd641ab8adf02e2) (w 0x32ec1bf89b305d6 0x186436341718006 0x19c42f08b2907e2 0x85a175c6990d36)) (q (w 0x25ea65dc3cf0796 0x18aa787c09b1cca 0x5c443d4f118dba 0x7fc40c41718b02) (w 0x32d41a488550cbe 0x213429383670286 0xada789c82d111e 0x3c561e3872d0512))) (q (q (w 0x25043448a0b0b1d 0x282e3a6875111aa 0xdb478bc3c1041d 0xb4448a83e306e2) (w 0x1614789883e9e33 0xe2a789c2f502e2 0xb3c3a982b306be 0x2f54306888a9e37)) (q (w 0x223c3f68527059e 0x1fca78ec603107e 0x3c7433c4f1f8c1a 0x3c62790c1ff07a2) (w 0x127c266874b0eba 0x239452788b90936 0x16a46e9812f03c6 0x111c1d68601031e))))) (q (q (q (q (w 0xdec540800b0506 0x2b2c3068da11116 0x149c187888d061a 0x4bc5ad4f19911e) (w 0xb442d480e31ba6 0x111c445860100ee 0x2a0400580ab0c1a 0xe8c1d08da106f6)) (q (w 0xc3478c83b3079e 0x20fc187888f0a4e 0x3c8e22385fc9e33 0xe846d08a810016) (w 0x206478c8679079e 0xc1878303061a 0xc3c1818f210412 0x16140b880031e26))) (q (q (w 0x2f52789c585105a 0x223c3f6888b0a4e 0x18345eaca1d0c06 0x7fc77283d10d8e) (w 0x12c457b4f19907e 0x1c2c4e883e49e43 0xfcc5f049d18ea6 0x1e043e785070d16)) (q (w 0x86410f888913a2 0x149c1b3865f1c02 0x223c42688190286 0x3c5c1f1465f905a) (w 0x20fc78c865e97c3 0x3c4c00181710b0a 0x2d6c2468a129e2f 0x111c1d986bf16b7)))) (q (q (q (w 0x2b7c097800b1306 0x161441689b306b2 0x85a792c60d1116 0x3c94793c37b06ee) (w 0x1854306888b05a2 0x3672792c527107e 0x3c940014d9d879e 0x3c8e1418f229e4b)) (q (w 0x3ca64d98adf0015 0xdec1bb8d1b042d 0x3c947918f291e57 0xc0b8888f1e32) (w 0x1b0a0b8cf171e26 0xd62789c3cb1c2e 0x5c44434f179e4e 0x3c6637182ba82e3))) (q (q (w 0x5c62c0817110f5 0x2e5277ccef90755 0x1a5a5cac215053e 0x26dc65085c71c56) (w 0x3c9616883e30e9e 0x3ca62f182e90c75 0x284a5b9c3cf16e5 0x161a796c2d1092a)) (q (w 0x3cc62808f2f82e2 0x292a58bc3cf162d 0x199418482171d06 0x85c744888a9e67) (w 0xecc1e586bb1e4a 0x2644894f258c06 0x287443687ed1116 0xeb4135860d1432))))))) (q (q (q (q (q (q (w 0x20fc58b86031e4a 0x26164c285909227 0x1b1c1d6855704d6 0x17f45a8874a9e4b) (w 0x3c941d983a107c6 0x1fb424b82cf0132 0x20fc4898b5190da 0xb3c04c89e09227)) (q (w 0x3cd643687ed1e4b 0x20fa79bc48d1d45 0xec41d9826b1e6a 0xc0b889130756) (w 0x221c79881fd03d6 0x36661e78d989227 0x27d2744ce891e51 0x1fb429384971776))) (q (q (w 0x21b45ddc88f109a 0x7f4443883f1e63 0x244c28081710b0e 0x2ba657487069e6b) (w 0xb4424a8e6f1229 0x164c2e38bb29e73 0xb445484bb385d2 0x2a4415987bc9523)) (q (w 0x383a79dc0a305a2 0x316279ec37f029e 0x2f5441f4f3f85a2 0x26d47864bd58cf2) (w 0x96c5ea8de707da 0x2c5c10b825904aa 0xc0c18789b30cf2 0x16a25eac35b06b2)))) (q (q (q (w 0xe8478e85fb1ba6 0xd641878bd5079e 0xc3c58b867897ab 0xf3c58bc3ab042e) (w 0xdec1bb82171e1b 0x3d045ea88869e83 0x7ec0f581ed03fa 0xc28081710b0e)) (q (w 0x21c2001c9131e6a 0x84478641ed93f6 0x19f43278bb69227 0x134011851d09de) (w 0x84410a81890876 0x161c2a086991276 0x6840e085871c26 0x7ac10483cd0346))) (q (q (w 0x2a443c78d1c97ab 0x34743c78a649c27 0x624086812c8f1f 0x4b2786c3ed008a) (w 0x347279ac10d09fa 0x24fa7a1c49517ee 0x19343004f45878a 0xea46298da3062e)) (q (w 0x17ac2da851c9e8f 0x62407480e70c7a 0x7fc10882151e1a 0x17ec0d4811b0292) (w 0x3d1c4dd82a900e6 0x7fc79a81eb04f2 0x150449d8699042a 0x5c45ea81eb0b0e))))) (q (q (q (q (w 0x1ecc317888a81d3 0x286450e82b711c6 0x3a441d4bd5907e 0x125c16789509077) (w 0x1fac40b8cff078a 0x160c43e886b110a 0x5c441d8f0d8412 0x3d0a41dc83f0006)) (q (w 0x3d2e4458f4985a2 0x3a5a7a6c4fd0e85 0xb9c2ea863d1a4a 0x171c41f8de51e96) (w 0x221c2a086991276 0x7f40ff858719fe 0x3d46691863c9e9f 0x7fc3e48b191e9d))) (q (q (w 0x8540b880e91076 0x286450e8e6881d3 0x137c30e483b907e 0x124c2478ae30ec2) (w 0xb2416687f9091a 0xf941c583e10b22 0xe2a249c74b0f12 0x1f843fcc497128a)) (q (w 0x20ec24988b903ca 0x124e41f8ca3031e 0x20fc50c8a1d1309 0x18f423184c09077) (w 0xa740ee883b166a 0x2c641d6826b0532 0x20fc65183cd0926 0x22e43a5838a8927)))) (q (q (q (w 0x63c4be498583ca 0x155c3f6882d130a 0xf342c38de50926 0x7ec443883f1946) (w 0x3a40ba835f02e2 0x251624b89448927 0x21ac3f58cff0ff1 0x124c104858310fa)) (q (w 0xd7c41f800302e2 0x2c647a8449381d2 0x34740c7848d1102 0x22e44a081e50b22) (w 0x28c52d874b0ea2 0x221441588170ac2 0x20b23fcc21510d6 0xf14454487d8146))) (q (q (w 0x1ac0d4481d903a 0xaac62980f11103 0x123440e863d053e 0xf942c883b30592) (w 0x1d2c3c483e1122a 0x22e40f2882c92fb 0x21f40c7897d130b 0x20741648bb492fb)) (q (w 0xf8448a83e50b22 0x24525dac74b0f12 0x39a668e89439286 0x474005827700ed) (w 0x10fc1f9851d0062 0x38c06f847708f2 0x34ac31e823d091a 0x222c58c821105ce)))))) (q (q (q (q (q (w 0x21f45da87dd1cd2 0x37944be87c91632 0x33fc10a883f0ff2 0x124c0ff81fd110e) (w 0xd7c0c0816f02fa 0x38e001817101d2 0x1644074c4970fd9 0x2cba0b7c8b90f12)) (q (w 0x178c10b417d8792 0x171c7a4888b0303 0x7940c7817d107e 0x3794651882d02de) (w 0x1b9c3c1416f907e 0x1e2429a82451a52 0x107c10b86ed128e 0x2b1c38388b909ca))) (q (q (w 0x125c0c781e514d2 0x99c75d824c847b 0xeb410b83b3039e 0xb3c0b389d3047a) (w 0x7940c7817c839f 0x1cbc2f18709042e 0x73c13582b717aa 0x5bc3f6882d059e)) (q (w 0x150434c8ca30d02 0x7ec49d8de50b8e 0x5c42c38e2b107e 0x5be0fd80e30006) (w 0x1c2c1c58e9b0571 0x5f616787530dc2 0x25420b7c16f110d 0x5bc78641cf878a)))) (q (q (q (w 0x5be41f800302e2 0x1c0a4811b14f9 0x2f4c10b423d8352 0x17842ea8eed047a) (w 0x1a642e38f4b0bc6 0x379471585411276 0x221c11ec58719fe 0x38c0b781ff03fa)) (q (w 0x2f72071c83f02e2 0x9ac3c983ad0e16 0x5be50c883b0b22 0x16443c9817d0fd9) (w 0x20b442680e981d2 0x18415f44939946 0x22e423b8f2503ca 0x1dcc359813b027e))) (q (q (w 0x27d40be8e1f0e96 0x125c447884d06ce 0x124c3f6882d1122 0x221c2c18ca31bca) (w 0x21ec2c182090362 0x4fc247875680c3 0x79c2c881910326 0x14c445c894103ca)) (q (w 0x124e3a587510a5e 0x28c52d85611822 0x20ac441896f102e 0x1b9e435884b110a) (w 0xd9c608849314b5 0x2134051888f1032 0x33fc6f2882d1122 0x7fc0fe88870dce))))) (q (q (q (q (w 0x5c41c780e300c2 0x21ea030c83f0006 0x5f460b40e38006 0x9241e34493892e) (w 0xae4373c3230512 0x1b841c583e3056e 0xb3c2c887930ea6 0x20fa3fcc7e5092e)) (q (w 0xa241e340e981d2 0xf8c15b8361102f 0x1d4c370838b05ae 0x125c16785910f26) (w 0xe3c3fc80e90fc2 0x3a641f8ca30d4e 0x107c29a83e90f05 0x11e42c9844d09ca))) (q (q (w 0x5f43b9879308ee 0x3be41d643e9892e 0x226c49d453587a2 0x367410b86130706) (w 0x1b1c33885351de6 0x379407485570d8a 0x3bd410481b107a2 0x5c407185410b06)) (q (w 0x275c36140e980c2 0x16442468f1f126e 0x14d631187930f9e 0x85c2ec8b3f1bcd) (w 0x86410f87f11cd6 0xf1c18d831f1246 0xf8416482cb059a 0x14d43a9874107ca)))) (q (q (q (w 0x1fe424987f706ce 0xf440d886a7071e 0x14d641f83d102de 0x20dc3f0894513e9) (w 0x37946518535104a 0x158a29ac83f0b0e 0x164c22684e5083e 0x1dcc3c9847708f2)) (q (w 0x1e0e353849702fa 0x1fdc1b38f391e3d 0x1e0e2ab86c70f06 0x180c3de8a911a05) (w 0xdc41b688168ff3 0x1b841c583e3056e 0x215c16787f90ea6 0x1b1c35387830fca))) (q (q (w 0x379429a882d0aae 0x328c0d883d10b0e 0x14d641f838f0412 0x220c24b8a8d13e9) (w 0x160c435884b0fd6 0xc0b880e90a6a 0x3a64438061107e 0x380a29ac7010e95)) (q (w 0x4ec09f83410dc2 0x12542c88dfb0f26 0x7943018ae88e03 0x1c042ab81b90d8e) (w 0x39bc1b0836307c6 0xb4424a80a31e72 0x9e47a386c28e03 0x43477e47838c2a)))))))))) (q (q (q (q (w 0xeac0d482170292 0x150477a8efb1306 0x18f425b85748fd7 0x22c430d82e70ce2) (w 0x1e0c3f547f99b32 0x85a3c1c5411dea 0x26dc31785c717e2 0x125416883e30e9e)) (q (w 0x24ec2f1888b0fd7 0xecc1e782170706 0x150477a8de50f06 0x205e0fe81ff0b0e) (w 0x221a3fcc3cf0ff1 0x14d41f24817902e 0x20ae2478e748a6b 0x29ec2c8858f1b4e))) (q (q (w 0x1d4445c894103ca 0x1154220483b8e96 0x11565488ae11a3a 0x212e2af855b0ec1) (w 0x20ae2c8882b0b1d 0x21ae4a08f370b21 0x3ce41b387011041 0x12dc480487d909a)) (q (w 0x183475186c70d86 0xd9c29a82c91107 0x213441f80a3111e 0x21f641f887d1116) (w 0xf843b083bd0db1 0x21f643e882c9137 0x240621f86030bf9 0x1f744db8ae11522)))) (q (q (w 0x27843a5874f04d6 0x251605182d107c6 0x64c36b884b1075 0x29ec080813f1032) (w 0x22e44a081e503ce 0xd9c1f0874b0ea2 0x28c447884d12df 0x20fc43e83b3105a)) (w 0x161c6f2888710fb 0x3a40ff81fd102e 0x1860b8883f00c2 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8264983613820514803799),(6,2810232853474488918725725573283661103539609631),(9,282284484690553545800907612230),(12,886399526351577952744722546698),(30,65289927187896921448718471),(31,65289410570967669760229511),(41,124258572910733),(44,91284893901607603404111910),(45,626472924476854022259514900667),(48,8264983618219433795737),(73,1771099121151404851217),(82,23575750664013640577925126),(92,716152614698401870),(101,927837191354318991),(102,963870386419859607),(113,8265105218158151868569),(129,6937411062853300203674309803769935),(133,534854176828936409132123234440),(146,8117409665079062012051),(162,5903674262249740066958),(165,55616823422433217888854151),(170,1094475325906346131),(172,828762947891486858),(176,9335146994218279608473),(177,1099011912359174291),(183,39881018515447806904707021547917008910),(184,8265073692960760275097),(185,458091013175300982749267083404),(187,12706380445616954336313556516397462978586974087480039466262559),(189,2676388908366093767978904646179397409430421644),(190,15975128091652580843534),(191,932341341542989959),(192,1121528814004240556),(205,34457485285851971472023562),(206,1094498968627724434),(213,102265185861787),(214,3383607),(231,4612122918174146822173),(233,121508719665298),(246,569514682215606111830561718319),(263,222104838832168),(270,176473696845838),(286,343046002621444615715413945523199613345839),(293,891425031574052344718489616454),(294,270241818246037521),(313,8892118868581690892434),(327,4464580493531446706232),(328,710652844971044110869247746108),(329,710606902211027717935759237134),(344,3288653839),(345,1072112598092432306224916324366),(351,2139948428184489377798),(363,175925551767569),(373,76473745654660272726933661),(375,131953275027600),(376,1022594995413635990054074892310),(379,299612621560792135240014749727),(382,226503422312496),(402,7626493056676983223126425174900808),(414,7859263338288086687922),(442,36269877760486248263516184),(452,136351858475160),(453,175925618925585),(460,1139543212782420168),(483,37478951172067865624117276),(500,163351654897976397272055495985492438163470),(516,7674777890850203615367),(524,1035947225669755014),(528,891425031574052344718489354278),(531,824254950418882710),(533,133606166700233),(535,7416487435123968778406),(554,61151628041330302333717638000953901066),(559,15168282794),(585,240188175830048197267666640910),(594,132505379938511),(610,1080987069898670224),(611,8265100726655300206736),(612,1080987070167130256),(647,14564352151),(666,56826412856399109149679630),(668,69520835470079213196247057),(674,123709622419609),(676,136904298930380),(677,132506252378321),(689,4575211411229903487004),(699,138553499295900),(700,1585329197751664657),(728,1823983689688825871),(741,436972739998644274159407286052359592345647),(742,9334894773395344654475),(743,33853797224871843798024232),(744,36271648864101102147436584),(747,1085494517279621265),(767,1139547611231699126),(770,13577366650333038387277),(772,4132561606655254822952),(782,9187564032779745624237),(786,1121528812326486185),(788,13245271208861257801798),(801,4316799350066922192914),(814,391846156621463577),(815,74960116142604348650348591),(816,4237311748844564992579202210735489976996601903),(828,9335169527061367193780),(833,15200662114420499546160),(850,224308694499386),(858,309514329519489523862454132765),(868,215425445371344059221663891487),(869,4464580488031405129753),(870,216055242899462),(871,1734183115005848895502),(872,9335174032310597722319),(873,34456525915544702910005266),(874,222652312666118),(875,224851335921670),(876,224853617901608),(877,529900602323420399103912361998),(878,3023169),(879,235859270705244),(880,3547439),(881,11179569179658599784462),(883,37478951172070614336069660),(884,3318029),(885,9298276039463032750258),(886,3481873),(887,3514641),(888,2351385),(889,3449113),(890,3514649),(891,3547417),(892,463045192032744552131226492942),(893,37782510950181812616658984),(894,3416349),(895,3547421),(896,5131915129334377348520200770936861),(900,3514655),(901,3547423),(902,216057524879400),(903,218256548134952),(904,220455571390504),(905,216059672625224),(906,217711624732730),(907,846779546028261515),(910,96768768458891),(911,2140056523923073073162),(914,3350827),(915,837771247731761298),(918,3481903),(920,121508115734677),(922,34456525915544701768908806),(923,3055923),(924,544999332492312632),(925,3449143),(928,3547447),(929,116560246309013),(930,3416379),(931,1585380325042356241),(932,136355885244595),(937,3547457),(938,3187043),(939,3099395317538511470598),(940,3252563),(941,100948405351157325292437574),(942,222656742391880),(943,15838961803),(944,224306009833544),(947,8560329705972183711912),(949,3023183),(950,1508763056686546982),(951,2951834876848101343246),(952,3514703),(954,3187027),(955,103915929821352),(957,3383639),(958,188572754477144),(959,3514711),(961,42041886219060317052655892496213287057),(962,62871706699349633019265160),(963,837771247530205330),(967,4169450606599229636687),(968,1035923583082487945),(970,1035941177416278159),(973,1661885444017373222),(974,2941263),(975,31435871654542306642878486),(978,15532703509395867631641),(982,932341891634380939),(984,175925820325917),(987,202866405605456),(988,1085489020191482032),(989,1099011914909311159),(991,1094478076094660755),(993,1035943925054292115),(995,314456800247770870948035793811314557714566),(996,9298001285247925452954),(1000,508966136889966640),(1001,76473708761179823231574216),(1002,133605831188693),(1003,133605831123122),(1004,3416445),(1005,846779546229530781),(1006,3383631),(1007,8265105211560008229007),(1009,131953073455153),(1013,41376602814990298903135542020332290095),(1018,8597191663976556691608),(1020,626472924403012982425565495441),(1022,136351656902713),(1025,963870386016215063),(1038,1135039057962598461),(1039,1089973374874959933),(1041,3209985700644520189978),(1045,123323420653508954744807496),(1050,133051511185438),(1053,6510953093581538950479328233766918),(1056,75264635291046463315312792),(1058,4612194978516963917872),(1061,1837521980522823709),(1066,79167991570447),(1074,252227969492369422),(1077,15828445958451483123804),(1086,344406965935581853222206998984605817380943),(1087,1121530463943147702),(1088,711654513434574991),(1089,76473450430178505740484753),(1099,616564265526762257295689056408),(1101,792307015389084672314409549853),(1104,9150620988537844391975),(1109,1121530459982790758),(1112,1139544862318100653),(1113,14832836817),(1114,3383655),(1115,2941249),(1116,3383583),(1117,2629919),(1118,176473696845846),(1119,1616818657659502606),(1120,9150621011627119288416),(1121,2629935),(1122,270242368001884182),(1123,9150666047626010296409),(1124,6420237140058287759494),(1125,846779546229465235),(1126,436899747295854640),(1127,2941215),(1128,23021416385290413956956423100708689413285773762577),(1129,102816283074587),(1130,3449209),(1131,4464580488581496635440),(1132,544999333566021680),(1133,36574175493949131160223792),(1134,36574286196931022402813969),(1135,133606233923782),(1136,119311441690777),(1137,3383599),(1138,3579064711049407315990),(1139,1008927826257715356),(1140,36574175471427284195803161),(1141,4464634536726706651192),(1142,13872496542763753201752),(1143,1585333595798208599),(1144,194065882857486),(1145,21476384824),(1146,3088743),(1147,846779546028318867),(1148,824256599686439062),(1149,100617260703894),(1150,9150666051479267770566),(1151,119311240405195),(1152,11409399883),(1153,116562259992721),(1154,1121528812259319953),(1155,63174011941252126548869255),(1156,238046348001294),(1157,102816082608270),(1158,11142297321521979711530),(1159,828762948495417479),(1160,9335147008512400974026),(1161,76473708517959602951004314),(1162,175929444204591),(1163,846779544618811526),(1164,175932329910328),(1165,828762948696744083),(1166,1585384724699553872),(1167,1094477525801844870),(1168,113812808974422),(1169,1396182408629731366),(1170,1135043461982617785),(1171,7933005284633293947047),(1172,34156139369264188121284678),(1173,72846340956976084891861126),(1174,129754184671371),(1175,132502896615563),(1176,166578092195854),(1177,2250768515211653799950),(1178,139104596893867),(1179,139104396050640),(1180,1044962122311065775),(1181,1121523864993988761),(1182,1139547611231568050),(1183,270242368001851406),(1184,3514721),(1185,194071386062895),(1186,4169401053256949817375),(1187,3481935),(1188,24181431311148993462222862),(1189,157786428899408),(1190,102814874558598),(1191,86322065752122),(1192,436899746759016496),(1193,139103322218696),(1194,1040432131049119914),(1195,1843278),(1196,87420771614766),(1197,1445681871819423758),(1198,2629943),(1199,247724370334785558),(1200,1292563883072208918),(1201,3449175),(1202,2810143),(1203,3247018808625449877526),(1204,842269349196734606),(1205,7896026205551691227270),(1206,1891538234929102862),(1207,386273865842106155960316977166),(1208,1040432131183337622),(1209,2892119),(1210,1121530462063755417),(1211,112713499254954),(1212,931005871208383140415272714336),(1213,213310893555784),(1215,1139547611231617208),(1216,9187573042176412975271),(1217,103366643826827),(1218,227059754549262),(1219,1589797059895279630),(1220,436899747295887408),(1221,842260551895695494),(1222,102815008776326),(1223,102816149790886),(1224,129755929600175),(1225,1139547611231699122),(1226,133606502359210),(1227,270242369075724302),(1228,4169401058206027431950),(1229,3579064711052628901902),(1230,9298280537558256320614),(1231,792729753094414482),(1232,1139547611231748312),(1233,2744607),(1234,1139543210634641553),(1235,1085494517078286505),(1236,3247018808625449869326),(1237,1139544312227045589),(1238,138548934582331),(1239,1771099121151404851214),(1240,9150670557827942449320),(1241,842274297670213779),(1242,132505715417264),(1243,3481969),(1244,129753781854347),(1245,13557538989),(1246,1135039063399211180),(1247,4169450606595873783822),(1248,6494024117452704669832),(1249,833263249520951440),(1250,1035929631336022183),(1251,126456051392551),(1252,103366643761203),(1253,103366642786347),(1254,102808431255595),(1255,102816753819802),(1256,15975272211790069817375),(1257,134702725243050),(1258,1918659564040838266886),(1259,1693488165703065656),(1260,87420772081680),(1261,842260551895736336),(1262,455616342022563348727372857480),(1263,977373487780929670),(1264,270242369075757070),(1265,842272098110234792),(1266,136349642858551),(1267,139104395927756),(1268,13872496542762075086873),(1269,108202661326189092844003375),(1270,139104060145781),(1271,15167873163),(1272,15167774859),(1273,4464364297656769839142),(1275,139104396001450),(1276,102816149790862),(1277,4464621031976144928815),(1278,1441290983744380984),(1279,846779546229424262),(1280,139104597450972),(1281,1360165705768886314),(1282,1117027414004408500),(1283,4169211886128809058326),(1284,270246767659204630),(1285,97025631923318545212702776),(1286,139104060407989),(1287,103915594293390),(1288,96218677321870),(1289,76472675166977817615925296),(1290,8006792252681929171110),(1291,76473450484245341574242449),(1292,1080977169931051089),(1293,1085494518957596873),(1294,131951059410991),(1295,3449191),(1296,121510599155912),(1297,9150670557827942711496),(1298,851282596235452572),(1299,136351858401432),(1300,121510196502728),(1301,9298280542513307254996),(1302,13872496542762007986201),(1303,833265998635532440),(1304,9187577558973267247304),(1305,1914056233065988110),(1306,1035929630799093894),(1307,69519986937908557633470598),(1308,8486326530506415587462),(1309,1042418959786412277014991396902),(1310,1094477526070509718),(1311,1094477526070542490),(1312,1085495067505270953),(1313,954875282531164297),(1314,66497229585940075653529739),(1315,1585320401323089945),(1316,1121530462063894697),(1317,136905573990569),(1318,20871315504),(1319,3247018815222519644182),(1320,1288077324264357913),(1321,1094498968359362743),(1322,134156727935186),(1323,170976138674190),(1324,2066283061724846407694),(1325,175930249510941),(1326,1099011912292032595),(1327,1121528813870252208),(1328,188572754444368),(1329,3579064714900986707990),(1330,13577312604388730871887),(1331,3579064711049407315982),(1332,3579064710499651502097),(1333,1288061931101593622),(1334,515043509127709532471063355532),(1335,5866758253904959512715),(1336,29319698144468333356040209),(1337,3247018808627060531226),(1338,1094477526070411403),(1339,623993417178057513059625566343),(1340,1085494518957400233),(1341,1585333595798102089),(1342,569517707998579937309006938246),(1343,833232459302371388),(1344,100616656593031),(1345,15052980059495773888584),(1346,59489727883929521748681010505543049230),(1347,9187577559523492823249),(1348,3579060207452397428761),(1349,1094477525802115206),(1351,1950088878576943126),(1352,13577312604388260962351),(1353,69520909405732027682111622),(1354,12987629351754437238876),(1355,623996742240588306150480822446),(1356,8486331036855090659496),(1357,4169450606599229603919),(1358,1288077325875011610),(1359,13208413754460270772294),(1360,824256049930616982),(1361,112713499369645),(1362,950360688727310483),(1363,1121523315976634537),(1364,1040455771153162409),(1365,1121529913046130869),(1366,7896134317234737184967),(1367,8966162581944348033224),(1368,8560329705974331457736),(1369,1040455772629491847),(1370,1121530463808970968),(1371,1139547611231781084),(1372,1080992019110232231),(1373,1121529911972389045),(1374,1099011914909532372),(1375,9298276039463033012434),(1376,175929981108249),(1377,4464634540575601393744),(1378,1085497266327126161),(1380,11437373169657520209951),(1381,1139547061408456877),(1382,129757540368588),(1383,1139544861982859464),(1384,100949475365906288218857546),(1385,851278747542053002),(1386,193528073035864),(1387,1121528814205984976),(1388,544999332492312601),(1389,1288072926217846801),(1390,1441214006856900633),(1391,101167352135815),(1392,12322934001327489499150),(1393,224858516987944),(1394,9187573055923462873301),(1395,100615985488010),(1396,1292595222710714416),(1397,15680241428789941633041),(1398,111611974123661),(1399,73450729886136926427529384),(1400,950361788171845811),(1401,1445722007819452472),(1402,4464621029226359226415),(1403,8892393607397393498168),(1404,186368428949510),(1405,604188184661825966002705719318),(1406,1094475876803010707),(1407,8597223194669492920498),(1408,828762948696940713),(1409,3247018815222519644185),(1410,29058629688),(1411,9298253519815964197066),(1412,12618009843415447429145),(1413,846779545692659851),(1414,1139543212044173516),(1415,113650834099513976660099128),(1416,1585403414786572375),(1417,1508749307959001105),(1418,175934276608029),(1419,626472620216036571570293244058),(1420,130304678666394),(1421,508963937866678320),(1422,139104395952309),(1423,9335169527061703000269),(1424,544757697290793403921059741836),(1425,129757540491469),(1426,129757540491470),(1427,103915929870504),(1428,139103053611165),(1429,1121523314298642585),(1430,1094507216106086601),(1432,1121523315976626377),(1433,132506990485703),(1434,132506990485680),(1435,842269348726972551),(1436,9298276039463368556754),(1437,133606502359242),(1438,1139544311555875029),(1440,1139544311555596466),(1441,1040432681274646678),(1442,100948257772699486318157842),(1443,103375628089503363965288518),(1444,133606233923655),(1445,1103480874954039442),(1446,436899747295887416),(1447,23689920568),(1448,5132033999688994915414382190796847),(1449,111230141562606080072745008),(1450,127008761258150),(1451,3579082729847842537501),(1452,1135043461982617789),(1453,2821343750494885970730520556596602729767624726),(1454,1094504467327066318),(1455,1089975025887764626),(1456,968390481809039495),(1457,3579082725447916797974),(1458,900812295659192457),(1459,1139544311555645621),(1460,76473524271210642504515772),(1461,846779546028187787),(1462,103366643654795),(1463,12618036865563303231567),(1464,12618036865563303206934),(1465,139100771688602),(1466,1094477526137757862),(1467,21476352060),(1468,12618090908207934595091),(1469,132506319446221),(1470,132505379938449),(1471,136903762043084),(1472,1121523315976560841),(1473,8560329705974532849870),(1474,136903761952921),(1475,1085495068646342861),(1476,103916265373864),(1477,139102986518701),(1478,139104127451336),(1479,175930249535544),(1480,139102986395821),(1481,1139547609687875765),(1482,73148756690155549895319725),(1483,8929070911221921120426),(1484,1121528813937164464),(1485,842273746773524627),(1486,1121528813869989969),(1487,9187518998433074962585),(1488,1121529912375042229),(1489,842273747780214938),(1490,139102986281117),(1491,1121523865061089449),(1492,1121523315305275561),(1493,1139547611097399465),(1494,139104395853929),(1495,623997044361407791259610415304),(1496,1139543212446982356),(1497,106394364217918954043875416),(1499,103366643826861),(1500,75264598474125007253782681),(1501,74960116079521517602988079),(1502,139104597278893),(1503,202866405638224),(1504,235851754438736),(1505,1094478076094898330),(1506,1121529911972421813),(1507,116562125742280),(1508,1017924578943811722),(1509,9335174029561080512725),(1510,113809252556943),(1511,132505111208081),(1512,15090724729618677604366),(1513,134702725243034),(1515,9335169527060629192904),(1516,9335169526510806311126),(1517,205066502307889),(1518,157240564899854),(1519,1288077325875011598),(1520,14906410392028600139805),(1521,1121529913046376658),(1522,1121529913046393045),(1523,1094477525197996179),(1524,8965964399369138708614),(1525,1099011913835520147),(1526,119311374639259),(1527,1044962121035997319),(1529,1121523315305160857),(1530,1842005786189193256),(1531,1589832797848731696),(1532,4169432588351825117201),(1533,6936818046012461826194),(1534,8965964399367460831366),(1535,1139547609419415733),(1536,2066283061724846432270),(1537,1139544312226742453),(1538,1950089428668301334),(1539,1135041812513890484),(1540,1008923974476701785),(1541,9150679567226287751366),(1542,15054128499941815549969),(1543,129755929501835),(1544,563003285641297949),(1545,563003285641232413),(1546,6715326495140123959319),(1548,102816284008602),(1549,133606166577322),(1550,132506319282349),(1551,102816283836555),(1552,544988887400284185),(1553,1445681871819456526),(1554,1842004685268148230),(1555,1121528813870096557),(1556,213308745850927),(1557,123709890822301),(1558,222104838873135),(1559,102816485294234),(1560,133605831155925),(1561,792729753027223687),(1562,103366643802266),(1563,8892272006913349509262),(1564,133606166700245),(1565,1085463729074946190),(1566,119311374639250),(1567,8486322025257252274310),(1568,1139544860908757171),(1569,1121528813937500377),(1570,1044962122311000233),(1571,124258639757450),(1572,36573843430029008950460454),(1573,8117414157133615882380),(1574,70427603630808318149271692),(1575,1049465169229701254),(1576,1040428282691272873),(1577,103366643761299),(1578,1085497266528559277),(1579,544755278406032920444406988938),(1580,55617339480846288808042510),(1581,1896072624640639014),(1582,1103514961828012178),(1583,571996609764109550677930729494),(1584,9150670557827942441133),(1585,1950085030084952078),(1586,8265082710607321956496),(1587,1135011021960126620),(1588,6899906535768877908119),(1589,98416425255046),(1590,8966135548799832473746),(1591,1896081971361939512),(1592,18438037404183536125165574),(1593,1040432681274695830),(1594,8523413684433464967302),(1595,114912857038895),(1596,175925820260381),(1597,69823804979450584575099014),(1598,1040455773166289031),(1599,11142297321521979711502),(1600,65289336892081614470955143),(1601,1612398074918617126),(1602,189339823020901686111294472016463264439849721583337503),(1603,9335151502765642449052),(1604,4169211884478937636886),(1605,1445681871819456550),(1606,1445686270402904102),(1607,9298240001317547622554),(1608,127008760782983),(1609,851206721006551054),(1610,8486511180284925698087),(1611,87421443301514),(1612,1139531665762648237),(1613,8597079050343285055622),(1614,138554572750960),(1615,138552290164795),(1616,1657386792527921199),(1617,927828394320977935),(1618,12322888959833724805134),(1619,13577312602188029493265),(1620,31133086873890274500878350),(1621,12617969311018801094687),(1622,1585329197751664719),(1623,1914091971288039472),(1624,2066283060625334804494),(1625,132506319167658),(1626,3209985700644520189966),(1627,846779546095444138),(1628,846779546095444141),(1629,139100906021032),(1630,14942254558507151458323),(1631,8892118868581959295122),(1632,824256600088977543),(1633,76171477315281164491440278),(1634,4464634536726975152184),(1635,102816283992218),(1636,136351858450599),(1637,69823103782471361639809159),(1638,8966158068998334627974),(1639,133606166544550),(1640,133606233923750),(1641,102816753819818),(1642,101716571013289),(1643,121510397894802),(1644,9003105604190109843602),(1645,9335169526511208620205),(1646,139103389049005),(1647,139103388950701),(1648,842269349196808334),(1649,833262149740863630),(1650,9150670554525783662760),(1651,136349643186265),(1652,1085495068646342832),(1653,36574175471427282584936465),(1654,139104396050608),(1655,968374537145409671),(1656,1585386372356235281),(1657,138548934877277),(1658,1139547611231781052),(1659,435806883542358030672054009992),(1660,6899802946929194852494),(1661,1017926778034184330),(1662,124258371461295),(1663,138553498763357),(1664,102816753770665),(1666,123709286932626),(1667,1040455770549117063),(1668,123709286916241),(1669,96768768532615),(1670,1040432681274704047),(1671,828762948562706598),(1672,1139540462124204220),(1673,3062420740409147867142),(1674,132506319184045),(1675,9187577558973266985127),(1676,134702725243019),(1677,1139524517728985244),(1678,1585329197751697487),(1679,13577348635934797389872),(1680,13577348635934797389871),(1681,132503232192657),(1682,134705611301043),(1683,65289410570967669760229521),(1685,1121528814205984944),(1686,1139547610761617589),(1687,1139547611097161909),(1688,977399328988913830),(1689,139104597450940),(1690,9335151512112900833489),(1691,9187564032777598115985),(1692,1139544860908757149),(1693,7896161342680993431751),(1694,1508732266602610702),(1695,138549068783646),(1696,1085497817962438868),(1697,139104060145757),(1698,914332989542064274),(1699,138550948642846),(1700,128106460790951),(1701,1117015867252736089),(1702,9298086833846011830353),(1703,134704335896755),(1704,1080981022584717456),(1705,96768768655499),(1706,8929061902373466046630),(1707,626464157735231702525732356240),(1708,128104850071694),(1709,846779546430840979),(1710,846779546430857363),(1711,134702725243055),(1712,918845935957803149),(1713,1121531011081502901),(1714,900812294585450633),(1715,75263159357832243644145800),(1716,3579082725449796026397),(1717,614088687900872197106937569428),(1718,554662729721712285920464666768),(1719,1121496924677357718),(1720,13208337187767973437478),(1721,114912791191690),(1722,599232499111751435999570624679),(1723,9298194954321929101383),(1724,9150666051479267508390),(1725,9298276032309361516649),(1726,1099011914909589718),(1727,1062973769357050028),(1728,8966180596340978229422),(1729,284361177878818876202887401364310283138205017373548591),(1730,1121523863249158325),(1731,8265069165717538734161),(1732,932341339932188806),(1733,14228717645),(1734,1135039062660710570),(1735,103366643810479),(1736,711654513434615946),(1737,968375087236792473),(1738,1085495068780265643),(1739,76171477315281164759933111),(1740,1139543211641364653),(1741,76473708765689468830515373),(1742,1139541010403442861),(1743,73450729886136926427553966),(1744,842273747646120104),(1745,7490224873471770607772),(1746,13872496542763753201720),(1747,1841989291971141638),(1748,133056746537130),(1749,1085463728873529489),(1750,1121529912039489715),(1751,846779546363822234),(1752,1094478076094898346),(1753,896317493198766215),(1754,1094477526137757831),(1755,6899911046515666509959),(1756,12987516721075648659486),(1757,101167351849095),(1758,136903225057464),(1759,9298262511619103187123),(1760,842270998598623371),(1761,851276548451647627),(1762,828762948696760467),(1763,846779546565165203),(1764,1017916331868340363),(1765,1135039062660751530),(1766,5829819707764255350814),(1767,842272097640333373),(1768,968375087236792467),(1769,8523238036351483216022),(1770,69823804974949733793865862),(1771,7600770183740147687454),(1772,842274846889312426),(1773,136901614297260),(1774,1139513522210095258),(1775,75264635254996223537774744),(1776,2213861516815712436238),(1777,851280946833752214),(1778,1761358),(1780,8486430115490425069607),(1781,76473745654669068887064752),(1782,85765866643483),(1783,1288115259294605326),(1784,1139547611231748280),(1785,544755279439118145865691332752),(1786,4665414770292676692496626244517935),(1787,1085495067438088337),(1788,1589814102325452822),(1789,34155733486838173420216342),(1790,12322780866295170981919),(1791,100949106358957323512569887),(1792,11437373169657520111647),(1793,6125438744705404038538038238920710),(1794,1094478076094898349),(1795,3210003715042895454234),(1796,1360181098931675174),(1797,175929444237359),(1798,175925887426585),(1799,6899911046515666370695),(1800,1135039063398908045),(1801,4169450602750603288623),(1802,118207768879242),(1803,134702725259445),(1804,2914801762269296582678),(1805,5111721881337825933207185560600721),(1806,15975272211790069809183),(1807,252227419736555537),(1808,1080965627274182828),(1809,837769598330101899),(1810,594274089419844137426158207116),(1811,1121530461325557913),(1812,1121498024121827481),(1814,1099011913835569335),(1815,227051231723542),(1816,8744693534779314937998),(1817,1824026575072108616),(1818,8486466160789045043374),(1819,98967926202513),(1820,1837537373954220104),(1821,1040432681274515591),(1822,8523413693231168536719),(1823,1288072927291629594),(1824,74962256293718159898493070),(1825,842259452384067718),(1826,9335156016812308357286),(1827,13208337187768711438383),(1828,11843372707403870634032),(1829,932345739992227975),(1830,1121530463808970936),(1831,1121530462734844057),(1832,8892380109249002995888),(1833,1085497267669303441),(1834,1085497266797142192),(1835,139102114128042),(1836,132505044361386),(1837,1657386792259280913),(1838,1035927981732978822),(1839,96768768655375),(1840,96768768688167),(1841,963885233048445062),(1842,1751930493697449994),(1843,1139543212379472041),(1844,4169401060405050540079),(1845,9335137972173134995613),(1846,8523413689380864647334),(1847,97025631923314147166126128),(1848,132504641470601),(1849,133606166569126),(1851,467996044942069503757403734160),(1852,1085497267669598384),(1853,1049465169229701263),(1854,227051231723534),(1855,2176968032516651081750),(1856,226503422304281),(1857,1139547610828972185),(1858,1139547611097522352),(1859,1121523864255791257),(1860,9335174030106742169745),(1861,626472924550591456755938697361),(1862,1139547611231649980),(1863,9335174030110232223920),(1864,1139543209292456105),(1865,36574175471427284128694297),(1866,117658415185998),(1867,8892393617298904694929),(1868,1085489020795486384),(1870,13209463093723271061542),(1871,9187451442788792869017),(1872,1139547611231740086),(1873,139104395854000),(1874,7896026205551489368087),(1875,1292559484488859662),(1876,13557440685),(1877,1085466478122434705),(1878,62870636653085369849487502),(1879,139104060121269),(1880,1139543212715114672),(1881,626468994213399527222456688796),(1882,9335174031207529119901),(1883,1139544311555612853),(1884,1139544311891157173),(1886,7464553207068291335786636750848048),(1887,1094504467326804141),(1888,103916131229862),(1889,1085497264984948905),(1890,1085495617529675945),(1891,76169300342745599445246101),(1892,88520954880030),(1893,136345952133207),(1894,175929981108279),(1895,9298001282498743730330),(1896,1982589),(1897,2064626),(1898,138551015956659),(1899,1135009922784092310),(1900,4612231005115496497208),(1901,124531165899530459224408120),(1902,65288783413194361027068039),(1903,1288072927291629590),(1904,10551929466763308425241),(1905,824254950418817166),(1906,995398333932773533),(1907,436896997912944662),(1908,75264598361503676259762278),(1909,11142045110595588571147),(1911,8965959893568810270854),(1912,824254950418858126),(1914,1139547609419391129),(1915,5132066189153068790145793173717145),(1917,5132066189152146416907261819691153),(1919,9335174031210079502548),(1920,76473745663671871638831260),(1921,9335174016915152912537),(1922,5132066186432247785702687350333529),(1923,1121530462130831532),(1924,189339823020911214349996956653887383641880227559956511),(1925,1062973771102150856),(1927,207996898847095434571656912911),(1928,1445717610041507888),(1929,1139540460647669941),(1930,70617752445910724691025707486394155022),(1931,824256599887650966),(1932,463043373957952102340797653006),(1933,130873119879751747946815502),(1934,76473708743134634100662359),(1935,1139541007517220880),(1936,72846488427309044264009784),(1937,129756265144459),(1938,355817359065563153),(1939,101717107900569),(1940,1121528814205477009),(1941,76472195884946658480586905),(1942,76472675166977817615917103),(1943,67707741947151580107358361),(1944,74961001694399680695951407),(1945,626472924476858505515962302617),(1946,1103480875222524053),(1948,76471494575357099600445487),(1949,3793266213129845087191333341618207),(1950,9187320822454532907143),(1951,55617339719543666128445454),(1952,76473708517960702663803033),(1953,4169432588352093806640),(1954,4611902208253878255630),(1958,134702188167317)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2084689,get4 s2084689 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2084689 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e7c0948edd047d 0x54c1ad825b0a82 0x161a074c37f1276 0x3a46df481783f6) (w 0x364c2a082090d32 0xdfc001887b0b06 0xbac2f5497d80c2 0x137428e89270b72)) (q (w 0xd6c12d80e907a2 0x54c49d8209061e 0x21ec2c18d930a82 0xdfc4d9800312fa) (w 0x7f4797400380c2 0x137428e40e98006 0x8fc5cf82eb8b72 0x96c7a68189006e))) (q (q (w 0x24ec187869906b6 0x3a46c9854102a6 0xdfc4d9800303fe 0x29ec415400380c2) (w 0xdc415986d90f26 0xef41e0853506be 0xae2074c0a30766 0x1d2c41d88e3002e)) (q (w 0x28c07483e3127e 0x1e2453d884a81d3 0x7941b888b90db2 0xef41e081b90a6a) (w 0x212a26ec0a30766 0x4040c980170dae 0x25040f282b914f6 0x1d2c3a888b911c6)))) (q (q (q (w 0x28c26e83e3127e 0x20ae0fe858689bb 0x20ee1af8ed51b25 0x378410c8a3d1da5) (w 0x54c41d85350766 0xaea41dc5831946 0x1b8c13589278432 0x1b8e1878db1147a)) (q (w 0x20ec4bec2cf0fd9 0x20ee2c1882d107e 0x164433c84971e3d 0x364c3c9830f0606) (w 0xace29a835f0566 0xc3c371835f1b25 0x25f415946e382a6 0x328c6f2816f0c46))) (q (q (w 0x105a0b7c83f0b06 0xfb4094802f0f8e 0x1d24502867b0a3a 0x54c6c9835b0606) (w 0x85c30d87e28567 0xd7c1bd83770a6a 0x155c36386c50566 0x160c65186e302de)) (q (w 0x160c416883f07a2 0xc030883b110e 0x5c407185830412 0x1d2c0c78e7c82df) (w 0xd7c1bb83e10f92 0xc3c3718d930766 0x379441680a31da6 0xf3c78b42b38b06))))) (q (q (q (q (w 0x1d260a9830f0dc6 0xdec1ad825b19d9 0x220c1e78f171b42 0x3a416482d11116) (w 0x13c428e40e99032 0x12f40c483f1082e 0x374c12d863f11c2 0x10c1bd8a8106b6)) (q (w 0x366458f8f171b42 0x137416482d11116 0x1d2407485571032 0x221c074c1530146) (w 0x381226ec83f111e 0x368478b4749879e 0x379426e882c8f8f 0xc41f81710566))) (q (q (w 0x7fc03080e30b06 0x50c126400382de 0x21343f688910776 0xd7c34d406190ba) (w 0x186030883e81c7 0x5be38383951465 0x50c5ef82cf049a 0x217442687ed10aa)) (q (w 0xc0b8c87b107e 0x224226ec585105a 0x220e42e883b8d42 0x27d62d185c71c8d) (w 0xb4463b8ea31115 0x1d2c1f18a338592 0x50c1dc8a6b1172 0x20fc42e884d1032)))) (q (q (q (w 0x20b4546c87b1106 0xc2c284dd03fe 0x2cbe3508858958f 0x22242d188b513d5) (w 0x31e475085ff0e96 0x1a8c4368819111a 0x213441f87ed059e 0x220c42e858703f6)) (q (w 0x2cfe001887b158e 0x2e7e10f8d3d1949 0x22e4148874b1629 0x28c2b083c503ce) (w 0x209c43488130286 0x2aba148c84710b6 0x2a144ce88a30bae 0x287c39689471152))) (q (q (w 0x1c1c16482d1115a 0x24fc35086a30e0a 0x15860a180a317be 0x2cbc4d68c9f1a7e) (w 0x175454a42918522 0xd7c36c88611096 0x26bc432821b043e 0x16445ce88609153)) (q (w 0x1b64700884b043e 0x22a416482cd07ba 0xef41e0870110c6 0x1cec0a18ee70766) (w 0x2f7c45c87890e0a 0x148454147018146 0x1b64425858f0b22 0xf8416582cd06c2)))))) (q (q (q (q (q (w 0x1d2c3c48701127e 0x50c5ef8ee71172 0x216c41388130146 0x27d44384701908e) (w 0x3a842ff835f0d2e 0x1d2c43a83e10cca 0x1c1445c86a3143e 0x205640a83b914d6)) (q (w 0x1b261ca83910d91 0x1cb43828a1f1509 0x28c5ef8707128e 0x25fc25b8b8490eb) (w 0x227e44e889f1d46 0x227c7508e851149 0xb441af8875113f 0x1b2449f83e10592))) (q (q (w 0x2f7c35188b90e96 0x20b40a188150146 0x3a8c2468ca48d93 0xd7c42986a3113e) (w 0xf8c1f082c905a2 0x1c1c45c89470e96 0x28c1dc819503ca 0x1b2442488251022)) (q (w 0x7fc41f82910e02 0xee42b0429183fa 0x20bc42f881b0d92 0x20fc148886f109e) (w 0x2b1c59f81fd03fe 0x20b2148c00310f6 0xd9c70f45618b0a 0x221a364c88f0fda)))) (q (q (q (w 0x21ec41f84dd1e62 0x197c41f44dd8522 0x1c0643d88870cbf 0x204629383671699) (w 0x1c0240ac1090c85 0xa4426e81ff03fa 0x1376001885c8523 0xdd2380c5210ec1)) (q (w 0xae41de83c10492 0x1cbc3a883e307ca 0x31641dd889086eb 0x20fc42a87ed059e) (w 0x215441f481b86fe 0x1a8c75a888c90eb 0x25f41bf8c590766 0x20fc104881b10ea))) (q (q (w 0x21d60f084dd0522 0x3af445585c70031 0x1a8c44686651be2 0x4bc09e835b0432) (w 0x22e445a89b714d6 0xee41f1874b0e9e 0x227e519883e8033 0x227c62c809b0031)) (q (w 0x6641f88190772 0x21ec43a81ff1076 0x161c26e829106fe 0x147c5e0487583c2) (w 0x2644bf8375113f 0x1fb444682cf092e 0x161c0fd881910da 0x1a0419f81670d46))))) (q (q (q (q (w 0x21d41bf85611076 0x3b2441f829109ba 0x18f243ac88710ea 0xe5c1f148a588fe) (w 0x22e447185cb03ca 0x128c5fc86830b92 0x1e4c1ca8c628b97 0x183436343959622)) (q (w 0xe561d983950aae 0x27843a5839d1cf9 0x172c445839507c6 0x223c42a87ed0a4e) (w 0xe564be86a7067e 0x1de4425841d168d 0x50409e809b0dae 0x250453581e50b26))) (q (q (w 0x1d2c3a888b90ef6 0x2d5c1f1855b0d46 0x206429383b9032a 0x7fc51985cb911e) (w 0x20fc26e883b072a 0x221c43a829110f6 0x4bc478858e8523 0x86436c835b1096)) (q (w 0xef41e0835f06e2 0x13761f183e50572 0x1a0e0b7839703c9 0x161a3bcc75d1859) (w 0x1584148c1e10522 0x1d4c63c88189153 0x125c447891d0f26 0x217443688170fda)))) (q (q (q (w 0x205e00188751152 0x20cc192848d1759 0x25047968a7b0b26 0x155c2af855b11aa) (w 0x20e4351874d0ea2 0x149c35083e31312 0x7f440788370772 0x2174436881703fe)) (q (w 0x21ec43a82911152 0x1fb2148c003107e 0x22a414882cf1056 0x3192148c887107e) (w 0x18342fe8ea3166a 0x1a041f48492864b 0x37943f68167109a 0x160c2c08ca30a02))) (q (q (w 0x14740178c9a87d3 0x1a641ad8d4f04b6 0x54c1bf8d931276 0xfa641f854107d2) (w 0x11342adc52f0ac5 0x1e4c23b8a7b0b26 0x2134249817d0ee6 0x20ec3538497111e)) (q (w 0x16046518de50fda 0xd7c1ad444d8b06 0x115c2ad44938432 0x35453d85910b26) (w 0x22e4376878908af 0x115a2adc4970e0e 0x115e24b86ef1282 0x1cbc1f18393056d))))))) (q (q (q (q (q (q (w 0x156c0f284570ea2 0xb3c447883b0d4e 0xae424983e48727 0x37941c987ec88af) (w 0x1604651885d07d2 0x8240d88003107e 0xe4e44382910b06 0x22421f4c0a31bc9)) (q (w 0x1a8c350888d12fe 0x20641dc83e106be 0x37bc45c85410e96 0x1ea249c83f07d2) (w 0x16440df826d091e 0xbd4374884b073e 0xdb46c98c2d0db2 0x213416582cd06be))) (q (q (w 0x6544b783e307c2 0x379440c8a7b0772 0x1c0c3a286fd111e 0x37bc45c87890e96) (w 0x2174249807b87d2 0x3441488003107e 0xe443839303fe 0x22e4396874b08ad)) (q (w 0xc41641bf8e0e 0x1a6a001c2910b06 0x36d44ff426d8baa 0x1c046064291861e) (w 0x1b641e3849d0942 0xf8c3c4887b0526 0xa2419188b90e96 0xadc1c583e30492)))) (q (q (q (w 0x22e4396874b0572 0x25416781b10e0e 0x21ec0a1884c8727 0xe3c1c981e7073f) (w 0xe4e41f87ed012a 0x3cf40df8bdd16e5 0x3b4c5b6800b029e 0xb3c1bf89b30522)) (q (w 0xb3c62c4493812a 0xecc249455b812a 0xe4c3f6837f0ab6 0xe7c3644393907e) (w 0x1aac53f4493909a 0x224429388d10d66 0x1e4c0f0888f1622 0x350a364c0951e36))) (q (q (w 0x3c6c3c98b111e3a 0x1f1a380c83f012a 0x1d160a78a811596 0x124c36483d10e01) (w 0xe4c3f6887b107e 0xe7c7a288908727 0x14842c744939032 0x1274250884b0eba)) (q (w 0xd8c14986d9041e 0x387c3c983bd0782 0xe7c5ef817d049a 0x2541678819109a) (w 0x21ec3f68393107e 0x1284128803482fb 0x1b3406a80d30dca 0x6440db81930282))))) (q (q (q (q (w 0xecc0f281e70a6a 0xdd42ad86ef0e12 0xb3c19f81671032 0xdfc340883f012a) (w 0x1d2c26e403590f6 0x2f4438388b90e5a 0x149c2c984a11096 0xb3c40c888f1622)) (q (w 0x3c6c3c9883f012a 0xd443d883f012a 0x25fc61e8e2c806b 0xd43f640d38cca) (w 0x85a01ac39302fa 0x2e5410b41419b3a 0xf0c02c41418282 0x1e8c3a986e107c6))) (q (q (w 0x1e5c39185a50b5e 0x181424d8bbe82cf 0x149416881670eba 0x2574700417d8a42) (w 0x1ac465741b7922a 0x5f42c789890f1a 0x6dc1af869b0b8e 0x87c1c782d10d3e)) (q (w 0x9466c5875c82fb 0x16bc1b08e1d0f45 0x1e5c0b385a5185a 0x3b4434f866704a2) (w 0x9462908525043e 0x1dec54e8d131955 0x163c3c987890e16 0x171c2f082508527)))) (q (q (q (w 0x946445869b0d32 0x2a741f0818f1b9d 0x1cfc0d687090e96 0x9441af83811c02) (w 0x87c0be888b120a 0x185c712417d871e 0xfc478584a70112 0x169c43f8b810cce)) (q (w 0x224431182519da2 0xe0410b43759112 0x175452f869b05ce 0x2fcc1ba888b0962) (w 0xa4c048817d1112 0x213441f809f0136 0xe4e448838f0362 0x38940448e9f042d))) (q (q (w 0x126c3ae820f050e 0x164224ec623091a 0x1a6c2e3849d17ee 0x2f2c1af836106c6) (w 0x24431182d1036e 0xe4c77a85210a4a 0x27c04d82930a3e 0x87c2d5838f0362)) (q (w 0x3a8a24ec83f109a 0x12c4250c9051d56 0xe4c77a849d1116 0x27c04d82930a3e) (w 0xe3c0d8884d107e 0x85c13c8b96893b 0x22245f984dd9d42 0xe4c1e88ef5093a)))))) (q (q (q (q (q (w 0x27c04d82930a3e 0x21340d8838f107e 0xea41e888908727 0x9ac1ee82f50cc2) (w 0x26bc15d8e01069a 0x1c1439d87030fb2 0x14942c887070e5a 0x22e43c4858f0a42)) (q (w 0x2fd43b0449d97be 0x126c49f82b706c2 0x21922adc2d1122a 0x297c34d82c906be) (w 0x22242ad888b0baa 0x123424e821b043e 0x164428f85250a42 0x1cb43a587890b1e))) (q (q (w 0xe4c5ef87071172 0xe7c4268681107e 0xd340828e028727 0x1c2c3a083e3153a) (w 0xd8416887530dc2 0x18ba24ec1b706c6 0x147c2c5869b0b8e 0x1acc0cd8e068ab7)) (q (w 0xfe422885630d3e 0x32ac283859309c6 0x1e043c987bd0ab6 0xb440db835f093a) (w 0x83402c449d843e 0x59c3a585d311c6 0x28220b3c7a707c6 0x59c616836105f2)))) (q (q (q (w 0x1acc71987250dae 0x59e10f869f1c72 0x8363638e8d0281 0x59c44883d11dea) (w 0x1a041c7851f0a4a 0x1e0217cc557109a 0x141c15f8105151e 0x2e4c106455b94e6)) (q (w 0x59c44883d10b17 0x241417c855b07f2 0x27c04d849d1116 0x155c0d88681071e) (w 0x16920b3c84d043e 0x30a42d787550c8e 0xd346fb83610b8e 0x1cec50f888b1c02))) (q (q (w 0x26bc38282c905a2 0x213410f816717be 0x2fcc1e8820c82cf 0x222428f83751dea) (w 0x9461288890841b 0x2fcc17cc0891709 0x123471881411c4a 0x2e4c5098e8d0d8e)) (q (w 0x244106825107a2 0x20fc16886231112 0x1acc1b08f148283 0x24fc43287070436) (w 0xb440a08bdf135e 0x155c42681b1071e 0x77a0a0c83f02ce 0xe04093869b05f2))))) (q (q (q (q (w 0x297c17382170792 0x222c25889050baa 0x155c0b388890282 0x50641f839f0726) (w 0x13720b3c2e71d59 0x85a106cbf31dea 0x50443d42518c2a 0xad44e683e28283)) (q (w 0x1cec396874b069a 0xbe638287071172 0xf041f182f10e95 0x63c0c885b1041e) (w 0xd841b182f9153a 0xbc61688143036e 0xdd64bf85471e01 0x2de4527841f0805))) (q (q (w 0x16c41ba888d09a2 0x224436c820f0eca 0xd841d983c50782 0x1d2c48a83e306be) (w 0x2a7438288b912c6 0xb4440c8143013e 0x3af400688908727 0xf041f1874f136e)) (q (w 0x20641af8361041e 0x1f247828c84801b 0xec418d83bd0536 0xd2417a87350756) (w 0x3448a874b035a 0x26c04f838f0c82 0xbc410d82d10286 0x20640c885b1031e)))) (q (q (q (w 0x147c0bb400d907e 0x3c12201c3ab041a 0x3c2420fc51f1df6 0x3b4c5b984030796) (w 0x22241c9818f001a 0x2064178821f0436 0x3fc0dd400d907e 0x30b407985b100f2)) (q (w 0xd341b083dd0592 0x50c0488e0105f2 0x1c1439d87030dfa 0x24dc4484079953a) (w 0xf8c44483c50baa 0x1d2c03c82b1043e 0x206441f8a9d1172 0x1ad428f817c80f3))) (q (q (w 0x5f640c8cf31122 0x107c0bb8ddd042d 0x2ee20bbc9050ff2 0x5f435a88890a3e) (w 0x63c0bb88911da6 0x3444584b100f2 0x2134001883f1032 0x6a4028826e801b)) (q (w 0x1c3c62983ad0e42 0xd8c1d983c104d6 0x245449f82b706c2 0x20641c781e105a2) (w 0x296c2928d8280f3 0x22442c78591078a 0x1c0c3ec8cf30926 0x2f7c45c87890e96)))))))) (q (q (q (q (q (q (q (w 0x155c5c941779032 0x1fe420f82170b1e 0x1e4445890502ee 0x1c1c3968681107e) (w 0x2f7c45c87890e96 0xc0a0800d0286 0x3643d884d006a 0xd2427186450335)) (q (w 0x6b46558689153a 0x1d2c3c087cf1172 0x50c0db891513a2 0x3b6203cc3670a4e) (w 0x183444841418d66 0x1e44458f210282 0x223c29383670526 0x1e60d8838f107e))) (q (q (w 0x1e20bbc26101e9 0x1e641f809f0136 0x138c22883210ef1 0x296443286890846) (w 0x1a2c655858f0b26 0x50c447852706ce 0x1e24382896311aa 0x20fc03c8bdf1172)) (q (w 0x5f63068a1680f3 0x3401a80791099 0x6de2588ea280f3 0x197a03cc07910f5) (w 0x3403c887b03c2 0x153c5578c06801b 0x1e62ea8e4d0d36 0x360f0800d0b0d)))) (q (q (q (w 0x3b4c0ddcdb50015 0x95407642938346 0xf3410b807f0086 0x2dd414881bb0792) (w 0x129c07742f19366 0x3cf40c58087170a 0xbe61bf8037029e 0xdfc04882f11da5)) (q (w 0xbe605882f885e3 0xa4e1bf89b30525 0xa4c1bf8ed50df1 0x2a149c83f05e2) (w 0xf4417c82f196da 0xa4e149837f1366 0xd641d9812f1189 0x2d8a17cc30f0522))) (q (q (w 0xb2409780f3091a 0xe4e18782f906b2 0x6a405580651da6 0xdfc4d981e1031e) (w 0x29d40dd440399e6 0xdfc4d984031da6 0xc01a800d0526 0x2ea477a82168807)) (q (w 0x180430985a9170a 0x1c40398d1b1e46 0x7841bf89b30352 0xec45c28ef6883f) (w 0x2c79182830c26 0x346c79e837f1366 0x9dc1d6441f883e 0x107a249c3cf0847))))) (q (q (q (q (w 0x26cc149840301a6 0x3401a800306fe 0x85c1e68e0481a7 0x6ec1bd83770527) (w 0x3ba201c1a10346 0x100c769441f891a 0x12743a2894c893b 0x51c77744038806)) (q (w 0xf3410b8f171502 0x12765d1830f0756 0x3b4a26ec08703b5 0xbc224ec403093a) (w 0x2c5c1d58a81061a 0x100c5d1849d07a2 0x1400381a885e3 0x173402180ec8807))) (q (q (w 0xa4417c83cb0592 0xf2c4c14291861e 0x1d4217cc2171b42 0xa841f080f30dbe) (w 0xd7c6d882170766 0x2ac0328392893b 0x63c0f089b30352 0x1c4032849c8727)) (q (w 0x245440e449d8156 0x156e3c9875307c2 0x51c5cd85a71469 0xddc6cb849d0352) (w 0x33cc769839306f6 0xbe21c9c1e10806 0x16a430042f99a36 0x120c12a82610b86)))) (q (q (q (w 0xbe402180ef01da 0x1c403280730522 0x7844d981a90156 0xe4c7958393031e) (w 0xd400680d305e2 0x9e42fd42918006 0x26cc00542f99632 0x60c27b87428727)) (q (w 0x53c56f849d8316 0x29d41c945cd806e 0x1f221c9ced30b9a 0xbc41c983771daa) (w 0xc01a800d01a6 0x36846ee43938522 0x4bc5ad45d3842e 0x222c6e9852705a2))) (q (q (w 0xecc35f85a9111e 0x111c30683ad0c02 0x29d443d8f230506 0x26cc2e6800b0926) (w 0xe4c7a082f1107e 0xd400180d30522 0x360f08587001a 0xf341d6829d03a9)) (q (w 0x34e1e68422806b 0x9a42ee85e31139 0x3312148c219043e 0xbc61ee86b30d5a) (w 0x85a1c9cbe90755 0x8424e4423865e 0x124e0a78adf06b6 0x342e6c4710b0d)))))) (q (q (q (q (q (w 0x1c0d7400d83c2 0x12c40b34605800a 0x5ec5108ea882cf 0x153c5c284a701e6) (w 0x38c4237417b810e 0x1cc41f88d45094e 0x61c02281290242 0x25ac043817b0316)) (q (w 0x185e0b381e10c0a 0x155c62582a908dd 0x61c28f8b850b1e 0x6bc45c81210f12) (w 0x2ac243848503ca 0x63c04386170122 0x185e0f0860512d6 0x6bc25380ab1c49))) (q (q (w 0x62c09081c7170a 0x85c48280430306 0x784302896b0c2e 0x6bc0388e58838f) (w 0x241428e588c2f 0x78471286170c8b 0x3b4a30bc4a7042a 0x312c19c865f8cae)) (q (w 0x46c3c4858f0aae 0x7940d788b90232 0x22430b80910156 0x49c0c3851f170a) (w 0x784302896b038e 0x185e43d818f00c2 0x13b432fc4f90cbd 0x21c4dd81df0cc3)))) (q (q (q (w 0x129c0bc83f10d6b 0x3aa407980ed0956 0x21c0f087271a8a 0xa8432f81de8d93) (w 0x3cc23f86b48cbf 0x197e04383f10cbe 0xa84754845d03bd 0x11432f84a701e6)) (q (w 0x48408c811b030a 0x21c0b3817b0d92 0x784302896b042e 0x185c1c1838100c2) (w 0x37dc64e416790f6 0x245476986570d1e 0x22e408c811b0e96 0x121c0f281af1d52))) (q (q (w 0x85c0b380910156 0x185c1af83810706 0x784001858700c2 0x63c006887b107e) (w 0x59e64f885a8157 0x2e140228d630d31 0x1dc005417b9ace 0x76c094857308ba)) (q (w 0xdc14c82a103aa 0x2f3404380ef01e6 0x3cc24389ba80ef 0x1dc09081d50542) (w 0x26ec0ea4077810e 0x197e09483f08c2f 0x11fc25584a70c2e 0x76203bc08700ee))))) (q (q (q (q (w 0x389230bce1b0cc2 0x5dc7434661979a 0x1fc00583830162 0x85c02186610112) (w 0x60a0bbc87b00c2 0x185c1c1804318d6 0x1c0048121042e 0x240c48281768d6b)) (q (w 0xc5410b86170252 0x18403b83d90d6a 0x5de006887b0006 0xe040ea808902f5) (w 0x169c43f4617824e 0xfc235ac5eb1da6 0x3b4c32b84db0c8a 0x1a5c2a785470d6a))) (q (q (w 0x185c19583390d32 0x1dc0bb82130702 0x3443d800300c2 0x18600680ab02ce) (w 0x15c45948b851a4d 0x21c1ea81211896 0x3aa430a82ac8157 0x1c46a2808707aa)) (q (w 0x5c405581e1035e 0x2ae0f0860512d6 0x1b120bbce29038d 0x19cc1e9817b0ae2) (w 0x2ac0bb41c78702 0x3aa2055c171038e 0x11407b80ef090e 0x21c0ed8b290956)))) (q (q (q (w 0x179c10b417787aa 0x1a6433883f10c0b 0x1ad65c286458d36 0x1ad635a80890cc1) (w 0x2e14594808903ad 0x85c021818d0a9e 0x1a6235ac6b50242 0x129c1f88b850ce2)) (q (w 0x128435a46c98956 0x71c71481c70d92 0x2ae0b880ab02ee 0x161a0b8c3d509b9) (w 0x78400180610156 0x178434d4061801a 0x1a6a055cb8507e2 0x3b1c0eb41778bc6))) (q (q (w 0x2e140c644a183b6 0x85c0eb80430112 0x173403044dd8242 0x206c42e406183c2) (w 0x1b26026818c8d6b 0x77a366c1191235 0x122c150842d0cbe 0x199c769465f81e6)) (q (w 0x15ca255c4ab07e2 0x1a64255865f09f2 0x25dc1bf8b850d36 0x129c2558e268cbf) (w 0x39640bd44ab9c4a 0x197c2558905042e 0x1c4032806b0d6a 0xc36681af1a8a))))))) (q (q (q (q (q (q (w 0x1841bf800d03c2 0x4a427c81d88957 0x1a6c34c860507e2 0xdfc0bd8b8507b2) (w 0xd6419583d882f7 0x181609081471c36 0x2a6410b832b0c2d 0x1814330890515ae)) (q (w 0x129c04484a108d2 0x1ad403b817b07de 0xdfc00680030956 0x4a40eb407780c2) (w 0x3403b816682f7 0x2a641a9818a80ef 0x19c41f88b2b0876 0xdfc5c2869b0d32))) (q (q (w 0xf542b88c9882cf 0x3ad40b38d548943 0x85410883d50942 0x3bd4322416786fe) (w 0x3552253c37f170a 0x12ae34d897f04b6 0x6bc03882171e06 0x18160f0837f0d9a)) (q (w 0x185e09383d31aad 0x37c2322c4ab042d 0xd641ad831904b6 0x2c04281d702da) (w 0xdfc32282171502 0x9640c140858ae2 0x4840a3821706b6 0x15c430b8605010a)))) (q (q (q (w 0x5b61bf8167094e 0x15c430284dd0109 0x59c1bf81c7094e 0xc03b858702da) (w 0x186030800d03c2 0x18203bc25906b5 0x2a34030c1e10b9a 0x2160f08587001a)) (q (w 0x161c1bf801910b9 0x78403080851106 0x39fa00cc00d10f6 0x50c519888f06ce) (w 0x21ec41f885d109a 0x1860f085871106 0x16c2042ca0b07c9 0x5bc24d849f197a))) (q (q (w 0xe5c52781e311ca 0x16c40df81e482cf 0x83c0b3812f027a 0xed41cb808506e2) (w 0x4f629383b3076e 0x140c2e38b491111 0x139c271868511da 0x284c24d849f0ac6)) (q (w 0x1d342ab877b11aa 0x4f41f189890e96 0x149c35386a3111a 0x85c0938d6a827b) (w 0xb9c1748d8106be 0x3a8c49b888d1e42 0x222c25886a30c1a 0xe542e581b1027a))))) (q (q (q (q (w 0x20fc5198527107e 0xc441885d111e 0x3400c806110f6 0x3794006c1e10b0e) (w 0x87c45f84208033 0x1e643d488890b4a 0xd8c4458ae31772 0x1ac435985351c26)) (q (w 0x1a7c41f80a30766 0x31fc44440619da2 0x222c3a58bb911c6 0x2134030894507c6) (w 0x18641f80a31da2 0x7940c78b73042d 0x1cbc0c5870904ce 0x87c70c82b9025e))) (q (q (w 0xd7c49d820d1112 0x3bd442680a30a6a 0x178c49d413d8a82 0x251410b888b0706) (w 0x3bd409e83b3079e 0x150403085411122 0x10742024061907e 0xaec23d8477043e)) (q (w 0xafc3b2826b00be 0xecc1e28ae3075a 0x4f60c7838f0a02 0x4f20b3c05d057d) (w 0x79c0f2813b027e 0x1b843858771027b 0x169421087a30f42 0x28c57187990f52)))) (q (q (q (w 0x1d5474e416d843e 0xd8449d8c290b8e 0x287c3a583e106be 0x5be10f87051172) (w 0x2c10b83830079 0x1efc13c82830612 0xf62a083ad0756 0x112428e8005082d)) (q (w 0x1f2422d8651038f 0x26ec6598b350c7a 0x160458c83cd0536 0x1bec32d86b6841b) (w 0xd7c1b086090d32 0x11dc1f083f7091e 0x1f643b8874b08f6 0xaec394872f11c6))) (q (q (w 0xb4415f805d00be 0xc6610f82cd0596 0x6c411e82150419 0x4fc0c7803d0632) (w 0x79c0f2812f0276 0x2ee4444816d02de 0x784353869f1da2 0x28c2a0838f0b02)) (q (w 0x222c42682cd0592 0x3400c806105a2 0x3a5a01ec83f0006 0x17542d48ea30c1a) (w 0x15042c0893b12fe 0x162c7478b2882db 0x5b41c18cbb0f06 0x222c3f6803d1122)))))) (q (q (q (q (q (w 0xb3c16882c903c2 0xc006801900c2 0x272c15d4019907e 0x1c1c39d872d068e) (w 0xbac11f403d8e0a 0x96c010830f09fa 0x24ec34c818b030e 0xdfc1ad83591366)) (q (w 0xc2a0801902a6 0x5841f84019801a 0x1f1c1bd8dd280c3 0x6600c888e82db) (w 0x22e40d8816703c9 0x4ec09f896f13c2 0xf9443283b30e96 0xd9c051838f0a6a))) (q (q (w 0x1c2c3ee813c82cf 0x16443c987890dc2 0x14c4297875d091e 0xefc35982f1185a) (w 0x4f60b382cd0146 0x8362eb8399142d 0x7943968eeb057d 0xe3c491803d0e7a)) (q (w 0xd9c52c813f0276 0x87c0be8888807b 0x6c41e3831f007a 0xecc09e889110fa) (w 0xb2c051838f03c2 0xb4444582cf0fda 0x37944268167059a 0x3400c8681107e)))) (q (q (q (w 0x1c4c297868a807b 0x22242e187630b8e 0x87c1f98405091e 0xaec23d84770432) (w 0x4fc15f805d00be 0x7940f38a7b0202 0x238c3ee88d51282 0x1d2c3a687511172)) (q (w 0xf44b783e10362 0xe3c280884d06ce 0x3400c8de50146 0x169c63e403d907e) (w 0x4ee3068eb080bf 0x83209ec60d0cf1 0x180c79d416182c2 0xdec09e86791116))) (q (q (w 0x2b2c78b87c70606 0x1b8c1d986811da6 0x54c41f80a30766 0x4f43068f1282cf) (w 0x4f641f86e31da6 0xf340bec30f1e2d 0x8360a982b31da6 0x3c5c30683a316a1)) (q (w 0x8341e883cf01d2 0x1a042c0888b027a 0x59c4a281530146 0x3400c8de5007a) (w 0xf546f74019907e 0x24cc6f08cf502de 0xe0c10b821f0c2a 0x25fc77a888906be))))) (q (q (q (q (w 0x1a8444688911d42 0x28c42e884d0d46 0xf62a0883f1bca 0x96c0108c9b0a39) (w 0x1a641ad818b1a9e 0x54c1bf893b1b26 0xf64478541007a 0x3a630a83d519e9)) (q (w 0x4f61bb83051b25 0x6400680030079 0x222c0b08888807b 0x87c22688190592) (w 0x24cc1dc86831e72 0x3794051884d0766 0x1a8444886a3111a 0x285c1ea8d7e82c3))) (q (q (w 0x6c430685a7089a 0xbdc4b7888b1112 0x22344488161128a 0x1a8c35080a306ce) (w 0x1a0442e8de5109a 0x39ac10b4161907e 0xb441ad888b06f6 0x1a0c10c88190592)) (q (w 0x22441d989330772 0xe740f241678d42 0x1820b7c1bf13c2 0x2cd43f6807b096e) (w 0x5bc16482cf1d46 0x59c4a2888b0c1a 0x223444880a3027a 0x217435186a11bca)))) (q (q (q (w 0xf4340816102a6 0x3641f800d0032 0x375200cc37b1685 0x11242fe403d8b4e) (w 0x160425082790c2a 0x99412b85be80c3 0x36006888680f7 0x211209ec56110d9)) (q (w 0x325c0fc4161878a 0x92a0b3c19f16da 0x1e5c3d388890b4a 0x123c3ae84731772) (w 0x250468e85911116 0xf8c3a58751116a 0xf1428f85250a42 0x59c67988191826))) (q (q (w 0x21ec34080910c82 0x161c42e8ed31122 0x6fe021818282df 0x5be09e856102dd) (w 0x149c60981671031 0x21ec42e8891111e 0x5bc106c5610b0e 0x32441c9416f8122)) (q (w 0x8f62d3819f02ce 0x8f467981cf1031 0x224424b8b9f1112 0x59c0568392839f) (w 0x87c774423d833e 0x238c4a082b91a3a 0x147c1f1874b0ea2 0x33cc40c8c13078a))))))))) (q (q (q (q (q (q (q (q (w 0x3b4c0e787ed047a 0x21ec42e884d1122 0x5bc09e85610b0e 0x8fe001800d107e) (w 0x834125c1f50759 0xace2b0858710ba 0xeac48f81cf13b1 0x3b4c15981f500da)) (q (w 0x21ec42e884d041a 0x8fc09e85610b0e 0xc006883f02de 0x5be0d3844880db) (w 0x2120e7ccf31199 0x836447852706ce 0x18542f98f330751 0x3bd211fccf50bfe))) (q (q (w 0x52a159cd2d1d06 0x9e44c682170706 0x59c18b83a90756 0x6fc064414b99f2) (w 0x85c003810f0706 0xeb45b983170506 0x52c0fa81f70756 0x1b0a064c23f0566)) (q (w 0x324106414b8be6 0x1584426882d10f6 0x212064c003001a 0x17cc6be40858a4e) (w 0x1b0a0b3c6c30d8a 0x3c1a0dfc679065e 0x18543098b851dea 0x2a7a106c66519ea)))) (q (q (q (w 0x168c2d9423f87f6 0x1b4064885c8567 0x326249800a80db 0x3b4c0bece0502f9) (w 0xbae41682cd829a 0x53c178c1470015 0x381418782831e2e 0x69c06442f79b62)) (q (w 0x2a064c9b3033e 0xeb45b982831e7a 0xbac1bf89b30192 0xc66001800d105a) (w 0x2a0418680c9122d 0x2b2c3e38f1706f6 0x20b40a6831902fa 0x326001800d05d6))) (q (q (w 0x2882175ceb506e9 0x32442e43198a9e 0x160c416406d80da 0x1b6006806d0193) (w 0x1a620bbc38302ed 0x2b121b8c3810cd2 0x1dec08143758c1e 0x1aac34443958fba)) (q (w 0xe543c487c50b1a 0x123425e83f109be 0x87c62485c70c7e 0x34416439987f6) (w 0xe8e10f8d70873b 0xed61b385270d15 0x17f21dbc3a31111 0x9e430883ad02de))))) (q (q (q (q (w 0xcf426d416f8b0a 0xc245e283ab0236 0x5dc10b433d8702 0x1fb41ba816f170a) (w 0xb24769833d1116 0x222a0b7c2cf05a2 0xc2410b433d85a2 0x176456687d70c22)) (q (w 0xfde1f88aaf0b4e 0xd9c2938c111031 0x21ec44787ed047a 0xfda11ec891109a) (w 0x3b4a1fbc3750bae 0x1b4167816f047a 0x5be1ce8003107e 0x5bc11ec13b0679))) (q (q (w 0x217403682c9107e 0x20e417b883482df 0x13f40c342f7904e 0xdfc5c280ab0d32) (w 0xbdc166885c8157 0x2aa0b7c16f001a 0x8f40b740ab934a 0x32403682c9107e)) (q (w 0x1254422406d801a 0x224444583b3027a 0x85a0b7c83f067a 0x12344a842cd8792) (w 0xa841548cf30c7a 0x1fb217bc3b3079a 0x1e45cc82e90a72 0x161410b83830bc6)))) (q (q (q (w 0x147c609407990f6 0xe0419c88190d32 0xecc17b80790792 0x29c0b940799122) (w 0x112434c81a714de 0xa9c69b89bb0cce 0x5ce1ba8b850b0a 0x85c1c083390d31)) (q (w 0xdd45c2817702e6 0xb241678ed30fda 0x1e641f816f00f2 0x21340b7c367111d) (w 0x21241b3887682e7 0x206424a8160880b 0x149c0e74161827a 0x221442c88af06ce))) (q (q (w 0x1aa454841cf82c2 0x1d3c46a89b70d12 0x5cc29383df0e9a 0x108609e887b111e) (w 0x169c6c683a10dd5 0xd9c29388d71af6 0x10844428859115e 0x3b4c0e783cd0792)) (q (w 0x73e1d9833d1116 0x235434486ab1311 0x5cc29383df0e9a 0x22441d9887b111e) (w 0x149c1cc88888843 0x5cc3f683f706ea 0x4f4426887b111e 0xb241678ed30d3e)))))) (q (q (q (q (q (w 0x1e40e784211122 0x1b4001800d107e 0x1e642e839d0b0a 0xf8c3f5889f0ea1) (w 0xf3c09e888b092a 0x3cb20e7c3b30796 0x149c73483998aae 0x21ec445888f02e6)) (q (w 0x149c4c443f7827a 0x73e0e783f68843 0x3a240bb8cf10fd9 0xf8c3a889411976) (w 0xed21fbc3b3027a 0x32ec5dd85271766 0x250409e884d111e 0xed63a6875111aa))) (q (q (w 0xfdc43d83b307c6 0x73e006883f039e 0x85c2f183831bd5 0xed41f043f78592) (w 0xfdc43d83b302e6 0xf2c1e781cf067a 0x1b442e800d107e 0x34064407980f2)) (q (w 0x53476b407980f2 0x73e03c837f073a 0xed60a683cd0f8d 0x222c0b08d1d10f1) (w 0xd7c1ef87511282 0x33cc2c283b31dae 0x58417b87c682c3 0x3b5a0b0c14d076a)))) (q (q (q (w 0x5860a6816106f6 0xc3c51e85b71985 0xaa431d89b11da6 0xb240a6833d0f8e) (w 0x7e44f88c4685ef 0x67c18783a10b52 0xdec1ed8f171ba6 0x58417b82130422)) (q (w 0x73c4168585029a 0x1b4001800d107e 0x96424e416180f2 0x85c78b837b06b6) (w 0xf441e7882d029a 0xc00681610796 0x1b642e807900da 0x83444640799076))) (q (q (w 0x58603c806d0d46 0xfec4db8b531111 0x1634009878d07e6 0x8f20e7c495111a) (w 0x5cc04281f98592 0x20fc03c8161111e 0x138c281416190f6 0x18bc3d9877b072a)) (q (w 0x149c24a85c90026 0x2ac3f6401387f6 0x1a8c175888c8157 0x8bc128420d86fe) (w 0x4c2ab88890d8e 0x22341828527039e 0x2d7412c87908027 0x18345ec86c70316))))) (q (q (q (q (w 0xd6c1ac80131116 0x223c09e808506be 0x83435181f9111a 0x1e41ce8585029a) (w 0xc006883f02c2 0x75a009c06d10f6 0x389a042c3d9054e 0x2ada0b0c6bb0c26)) (q (w 0x5844bf85fd0632 0xf7c15a835f04d6 0x27ac3d187530dc2 0x3a842d18889043e) (w 0x4f4426888d0bfe 0x75e1d9883f0d46 0x153c51089bb042d 0x37c44bf8ab704b6))) (q (q (w 0x1a8c195888d02c2 0x5341bf835b06b2 0xedc426416183ae 0x17ec14d8d7e83af) (w 0xd7c58287a283f3 0x171c5c2869903ae 0x33b469583750cca 0x222c3f6888d0c1a)) (q (w 0xb241d986a3027a 0x222a0ebc2cf05a2 0xb3c0eb814d0156 0x21ec0b082c905a2) (w 0x47439340ab907e 0x19520b0c6530caa 0xf5a0ebc65315e2 0x84c108820d8ade)))) (q (q (q (w 0x169c33589b11402 0xdd40fc8b3507e2 0x222c3f6888d0c1a 0xb2416882cf0d46) (w 0xe74055883f071e 0x34036801300f2 0x22dc4f5423d8006 0x4f40b9884d07be)) (q (w 0x19340e98a0084a3 0x53457e8359030e 0xddc59389b083a7 0x222412881d306f6) (w 0x2f640fc85a30b4e 0xf20e9c3b30c1a 0xe640e742519502 0x223429381d31116))) (q (q (w 0x8f4351813d111e 0x4c03c839d0156 0xc006883f10f6 0x34064806d071e) (w 0x1dc0c54003910e 0xeaa009c37b001b 0x1b632c819d0236 0xd3203bc7711949)) (q (w 0x117a03cc3a905ea 0xfac60540ab9516 0x74e2668756839f 0x2a11ec64d0d2d) (w 0xa6410b42eb8622 0x219a18cc26105ef 0xdd643088631b4a 0x20ca1ccc02b0309))))))) (q (q (q (q (q (q (w 0x1c2c15c81e51b9a 0xce432a439d8dc2 0x142c0c343b58656 0x147c28e43b78a32) (w 0x363432683b087ef 0xd6456f82f0889b 0xeac4c181a885e3 0x123e42086c488e7)) (q (w 0x124e42e86a31119 0x1276400853310ed 0x2ffa250c53310cd 0xa7c59d44a786f2) (w 0x12843ff44cd9836 0x127424a88c68943 0x13762c4858f0b22 0x139e43680990fd9))) (q (q (w 0x25fc61885e70aa5 0x9451e45019be2 0x14960518ca88a43 0x14d63f68ce70e8d) (w 0x2a29cc4630ae5 0x22ba2c5c15702b6 0x18022c6c8670d42 0x199468b45a58506)) (q (w 0x2a646ba8d548b97 0x175e53588188b9b 0x8bc302c2610b7d 0x185e49882b68c13) (w 0x360c5800d0099 0x3b40798435009d 0x19161558e10809f 0x356a32fc33b1e69)))) (q (q (q (w 0xcfc60a46618792 0x34e0d180d28d07 0x232a0a2c1fb0289 0x84c73b4685822a) (w 0x1a8e10a89128d3f 0x366a030c0d300c1 0xa6c6f146a9842a 0x84c1be84aa8d57)) (q (w 0x1ad61738d368957 0x222a263c3ed098d 0xa7c10b46b79a3e 0x1b7e2e48bf88d9b) (w 0x20c2371c3f30879 0x126465246e59bae 0x1bee1548d8c8df3 0x35e237ec227131d))) (q (q (w 0x39c40264701846a 0x219c147885e8e07 0x1c4e13a82c2851f 0x2a6a35bc6b7111d) (w 0x2c0454c47258b92 0x20bc36f87e08e4f 0xc446e846df906e 0x1c76054871c8e53)) (q (w 0x81a39ec37315e9 0x1d1607a80f100fe 0x1d1e1878a371479 0x2e6a3aac6a110b9) (w 0xf3c2e9475d946e 0x338c5ba4761875a 0xf3c0358217044e 0x9f46d883b10796))))) (q (q (q (q (w 0x9dc2e94763861e 0x9ac64942778ec2 0x2a2e9c3b10756 0xf8a3b0c3ab061a) (w 0x1edc31747659916 0x4840ff81828ef3 0x1e4626a86568f07 0x1e5e13f830d0761)) (q (w 0x1e660c389df0305 0x1d723d3c3b316ed 0x1f4c1f8475d861a 0xb8c11382c08f53) (w 0x1efe3088c608f6f 0x31023e9c11d1549 0x290c21e47d9865e 0x82c6f947eb8bca))) (q (q (w 0x46408d86588ff3 0x205e2408448901f 0x74a40dc7d50ae5 0x1cf43fd41d389a2) (w 0x9744f148279066 0x2b3a415c2c5058e 0x2e9a41ac3eb0c26 0x19ac3c845e78bce)) (q (w 0x20e626c86588f23 0x12c21e48458622 0x2454168895a90b3 0x21e630187d090eb) (w 0x248a43ec6831d49 0x227e429889d043e 0x18fc21e825f0095 0x22a6151808e8097)))) (q (q (q (w 0x210a455c2191ce5 0x9f461f4843913e 0x62c199812c913f 0x131c29c412d830a) (w 0x383409a88bc8a73 0xfac1f68572915b 0x22de3348ab4915f 0x206a462c0af05d5)) (q (w 0x206e5ae85a708d2 0x232e24b894b15b5 0x288a3dcc4630f71 0x1ee2466c46308d2) (w 0x29f2468c45d1d52 0x1e1a46bc007022a 0xdfc6c94787822a 0x23c624a888a91db))) (q (q (w 0x172472d490590da 0x245e4b081e29227 0x61248dc2e51669 0x2cd248ec1210292) (w 0x2cf42ba49318c1a 0x24ce5ae85a708d2 0x239a4a2c57b110d 0x3acc4d848e787d6)) (q (w 0x18343df82e51446 0x27407d89d49297 0x37bc0de836d0142 0x1d4c38586ff07c2) (w 0x2d8c3c982d905aa 0x222c24a8d1d1ad2 0x20143f680031296 0xee46f68c211196)))))) (q (q (q (q (q (w 0x21b44478819105a 0x24cc2c1838f0aae 0x2762c488e71076 0x26dc4368a651115) (w 0xcb40c484dd0f1a 0x171c21d8519042e 0x295432a825b1992 0x185435c8b5511be)) (q (w 0x169c596840b0c06 0x15bc1f8855716ba 0x20ec4a2809d0ae2 0xc673858e81f7) (w 0x1fb445c82e50f12 0x6f62c488cb03c6 0x25c001891b0fd9 0xe5c4c4893f19ce))) (q (q (w 0x6f61648589037a 0x85c67382e30005 0xecc1e983d51312 0x6f4097851d16d2) (w 0x18344988b330592 0x160c416886d0b12 0x30943d7860a837b 0xac457081e5089e)) (q (w 0x168c2d685af07fe 0xb545328603159a 0x1c2c3ee88b5136e 0x1e4c3c4878d1e86) (w 0x6f44458d1d0b92 0x21b44478889105a 0x15c42b783f101f6 0x155c4a28583013a)))) (q (q (q (w 0x246a07dc83b0d4e 0x1e1c49e41bd8c1a 0x1b74650436d8a32 0x28a40e343ff922a) (w 0x3abc10b89bb08ba 0x24cc518860d19ea 0x1994525897f11ce 0x180c5b441c78af6)) (q (w 0x26dc1f08a650766 0x34743c9878d0ea6 0xd7c443886d1116 0x199434a85c712fe) (w 0x2ca42f0842d0a3a 0x15ec1b681c70ae2 0x3ec332897f0d2a 0x3ee41d838f0aae))) (q (q (w 0x23320e3c1350d9d 0x22221b6c8e71266 0x221a227c8e90856 0x27607d8595013a) (w 0x113a37fc7fd07c9 0xb2474c888b092a 0xdcc3c9875307ca 0x223c44388050b1e)) (q (w 0x15c459488e110da 0x155c2ca88b3013a 0x27607d851f1076 0xb242ba84631d31) (w 0x221c2ab851f1312 0x19942798c870766 0x3ec04e853b1076 0x213476083d6889f))))) (q (q (q (q (w 0xd7c1b289bb0b96 0x163c3c9875307c2 0xecc28f838f089e 0x11744438541100a) (w 0x19942798c870aea 0x14ec2ab883b1266 0x14f459480fb013a 0x27641d80fb013a)) (q (w 0x185a07dc7fd07c1 0x87c4cb444f84d6 0x214c14881c68a77 0x15da0e3c80b1066) (w 0xc244f142918af6 0x74477283ad0aef 0x2dac5fe41d1838a 0xeb42bb83aa8b97))) (q (q (w 0x1e1e0ad8a3c8aef 0x36c45e180711c85 0x104c11b85c48f5f 0x2dac72185ca9077) (w 0x202c09a8ede8b97 0x32da465c8531066 0x246e1f082c90766 0x252e234845d1321)) (q (w 0x313c05485390c7d 0xb0416182290016 0x14e63df821705c6 0x30024a8c3671475) (w 0x328c15b49638146 0x13b427c8e2c92d7 0x1e4c26e882e92df 0x2874651839d0c2e)))) (q (q (q (w 0x9c5e18e25031e 0x1d1c51e86ab0432 0x2a8c2fe851904d6 0xc772883f119a) (w 0x22bc14885570b06 0x1174235846908c6 0x25bc54b8e2d0ae6 0x38221cec30f1036)) (q (w 0x11a43dc85fd0592 0x32fc01a46ab88ba 0x292c18981d1042e 0x13ec27c8bc50cae) (w 0x252c2b98b7f09da 0x292c6ef403584fe 0x74627684f9178a 0x28c227dc13512bd))) (q (q (w 0x22bc2b98b7f09f2 0x23446ed8d9e92fb 0x14e23dcc94b0f72 0x3004402453984fe) (w 0x14e441f80030146 0x195c17a83090626 0x23342b984ed09f2 0x206c457884d10da)) (q (w 0x254413f8e608a73 0x2c6c3c5883f0592 0x12542e48d1d1cd2 0x160c41685391116) (w 0x15ec40d88871112 0x2174436855706ce 0x14e6447884d013a 0x1cac2d185c718b5)))))))) (q (q (q (q (q (w 0x118c35585f90c72 0x265a355c45d08d2 0x20b40518e130d62 0x222a358c2d10b06) (w 0x20fc10f86b10d56 0x1aae42e85571296 0x25f40e880350005 0x2224355857316fe)) (q (w 0xa442bd881b110e 0x27442e889110da 0x16201ac539109a 0x1c3c37082190e42) (w 0xdac3c9860716ea 0x3474709835f06de 0x222a02cc2d11cd2 0x23b440280590f72))) (q (q (w 0xc3c4488557073a 0x20fc436881b110e 0x25bc2bd85731296 0xd604e885d006a) (w 0xb444a8874d07c9 0xecc1b28b0480b3 0x163c64387ff0f26 0x155c28f84f30a82)) (q (w 0x1d4c44d41d190be 0xb5416c852f0a62 0x34747a1828f0f26 0x112c1b688630b92) (w 0x204c433885b0aae 0xd4499886110be 0x17243c7428f813a 0x1b0c301860d10c6)))) (q (q (q (w 0x13cc46b83150656 0x15d427684f90f22 0x239c4998861051e 0x217c42d80350aae) (w 0x219c42383670af6 0x6f4001428f813a 0x163c24b84a10fce 0xf943a889410b22)) (q (w 0x6f642f89310592 0xc9c1a388ab06e9 0xb5416c83c7063e 0x1d0446a83e507c2) (w 0x34743c9878b0ea6 0x6c459481bd10c6 0x1a9c2ab8367051e 0x219c423885b006a))) (q (q (w 0x6f604e857b10be 0xa84147c86b0ea1 0x3abc1d983d707c2 0x28c41af860d19ea) (w 0x155c47381d112fe 0x218a0e8c66510be 0x171c2f086030f1e 0x85c4bf86951d5e)) (q (w 0x2ca40748b7f1492 0x211c2ab81d10ae2 0x6f4750866510be 0xd404e885b0af6) (w 0x7464b08ede837b 0x24ca148c6f30e99 0x16216ac0350af6 0x21c42e488491bd2))))) (q (q (q (q (w 0x16643b840510e6 0x74216cc5c912a1 0x87c4a84375826a 0x224c460874d073b) (w 0x10161b38e69122a 0x131c22482e50e39 0x112e3068a231322 0x1124034806f01d9)) (q (w 0x33b42fe820704ce 0x348c10b83a10006 0xf2c1e787910896 0x288c6888575098e) (w 0x160c473860d06da 0x246c1f2436d806a 0x242c3ca851c8897 0x248c1a48219025e))) (q (q (w 0xd9c225874b035a 0x13cc17a888f04fe 0x252c2ba84ed0f22 0x226224bc8e7006a) (w 0x279444584051cd2 0x155c24b883f0006 0x6f4436836d109a 0x261a1b6c57b05aa)) (q (w 0x20dc1688d1d0146 0x125e45388991142 0xb4405182d912d9 0x224c44a882f043e) (w 0x1e4c38588ca85b3 0x25040f28db88943 0x1bfc3a587511172 0x10f4048851f0a7e)))) (q (q (w 0x98412f84c5058e 0xc2410b82e104aa 0x103430682c9031e 0x264465b83ad0752) (w 0x13161e8827f0b96 0x237c5b385df042d 0x257a29cc40b0b4e 0x24c409a85738592)) (w 0x1646f488291002 0x599092 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15033811097),(6,4381495706021814894946548746158214),(9,7969817691493806317718),(12,1040432130579177622),(26,1135040711592960206),(30,73450766901234358413500550),(31,65289410570967669760229511),(37,4888635183947949998675866315522182),(39,435805674616520401644369838214),(41,124258572910733),(44,344406966321054105789518429698491318648879),(45,626472924476854022259514900667),(47,1094501717473804423),(48,1139528915775496349),(54,8966135550998989988018),(59,15827770333838539612174),(60,93698687838172068329078806),(61,127008761127081),(66,5111711970866114490478215791067284),(73,1771099121151404851217),(78,1094496219915993147),(82,23575750664013640577925126),(85,8966135546051120488582),(92,716152614698401870),(100,1761310),(101,927837191354318991),(102,963870386419859607),(105,102815948316811),(113,136904768684089),(116,1139547611231264925),(125,1441288232415461436),(129,6937411062853300203674309803769935),(133,534854176828936409132123234440),(146,8117409665079062012051),(150,534854175943384603354314457224),(157,139104395690160),(158,639006),(160,563016480116637752),(162,716158662683549838),(165,1139544861378576555),(170,1094475325906346131),(172,828762947891486858),(176,9003105606937009922230),(177,1099011912359174291),(179,9335151513211137130667),(182,8523238035800989048982),(183,16643465271),(184,76472675437228434505547921),(185,16644489273),(187,1121528812863299737),(189,66498779112442267255906444),(190,8965964399369407111318),(191,932341341542989959),(192,1121528814004240556),(205,34457485285851971472023562),(206,1094498968627724434),(213,102265185861787),(214,3383607),(219,1139543210768859281),(221,8965959894120512241802),(222,8966113033551816900790),(223,9335169527061367193779),(227,22747295570864065900159207174642895652196312236046),(231,9150679567226287792326),(232,23878351220449002249248790),(233,34759827421229969580310534),(235,9003105606937009897652),(246,569514682215606111830561718319),(252,1062973769558474926),(262,76472712510876511884443820),(263,222104838832168),(270,176473696845838),(286,9187573050975391776947),(287,108203325476538538166771791),(293,846779545692659855),(294,270241818246037521),(296,73450766901234358413500569),(310,1121528813870317752),(313,8892118868581690892434),(315,9334894775043940892811),(327,11843949238530219974748),(328,2629913),(329,8965959893570555281565),(344,3288653839),(345,1612413468081176614),(351,2139948428184489377798),(358,851283145454321821),(362,8966158072847229632668),(363,175925551767569),(364,40380168719791819787244348112695124015),(373,1094475326778589318),(375,131953275027600),(376,828762948696744074),(379,98967926169768),(380,124257364713626),(382,226503422312496),(396,128105185681579),(402,76473450430188401345249424),(414,16106528815),(438,74962366929140560648650908),(440,1121529912375025817),(442,23878351220449002249248793),(452,136351858475160),(453,175925618925585),(457,8965964399367662289030),(458,1022572930636008767783925579855),(460,65288156192370657376403591),(462,127248408177052279909048367),(463,117659958239255),(465,108202698242195238399959087),(474,133605830926517),(475,7933050312382290796692),(483,37478951172067865624117276),(500,118200654356495),(507,968389381894357081),(511,508966138500546607),(513,86871888846983),(514,41210997064386201797725406916575158319),(516,7674777890850203615367),(524,1035947225669755014),(527,5903611203607747166289),(528,4464548965584940269616),(529,134702188298408),(531,824254950418882710),(533,133606166700233),(535,7416487435123968778406),(549,1441254696841199672),(550,623995835472481641135401681050),(551,6309002671831384277006),(554,61151628041330302333717638000953901066),(555,96725208226832052948164622),(559,15168282794),(569,6936818042712249041042),(583,626472924513693461712236642456),(585,1982650),(587,41210936217157393093419589444653670447),(590,9150512885652569923662),(592,874058209999981846971065950255),(594,132505379938511),(595,1139547609419407541),(597,9335174016363987919017),(610,1551071085187235346489979793014735793557006783078204678236),(611,1008923428546789520),(612,1080987070167130256),(614,133606166577325),(622,106394622792125097779667036),(627,113259361722383),(637,247724370334834713),(640,5132066197314019215469570044534936),(647,14564352151),(656,8965959893569615552647),(658,31133086873890275574669337),(666,12987624833859011608673),(668,76473524248694843055235244),(669,3800299525401601237006),(674,123709622419609),(676,136904298930380),(677,132506252378321),(685,13024536355096905580591),(688,1695774),(689,4575211411229903487004),(697,797167373164683286),(699,8965964399368870363290),(700,1585329197751664657),(709,118209782145162),(710,138555109621880),(722,124258371461259),(728,1823983689688825871),(741,8965964399368870273158),(742,599232499111769452597506064552),(743,33853797224871843798024232),(744,36271648864101102147436584),(745,6899884008966661201934),(747,1288115259294605334),(755,1121515067961434281),(767,1139547611231699126),(770,1040455770616176806),(772,1040455771018895529),(779,1771099123350428139534),(782,9187564032779745624237),(786,1121528812326486185),(788,13245271208861257801798),(801,4316799350066922192914),(802,138554573168781),(814,391846156621463577),(815,134700644655253),(816,102816485187731),(828,9335169527061367193780),(833,711652309847171095),(834,103366643605651),(847,57128423450335020332531856),(849,9335169496821240537242),(850,224308694499386),(852,9335169527061702738093),(858,1121528812594897041),(859,13577920662906461806640),(868,4381495706021261492624337325392006),(869,4464580488031405129753),(870,130304208887976),(871,1734183115005848895502),(872,9335174032310597722319),(873,34456525915544702910005266),(874,222652312666118),(875,224851335921670),(876,224853617901608),(877,529900602323420399103912361998),(878,3023169),(879,5030592226601097161536542526013470),(880,3547439),(881,8560262142083443261511),(882,8486430102296889712670),(883,37478951172070614336069660),(884,3318029),(885,9298276039463032750258),(886,3481873),(887,3514641),(888,2351385),(889,3449113),(890,3514649),(891,3547417),(892,100949475365900790123339790),(893,9298240007367478976682),(894,842273747444818089),(895,1441288232415461424),(896,74962256293718160435437736),(897,8892123369431062618246),(900,3514655),(901,3547423),(902,216057524879400),(903,218256548134952),(904,220455571390504),(905,96768768712846),(906,217711624732730),(907,846779546028261515),(910,96768768483467),(911,2140056523923073073162),(914,36574175493948582008651855),(915,8486331036855090684078),(916,1094492919300546707),(918,3481903),(920,121508115734677),(922,34456525915544701768908806),(923,3055923),(924,544999332492312632),(925,3449143),(926,4464621029226359152665),(928,3547447),(929,116560246309013),(930,4543774787472882811956385713053832),(931,73450729886136376067539078),(932,1139544308938367149),(937,3547457),(938,1523837),(939,3099395317538511470598),(940,3252563),(941,100948405351157325292437574),(942,69520134534379144305860742),(943,15838961803),(944,6936818045460759527558),(945,9335146978823103701131),(946,270242369075757094),(947,8560329705972183711912),(949,3023183),(950,1508763056686546982),(951,2951834876848101343246),(952,3514703),(954,3187027),(955,103915929821352),(956,4169432588351825379376),(957,3383639),(958,188572754477144),(959,3514711),(961,55616380669045303061651592),(962,62871706699349633019265160),(963,8966085996559346221191),(967,4169450606599229636687),(971,842273747377537171),(972,455612715245090992391564951686),(973,1661885444017373222),(974,2941263),(975,31435871654542306642878486),(978,15532703509395867631641),(979,21476384953),(980,76473708761179823500034248),(982,932341891634380939),(983,8965964399369407144070),(984,175925820325917),(987,1085468127255675049),(989,1099011914909311159),(991,1117025214175502509),(993,1035943925054292115),(995,6899906536868456636566),(996,9298001285247925452954),(1000,508966136889966640),(1001,116010826260627),(1002,133605831188693),(1003,133605831123122),(1004,139102986346675),(1005,846779546229530781),(1006,3383631),(1007,8265105211560008229007),(1009,131953073455153),(1013,4888595568657767060404891605606545),(1018,8597191663976556691608),(1020,37222846517226809697148522232261279888),(1022,136351656902713),(1025,963870386016215063),(1031,133605830647955),(1032,4464548965584940269623),(1034,4316911943906366947368),(1035,941364485930737802),(1038,1135039057962598461),(1039,1089973374874959933),(1041,3209985700644520189978),(1043,594258977035212500397350838302),(1045,6899915548466227757198),(1050,139104597319885),(1052,1094498968694833299),(1053,1040455773166362759),(1056,75264635291046463315312792),(1057,767595368392434672892147269682),(1058,1094498968694874259),(1061,1837521980522823709),(1066,79167991570447),(1068,4706053881015717925517962442309766),(1074,252227969492369422),(1082,508937547372871694),(1084,1067415239462977584),(1086,7896026205551489114135),(1087,1121530463943147702),(1088,711654513434574991),(1089,2064570),(1099,616564265526762257295689056408),(1103,69520134529876093897367686),(1104,9150620988537844391975),(1106,1085497266461565104),(1108,918831641232777354),(1110,270246216292581401),(1112,1139544862318100653),(1113,14832836817),(1114,3383655),(1115,9187573055923462799541),(1116,3383583),(1117,2629919),(1118,176473696845846),(1119,1616818657659502606),(1120,9150621011627119288416),(1121,2629935),(1122,73448995856160250357997706),(1123,9150666047626010296409),(1124,6420237140058287759494),(1126,9150670554528803823816),(1127,2941215),(1129,102816283074587),(1130,3449209),(1131,569517707998579937309007175827),(1132,544999333566021680),(1133,36574175493949131160223792),(1134,36574286196931022402813969),(1135,133606233923782),(1136,119311441690777),(1137,3383599),(1138,3579064711049407315990),(1139,123160135016604),(1140,36574175471427284195803161),(1141,4464634536726706651192),(1143,1585333595798208599),(1144,131947905556559),(1145,21476384824),(1146,3088743),(1147,846779546028318867),(1148,824256599686439062),(1149,100617260703894),(1150,9150666051479267770566),(1151,119311240405195),(1152,11409399883),(1153,116562259992721),(1154,131955220553809),(1155,63174011941252126548869255),(1156,238046348001294),(1157,102816082608270),(1158,11142297321521979711530),(1159,828762948495417479),(1160,9335147008512400974026),(1161,13577348635934461648913),(1162,175929444204591),(1163,2066283055127776673814),(1164,175932329910328),(1166,65289927079803932852248712),(1167,1094477525801844870),(1168,113812808974422),(1169,1396182408629731366),(1170,1135043461982617785),(1171,1360178899841269774),(1172,34156139369264188121284678),(1173,72846340956976084891861126),(1174,129754184671371),(1175,132502896615563),(1176,139104395796656),(1177,626471110645348697702129057948),(1178,139104596893867),(1179,139104396050640),(1180,1044962122311065775),(1181,1121523864993988761),(1182,1139547611231568050),(1183,270242368001851406),(1184,3514721),(1185,194071386062895),(1186,1761376),(1187,3481935),(1188,24181431311148993462222862),(1189,121509793718447),(1190,102814874558598),(1191,86322065752122),(1193,139103322218696),(1194,1040432131049119914),(1195,1843278),(1196,87420771614766),(1197,1445681871819423758),(1198,2629943),(1199,247724370334785558),(1201,23878351220450652120670233),(1202,2810143),(1203,3247018808625449877526),(1204,842269349196734606),(1205,91281500151110780208930858),(1207,1094496219781619895),(1208,1040432131183337622),(1209,2892119),(1210,1121530462063755417),(1211,112713499254954),(1212,931005871208383140415272714336),(1213,213310893555784),(1215,1139547611231617208),(1216,9187573042176412975271),(1217,103366643826827),(1218,227059754549262),(1220,436899747295887408),(1221,842260551895695494),(1222,102815008776326),(1223,102816149790886),(1224,129755929600175),(1225,1139547611231699122),(1226,133606502359210),(1227,270242369075724302),(1228,4169401058206027431950),(1229,3579064711052628901902),(1231,792729753094414482),(1232,1139547611231748312),(1233,2744607),(1235,1085494517078286505),(1236,3247018808625449869326),(1237,1139544312227045589),(1238,138548934582331),(1239,1771099121151404851214),(1240,9150670557827942449320),(1241,842274297670213779),(1242,132505715417264),(1243,3481969),(1244,129753781854347),(1245,13557538989),(1246,1135039063399211180),(1247,4169450606595873783822),(1248,6494024117452704669832),(1249,833263249520951440),(1250,1035929631336022183),(1251,126456051392551),(1252,103366643761203),(1255,102816753819802),(1257,134702725243050),(1259,1693488165703065656),(1261,842260551895736336),(1262,455616342022563348727372857480),(1264,270242369075757070),(1266,136349642858551),(1267,139104395927756),(1268,13872496542762075086873),(1269,108202661326189092844003375),(1270,139104060145781),(1271,15167873163),(1272,15167774859),(1273,4464364297656769839142),(1275,139104396001450),(1276,102816149790862),(1277,4464621031976144928815),(1278,1441290983744380984),(1280,139104597450972),(1281,1360165705768886314),(1282,1117027414004408500),(1283,4169211886128809058326),(1284,270246767659204630),(1286,139104060407989),(1287,103915594293390),(1288,96218677321870),(1290,8006792252681929171110),(1292,1080977169931051089),(1293,1085494518957596873),(1294,131951059410991),(1295,3449191),(1297,9150670557827942711496),(1298,851282596235452572),(1299,136351858401432),(1301,9298280542513307254996),(1302,13872496542762007986201),(1303,833265998635532440),(1304,9187577558973267247304),(1308,8486326530506415587462),(1310,1094477526070509718),(1311,1094477526070542490),(1312,1085495067505270953),(1314,66497229585940075653529739),(1315,1585320401323089945),(1316,1121530462063894697),(1317,136905573990569),(1318,20871315504),(1319,3247018815222519644182),(1320,1288077324264357913),(1321,1094498968359362743),(1322,134156727935186),(1323,170976138674190),(1324,2066283061724846407694),(1325,175930249510941),(1326,1099011912292032595),(1327,1121528813870252208),(1328,188572754444368),(1329,3579064714900986707990),(1330,13577312604388730871887),(1331,3579064711049407315982),(1332,3579064710499651502097),(1334,515043509127709532471063355532),(1336,29319698144468333356040209),(1337,3247018808627060531226),(1338,1094477526070411403),(1339,623993417178057513059625566343),(1340,1085494518957400233),(1344,100616656593031),(1347,9187577559523492823249),(1348,3579060207452397428761),(1349,1094477525802115206),(1351,1950088878576943126),(1352,13577312604388260962351),(1353,69520909405732027682111622),(1355,623996742240588306150480822446),(1356,8486331036855090659496),(1358,1288077325875011610),(1359,13208413754460270772294),(1360,824256049930616982),(1363,1121523315976634537),(1364,1040455771153162409),(1365,1121529913046130869),(1366,7896134317234737184967),(1367,8966162581944348033224),(1368,8560329705974331457736),(1369,1040455772629491847),(1370,1121530463808970968),(1371,1139547611231781084),(1372,1080992019110232231),(1373,1121529911972389045),(1374,1099011914909532372),(1375,9298276039463033012434),(1376,175929981108249),(1377,4464634540575601393744),(1380,11437373169657520209951),(1381,1139547061408456877),(1382,129757540368588),(1383,1139544861982859464),(1384,100949475365906288218857546),(1385,851278747542053002),(1386,193528073035864),(1387,1121528814205984976),(1388,544999332492312601),(1389,1288072926217846801),(1390,1441214006856900633),(1391,101167352135815),(1392,12322934001327489499150),(1394,9187573055923462873301),(1395,100615985488010),(1396,1292595222710714416),(1397,15680241428789941633041),(1398,111611974123661),(1399,73450729886136926427529384),(1401,1445722007819452472),(1402,4464621029226359226415),(1403,8892393607397393498168),(1404,186368428949510),(1405,604188184661825966002705719318),(1406,1094475876803010707),(1407,8597223194669492920498),(1409,3247018815222519644185),(1411,9298253519815964197066),(1412,12618009843415447429145),(1413,846779545692659851),(1414,1139543212044173516),(1415,113650834099513976660099128),(1417,1508749307959001105),(1421,508963937866678320),(1422,139104395952309),(1423,9335169527061703000269),(1424,544757697290793403921059741836),(1425,129757540491469),(1426,129757540491470),(1428,139103053611165),(1429,1121523314298642585),(1432,1121523315976626377),(1435,842269348726972551),(1436,9298276039463368556754),(1437,133606502359242),(1438,1139544311555875029),(1440,1139544311555596466),(1442,100948257772699486318157842),(1445,1103480874954039442),(1447,23689920568),(1450,127008761258150),(1451,3579082729847842537501),(1452,1135043461982617789),(1454,1094504467327066318),(1455,1089975025887764626),(1456,968390481809039495),(1457,3579082725447916797974),(1458,900812295659192457),(1459,1139544311555645621),(1461,846779546028187787),(1462,103366643654795),(1463,12618036865563303231567),(1464,12618036865563303206934),(1465,139100771688602),(1466,1094477526137757862),(1469,132506319446221),(1470,132505379938449),(1471,136903762043084),(1472,1121523315976560841),(1473,8560329705974532849870),(1474,136903761952921),(1475,1085495068646342861),(1476,103916265373864),(1477,139102986518701),(1478,139104127451336),(1479,175930249535544),(1480,139102986395821),(1481,1139547609687875765),(1483,8929070911221921120426),(1484,1121528813937164464),(1485,842273746773524627),(1487,255041945181199821217651351566),(1488,1121529912375042229),(1490,139102986281117),(1491,1121523865061089449),(1492,1121523315305275561),(1493,1139547611097399465),(1495,623997044361407791259610415304),(1496,1139543212446982356),(1499,103366643826861),(1502,139104597278893),(1505,1094478076094898330),(1506,1121529911972421813),(1507,116562125742280),(1508,1017924578943811722),(1509,9335174029561080512725),(1511,132505111208081),(1513,134702725243034),(1515,9335169527060629192904),(1516,9335169526510806311126),(1517,205066502307889),(1518,157240564899854),(1519,1288077325875011598),(1520,14906410392028600139805),(1521,1121529913046376658),(1522,1121529913046393045),(1523,1094477525197996179),(1525,1099011913835520147),(1526,119311374639259),(1527,1044962121035997319),(1529,1121523315305160857),(1533,6936818046012461826194),(1536,2066283061724846432270),(1537,1139544312226742453),(1538,1950089428668301334),(1540,1008923974476701785),(1541,9150679567226287751366),(1543,129755929501835),(1544,563003285641297949),(1545,563003285641232413),(1548,102816284008602),(1549,133606166577322),(1550,132506319282349),(1551,102816283836555),(1552,544988887400284185),(1553,1445681871819456526),(1555,1121528813870096557),(1557,123709890822301),(1558,222104838873135),(1559,102816485294234),(1560,133605831155925),(1561,792729753027223687),(1562,103366643802266),(1563,8892272006913349509262),(1564,133606166700245),(1565,1085463729074946190),(1566,119311374639250),(1567,8486322025257252274310),(1569,1121528813937500377),(1570,1044962122311000233),(1571,124258639757450),(1573,8117414157133615882380),(1574,70427603630808318149271692),(1576,1040428282691272873),(1577,103366643761299),(1578,1085497266528559277),(1579,544755278406032920444406988938),(1582,1103514961828012178),(1583,571996609764109550677930729494),(1587,1135011021960126620),(1588,6899906535768877908119),(1589,98416425255046),(1590,8966135548799832473746),(1591,1896081971361939512),(1592,18438037404183536125165574),(1593,1040432681274695830),(1594,8523413684433464967302),(1596,175925820260381),(1597,69823804979450584575099014),(1600,65289336892081614470955143),(1601,1612398074918617126),(1603,9335151502765642449052),(1604,4169211884478937636886),(1606,1445686270402904102),(1607,9298240001317547622554),(1608,127008760782983),(1610,8486511180284925698087),(1617,927828394320977935),(1618,12322888959833724805134),(1619,13577312602188029493265),(1621,12617969311018801094687),(1622,1585329197751664719),(1624,2066283060625334804494),(1625,132506319167658),(1626,3209985700644520189966),(1627,846779546095444138),(1628,846779546095444141),(1629,139100906021032),(1632,824256600088977543),(1634,4464634536726975152184),(1635,102816283992218),(1637,69823103782471361639809159),(1638,8966158068998334627974),(1639,133606166544550),(1640,133606233923750),(1641,102816753819818),(1642,101716571013289),(1643,121510397894802),(1644,9003105604190109843602),(1645,9335169526511208620205),(1646,139103389049005),(1647,139103388950701),(1648,842269349196808334),(1650,9150670554525783662760),(1651,136349643186265),(1652,1085495068646342832),(1653,36574175471427282584936465),(1654,139104396050608),(1655,968374537145409671),(1658,1139547611231781052),(1659,435806883542358030672054009992),(1661,1017926778034184330),(1662,124258371461295),(1663,138553498763357),(1664,102816753770665),(1666,123709286932626),(1667,1040455770549117063),(1668,123709286916241),(1669,96768768532615),(1670,1040432681274704047),(1671,828762948562706598),(1672,1139540462124204220),(1674,132506319184045),(1675,9187577558973266985127),(1676,134702725243019),(1677,1139524517728985244),(1679,13577348635934797389872),(1680,13577348635934797389871),(1681,132503232192657),(1682,134705611301043),(1685,1121528814205984944),(1686,1139547610761617589),(1687,1139547611097161909),(1688,977399328988913830),(1689,139104597450940),(1690,9335151512112900833489),(1692,1139544860908757149),(1693,7896161342680993431751),(1696,1085497817962438868),(1697,139104060145757),(1699,138550948642846),(1700,128106460790951),(1701,1117015867252736089),(1702,9298086833846011830353),(1704,1080981022584717456),(1705,96768768655499),(1707,626464157735231702525732356240),(1708,128104850071694),(1710,846779546430857363),(1711,134702725243055),(1712,918845935957803149),(1714,900812294585450633),(1716,3579082725449796026397),(1718,554662729721712285920464666768),(1719,1121496924677357718),(1721,114912791191690),(1723,9298194954321929101383),(1724,9150666051479267508390),(1726,1099011914909589718),(1727,1062973769357050028),(1728,8966180596340978229422),(1730,1121523863249158325),(1731,8265069165717538734161),(1732,932341339932188806),(1734,1135039062660710570),(1735,103366643810479),(1736,711654513434615946),(1738,1085495068780265643),(1742,1139541010403442861),(1743,73450729886136926427553966),(1744,842273747646120104),(1745,7490224873471770607772),(1746,13872496542763753201720),(1747,1841989291971141638),(1748,133056746537130),(1749,1085463728873529489),(1750,1121529912039489715),(1751,846779546363822234),(1752,1094478076094898346),(1753,896317493198766215),(1754,1094477526137757831),(1755,6899911046515666509959),(1757,101167351849095),(1758,136903225057464),(1760,842270998598623371),(1761,851276548451647627),(1762,828762948696760467),(1763,846779546565165203),(1764,1017916331868340363),(1765,1135039062660751530),(1769,8523238036351483216022),(1770,69823804974949733793865862),(1772,842274846889312426),(1773,136901614297260),(1778,1761358),(1782,85765866643483),(1783,1288115259294605326),(1784,1139547611231748280),(1785,544755279439118145865691332752),(1786,4665414770292676692496626244517935),(1788,1589814102325452822),(1789,34155733486838173420216342),(1790,12322780866295170981919),(1791,100949106358957323512569887),(1792,11437373169657520111647),(1794,1094478076094898349),(1797,175929444237359),(1799,6899911046515666370695),(1802,118207768879242),(1803,134702725259445),(1807,252227419736555537),(1808,1080965627274182828),(1809,837769598330101899),(1812,1121498024121827481),(1814,1099011913835569335),(1815,227051231723542),(1817,1824026575072108616),(1818,8486466160789045043374),(1819,98967926202513),(1821,1040432681274515591),(1822,8523413693231168536719),(1823,1288072927291629594),(1824,74962256293718159898493070),(1826,9335156016812308357286),(1828,11843372707403870634032),(1829,932345739992227975),(1830,1121530463808970936),(1831,1121530462734844057),(1832,8892380109249002995888),(1833,1085497267669303441),(1834,1085497266797142192),(1835,139102114128042),(1837,1657386792259280913),(1838,1035927981732978822),(1839,96768768655375),(1841,963885233048445062),(1842,1751930493697449994),(1843,1139543212379472041),(1844,4169401060405050540079),(1846,8523413689380864647334),(1847,97025631923314147166126128),(1852,1085497267669598384),(1853,1049465169229701263),(1856,226503422304281),(1861,626472924550591456755938697361),(1862,1139547611231649980),(1864,1139543209292456105),(1865,36574175471427284128694297),(1866,117658415185998),(1868,1085489020795486384),(1872,1139547611231740086),(1873,139104395854000),(1875,1292559484488859662),(1876,13557440685),(1879,139104060121269),(1880,1139543212715114672),(1882,9335174031207529119901),(1883,1139544311555612853),(1884,1139544311891157173),(1887,1094504467326804141),(1889,1085497264984948905),(1890,1085495617529675945),(1893,136345952133207),(1894,175929981108279),(1895,9298001282498743730330),(1896,1982589),(1897,2064626),(1901,124531165899530459224408120),(1903,1288072927291629590),(1904,10551929466763308425241),(1905,824254950418817166),(1907,436896997912944662),(1912,824254950418858126),(1914,1139547609419391129),(1919,9335174031210079502548),(1927,207996898847095434571656912911),(1928,1445717610041507888),(1929,1139540460647669941),(1932,463043373957952102340797653006),(1937,129756265144459),(1938,355817359065563153),(1939,101717107900569),(1940,1121528814205477009),(1948,76471494575357099600445487),(1951,55617339719543666128445454)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2084689 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d2c17488e312d5 0x19b413586ff042e 0x24c436185fd0592 0x128426e45df8c1a) (w 0xb6624b82d9080a 0xb644278e6910a5 0x14e43fe80590bbe 0x1124262883f0006)) (q (w 0x15c42ab8b6d00c2 0xf4459485830ada 0x16601a836d037a 0x1863068d111445) (w 0xb665b385f31d5d 0x24f21b6c5e30c71 0xe8452584058a16 0xf3c22e85fd042e))) (q (q (w 0x321c2ba86bf0796 0x22c224bc57b0cca 0x292c5188217079e 0x125c27684f3178a) (w 0x6f416a857b11ce 0xb5601a80590cca 0x18542f98cd3042d 0x199475a8a490bfe)) (q (w 0x15b402d83d11652 0x16416a85710ade 0x36c202cc035037a 0x217202dcbc300e2) (w 0x22ec7054071813a 0x28f41168746813b 0x3c4c14182170b16 0x11a422e894b0bfa)))) (q (q (q (w 0x1d244b789330aea 0x6f62bd803500b2 0x5f411682d90719 0x36c40ad8db5147a) (w 0x1c40de83d10f5e 0xd620bec059006a 0x1d246ed897f0a1e 0x1c4332830f1c5a)) (q (w 0xd601a805902fa 0x85c6d08cd306b1 0x89c66a835a80b3 0x94163407180b2) (w 0x5f618683530016 0x1e8a0decdc30e2d 0x21f441242d5951e 0x37d442342d99006))) (q (q (w 0x125e0178db288d3 0x195a250c6671495 0x199c2768699145e 0x143e4b28508898b) (w 0x10f229cc41b10b1 0x1e022b8c029003a 0x9c12045df980a 0x12cc3188acc8483)) (q (w 0xb0473d82c28c0f 0x21ec1d1884c8c63 0x25c0f346ab9112 0x9fc6d186008d63) (w 0x18b414a85d08e43 0x2540f345d18c5e 0x25c16d893e8e57 0x1e4619a83848e93))))) (q (q (q (q (w 0x20fa050c0a115f1 0xf841af82c91a1a 0x31e23cac3e31c16 0x235a10ec195043a) (w 0x268c57047b98b02 0x200e73783e48fcf 0x25440dcea703cd 0x14004815e908f)) (q (w 0x138c083875690b3 0x24541488168820f 0x5c1248c708523 0xae415b810100ba) (w 0x1c2c37081e703ca 0x17436b47578646 0xae415b8101002e 0x22e44718edf03ca))) (q (q (w 0x186c62a40178146 0x216e3388ab48203 0x217e56b82a514bd 0x1d4c1f2875707c5) (w 0x5a407e81e28eaf 0x1b8422b48618262 0x73407744578ea6 0x39607281de90c7)) (q (w 0x28b2435c1a7183d 0x22e446a874b13fa 0x2c3a43ec3730e0a 0x1c1445c88d50e96) (w 0xf9437383e29137 0x22e4396874b0572 0x28c0f286170e0e 0x12544cd42b985a2)))) (q (q (q (w 0x198c39b83008dcf 0x8142a285a08e6f 0x22be1e28e0a9157 0x16a240bc45b102d) (w 0x5f41ad48cb9cce 0x234613f822706ae 0x254a46bc7570f79 0x16a22f3c5950bce)) (q (w 0x8cc48548ed9656 0x24ce0bf8d889237 0x254618681130761 0x85a4b0c30d06b2) (w 0x25b613e8ce11422 0xd624b7c65b14b9 0xddc1ac497d86fa 0x33ec5b58720930f))) (q (q (w 0xe4a390c57d0afe 0x16a43034393929a 0x15f4695863b0c7a 0x267623f89ba9337) (w 0x5da44bc003112d 0x17643d449a3970a 0xfac1f784b3170e 0x26967628bb08f53)) (q (w 0x1a644e5c3310d89 0x3abc34c49cd8ce6 0xa9c07b49d18ce6 0x2e4c10b49d58542) (w 0x277e22e844893b3 0x278e10b82751875 0x1a7412e8eaf042d 0x18dc31a84a50ce2)))))) (q (q (q (q (q (w 0x292c3bb49f58532 0x14123bbc6990662 0x177e10f81390bbe 0x2b5a4ffc569163d) (w 0x2c4c23b4a0b8a96 0x282e42d8a0a9427 0x164250bcd350d39 0xe2c3a889411a86)) (q (w 0x1fa443782df107a 0x309c5058d2b091a 0x85c30d885f0d6a 0x2ad43398bab10b6) (w 0x85a35ac26d06be 0x19cc35a84a510be 0x1ad655a885b1756 0x9da0c0c181126d))) (q (q (w 0x16a44fb483d834e 0x40431e829919ea 0x34bc0c0c60d0302 0x254c643485b8926) (w 0x216c74684c51652 0x3bd434c833106f2 0x17842f181810ce6 0x85a0c0c6b5126e)) (q (w 0x2a1c7578d11133a 0x12943388a4b0d32 0x175c42e44c58952 0x60626281808baf) (w 0x2b32262c60d1a21 0x32e235ac5f908b6 0x604436485b85be 0x267666986988303)))) (q (q (q (w 0x39940f14a0b8ce6 0x89c6874a218136 0x112a517c37d1453 0x10a42de4a3384fe) (w 0xa44854a359562 0x16ee2dd8429082a 0x2af251bc14702d9 0x15f45ae85650d72)) (q (w 0x277a51dc5a70af6 0x3aa45c88b7300e6 0x24964928e2c9487 0x141252ec1a10339) (w 0x85a535c52d026e 0x372450783b50456 0x306c623872100de 0x1c8613f857d0b4e))) (q (q (w 0x35e471e8d590b7d 0x29ee41a854894df 0x1c2c1f088d314a1 0x29ec34c48d38ea6) (w 0xc3c6e281ba94f7 0xce4195865694fb 0x2a0e301899094ff 0x1eac03e88af0c15)) (q (w 0xc8c107870f0dd2 0x18f203ec29707ca 0x28cc41f42978962 0xdc07a460b8716) (w 0x15fc00140af815e 0x9420f8b628dd3 0xf34166441f825e 0x1c3e2ec863e859b))))) (q (q (q (q (w 0x1a2c1f286270b25 0x22e446a874b0f12 0xcc46c247ab8e0a 0x84c10a82ec915f) (w 0x2a1e0148414950b 0x1a6a546c0030aa5 0x308a3c8c6950f22 0x2a3e16889150146)) (q (w 0x250e24a89430b25 0x1b254ac11b09b5 0x363a036c309076a 0x314254dc2a9054a) (w 0x181610b822b0c0a 0x90616182410581 0x25fa551c2d109f5 0x128c2c84aa5970a))) (q (q (w 0x2ad611b817e9563 0x1b0a562c9411561 0x19e2563c3cb13a6 0x93c2e74ae19d5e) (w 0x17042148a86849f 0x1764115870f058a 0x173e5c2869c8b83 0x18e416485c711b1)) (q (w 0x22cc5d5469d8c7a 0x84c30686c70cf2 0x23662d485d9126e 0x19c436287a7142d) (w 0x285e3068eae8f4f 0x2a1e0b1830919b1 0x7940f3813f1b4d 0x2b8e5be863e827f)))) (q (q (q (w 0xea254ac4ed1529 0x25c5094af184fe 0x2be629485929427 0x140c1f384cf1689) (w 0x1e243ee877b072a 0x2f821cac3fb0b26 0x169c623436f86de 0x133e45e83e087cf)) (q (w 0xd4c163806b02f9 0x141c1cf882c82fb 0x22f648c885c8a07 0x2466108861b1361) (w 0x314215ac2d10569 0x13842694b0185c6 0x2a42270c5070a12 0xa0430046dd8dba))) (q (q (w 0x18c0474a91888e 0xe6c1cb8a08960b 0x2c3e09a8365122e 0x14123c2c45b0f09) (w 0x13c40ee4a6194c2 0x1b7636e8e0a9623 0x24de7518261126d 0x32c2589c03901ed)) (q (w 0x10fc5414b1586ca 0x9544854a838c5a 0x2e5a58bc27f0586 0x382a58cc6c513a6) (w 0xd9c4f94b1f8766 0xf440cf83ac93e7 0xb7c5638216964f 0x9fc769860d05c6))))))) (q (q (q (q (q (q (w 0x6c42ba4ac78926 0x94c36183c709f2 0x18b43178603052a 0x252c558878d136e) (w 0x128c2c4838f0aae 0x5f41ad42538646 0xbcc62e829584aa 0xd7c1298b910d8a)) (q (w 0x128c737880307c6 0xea461a8ed31da2 0x222c164827f18a6 0x3442498d8f158e) (w 0x317466a829484a7 0x363c5c886c505e6 0x9fc62983a9186a 0x19ec47685fa852b))) (q (q (w 0xea435c89d318ba 0x622476c27f18a6 0x335412f8b9702fa 0x1b0c30a82f30426) (w 0x254c2a2874311da 0xa542b685690aca 0x3b4c0688253110e 0x2b1c13f83a9186a)) (q (w 0x632068c4931b1e 0x8144a98545008a 0x60c20f882c82fb 0x2c9c0ff894f039a) (w 0xe3c76988e7008a 0x221c2ab818f0926 0x59424a8de484a7 0x4bc416840316c6)))) (q (q (q (w 0x314c0c6818903fa 0x3684563888b031e 0x13cc59488870aae 0xcb40be825307e2) (w 0x1f644a58c3519a6 0x1fb417082dd042e 0xea47698d8f01a2 0x245a14ac49304fe)) (q (w 0x4bc416897502de 0x61c4c681650432 0x37407380371216 0x94c1f884f3052a) (w 0xcb4426894b02fa 0x36843ec8cd313a6 0x1fb417082dd042e 0xea4629818f01a2))) (q (q (w 0x3b4c13f8d8f186a 0x16a467d40d18926 0xb8405a80a918a2 0x33ea06ecb1704fe) (w 0x16a430089f1090e 0x5f658b827f18a2 0x3441e583cf042e 0x1ada129c4931da6)) (q (w 0x17ec30186bb0b9e 0x16a4444845f052b 0x16041cf441f84fe 0x24fc0978c730b9f) (w 0x2c5c04880c3105a 0xf8c3a789b7083e 0xb2456382610766 0xf3c10b8cd504a6))))) (q (q (q (q (w 0x3b4c068827f0796 0x2a0c23b40c38926 0x30c436841f8932 0x1d2c3a787dd136e) (w 0xb2456383e31116 0x24406e87ed04a6 0xf2c1e78217162e 0x124c76980d10766)) (q (w 0x3b4c65d84928187 0x1fb416d888a81a3 0x34412d80dd19da 0x3b4c1648d8f0582) (w 0x124a129c49304fe 0x1f7420f417d82fa 0x107e3a789b70e96 0x2c540c787971099))) (q (q (w 0x304416800b03ca 0xabc43689590176 0x124c58b809104a6 0x107c45c80c3100a) (w 0x2c5c04882530e96 0x222c24980dd0fda 0x234206ec17d05c6 0x1ac5cb827f19aa)) (q (w 0x3741f183b3186a 0x124c13f8213162e 0x290c6d040dd84a6 0x3044168b15109a) (w 0x244035800b017a 0x94c06188051da6 0x314c1d48c351b1e 0x124c13f80dd01a2)))) (q (q (q (w 0x8d42d48cde82fb 0x29341a3441f9b42 0x86420f884d06ca 0xea417a817d1216) (w 0x9fc76980dd01a2 0x94c06188050926 0x37608c88808187 0x9c12b834f0475)) (q (w 0x124c0688dae82fb 0x21342e78a5884a7 0x30c41680cf068f 0x160c43d441f8122) (w 0x20143cbc1390b9f 0x6b41a486e9109a 0xb4442683e50e96 0x33b4445841f107e))) (q (q (w 0x464129825d04ca 0x1c0048ed30186 0xbd41af8329062e 0x2fc4ef86c68233) (w 0x9e430a800b0bfa 0x3b4c0688217107a 0x124c08c830d0652 0x20f62e48b1a84a7)) (q (w 0x21b42e184991112 0x2b405f80290fda 0x2206061883f05a2 0x126430187bd0c59) (w 0x1bc3f685fd08ae 0x2c05c8283014e 0x30c41f82d11102 0x220644784930122)))))) (q (q (q (q (q (w 0x2204468cced1115 0x94c1be825d04ca 0x30c0be835f1da6 0x4641a88493061a) (w 0x9bc1458d2082fb 0x1b5438d8723044a 0x238c0f282b700ba 0x1ef409981311172)) (q (w 0x21d422b88650e96 0x33b444582d1122a 0xdf412e8265111e 0x89619f835f048a) (w 0x120400585711651 0x374347869113be 0x1b1c36185fd00d6 0xe3413c8615075a))) (q (q (w 0x201411280d1042e 0x30c41f838f1da6 0x124c18683290122 0x5f4416811906a2) (w 0xdec565821682fb 0xca408c817d06fe 0x2a08cced30926 0x94e035817d9b76)) (q (w 0x17f43068f3f1115 0xecc6dd800b00de 0x20fc7698253075a 0x124c18680910186) (w 0x5f2129c82d0232 0x94c0bec30d0506 0x1d3a129c4930232 0x18341f1888b15d6)))) (q (q (q (w 0x17f41d982cf0c06 0x29c03783ad0fda 0x124c00580b9131a 0x36ec061883f1da6) (w 0x124c186817d04a6 0xd044cb40a78232 0x21341688347127e 0x1fb42bc88868173)) (q (w 0xeb20bec1ff0402 0x62428f817d01ba 0x1d5c40287930306 0x4640488493162a) (w 0xcb45af882d109a 0x7401280a7062e 0x5f6061883f05a2 0xeb2129c3651801))) (q (q (w 0x124c0be800b00d6 0x2d7c62e8d331116 0x61a0beced3014e 0x107a06dc18901b6) (w 0x36c5c2888f06ce 0x43c06280cf1cae 0x5f40038009022a 0x3b4c4168253100a)) (q (w 0x46417a80910186 0x173a062c0a7109a 0xbd437488050cba 0xecc06180a7109a) (w 0x5f624980c518a6 0x92a137c6e91009 0x124c062817d16be 0x15403e40c5814e))))) (q (q (q (q (w 0x35416b862d08b2 0x238c377874b0f66 0xadc24c89490e5e 0x1fb450e886d13c2) (w 0x34cc05680bf1116 0x20fc7698c5d0016 0x29c42680910186 0x3141d0828304d6)) (q (w 0x2b7413740558926 0xb4415b88e30e96 0x29c4268091107e 0x1f606180c504d6) (w 0x34cc33c86d10d69 0x222c30688d9126e 0x154183821700fa 0x3141d082791da6))) (q (q (w 0x6e42c740558926 0x2e43ab86170f26 0x24dc443888b05a2 0x60c40c80df040a) (w 0x36c021851f0f06 0x43c10b88c9019e 0x3b4c0038307022a 0x9ac08c80c3107e)) (q (w 0x124c06282790506 0x1544168253100a 0x24417a80a7109a 0x15040b7891480fb) (w 0x206c471839f0e96 0x222c0c482d1056e 0xcb46998025003a 0x1f418b8c5d0016)))) (q (q (q (w 0x1544168253100a 0x31413582830742 0xbd408c80a7109a 0x30c41f8ed30926) (w 0x63c227401d8122 0x124c02ac5d30752 0xb44416801d0122 0x110203ec0c3107e)) (q (w 0x63c2e940a78922 0x382c3a588b903ca 0x124c168807d0766 0x7404880c3107e) (w 0x1bc40b407d905a 0x27841648e66815b 0x17f42fc826b0b52 0xecc0688937015a))) (q (q (w 0x183404880c3107e 0x129406540b99da6 0xb2402a40c596fa 0x34cc27c80c51d46) (w 0x20fc24980b90d8e 0x20b400e80910186 0x3b4c03e888b0c1a 0xecc04e81e480fb)) (q (w 0xb442e98055031e 0x3161aa884c813b 0x35606186e900f9 0x31206fc3d10fb5) (w 0x1d2c1f2835f06ca 0x9c16782b711c6 0x26344ed81f104d6 0x31604883ab0752)))))))) (q (q (q (q (q (q (q (w 0x126423b89010c59 0x1f744db80bf10da 0x1d3c4c689db074a 0xb4470585d30e96) (w 0x3141d980b91116 0x7403e80d5100a 0x30c41f84930122 0x1f649b888a803b)) (q (w 0x222a05cc1e10279 0x17f4301860d0c5a 0x2fe7698477087e 0x1254062c57f110d) (w 0x123449b888b01ab 0x1f744db80b9017e 0xecc1f1874b0e9e 0x124c0688ed3074a))) (q (q (w 0x222c46589f68173 0x35ca08cc2c905a2 0x183449b85fd08fe 0x7a4018416f9da6) (w 0x11d401c878507e6 0x161443684e70892 0x18b430185fd087e 0x1d2c3ee80b9003a)) (q (w 0x5bc445874f136e 0x30c41f811907c6 0x8c41d28ed30766 0xe6249898d01a2) (w 0xe42c280d510d9 0x3441d2816f1116 0x158422440398926 0x16a42fd86130c02)))) (q (q (q (w 0x124c1d281e10072 0x2be443d40399da6 0x4f42c18887092a 0xf8c3a889410afe) (w 0x399a05cc1e105a2 0x3c942d487ed1a46 0x20fc2b0813d0d6a 0x124c1e583b30186)) (q (w 0x3b4c06889370c1a 0x1ba440280b91116 0x21ac01c83b104d6 0xecc0f080c3107e) (w 0x125403e40398926 0x21ec2948593091a 0x15fc09e8583110e 0x20141f187511282))) (q (q (w 0xe8408c83b303c2 0x20fc06884930072 0x30c3748ed30186 0x1f61418b0a8073) (w 0x2a6205cc0c30dd1 0x2b9c6e980c31b42 0x124c13c803900fa 0xd54116898c81ab)) (q (w 0x8b40ac416f8756 0x5bc1d3876102fb 0xe403e8ae701aa 0x5f400540d58926) (w 0xe403e80d51b8e 0x8e46d4416f8926 0x5bc10b861502b2 0xea46e383030016))))) (q (q (q (q (w 0xe403e8ed301aa 0x1e5c50340d58926 0xbd462e8d331116 0x20fc76983a918a6) (w 0x201401c84930186 0x56606a884d0172 0x15d4447846315ad 0x317427c8cc501be)) (q (w 0x1b1c69985570cb6 0xd9479c888b0c1a 0x30c41f8ed30926 0x78409e884d0072) (w 0x20142bf88870a52 0x3542c1887b0172 0x2b7446182b481bf 0x17e42c289de82df))) (q (q (w 0x5f603e860d0d8e 0x87c0be816f1115 0x3b4c06f85a91112 0x2e440280c3107e) (w 0x56413580d5109a 0x2c2206fc4930072 0x281c3a586490ef6 0x36f4262416f95ba)) (q (w 0x222c3068937037e 0x85c43d8139140e 0xeac6ae82f50b06 0x56413c80df034a) (w 0x20fc76980d5109a 0x201401c84930186 0x3ce409e40b98172 0xe405c835f01ab)))) (q (q (q (w 0x3b4c061883f03c2 0x35cc75440df9116 0x2b5c695821708e2 0x1a442d488d90302) (w 0x34cc0be8eaf15c2 0x31203ec07d0c1a 0xe405c807d01be 0x1e7a01cc4931da6)) (q (w 0x34cc542407d8b92 0x314c5cb8c5d0173 0x2e418b40c58752 0x4d450340b998ba) (w 0x8142798c8681bf 0x20140c487830306 0x1b1444582ef01be 0x30c41f8ed31a66))) (q (q (w 0xa0acc039105a 0x37c4028183040a 0x30c41f888b05de 0x5f601c882d109a) (w 0x19e435a88b313e9 0x1834363893711b2 0x43c17b825f02fa 0xbd405c8685060e)) (q (w 0x124c76980c3018a 0x223c1b3869c8173 0x21b469184b11a5a 0x15404a80a30fda) (w 0x20b4061883f0926 0x196c30682c90072 0x218a0c0ced31a66 0x379444b41bf838a)))))) (q (q (q (q (q (w 0x240c0df895711ce 0x13e402a80a310da 0x20fc36186c70cf2 0xb2401c882d003a) (w 0x9841778a850756 0x2e40c082ed04be 0x30c0628279109a 0x38ba0f4c4931da6)) (q (w 0xf8c3b2874b0686 0x16c417d820f0782 0x364407c815903e3 0x20fc44688190352) (w 0xb2401c882d0186 0x63c249828304d6 0x15bc48181be82b3 0x154051886d02b2))) (q (q (w 0x20fc76986b90e62 0xb2401c882d003a 0x9141778a850756 0x30c0c082ed04be) (w 0x3920acc49304f2 0x19c467340e581d6 0xfc4443800314e6 0x10242be83f310f6)) (q (w 0x392075c48b0b02 0x396075890309fa 0x253c07282b910d9 0x124c1c78ed10362) (w 0x20b400e80c3107e 0x1b140c7884d0072 0x7c40be40e59da6 0x364432f805501f2)))) (q (q (q (w 0x1b1407288190352 0x7a430985f502b2 0xbbc176824504be 0xeac0c781811116) (w 0xe4416883f0172 0x9ac164888d109a 0x30c06282790506 0x348a02ac4931da6)) (q (w 0x15471089c3142e 0x3b4c06180c504f2 0x1ef405f40558926 0x28c24a87570ee6) (w 0xe441680c3107e 0x11dc23e886c8173 0x16a421f80950b86 0x27dc2fe87ed091a))) (q (q (w 0x3b4c3068d23126e 0xe441680c3107e 0x37f2062c25504c2 0x3141f9888b014e) (w 0x17444480bf0b86 0x7943b4821f04d6 0x28c00b899713c2 0x213441680c3107e)) (q (w 0x34412a82610796 0x26dc3a587dd1172 0x124c76983e30e9e 0x1541d982c90072) (w 0x1adc49d839e802f 0x20143238603069a 0x16cc13589f70bf6 0x87c48685a909f6))))) (q (q (q (q (w 0x20b4061883f0b56 0x344130825d109a 0x1d2c45a81ad11c6 0x3b4c1f1874f136e) (w 0xecc1648039111a 0x2fcc44740a780aa 0x1974564880506ce 0x140c284851f0c92)) (q (w 0x2224490840f0286 0x213441683f3014e 0x1d2c3bd81ad01a2 0xb2401c888d07c6) (w 0x5c43680550766 0x395c4fb8294814f 0x243427d826b100a 0x170c2d48889043e))) (q (q (w 0x26dc00b886d014e 0xf8c3a5874f11c6 0x34412e826104aa 0x3b4c16480550766) (w 0xe441680c3107e 0x19cc34b4017909a 0x16c41078287042e 0xd341b0836305fe)) (q (w 0x21ec1cf8e01135e 0x85c1c0884d1276 0xb442d585a919ba 0x33b44458aa3100a) (w 0x87c01c882d002e 0x223442680c3107e 0x27aa02ac4931da6 0x29e10f80a3117e)))) (q (q (q (w 0x21b405fc57d0005 0xe7c1a68647014e 0x1541c1893b10f6 0x222c1688aa3100a) (w 0x5c01c882d19da 0x2134061883f043e 0xd2a02aced3111a 0x79a062c13506ca)) (q (w 0x16bc072c7a30e16 0x3ae10f834d0c8e 0xe7c07cc57b0005 0x2fc43680a301d6) (w 0x1542e380c5100a 0x20fc10f8039105a 0x156446884d0186 0xe7c09a80f91009))) (q (q (w 0x213401c882d0186 0x3160618002817f 0x2fc0628edf12ad 0x20b402a873f0e12) (w 0x3ae061883f0072 0x3e644581b710d9 0x3ac4028aa31dbe 0x1c2405f872b0fda)) (q (w 0x20b476980550e7e 0x20fc10f80170072 0x3e202ac84d0186 0x1fb47698edf122a) (w 0x20b4061883f1c3e 0x6b4384874b0072 0x87c00b834b0e7e 0x21341b380c3107e))))))) (q (q (q (q (q (q (w 0x2544ad838a817f 0x172446840eb859e 0xa5c56640f98b8e 0x5663068ea3096e) (w 0x14c429784531e1d 0x2bd44fd88751636 0x221c0ac888b05a2 0xd9c07587ed0af6)) (q (w 0x2fc1cf80f9043e 0x16ac2d48055111e 0x20b4061883f1da6 0x15600b884d0072) (w 0x27c4bd8da71441 0x2064425813f0abe 0x1d2c1e884251172 0xb4448a88031636))) (q (q (w 0x2fcc4ec40bf89ca 0xd941b38805111e 0x124c2ab8b91017e 0x20b4061883f1da6) (w 0x174205fc51f0072 0xd841b38363084a 0x26dc1f28e0b0c5e 0x16443c9878d0ea6)) (q (w 0x20fc1688889017e 0xe7c0b740bf8186 0xc6f2880510f6 0x20b4061883f092a) (w 0x223401c8589109a 0x2b74001880481d7 0x2fc2c987930ea6 0x30c41f858901d6)))) (q (q (q (w 0x174205fc84d00aa 0xd841b387bd07ea 0x24fc3ab86db0436 0xe7c05189af10ca) (w 0x15f42bd895710f6 0xe441682d1109a 0x221c061883f00aa 0x9ac58c40eb817e)) (q (w 0xe7c06889531036 0x3d42bd8043008a 0x2c543f68805040a 0x12344ab80a30932) (w 0x74769849301d6 0xb4400b8039105a 0x221c42680c3107e 0x282c5cb40eb817e))) (q (q (w 0xd9c1d9826b111e 0x28c432893f1036 0x124c2bd8957073e 0x20b4061883f1da6) (w 0x3ac28f884d0072 0x20fc16880bf110e 0x34468840bf8186 0x183475189311cce)) (q (w 0x15444480bf1116 0x2a3200bc0171da6 0x151c2a685410a9e 0x85a05fc0c300ab) (w 0x3a2c2f380eb99ba 0x1ef465387ed040a 0x3e605182d10eae 0x3ae2538bab01d5))))) (q (q (q (q (w 0x2ea44a98b911b41 0x3e404e85a91656 0x28c34d85c7094e 0x20fc249857d10da) (w 0x2fc34c80c50186 0xe4416801706fe 0x16a407540f99da6 0x1a6c07c888b0baa)) (q (w 0x3b4c249837f017e 0x46449f40bf802e 0x21b414183b30146 0x15f40058679042e) (w 0xc71d8f13025e 0x20fc2d4816d1366 0x3c9c01c882d0186 0x5c24980bf1596))) (q (q (w 0x2c32075ced30c1a 0x3ac06289ff0afa 0x37fa062c0bf1da6 0x9ac3ee8601087e) (w 0x180c69089bf0f66 0x15ec0518acd10f6 0x222c2e489570afa 0x15f471d841481d7)) (q (w 0x3ac44488fd0af6 0x30c41f8bd707de 0x3c9c4478039105a 0x31400b84931596) (w 0x260a075ced3017e 0x3754005835301a2 0x26cc0b68e3b16aa 0x3e624980171e4e)))) (q (q (q (w 0x3e444488d71a41 0x15ec0518acd0c06 0xe441689570afa 0xb442498acb111e) (w 0x30c41f80c51116 0x3ac1f58ed3017e 0x1c7a075c0c30006 0x219412482890646)) (q (w 0x3e640d89af127e 0x4bc00580a300a2 0x28dc71d800312ae 0xb4407585a902da) (w 0x2b2c79380c51116 0x20fc1c78ed3017e 0x5c01c882d0186 0x6c40d440bf8926))) (q (q (w 0xc8c02883ad078e 0x9ac12483b30512 0x26bc49f886501f2 0x383a028c38f1036) (w 0xeb4547827906be 0xf4415c818f00ba 0xeb202ec38f0362 0x22e4135874b163e)) (q (w 0x100c0c981e50c2e 0x144097805d1032 0xb44051809d061a 0x1da422a894480bb) (w 0x3b4c005805d0dae 0x1d5c3de87930ee6 0x4dc43d81310266 0x28c04e830d00a2)))))) (q (q (q (q (q (w 0x3b44061883f05a2 0x201401c882d0926 0x251202ec017017e 0x21ec02e82830172) (w 0x2741868051026e 0x124c00b8ed10146 0xe441680bf100a 0x176061883f05a2)) (q (w 0x170c42a84830e89 0x974112826304ca 0x16a402c8dd3045e 0x17f42d2857d0c2a) (w 0xe3c7698283088e 0x5c00e80c3107e 0x20b405f88050926 0x332c00540b98072))) (q (q (w 0x8bc6e98b9b04c6 0xec07740c58422 0x2ca40e28239120e 0x346c0e6800b0bfa) (w 0xeb462986151722 0x3b4c06280d100b2 0x124c00b80b9003a 0x346116800a8077)) (q (w 0x223c1be835b12c2 0x222466e873d00b2 0x20fc769803b0b52 0x21ec29480b90186) (w 0x21b42be88871bca 0x2014249801700ba 0xc34068403b817e 0x3461be897d06b6)))) (q (q (q (w 0x3446d08d6f042d 0x3ae4e7821681a3 0x78c0628dd3031e 0xdcc39e87ab1112) (w 0x142062c0d1111e 0x9e4629803b10aa 0x4dc29480c5079e 0x15f46f2888710f6)) (q (w 0x5c00e8ed31da2 0x20b405f88050926 0x30c41f82d10072 0xee02e886d0172) (w 0xafc4a081b5148d 0xf94148875101fa 0x122a05cc52905a2 0x1d84363802d0bea))) (q (q (w 0x1d4c70583b3075a 0x127c0e985050f02 0x164c2ab8451091a 0x316294812f148e) (w 0x13442d8836f057d 0x1e243a9877b0a0a 0x2e41b580c50f26 0x4bc168838f031e)) (q (w 0x26c2be88870a52 0x126c0e940b9813e 0x2e44728a4f093e 0x14a4097809b013e) (w 0x14205cc57d110e 0x216405c809d061a 0xec6f2812f10f6 0x3b44168805d10da))))) (q (q (q (q (w 0x30c41f888d1da6 0x20142498017003a 0x7601c882d017e 0x12345c88937042d) (w 0x14a452385930aae 0x2fc4028ed30926 0x85a01dc01d1116 0x17649b8ea31486)) (q (w 0x165c3d3887d111d 0x15f402e854b0b36 0x5c789803b110e 0x183405f88050926) (w 0x1d2c769801d1116 0x20b40f388b90f12 0x3c4c691403b8072 0x28c3f6886d052e))) (q (q (w 0x30c41f8493012a 0x183400b8039105a 0x2e6769801d1116 0xa0c08c875f04ed) (w 0x56c0ab800b00a2 0x3b44097803b10f6 0x124c00b80c3107e 0x222c3068039105a)) (q (w 0x14605c8ed3003a 0x17f45d482f71a55 0x164c21f851f19ce 0x22e44a3878908ee) (w 0x221c05c80bf0e0e 0x16a42468de50af6 0x1604789805d0d6a 0x222c3068493002e)))) (q (q (q (w 0x374a062ced3003a 0x63c5b98217044a 0x1ad42d480c503ca 0xe3c2c08f1300ba) (w 0x124c00b80c3107e 0xe441680bf100a 0x3b4c00e888b0c1a 0xea00bc0510172)) (q (w 0x2e400b887b026e 0xe441680bf100a 0x50c2878bde802f 0xe64598e98803b) (w 0x259a01dc30f002d 0x28744b5405187f6 0x2e64de86b480bb 0x2fe2f18c1d042d))) (q (q (w 0xf8a061c4611ac1 0x26dc3a5862b103a 0x2252062c7071172 0x1fc2068ca191b0e) (w 0x57a07cc831108e 0x1fc207ec0030b02 0x323a08cc831049a 0x13a098c28313de)) (q (w 0x17ea040c0050102 0x160401a413384fe 0x4fe2c18e94806b 0x261a0abc32b130d) (w 0xb7441f4159860a 0x5b624c847882bf 0x3aa0b7c20301e9 0x153434d40eb84ae))))))))) (q (q (q (q (q (q (q (q (w 0x152c2a9417d86fe 0x9b452f84f5136a 0x4e428341819c9a 0x10620dbc529036b) (w 0xb451e41bf8a2a 0x9c29041c5805e 0x7362968738804f 0x3ae51f829b01d5)) (q (w 0x74e1f089850e95 0x2f0a0f4c6850015 0xc3c1ac835d01d6 0x276051809c81d7) (w 0xd5a0f8cc8d1229 0x25429d420f8076 0xd9c41e4095859e 0x8963d287048437))) (q (q (w 0x8c6116837d041d 0x92616d8ae915b5 0x20b202dc05b03d1 0xd7c26741e9899e) (w 0x198c5ed824e8497 0x5a4146832709d2 0xafa126c3e107ca 0xe5c02b800f0366)) (q (w 0x79c430816b02d2 0x1d4c38586f707c2 0x4dc52785050f02 0x6ce48a883e801f) (w 0x35f2129c6650ca5 0x1c3ae426f806a 0x4ce54d813284ef 0x20207ec57d01f9)))) (q (q (q (w 0xfac46640818422 0x47608e87b8850f 0x25b2144c3ed0fd5 0xb8c2e041a7834e) (w 0x92624c82488517 0x3f20dfc02d037d 0x12f414440fd8b0a 0xa4625686068513)) (q (w 0x1a220d3c0b7034d 0x2f7a14ac505102a 0x211a14bc2bf00ae 0x3fc39b42b5859e) (w 0x5a41a4832109d2 0x14b409c836913d2 0x1f143c087410dee 0x172436542b98ef6))) (q (q (w 0x149c66242bf843e 0xbb6296800e85af 0x93a177c7e703cd 0x1a241f08425063e) (w 0xb4446a874b0d0e 0x32d438288b90596 0x50c0518edf10ca 0x23ac3a989fc849f)) (q (w 0xbee65684950f26 0x1cd217fccbb0d89 0x2b241de8057002a 0xf845ef8a9d1c02) (w 0x563a9870b0e82 0xc7c1468247078d 0x93c111428d87ca 0x4084850907f6))))) (q (q (q (q (w 0x1c6429186630602 0x1c3414a87c10e66 0xf9412386d90e22 0xef41e088b90e96) (w 0x7a44118917153a 0x543e787810286 0x1364239400186ce 0x91e1648e5e8447)) (q (w 0xd2207fc0ff0da5 0x22e439d874b051a 0x22b40f189170e0a 0x1c4c41f428d826a) (w 0x217214ac0910146 0x1db465243019bda 0x1cc6b9430387f6 0x2bbc2d480be860f))) (q (q (w 0x309c10882151106 0xaa4150863a817f 0xe455b40bf817e 0x2fc1e785cd12fe) (w 0x309c1508211042a 0x23fc2fe40bf8552 0xaa4150863d0536 0x195c05482ea861b)) (q (w 0x121418684eb098e 0x18ec346863d0b36 0xb0411982a90542 0xa8405f829b1876) (w 0x2bf45be80c685d7 0x8cc34c86670016 0x1a643338e55125a 0xa6c61d82c105d6)))) (q (q (q (w 0xa8415480bf0c7a 0x309c14d82a91b52 0xfb45678882817f 0x81c074888285d7) (w 0x84417584c1009e 0x1a3c31e83ef07da 0x35cc00280ad0c76 0xa9c00b85fd0c7a)) (q (w 0xaa415080bf06fe 0x16a460e42a78536 0x35cc03982a7147e 0x18f4613829b0bfa) (w 0x17f423f82a90542 0xaa4150863d0536 0x224c57c8808854f 0x250423a887b07f6))) (q (q (w 0xf843a587510fba 0xbae246843f0b06 0x2d3c2c985291009 0xbac09f848d110e) (w 0x18f4153835f0766 0xa6c15485fd0542 0x15fc61380bf06fe 0x27c458b40bf854e)) (q (w 0x372c3ec8216827f 0x26541618d41054a 0x2c115828113e2 0x195441d88df0b8a) (w 0x169c26c851709aa 0x33ea153c03514aa 0x1764622413f827e 0x1baa175cd15042e)))))) (q (q (q (q (q (w 0x4cc66f83e71c46 0xbac10b870104ea 0x17cc66a430d8b4e 0x35cc2fe43178c76) (w 0x24bc16f863d063f 0x33ea190c61104ea 0x188456643238262 0x27c46e582c2864f)) (q (w 0x18f418c86388657 0xc6622f860f0d6a 0x31b41d683b301f5 0x9ac1f3800913de) (w 0x1dcc3a986e10576 0x12346f280a308f2 0x86412a83f30e1e 0x176453c8cd111be))) (q (q (w 0x1844001883f042e 0x13542bd8be505d6 0x20b41f78581159a 0x4c444140fb8b06) (w 0x3ec58384490683 0x3ee1f78581167a 0x188414f8341188d 0xfbc2c08acd167a)) (q (w 0xd0e014851c8683 0x2cf41a3c30f1105 0x296442643518fae 0x4d442643558146) (w 0xd8e1aa8361900a 0xdae3fe82f5105a 0xdbe62389ef0759 0x4fc41f800306d5)))) (q (q (q (w 0x31b45668611042e 0x4741a083511bca 0x15ec2c1858101f6 0x1f5c61883ef07da) (w 0x62207dc4d517ca 0x8c014802f1056 0x32da011c1510a3a 0x47613e87171cba)) (q (w 0x77a1a0c265070d 0xd460d781ab00ca 0x219a042c08503b1 0x31d21b5c7ff06e6) (w 0x2afc33f8517054e 0x31ea1c5c30f01f6 0x2ac10b83f1027e 0xc3c07d858119ba))) (q (q (w 0x1a3428e438b8716 0x2ac1f843bd8ca6 0x2ae07d838b1662 0x1c1439d83650689) (w 0x21b409a82f51dbe 0x21342e282190b02 0x20fc2098805061e 0x15ec055883b0006)) (q (w 0x1b1a055c583105a 0xf9a1a2c3cf1b3a 0x85c66389ef04f2 0x145c2de85c504b6) (w 0x2ae2c080ab0cb2 0xe2e05589931105 0x25c41ac80030719 0x18540fc86c68783))))) (q (q (q (q (w 0x85c1c586eb061a 0x145c2de85c504b6 0x2ac01a85810cb2 0x265430a88828717) (w 0x85c11c800b04f6 0x136418a85c5045e 0xf1e055838b0a2e 0xd430a8ebf0d8d)) (q (w 0x1a3c28d835a881f 0x1a6a20cc5bf0b8a 0x16f220fc5110b72 0xd4c1a7841f077a) (w 0x17121dec6530832 0x1ec117835b0a36 0xef433f840f042e 0xf1c329838b01f6))) (q (q (w 0x30041b4888e80f7 0x35640488805109a 0x624722882d1afe 0x199417a821704ce) (w 0xc646bc43bd8b7e 0xfc433283bd0422 0x1714288834116aa 0x3ec2c185810b7e)) (q (w 0x1ec6368115021e 0x194c332838b0156 0xa141f34341878e 0x8ea1c5c2110456) (w 0xd041c5821719be 0x31b400480070b02 0x1ee05583c700f6 0x220a11dc27507cd)))) (q (q (q (w 0x37ba03dc0ab00f6 0x328c4168469018a 0x1d1409581dd143a 0x2409889ef13e2) (w 0xa9436682ab188e 0x10ec56686030552 0x8442f583eb1b7a 0x2ae41f80030b8e)) (q (w 0x287465183611035 0x30c029808e818b 0x81c0628c4d1382 0x324130826704d6) (w 0x363405c883f0006 0x21fc34780ab042e 0x15ec01a80fb00f6 0x2b32029c5810b06))) (q (q (w 0x328c07880890c8a 0xd8417740c38122 0x1b844e382ba818b 0x17e43018a650f7a) (w 0x20b46f280c5087e 0x14c44380c3038e 0x85c135826704c2 0x20fc0558d8d0172)) (q (w 0x3ec01a85810006 0x171c2c1857b00f6 0x902029c87f0d1e 0x30e10b80ab84ea) (w 0x3162c083231105 0x11842fc405380a6 0x2a3c41640f188da 0xd7c2c18de51116))))))) (q (q (q (q (q (q (w 0x71e1088d8d04d6 0x172177ce230509 0x163c3c986e11626 0x1b845014341840e) (w 0x95412f87930062 0x33fc1a0858f0592 0x2a2c1d3812b03ba 0x196417783130742)) (q (w 0x147c28585130a22 0x3c444381c70d36 0x363405c832704d6 0x3ec01a85810422) (w 0x31441f857b0006 0x9e444141c78b06 0x2dfc3c842ef842e 0xc0e382ef08be))) (q (q (w 0x14e2bd8053018a 0x222c6f283611bf5 0x3c441681dd19fe 0xe9c0958887064e) (w 0x2b4c001883f04f2 0x13640988323188e 0x1bac33f8abf03ae 0xd42c1858100a6)) (q (w 0x85a029c57b01f6 0x2a5c13c81c78462 0xc3c3dd8c470016 0x3ec2c088830262) (w 0x14e029884500f6 0x14a177cdef10b9 0x27bc0d74053818a 0x9d41958c46818b)))) (q (q (q (w 0x19fa195c2170647 0x21143dd800b0462 0x3246fc85908683 0x19645698df319fe) (w 0xc46f2812f0a32 0x2714065820b091a 0x1a6c4438289087a 0xfc45bf8041081a)) (q (w 0x1ec01a80070256 0x160c41f857b0006 0x3ec62382850682 0x2b3430882170bc6) (w 0xd062c080530632 0xe2e26c83130cb1 0x1e4c01886e1124d 0xa2429a80cb1946))) (q (q (w 0x10342858519110e 0xd041f88abf0082 0xa14135838b0016 0x184410b80fb188e) (w 0xc2c08319159a 0x160c029883f0af6 0x10414188828083 0xd065bf8ba68197)) (q (w 0x1044f78a751105 0x3246f6876e874f 0xec46f2808510ba 0x9a41c48dad0416) (w 0x12c2468635086a 0x142c28b82891946 0x27bc2c1883f006a 0x15ec00180090256))))) (q (q (q (q (w 0x85c07d83f10bca 0x160418c8acd0c22 0x32c300843f00a6 0x1403d83a70486) (w 0x974495404b8082 0x2afc5bf869b0a3a 0x17941d3815d0096 0x104002800907e2)) (q (w 0x3ec2bd85830006 0x2b34308821700f6 0x1062c080530632 0x85c020813f1105) (w 0x160418c8acd0c22 0x954550404180a6 0x14e03581ae8097 0x32e0038009018d))) (q (q (w 0x43e095810f1071 0x32a121c31d0e69 0xb8c161863115c6 0xc0a98426863b) (w 0x142c25543a78af6 0x2adc1548216877b 0x23044bc43c79d1a 0x229a206c8951132)) (q (w 0x21da207c85306ce 0x239220cc8711b4a 0x23c420fc36119ce 0x109642e80c91bda) (w 0x180c53285c9111d 0x22241f083b30d8e 0x1f3c3e58753136e 0x22246d2888e886b)))) (q (q (q (w 0x5cc445886d086a 0xd42c081d70cb6 0x15ec443807b0082 0xc6618c8b0c82e7) (w 0x21b44458ce70e49 0x11061b988e8886b 0x221c21ac4351111 0x185410b83a7111e)) (q (w 0x160418c8acd0c06 0xd0c77844538af6 0x33bc0ad85550c9e 0x111410b800b074e) (w 0x1b042fc81f90536 0xfac22f86130d8e 0x15ec0b9884508a6 0xc6403d80fb006a))) (q (q (w 0xf1a0adc5810082 0x56c12985ff077a 0x292a0adc041006a 0x199412983c70a16) (w 0x20320b9c041006a 0x37e42b88a701be 0x210a0f6c6dd03d9 0xf840f6874b035a)) (q (w 0x1ff4064888701be 0xc6409f8003107e 0x1eec32a82f50b02 0x1b04301807b02e6) (w 0x56c01a86c50766 0xa0f6c57b0082 0x16040ad857b027e 0x222c547841884a7)))))) (q (q (q (q (q (w 0xc641f0874d11aa 0xd0e3fe865b0766 0x1aec1a1826b0bf5 0x32409f883f08e6) (w 0xe2c2c080410b06 0xd0e03d817302b6 0x79445388c71135 0x20021dec0a3151e)) (q (w 0x1a9c1de8849051a 0x4fc41f428d8ffa 0x1fe2146c38f051a 0x84430c83f10512) (w 0x20cc29982fa8513 0x20a441788370ff6 0x6c414487fd051a 0x9ac1d5818f0d8e))) (q (q (w 0x33aa144c3d10752 0x1fec41987e106d2 0x20bc4188825106e 0x43c1448342851b) (w 0xd42bd858304a6 0x56c2c0804101f6 0x7b4327851702e6 0x43c47c8a3c821f)) (q (w 0x56c28c81ed0c9e 0x20ac0018388821f 0xe2466a800283db 0xdba129c6c70742) (w 0xa40f642898506 0x16042bd8289123e 0x56c529865902e6 0x7b632980410d76)))) (q (q (q (w 0x56c52981510711 0x2c0f6851d02e6 0x572144c15b0716 0xa2400287170006) (w 0x94c35d81ed0a3a 0xd42bd858304ae 0x19640b9838b0082 0x56c0878a530ca6)) (q (w 0x97c104810a83db 0x1c5c6a983d105c2 0x247c0ad42538006 0x2a4104425f8cb2) (w 0x9641e882c30216 0x9f4129811d04aa 0x160c001815104be 0x10403d80fb0af6))) (q (q (w 0x7b40ad810f14a6 0xe8435d85fa8153 0x21bc547889484a7 0x258c405425f905e) (w 0xffc419887310a6 0x94c36386030632 0x9a43fe883f0b8e 0x16040208035058a)) (q (w 0x5cc32c82f50ca6 0x7c012802b03da 0x43c52980a902ba 0x7b62c1815b0716) (w 0x123412f88031115 0x184c13583f1087a 0x16042bd831906de 0x20fc16480fb02b6))))) (q (q (q (q (w 0xd402086c70b06 0x7c28d81730ffa 0xe2c52980a902ba 0x43c0f6826102b6) (w 0x196402082530b06 0x4fc0ad810f0ca6 0x4fa054c15b0b02 0x2a2a0aec15b0b02)) (q (w 0x3ec1b7861316c2 0x104363815b0b02 0x19640208253006a 0x2a428e815b0ca6) (w 0x94c02040a9821e 0x142c32c815b0ca6 0x100c08e410f8152 0x10d406f411d8352))) (q (q (w 0x7b6413883681bf 0x1ff412f80df1062 0x20fc00186c70c06 0x16044da836f04d6) (w 0x56c52982f50a3e 0xd4020810f00f6 0x15542c1850b0cb2 0x5cc07d815d0006)) (q (w 0x1bfa03dc0a90af6 0x24415b88e30e96 0xdbc1358a8b0062 0x954164883f0006) (w 0xc2aa843900f6 0x1964529810f02ba 0x2a428585130a22 0x56c2c080fb0af6)))) (q (q (q (w 0x2e4410b407b82e6 0xd4020815b00f6 0x4ac10581de8083 0x1fb453486de80f7) (w 0x160c44588891bca 0x361c50940a98af6 0x20bc43788950fde 0x14740e08c8081bf)) (q (w 0x37c054851f0046 0x11241f7807b02a2 0xe1c0698393087e 0xb2416e82a31d52) (w 0x16041908cb9023a 0xc4c32882170af6 0x1040c780350b06 0x22e471f4023861e))) (q (q (w 0x1ff41f2874b1bca 0xb24054c583105a 0x2a206fc3ad031e 0x20fc06f8ce5067a) (w 0x85c2bd80230006 0x169c1d6818f061e 0x150403d40238082 0x11241f583ef1462)) (q (w 0x169c754811d00e6 0x32e442d82dd0546 0xc4c10b857b0b02 0x1043268583061e) (w 0x2a601183ad006a 0x11846d18bcf00f5 0x14f44bb845b0bd6 0x1a6434b8b7f0a6e)))))))) (q (q (q (q (q (w 0x1ee2bd8583070a 0x1942fe84610891 0x169c03d40658556 0x8c1878313042e) (w 0x1934054857b0006 0x85c13c80350082 0x1ff42ad84dc8047 0x18f42f5407b9362)) (q (w 0x1a5c29b853d11fe 0xe14443807b0d32 0x26ec0618003107e 0x319c1548cff0b4e) (w 0xc3c17f8023079a 0xd42bd85810c9a 0x21b2011c041042e 0x20fc6518a190ede))) (q (q (w 0x32444380c314da 0x1a442a08359040e 0x195c20b867f0a3a 0x136431e83eb07de) (w 0x2c6b984491b22 0x26ec201843f00e6 0x1941e682a10552 0x160413c85a70752)) (q (w 0xd41a2857b0b06 0x85c0118cc7031e 0x169c06140238082 0x3a341548ab680f7) (w 0x37e1b38b8e8153 0xa9415086c71105 0xd42bd800300f6 0x1ee0118041042e)))) (q (q (q (w 0x21b207dc0231105 0x1b1c1508919084a 0x2a42c08ba50c2a 0x10410b85a7006a) (w 0x221c011807b01f6 0x24b454c407b8af6 0x185436382a10b4e 0x2ef432683590b16)) (q (w 0x43e01a80a9144e 0x25c14a815f0fd9 0x43c441411d8146 0x5e40ba89d4821f) (w 0x2b400580c7023e 0x33bc1508a0f125a 0x192c0d586c706b2 0x2e2c5d286150c9a))) (q (q (w 0xc0a980fb177a 0x85c011807b021e 0xd42bd85830b02 0x23141ae40238082) (w 0x8c1138ee30b16 0x3ee1708c3280f7 0x1552087c42f082d 0xe24087851d142a)) (q (w 0x221a087c57b0b02 0x20b4237848d14ce 0x147c470818f0396 0x7fc090891d023e) (w 0x15ec2c1810f0086 0xb84162809101f6 0x3a04402410f8d8e 0x20b40f388b9109a))))) (q (q (w 0x19ac087812f0292 0x1b041d983d70c9a 0x17dc04886c7156e 0xb04162827f0be6) (w 0x169c2c18211006a 0x3ec00584d900f6 0x8c170871d0082 0x2c3c4748866821f)) (q (w 0x221c3fe888b100a 0x1e0a08fc889109a 0x125408f41538292 0x47e443888b10da) (w 0x23844448c830a39 0x1b1c3828613143e 0x5240a983d705de 0x293))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,215079061382421613772743372327453957791770),(1,15033811097),(6,4381495706021814894946548746158214),(7,3247018815224197406745),(9,7969817691493806317718),(10,1072090531616993043387986993181),(11,242),(12,1040432130579177622),(14,3210102802481504575502),(17,133605092655272),(19,1094477526070321287),(26,16309264599),(28,132505983983792),(29,12550856883),(30,73450766901234358413500550),(31,65289410570967669760229511),(32,133605831139508),(37,100617193595030),(39,435805674616520401644369838214),(40,31133086873890274500886550),(41,837756402512576655),(42,136903761707161),(44,6899906536868590977174),(45,8965964399369407094918),(46,91282754745888277596069930),(47,1094501717473804423),(48,9335169526511208825020),(50,927836642403901581),(54,1094498968627798197),(56,6899906538517992652950),(59,15827770333838539612174),(60,93698687838172068329078806),(61,73450176465798117071134858),(62,299615645461810701747874029590),(64,53199119357152700186869899),(66,623988277582909994478114914452),(73,1771099121151404851217),(74,3800299525401533997073),(78,6899883986428753207327),(80,12507248283389276577802),(82,23575750664013640577925126),(83,255045269985458178479815516191),(84,1139547611231649965),(85,8486322025807343886504),(86,14027415695),(87,62870636662092568835793031),(92,9298240001319024312492),(95,9187564033328226427053),(97,8486322028006434267304),(98,1017915780971585682),(100,1761310),(101,927828394523099279),(102,963870386419859607),(104,1080987069696835665),(105,102815948316811),(106,76471494575357098056867870),(109,65288783350142316842197135),(110,806231205188165775),(111,1441220608355950647),(113,136904768684089),(114,197364417740814),(116,1139547611231264925),(117,1094477526070411414),(120,15168282765),(124,569500175954271391087774220310),(125,96218610016391),(126,932340790511943814),(127,34456525915544702910005269),(128,1139543210836074669),(129,6937411062853300203674309803769935),(131,28110587807869520008265734),(133,534854176828936409132123234440),(135,76473524176618005818818705),(140,69519064447542895225200662),(142,95113057656847),(143,41210936217157393978989439861165178911),(146,8117409665079062012051),(150,534854175943384603354314457224),(152,1135039062660833419),(153,124257364730029),(157,139104395690160),(158,639006),(159,1017926778034184361),(160,563016480116637752),(162,716158662683549838),(164,104089714466516370905410049547169689109723042721931997470322319374),(165,1139544861378576555),(169,64986551913254707258335368),(170,1094475325906346131),(171,851280947034923158),(172,1094475326912929942),(176,9003105606937009922230),(177,1099011912359174291),(179,9335151513211137130667),(182,12322933991431280402446),(183,68009751991577410062631048),(184,76472675437228434505547921),(187,1121528812863299737),(189,66498779112442267255906444),(190,1121523865665069209),(191,932341341542989959),(192,75264524642103368145567896),(205,34457485285851971472023562),(206,1094498968627724434),(211,842272098110136459),(214,3383607),(217,175933538312248),(218,12617969311017995788313),(219,12618009843414642122777),(221,8965959894120512241802),(222,842269349196906635),(223,126458401448087),(226,1094484123408851079),(227,9187320822455069933703),(230,4464634531227269267481),(231,9150679567226287792326),(232,23878351220449002249248790),(233,711601730231681038),(235,9003105606937009897652),(244,711601730231681046),(246,614090800864581225166781407262),(248,4169216392477417005094),(252,1062973769558474926),(262,76472712510876511884443820),(263,102816686727334),(269,4464621029225822347312),(270,265738768374538254),(273,601703846640871878570775134364),(274,10588976097641707798553),(280,1121499123834757255),(285,8966158064598207799434),(286,9187573050975391776947),(287,108203325476538538166771791),(288,8486322025807343861928),(289,34456525938062699905761286),(291,96218407903247),(292,4169450592850904563729),(293,833198918492962838),(294,3568500368621258412596684201996406767069896726),(295,2454458794961784818978423998636063),(296,73450766901234358413500569),(310,1121528813870317752),(311,134156727894237),(313,8892118868581690892434),(315,8486344547653704138899),(323,1117025214175879373),(325,72846304045474638944657577),(326,5030631862445970836599073125040158),(327,11843949238530219974748),(328,1085495618469372113),(329,8965959893570555281565),(330,792728647474864143),(331,5800984565742667063303960822693894),(339,1099011915245084847),(344,3288653839),(345,1612413468081176614),(346,211692274311151633),(348,849264348114804446113095409689),(351,36574175471421784959868953),(358,103916399558813),(362,1616822506151526422),(363,4464634536726975143992),(364,963870386419859479),(373,1085494518957375663),(374,4464503924089027813401),(375,1288131758478581774),(376,828762948696744074),(379,98967926169768),(380,124257364713626),(382,226503422312496),(383,1139544860908806312),(384,102265050619931),(385,31435871731116696058249230),(387,114912791191707),(390,74962366974171607375143080),(395,72846340943450441059262633),(396,1139543212044173492),(398,40047658852178273607539151753364881555),(399,1062964424850358410),(400,132504977006765),(401,9298240001318822731949),(402,76473450430188401345249424),(403,9298240001318822969516),(405,76171182090803796155687080),(414,16106528815),(416,9187523502032098353321),(419,138554774053043),(424,544750443661998666758980010130),(426,55009039630258343636099094),(432,100065758928919),(433,55011732958479195396497439),(437,1116994972370288697),(438,1121528814205796521),(439,1017926778101391530),(440,1121529912375025817),(442,23878351220449002249248793),(457,1094478076094685318),(458,282281462375986494279235788823),(460,65288156192370657376403591),(462,127248408177052279909048367),(463,117659958239255),(465,108202698242195238399959087),(467,118209782292633),(474,133605830926517),(475,7933050312382290796692),(480,614088083216596963906486075542),(499,1094501716869857418),(500,118200654356495),(507,968389381894357081),(513,86871888846983),(514,9335174031209475530930),(516,7674777890850203615367),(518,931005871798895180185370263648),(519,1117024661197946937),(527,74960116115550314151796762),(528,4464548965584940269616),(529,134702188298408),(531,824254950418882710),(533,133606166700233),(544,4464621029226963402777),(549,1441254696841199672),(550,623995835472481641135401681050),(551,6309002671831384277006),(559,15168282794),(569,6936818042712249041042),(583,626472924513693461712236642456),(587,109413756493959),(590,9150512885652569923662),(592,1121529912375287977),(594,132505379938511),(610,1139543210903273660),(611,1008923428546789520),(612,1080987070167130256),(614,133606166577325),(615,270246766048395286),(624,103375628089502813068115986),(640,5132066197314019215469570044534936),(658,31133086873890275574669337),(666,12987624833859011608673),(668,315820256189040086022676158314906763001990),(674,123709622419609),(676,136904298930380),(677,132506252378321),(688,1695774),(689,4575211411229903487004),(697,797167373164683286),(699,8965964399368870363290),(709,118209782145162),(710,138555109621880),(733,571996912586256646341922349231),(741,8965964399368870273158),(745,6899884008966661201934),(747,1288131758478581782),(751,255042247670922653255986438169),(767,1139547611231699126),(770,8523413674537390538922),(772,1040455771018895529),(773,175934410260497),(782,9187564032779745624237),(786,1121528812326486185),(788,13245271208861257801798),(792,8597218666330316988586),(801,4316799350066922192914),(802,138554573168781),(814,391846156621463577),(816,102816485187731),(833,711652309847171095),(834,103366643605651),(847,57128423450335020332531856),(849,9335169496821240537242),(850,224308694499386),(852,9335169527061702738093),(853,108207347321653600325328943),(856,1288072926217814033),(858,129757540393166),(868,4381495706021261492624337325392006),(869,4464580488031405129753),(870,130304208887976),(871,1734183115005848895502),(881,8560262142083443261511),(882,8486430102296889712670),(883,4169401058206027399182),(886,3481873),(888,2351385),(889,3449113),(890,3514649),(891,3547417),(892,100949475365900790123339790),(893,9298240007367478976682),(894,842273747444818089),(897,8892123369431062618246),(900,3514655),(901,3547423),(903,1085494517749383337),(906,217711624732730),(910,96768768483467),(912,1094501718145065135),(915,8486331036855090684078),(916,1094492919300546707),(918,3481903),(925,3449143),(926,4464621029226359152665),(928,3547447),(929,116560246309013),(931,73450729886136376067539078),(932,4169319978016350322705),(937,3547457),(938,1523837),(940,3252563),(941,100948405351157325292437574),(945,9335146978823103701131),(946,270242369075757094),(947,8560329705972183711912),(949,3023183),(952,3514703),(954,3187027),(955,1121530462130905259),(956,4169432588351825379376),(957,3383639),(958,188572754477144),(959,3514711),(963,8966085996559346221191),(967,4169450606599229636687),(970,1441278886633414716),(972,455612715245090992391564951686),(973,1661885444017373222),(974,2941263),(980,9335169526510873321641),(981,10588976095993111707704),(982,932341891634380939),(983,8965964399369407144070),(984,175925820325917),(987,1085468127255675049),(989,1099011914909311159),(991,1117025214175502509),(993,1035943925054292115),(995,6899906536868456636566),(996,9298001285247925452954),(1000,508966136889966640),(1001,116010826260627),(1002,133605831188693),(1003,133605831123122),(1004,139102986346675),(1005,846779546229530781),(1006,3383631),(1007,8265105211560008229007),(1009,131953073455153),(1018,8597191663976556691608),(1022,136351656902713),(1031,133605830647955),(1032,4464548965584940269623),(1037,1771099123350428106766),(1039,1089973374874959933),(1041,3209985700644520189978),(1050,139104597319885),(1056,75264635291046463315312792),(1059,1771099123350428106769),(1068,963857191877664907),(1069,1085470876840091821),(1071,1121528813870252205),(1072,86448526675474818955157523),(1074,252227969492369422),(1077,102816283877515),(1082,508937547372871694),(1084,1067415239462977584),(1086,10589570629969407303705),(1087,1121530463943147702),(1089,2064570),(1103,69520134529876093897367686),(1104,9150620988537844391975),(1106,1085497266461565104),(1108,918831641232777354),(1109,8302025739450220486801),(1110,270246216292581401),(1111,136904768463029),(1112,1139544862318100653),(1114,3383655),(1115,9187573055923462799541),(1116,3383583),(1117,2629919),(1118,175934343970872),(1127,2941215),(1129,130873119857255741720354841),(1130,3449209),(1133,36574175493949131160223792),(1134,36574286196931022402813969),(1135,133606233923782),(1137,3383599),(1139,123160135016604),(1143,1585333595798208599),(1145,21476384824),(1146,3088743),(1147,846779546028318867),(1149,100617260703894),(1150,9150666051479267770566),(1151,119311240405195),(1154,131955220553809),(1156,238046348001294),(1157,102816082608270),(1159,828762948495417479),(1160,9335147008512400974026),(1161,13577348635934461648913),(1162,175929444204591),(1164,9335169526511208628397),(1165,842273747377438855),(1167,1094477525801844870),(1169,1396182408629731366),(1170,623996742166720263963106812087),(1172,34156139369264188121284678),(1173,72846340956976084891861126),(1174,129754184671371),(1176,139104395796656),(1177,7637740269920173834383),(1178,139104596893867),(1179,139104395853993),(1180,1044962122311065775),(1182,1139547611231568050),(1183,270242368001851406),(1184,3514721),(1185,4169401058206027284527),(1186,1761376),(1187,3481935),(1190,102814874558598),(1192,842273747041968275),(1193,139103322218696),(1194,1040432131049119914),(1195,1843278),(1198,2629943),(1199,247724370334785558),(1202,2810143),(1203,3247018808625449877526),(1204,842269349196734606),(1207,1094477526070108243),(1209,2892119),(1213,213310893555784),(1214,1121496924475957398),(1215,1139547611231617208),(1216,9187573042176412975271),(1217,103366643826827),(1220,436899747295887408),(1221,842260551895695494),(1222,102815008776326),(1223,102816149790886),(1224,129755929600175),(1226,133606502359210),(1228,4169401058206027431950),(1229,9187568552324171047088),(1230,9187577545776241746090),(1231,792729753094414482),(1232,1139547611231748312),(1233,1121528812057993369),(1234,9335137992516516282537),(1235,1085494517078286505),(1236,3247018808625449869326),(1237,1139544312227045589),(1238,138548934582331),(1240,9150670557827942449320),(1242,132505715417264),(1243,3481969),(1244,129753781854347),(1245,13557538989),(1246,1135039063399211180),(1247,4169450606595873783822),(1249,833263249520951440),(1251,126456051392551),(1252,103366643761203),(1253,1139544860908789941),(1254,1139547609688113333),(1255,102816753819802),(1256,1139547610761855157),(1258,7674696810111240904840),(1259,1693488165703065656),(1262,455616342022563348727372857480),(1263,121509860958346),(1265,1085466477988216974),(1266,136349642858551),(1267,139104395927756),(1270,139104060145781),(1271,15167873163),(1272,15167774859),(1273,544965794837430310),(1275,139104396001450),(1276,102816149790862),(1280,139104597450972),(1282,1117027414004408500),(1284,270246767659204630),(1286,139104060407989),(1287,103915594293390),(1288,96218677321870),(1293,1085494518957596873),(1294,131951059410991),(1295,3449191),(1297,9150670557827942711496),(1298,851282596235452572),(1299,136351858401432),(1300,828762948562706601),(1301,9298280542513307254996),(1302,13872496542762007986201),(1303,1121496924341788841),(1304,9187577558973267247304),(1305,175934411235384),(1306,8560329705974331482318),(1308,8486326530506415587462),(1309,1139544311891501277),(1310,1094477526070509718),(1311,1094477526070542490),(1312,1085495067505270953),(1313,1139523967973204141),(1314,66497229585940075653529739),(1316,1121530462063894697),(1317,136905573990569),(1320,1288077324264357913),(1321,1094498968359362743),(1322,134156727935186),(1323,170976138674190),(1325,175930249510941),(1326,73450582433783175621877915),(1327,1121528813870252208),(1328,3579064714901121007638),(1329,3579064714900986707990),(1331,3579064711049407315982),(1333,12618117929806504124441),(1335,614090803558139187331616596134),(1336,29319698144468333356040209),(1337,3247018808627060531226),(1338,1094477526070411403),(1339,623993417178057513059625566343),(1340,1085494518957400233),(1341,1139547611298799800),(1342,8965959894120512315530),(1343,133604757184693),(1344,100616656593031),(1347,73753441109525380510212277),(1348,3579060207452397428761),(1350,8265118743802991411374),(1352,124258706907275),(1353,69520909405732027682111622),(1354,121510397894811),(1355,623996742240588306150480822446),(1356,8486331036855090659496),(1358,1288077325875011610),(1359,13208413754460270772294),(1362,9335174031208602861721),(1363,1121523315976634537),(1364,1040455771153162409),(1365,1121529913046130869),(1366,7896134317234737184967),(1367,8966162581944348033224),(1369,1040455772629491847),(1370,1040445325121503367),(1371,1139547611231781084),(1372,1080992019110232231),(1373,1121529911972389045),(1374,1099011914909532372),(1376,175929981108249),(1377,4464634540575601393744),(1378,1932106369059225617),(1380,11437373169657520209951),(1382,129757540368588),(1384,100949475365906288218857546),(1386,193528073035864),(1388,544999332492312601),(1390,1441214006856900633),(1391,101167352135815),(1394,9187573055923462873301),(1395,100615985488010),(1398,111611974123661),(1399,73450729886136926427529384),(1400,103366643826863),(1401,1445722007819452472),(1402,4464621029226359226415),(1403,8892393607397393498168),(1404,1585320400987488281),(1405,604188184661825966002705719318),(1406,1094475876803010707),(1407,8597223194669492920498),(1408,1085494515534741673),(1409,3247018815222519644185),(1410,918828892453724301),(1411,9298253519815964197066),(1412,12618009843415447429145),(1414,1139543212044173516),(1415,265742617135013913),(1416,66498779342142890883367052),(1418,247724369865023502),(1419,102816082632846),(1421,508963937866678320),(1422,139104395952309),(1424,544757697290793403921059741836),(1425,129757540491469),(1426,129757540491470),(1428,139103053611165),(1435,842269348726972551),(1436,9298276039463368556754),(1437,133606502359242),(1440,1139544311555596466),(1445,1103480874954039442),(1450,127008761258150),(1451,3579082729847842537501),(1452,1135043461982617789),(1458,900812295659192457),(1459,1139544311555645621),(1463,12618036865563303231567),(1464,12618036865563303206934),(1465,139100771688602),(1466,1094477526137757862),(1469,132506319446221),(1470,132505379938449),(1471,136903762043084),(1472,1121523315976560841),(1473,8560329705974532849870),(1474,136903761952921),(1476,103916265373864),(1477,139102986518701),(1478,139104127451336),(1479,175930249535544),(1481,1139547609687875765),(1484,1121528813937164464),(1487,255041945181199821217651351566),(1488,1121529912375042229),(1490,139102986281117),(1491,1121523865061089449),(1495,623997044361407791259610415304),(1499,103366643826861),(1505,1094478076094898330),(1506,1121529911972421813),(1507,116562125742280),(1508,1017924578943811722),(1509,9335174029561080512725),(1511,132505111208081),(1513,134702725243034),(1516,9335169526510806311126),(1518,157240564899854),(1519,1288077325875011598),(1521,1121529913046376658),(1523,1094477525197996179),(1525,1099011913835520147),(1526,119311374639259),(1527,1044962121035997319),(1529,1121523315305160857),(1533,6936818046012461826194),(1537,1139544312226742453),(1540,1008923974476701785),(1541,9150679567226287751366),(1543,129755929501835),(1544,563003285641297949),(1545,563003285641232413),(1548,102816284008602),(1549,133606166577322),(1550,132506319282349),(1552,544988887400284185),(1555,1121528813870096557),(1557,123709890822301),(1558,222104838873135),(1559,102816485294234),(1560,133605831155925),(1562,103366643802266),(1563,8892272006913349509262),(1564,133606166700245),(1565,1085463729074946190),(1566,119311374639250),(1567,8486322025257252274310),(1569,1121528813937500377),(1571,124258639757450),(1573,8117414157133615882380),(1579,544755278406032920444406988938),(1583,571996609764109550677930729494),(1588,6899906535768877908119),(1589,98416425255046),(1590,8966135548799832473746),(1591,1896081971361939512),(1594,8523413684433464967302),(1603,9335151502765642449052),(1604,4169211884478937636886),(1608,127008760782983),(1610,8486511180284925698087),(1617,927828394320977935),(1618,12322888959833724805134),(1619,13577312602188029493265),(1621,12617969311018801094687),(1622,1585329197751664719),(1625,132506319167658),(1628,846779546095444141),(1629,139100906021032),(1632,824256600088977543),(1634,4464634536726975152184),(1635,102816283992218),(1638,8966158068998334627974),(1639,133606166544550),(1640,133606233923750),(1641,102816753819818),(1642,101716571013289),(1643,121510397894802),(1645,9335169526511208620205),(1646,139103389049005),(1647,139103388950701),(1648,842269349196808334),(1651,136349643186265),(1652,1085495068646342832),(1653,36574175471427282584936465),(1654,139104396050608),(1658,1139547611231781052),(1659,435806883542358030672054009992),(1662,124258371461295),(1663,138553498763357),(1664,102816753770665),(1666,123709286932626),(1667,1040455770549117063),(1668,123709286916241),(1669,96768768532615),(1671,828762948562706598),(1675,9187577558973266985127),(1676,134702725243019),(1679,13577348635934797389872),(1680,13577348635934797389871),(1682,134705611301043),(1685,1121528814205984944),(1688,977399328988913830),(1689,139104597450940),(1692,1139544860908757149),(1693,7896161342680993431751),(1699,138550948642846),(1700,128106460790951),(1701,1117015867252736089),(1702,9298086833846011830353),(1704,1080981022584717456),(1705,96768768655499),(1707,626464157735231702525732356240),(1711,134702725243055),(1714,900812294585450633),(1716,3579082725449796026397),(1718,554662729721712285920464666768),(1721,114912791191690),(1723,9298194954321929101383),(1724,9150666051479267508390),(1727,1062973769357050028),(1728,8966180596340978229422),(1734,1135039062660710570),(1735,103366643810479),(1736,711654513434615946),(1738,1085495068780265643),(1743,73450729886136926427553966),(1744,842273747646120104),(1747,1841989291971141638),(1749,1085463728873529489),(1750,1121529912039489715),(1752,1094478076094898346),(1754,1094477526137757831),(1755,6899911046515666509959),(1757,101167351849095),(1758,136903225057464),(1760,842270998598623371),(1765,1135039062660751530),(1772,842274846889312426),(1773,136901614297260),(1778,1761358),(1782,85765866643483),(1784,1139547611231748280),(1785,544755279439118145865691332752),(1792,11437373169657520111647),(1794,1094478076094898349),(1797,175929444237359),(1802,118207768879242),(1803,134702725259445),(1807,252227419736555537),(1808,1080965627274182828),(1812,1121498024121827481),(1814,1099011913835569335),(1817,1824026575072108616),(1818,8486466160789045043374),(1819,98967926202513),(1821,1040432681274515591),(1824,74962256293718159898493070),(1826,9335156016812308357286),(1828,11843372707403870634032),(1829,932345739992227975),(1831,1121530462734844057),(1832,8892380109249002995888),(1833,1085497267669303441),(1837,1657386792259280913),(1841,963885233048445062),(1846,8523413689380864647334),(1852,1085497267669598384),(1862,1139547611231649980),(1864,1139543209292456105),(1865,36574175471427284128694297),(1872,1139547611231740086),(1873,139104395854000),(1876,13557440685),(1879,139104060121269),(1880,1139543212715114672),(1883,1139544311555612853),(1884,1139544311891157173),(1889,1085497264984948905),(1893,136345952133207),(1894,175929981108279),(1895,9298001282498743730330),(1901,124531165899530459224408120),(1903,1288072927291629590),(1904,10551929466763308425241),(1905,824254950418817166),(1907,436896997912944662),(1912,824254950418858126),(1914,1139547609419391129),(1919,9335174031210079502548),(1928,1445717610041507888),(1932,463043373957952102340797653006),(1937,129756265144459),(1938,355817359065563153),(1939,101717107900569),(1940,1121528814205477009)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2084689 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24436385f30585 0x47c0a9814907ae 0x15ec2c0882d0b46 0x13642c18211006a) (w 0x96410c80fb0016 0x96c12b8df119da 0x1ec02085a7021e 0x47e01182e10e3a)) (q (w 0x20a441789991065 0x103448285928293 0x1c1445c88d50f12 0x147428f814903ca) (w 0x10fc22483eb082e 0x364432d86bb1322 0xf445f38657031e 0x363c13f891f0122))) (q (q (w 0x37c4676811f13f2 0x1604087825704b6 0x1ec2d385830af6 0x10407d800b09b2) (w 0x1ee01182e10e3a 0x43e1ed8d8f1105 0x220c13f894d17cd 0x3ec0058211021e)) (q (w 0x1ec01182e10e3a 0x18fc2f9863080f7 0x14dc25040fb8c7a 0x47e60c8882821f) (w 0x2adc0878a491719 0x52601180350cca 0x222c44782db0435 0x169c3f6884d1112)))) (q (q (q (w 0x54e03d80410292 0x54401483f714cd 0x30d41c98651031e 0x2b120a8c27f0752) (w 0xf8c3e887510d5e 0x54440c415b85b6 0x2c5c0ad83b3078a 0x1a8458a885d100a)) (q (w 0x222c3f6809705b6 0x221c426886d1122 0x104011858102a6 0x54603d80c90af6) (w 0x89c37e825d16e9 0xd5c130823c82a7 0x89c1088ddb145e 0x2014220888e82bb))) (q (q (w 0x1042d3815f9112 0x16042bd80d11116 0x5441d3888702ba 0x104011858101a2) (w 0x3b0a068c57b00f6 0x89c3db8d0f0be6 0x2b0c447415185c6 0x244432d851d0a3e)) (q (w 0x9fc01a88831402 0x342c01485c7110e 0x17cc2fb80c70c76 0x16041608d53058a) (w 0xd32014c57b0b06 0x194428e812f14ae 0x10c4426811f05ea 0xb0c260899f0122))))) (q (q (q (q (w 0x20b42f9860f063a 0x8a4676863b1256 0x160c014821904b6 0xb8c0a880fb098e) (w 0x1042d3802301a2 0xa62bd807b0b02 0x1042f183171731 0xa203dc02305c6)) (q (w 0x54407d807b091a 0x169c01180d105c6 0x182c3f640298082 0x1ee29a87930ea6) (w 0x63c1d882f506c5 0x1ff441f8de5083e 0x20b4441857b0006 0x32541ba40c78b06))) (q (q (w 0x346437884f100e 0x18ec41685f3018e 0x160c41f858119da 0x15ec00187fd0b4e) (w 0x190c63788a0823f 0x1b3c1658705020a 0x28c40d8edf06aa 0x9ac4368361083e)) (q (w 0x34444180c7071e 0x160c41f8581105a 0x31e2bd80030ffa 0x212443880950fd1) (w 0x1fdc1ce87f0812b 0xf84792874d0fca 0x2563fe8095020b 0x9ac04a81051051)))) (q (q (q (w 0x24da04ac7fd064a 0xecc335809516fa 0x179406380611402 0xd42c0811f0b8e) (w 0x1042d38023048a 0xa441f857b0006 0x193450040958b06 0x9945ba835707b2)) (q (w 0x1e1a063c21104b6 0x17cc51f894d045a 0x33b431d83db07b2 0x8440208035018e) (w 0x36c444140c78046 0x33b431d85f3020b 0x2dd40308882823f 0x47c12d82650bca))) (q (q (w 0x169c0118095018e 0x280444140618082 0x169c6cf87270c9a 0xd84432409584ba) (w 0x328c04a87fd105a 0x160403082c905d2 0xc0208023006a 0x160c014883f0af6)) (q (w 0x63c22785fc80c3 0x220c31c85d311fe 0x328c3268b7f0c1e 0x97417486970d36) (w 0x1042c185810592 0x524011810f0bc6 0x4bc70f87ec812b 0x10a4325851d023f)))))) (q (q (q (q (q (w 0x183c5bf83f11496 0x18fc31d835f16fa 0x10441680951732 0x178c2c18029107e) (w 0x1860308023021e 0x178c1b6860f0681 0x35341dd836a812b 0x221c6a38865127e)) (q (w 0x12c6cf8ca3025e 0xc164825d05d2 0x12c06381048097 0x24dc2d385810be6) (w 0x160c014883f0af6 0x8c030848d012a 0x98431c404b8082 0x23cc1d440958c7a))) (q (q (w 0xd5445c82f50e96 0x21b40518de503ce 0x160c41685810ffa 0x178c416888306c2) (w 0x15ec0148003107e 0x1042f989370b06 0x18424680950096 0x1ec06840c78046)) (q (w 0x1a6a03dc7fd105a 0xba4441807b16fe 0x12c063863f04ba 0x123449b80950c1e) (w 0x169c011858100c2 0xa4001883f0082 0x2012025c5830af6 0x20b419e884d162a)))) (q (q (q (w 0xfa441640618b06 0x1cf2030c58300c2 0x21cc4008877093a 0x12540af407b90e2) (w 0xc030883e818f 0x186025857b0052 0x222a068c18f01d5 0x221c2c0807b018e)) (q (w 0x12c00180410b4e 0x524014883f0af6 0x292c68b8d308053 0xd5c289898080f7) (w 0x376c03d864d12fa 0x1ee01182110082 0x220c53a82831371 0x195c33f83ef0c42))) (q (q (w 0xa410885190b16 0x12c030807b0046 0x8c47d80410b4e 0x184014834700c2) (w 0xa610489dc8047 0x79c41f8091162d 0x12e1b48e928083 0xd43ec84051399)) (q (w 0x357c44140618046 0x31e0b1847280f7 0x206442e89051ad1 0x25142c086a719fe) (w 0x15ec00182e50592 0x28341dc8878820b 0x206442e888b120a 0xcdc1db410f9122))))) (q (q (q (q (w 0x1b1432b81498662 0x57601180350fb2 0xd42c08105021d 0xb9416489450046) (w 0x1ea082c57b0006 0x357c011407b8cda 0x11ca087c57b0006 0x43c32b84d90292)) (q (w 0x8c2c181050612 0xcc419b8188820b 0x142c28c84d908e6 0x8c2c183090cae) (w 0x142c28c8188821f 0x57e36288828293 0x5ce011803514fe 0x5cc0a4833702bd))) (q (q (w 0x5ce0878023006a 0x5cc0afc33102bd 0x1ec0118035021e 0xc011810501ce) (w 0x144c0c640e78af6 0x14640c541058306 0xcec19686570a16 0x11ca082c023020a)) (q (w 0x43e26c83b7066e 0x57444183090cae 0x15ec07382090046 0x14fc02641738b06) (w 0x11cc70a8007030e 0xcbc10985831a32 0x5ca0bac3390676 0x15ec001802300f6)))) (q (q (q (w 0x195c111888282e7 0xcd4198832902ba 0x160c073820902e6 0x31a073c57b0046) (w 0x31e18483350662 0x8c0638309021d 0x5d432b410f8b06 0xc240638105021e)) (q (w 0x82444180230b06 0x572063c5830af6 0x160c10480c70cda 0x2a063c0230af6) (w 0xdc16181058502 0x146426c814901b6 0x195c19883370a16 0x8c01a87d90d8a))) (q (q (w 0x31c073857b0006 0x90413f8882818f 0xc0118213054e 0x31e2bd80c701ce) (w 0x36e01184d917d5 0x8c001807b018d 0x28c5ee407b8af6 0x28cc1d9883f0756)) (q (w 0x1e4c3a9870b07c2 0x379467383090b1e 0x3244a280231106 0x15ec67f807b0ffa) (w 0x22e41b081e2818f 0x21741f08ded0e96 0x19b436283b30796 0x8c01a87fd018e))))))) (q (q (q (q (q (q (w 0x21a203dc07b0192 0x31e4d68813078a 0x11cc28583310d31 0x36c4418309178a) (w 0x8c03d866900c2 0x17c4e340618b06 0x1c1c39682bb0432 0x20fc41680a303ca)) (q (w 0x684135827f0016 0x260c1d583a9031e 0x8c4418de50792 0x34e202fc0610b06) (w 0xc2402f407b8cda 0x8c030807b1106 0xd440ec405f806a 0x3c64051886c80c3))) (q (q (w 0x9ac119883f105a 0x84c2c080590f5e 0x8641af8583042a 0x14641ac833106ba) (w 0x166011805f060a 0x14641ac833502bd 0x17c0118035060a 0x11cc441405980b2)) (q (w 0xcd419886c500b2 0xd428c84d906b2 0x160c02f8023060a 0x1ca45fd8882806b) (w 0x29fc32b83350cda 0x8c02f8305006a 0xd649982c68047 0x1662fc86cd0c01)))) (q (q (q (w 0x136a02fcb250b41 0x50c41840c98992 0x279c4d040db90a2 0x17841f580e7802e) (w 0x17ac75c8ea0821f 0x85a0a4c213115e 0x38a20aec93d0652 0x2bea0afc54f1dea)) (q (w 0xdf4402884d0272 0xecc00b8665042e 0x5ce35f8eaf06be 0x57a0bac5490d35) (w 0xfac4738aa501d2 0x18544dd8cf482bf 0x271c58780d482f3 0x169c42e8cd5107e))) (q (q (w 0x17cc426835f100a 0x5c332826f19ea 0x132c3be8b0881ab 0x376c42680d502ba) (w 0x222c402884102e6 0x2ca4074810f02be 0x221c011887b0aae 0x35600b86650a3e)) (q (w 0x52401c82c916ad 0x147c00b885d0aae 0x206422e817907ae 0x354643857511ce) (w 0x221c00b866509e6 0x2f2c14787b08073 0xf5415085751032 0xcc42fe821708ba))))) (q (q (q (q (w 0x169c2ab86bf0eee 0x292c42e888704de 0xe44bf835f0cca 0x1e3c09e40d5802e) (w 0x132c4028529001e 0x28c4445815d02be 0x33d469986030c2a 0x292c2e3835f01aa)) (q (w 0x221c01c89a112fe 0x169c011887b0aae 0x3e00b866504de 0x16b43d187531179) (w 0x26841af83fb0b8e 0x16542b68a7b10da 0x169c444800f0afa 0x9bc2d1802310f6))) (q (q (w 0x572007c0170cca 0xe6332897f1496 0x3562d38aa700b1 0x1892007c00f1105) (w 0x2aac43f40e985c6 0x1dc4568410f8cd2 0x10dc306814882bb 0x3a3455b89cd115e)) (q (w 0x87c16a85ae8293 0x2014444884d0272 0x382c445415f85ea 0x5e63d181738ea6) (w 0x221c2c981730f25 0x3f4012848b091a 0x5e42d683fb10da 0x147c74683b31112)))) (q (q (q (w 0xd6c0df83110c1a 0x17cc160883f02be 0x168c2f8893d04c2 0x10dc2a984eb0a02) (w 0x184c5c285c70a92 0x1a4c011887b156e 0x85c52585dd04b6 0x199400780a90292)) (q (w 0x21320afc0171106 0x24f417a88050cba 0x8c43d8e8d0766 0x19945258613170a) (w 0x57c6f88ab706fa 0x3c0548149042e 0x21320b9c0171106 0x132c40288890bbe))) (q (q (w 0x17cc160883f02e6 0x95c1be8cd10bfe 0x57c6f8835f04ba 0x21ec55b8613170a) (w 0x85c525851f0046 0x199400780a90292 0x2272007c0171106 0x2dba0afc873173e)) (q (w 0x223a0b9ccad12e6 0xe744264179801e 0xabc6908a990f6a 0x6260bc85c90b56) (w 0xd9c1648f1107bd 0x17242d5884d0482 0x1eb443641ab82f2 0x142468f83fb0592)))))) (q (q (q (q (q (w 0x1e8445a877f0f66 0x2c09782190b5e 0x2b7c3e9835906ae 0x17cc0c4883f0356) (w 0x1b145a083b30b46 0x21ec10b866d0fb2 0x132c30a86030046 0x2d020c4c1790b92)) (q (w 0x62444485a70fb2 0x195a0c4c615042e 0x19b444581890fb2 0x6263068615042e) (w 0x5a0d5c2e31451 0xdfc72741bf8612 0x36b41d781788383 0xe42f98ddb152a))) (q (q (w 0x1a0430a8eff12fe 0x2e7a01cc6bf0aca 0x5a103c09905a6 0xa84152820b99ea) (w 0xc240b383a88437 0xcc37141678796 0x396c06b816d0b8e 0x12644db86ed128e)) (q (w 0x3441cf403385b6 0x1c1c0f381e5025e 0x87442e80170066 0x1872019c09705b6) (w 0x32ec3e386a90436 0xe7c0c7801301d6 0xbbc0f381e5025e 0x16642cb85650ada)))) (q (q (q (w 0x15ec2bf882d0b2a 0x1d0c091847281a3 0x5a06bc10b031a 0x1ae430d8217150e) (w 0x35c024843b0c72 0xf8c42e835f0766 0x25c164821d07ca 0x21b440c80331116)) (q (w 0x2af400b4049905a 0x1d2c02489308437 0xcc44580d11172 0x165c2b2857b012e) (w 0x21b441685950b32 0x15fc2b688190afa 0x186c582403392a6 0x12672980f501ee))) (q (q (w 0xecc1dc80d710b9 0x35e1f283e306be 0x22e43a580490592 0x165c2b4856501a2) (w 0x15b440c85950b32 0xcc3f680450afe 0x35c40c404992a6 0x1f1c1bf86a281a3)) (q (w 0xe7c0c7818b0026 0xbbc0f381e5025e 0x42c1af88bc81af 0x2c10a89d511ee) (w 0x20fc03180af011e 0xb2416880f501ee 0x35c45c874b01a2 0x15942bd80491116))))) (q (q (q (q (w 0x16542cc85970ad2 0x1142bf856d105a 0x1264a980330fda 0xbd418289231099) (w 0x6b400b866d0cae 0xb1c3a5888f0432 0x19c0688ef509b6 0xb2417082170012)) (q (w 0x3d441f82a31152 0x12404880a301de 0x254c01987ed008a 0x15ec2be882d10da) (w 0x165c2b485650ada 0xce2bf85950b32 0xea2022c68508e5 0x5a024c3ad01ba))) (q (q (w 0x1bc4ef40638cae 0x2be6d88016811f 0xab2068c57f1059 0x2dcc13c8a4300ca) (w 0x1961e7857d0c2a 0x176c4a940d7842e 0x9d44ef85fc81bb 0x19341ac8a9910b2)) (q (w 0x185467a86c3071a 0x22e417e40f58b4e 0xa5441f82ef143a 0x1bc4ab892d0102) (w 0x26ec512810113be 0x34406b80330766 0x165c10b86150ada 0x2012085c57d0b32)))) (q (q (q (w 0xb640f18179044a 0x42c36180f50cb6 0x165c2be861500be 0x85c01985950b32) (w 0xc042bd887b002e 0x15fc2b680d101ae 0x1404085388217 0x4044ef806f0bd2)) (q (w 0x3d44a989bb144a 0x15fc30a805f0b4e 0x16642cb856d0afa 0x1ff406b857b042e) (w 0x5c2ca835f12fe 0x292a040c10b0066 0x45c51e40d78cca 0x3d6716822f09b6))) (q (q (w 0x11423985a704ed 0x15fc35c86bd00be 0x16642cb856d0afa 0x20400b81530b2a) (w 0x38b407a8e348203 0x15942bd81530202 0x1f4a07ac081002e 0x136c2f987c319aa)) (q (w 0x2af432b86c31476 0xf5c00b85650af6 0x204108856d01ea 0x342c20d843c8203) (w 0xd74131825d04ca 0x1492085c22706ae 0x5e440288890a5a 0x169c4a9810b107e)))))))) (q (q (q (q (q (q (q (w 0x21ec08086b900be 0xcc2cc857d01ea 0x165400b80d10af6 0x17e2cb808112ae) (w 0x14207aca3b002d 0x2014444852d026e 0x21ec18080f502f2 0xcc2bd805f061e)) (q (w 0x255c00b80d10ada 0x22e43a588bc80a3 0xb64068856d0bae 0x14401987fd0afe) (w 0x5c04080d70af6 0xfd4126405f8b2a 0x28b44b3868b07f6 0x3d63e687510a5a))) (q (q (w 0x215c5198add107d 0x1d4443d80f5114e 0x202c51981b28203 0x78c37881008217) (w 0x10677080408203 0x9fc35f808f0bf9 0x6cc047cc35162e 0x42c080818f1116)) (q (w 0x4063fe86a70ea2 0x3b7c0c7808f107d 0x17c080870903c6 0x24dc4ab805105b2) (w 0x1904068808101ae 0x165c2bd857d002e 0x146019857f0b2a 0x17e00b866d02cd)))) (q (q (q (w 0xf2c00b866d150d 0x3d2040c0510af6 0x1c240bc88050de6 0x20b418085d70e0a) (w 0x21ec35382d90ffa 0x20142968b02811f 0x132c416830102f2 0x19b443d83050cae)) (q (w 0x3d4047886c81eb 0xe44e8408f8c82 0x15ec2be857f011e 0x14401985950ada) (w 0x5e2019c0170102 0x1ec4433403986e6 0x3a3432d8a2d1042 0xf841d9881f0d8a))) (q (q (w 0x1c1446a80330072 0x21ec52888b90e96 0x5a01cc3010af6 0x201401c80518c82) (w 0x11ec3ce8a9e8073 0x10fc2d1888907f6 0xa545c585fb132a 0x5e414d82a10552)) (q (w 0x283419881888103 0x222c04083d70426 0x222411f888e8103 0x21ec0198080811f) (w 0x2064ab80170af6 0x1fb207acd091155 0x255c07a888b0492 0x184c019866b0c06))))) (q (q (q (q (w 0x1b1436380390602 0xe600b80330102 0x289473c40818c1a 0x2043638a0d1356) (w 0x20b401980170072 0x152c04a40398afe 0x35fc1158a6e8103 0x152406b41018b4e)) (q (w 0x1b1419d81d88217 0x3b8c0b8821707a6 0x20fc3f680910406 0x213477086b103ce) (w 0xcc2be818f10da 0x294401c857b10f6 0x3442bd887b026e 0xcc0bc880510fa))) (q (q (w 0x2e92068c57b10f6 0x42a0b3c0390066 0x42e0198ab70c26 0xecc0bc81cd1009) (w 0x20d4309865b0d8e 0x85c08589e510f6 0xe4019807b0af6 0x1dec5b8888882e3)) (q (w 0x2014516852d0f8a 0x15ec43d8957111e 0x18344d589a48313 0x22b41cd8a088367) (w 0x1b141d9882d100a 0x42c4f281890cb6 0xcc03d8167042e 0x21ec06886830072)))) (q (q (q (w 0x20fa0c4c57f0af6 0x391410c822b03a2 0x20b42d3810103ae 0x5c40d989570312) (w 0x59c10b810b13ca 0xe4019857d00f6 0x21ec0688683067e 0x201203dc57f0af6)) (q (w 0x1ec00b40d186ca 0x10c10b407b90ba 0x44c155808d030a 0x1840ec81df0012) (w 0x19ec50283ef0252 0x355c04480f480c3 0x1ec100803303be 0x94463641718072))) (q (q (w 0x34142bd857d0b4e 0x1ec1008d570242 0xcc362866b0072 0x23403386008313) (w 0x19e06281db15da 0x172424c85a31251 0x184c1fd888b00ce 0x5e444487ed0c1a)) (q (w 0x355c090818910da 0x85c301887b0afa 0x1b14030857b02ce 0xe403d82010d8e) (w 0x14a033c0330afe 0x11b407781db1896 0x19c02180f508ca 0x1843358167042e)))))) (q (q (q (q (q (w 0x15fc01986c70d8a 0x14e01c807b0402 0x20b444480a71099 0x35fc06785a31502) (w 0x1bc16482e1107e 0x40423780f701de 0x184c04484b512ae 0x21ec019857d0f52)) (q (w 0xe4100857f0af6 0x2222030c07b0086 0x222a033c7dd194a 0x1ecc0bc88891a42) (w 0x26ac246860300ce 0x21ec01980f51156 0x255c051807b0af6 0x20c4372807c80df))) (q (q (w 0x1bc41288371066 0x342c557883f0366 0xdec12e826502ca 0x634097811706be) (w 0x19ac094818509fe 0x18407a854507da 0x804019857d0086 0x21ec01c83d500f6)) (q (w 0x2222030c57f0af6 0x19c3d981791226 0x21ec3f680970932 0xe7a033c82d1116) (w 0x1fb43a4812f0032 0x255c033882d1116 0x6603d857f0af6 0x168404a86190a89)))) (q (q (q (w 0xe403d82010066 0x19c25981b280cf 0xecc10b80610032 0x5c01c805307aa) (w 0x1b1433b81708033 0xcc10a83d3024e 0x6201cc03900f6 0x5a00cc039001e)) (q (w 0xcc5c982170216 0x167421e40398032 0x11e25d804701de 0x5c1e581b3042d) (w 0x186404040538032 0xf2c10b805307de 0xe7c76f40538032 0xf84705840e80c3))) (q (q (w 0x22e4030882c80cf 0x1382033c0670e96 0x6446d3878107fa 0xe7c1b38001002a) (w 0x643d882d109a 0xc3c0a9809d107d 0x1a9438a87590002 0x20b4447888b1032)) (q (w 0x1a9c4ab8641071e 0x15fc1e5821700a6 0x6401c801707a2 0x238c02e40018af6) (w 0x9941f080470e96 0x11e2bf857d06be 0x116187804511f5 0x229c429821f049d))))) (q (q (q (q (w 0xadc15d83dd05a2 0x19c03087070e5a 0x20b4051804510f6 0x1164ab857f0af6) (w 0x206c2e4814310ad 0x28c44582d1137e 0x16fc017839280a7 0x206c2e380db11be)) (q (w 0x214a033c2d1137e 0x19c453840f049e 0x255c2bf80a300a6 0x17cc416857b10f6) (w 0x9ac13f883f008a 0x15fc33682170c1a 0x1b1c30186c50cb6 0x6401c80170002))) (q (q (w 0x29745e140538066 0x20fc0228053061e 0x15ec135827f0be6 0x19b410b865b0072) (w 0x183400c80170d8a 0xe601980010d8e 0x1161d4864d06dd 0x1b1400c857d0072)) (q (w 0x19400b80330002 0xcd44e540018032 0xce72483e48033 0xe65078157042d) (w 0x14e695846514bd 0x3a344bf80d71711 0x19e5548d7880cb 0x192037c91f1831)))) (q (q (q (w 0x2c8c58640658152 0x8c00b407b8c1a 0x25fc2a4884080fb 0xfc2040c665154a) (w 0xe62044cc390856 0x30448d4037806e 0x29e2758184812b 0xd6c1ae82651b41)) (q (w 0x1fb470f813c819f 0xd6c51380ce81af 0x36e6678016819f 0x3642077c2390822) (w 0x381451e8a3f079a 0xde410b8279002e 0x3d61188005041e 0x3ac1bc82930351))) (q (q (w 0x8c400380051b6a 0x3d607a80170056 0x3de1d9824b1059 0x3e43f6884703d9) (w 0x9ac2f9863b0fc6 0x3da07ccd4b107e 0x3e451f8db1031e 0x6741c688fb025e)) (q (w 0x289c4e18007061e 0x3de6da800301ea 0x38b431d80c90915 0x334c70b85f30bee) (w 0x289c0ce89c301ee 0x9c6da830f038a 0x25407780f50006 0x32600385850afa))))))) (q (q (q (q (q (q (w 0x26c425485f10811 0x270c0ce85ed0bd2 0xc3c0648a2704ca 0x3d400b80271b6a) (w 0x15f404a800301de 0x102204ac0070b0a 0x17a466984a90bee 0x326132838d0bda)) (q (w 0x70c0e58e2101e5 0x28fc6d886390352 0x1424585f70be2 0x7146da80b1000e) (w 0x2bd444a40f38b0a 0x245444540f59132 0x3d42c987930ea6 0x3cc24684b11112))) (q (q (w 0x289c0ce8d4b0192 0xc3c2be800306be 0x25405880071b6a 0x2c60778017107e) (w 0x2540588233166d 0x2c66da8016812b 0x331c0d483cd176d 0xec00280070b0a)) (q (w 0x8c40588379042e 0x1eec00b40c9812a 0x3ce251815a81df 0x3d62c080c9001d) (w 0xa053c4f1014d 0xd7c1b98805121e 0x24d410640f782f2 0x12a425284c51402)))) (q (q (q (w 0x125c24583050c9a 0x8c0648dbb15be 0x3e630685fd0bf2 0x4061428151042d) (w 0x3abc08082991231 0x17e42fe8b3b01f2 0x8c06488830c1a 0x3e600b80f5000a)) (q (w 0x1efc0018d4b15ed 0x2b7a080c57d01ea 0x402085ceaf060a 0x42c10b89e31b02) (w 0x121c23f89371d46 0x5e407b860d01f2 0x15f401180c91106 0xb443bc40c9802e))) (q (q (w 0x17245f7888881f3 0x5e4064888b0b8e 0x14b457989148203 0xb24725410b86e6) (w 0x1d4c48a83e5107e 0x21ec293868b0f9e 0x15f401180f7110e 0x5c44581790202)) (q (w 0x160404a40c98192 0x3aa04ac0f50192 0x674064c11b022e 0x85a07ac30f14a6) (w 0x46c53f80f7941e 0xec46d8827711f6 0x121c00585f712a2 0x3d42d38095088e))))) (q (q (q (q (w 0xea2080c30f0046 0x23ec10b827f1376 0x29f4089833504ee 0x8c07a85a7061e) (w 0x302456c41138012 0xb4410c8764824f 0x3ca46ed888b16ea 0x1fb44028127111e)) (q (w 0x85c41f882d056a 0xecc53f826b0be6 0x3064663812f028e 0x44c0758bc3147e) (w 0x15f42c28e2d0cb6 0x8c07a8101061e 0x1c43a340c98192 0x2a4c61b862080e3))) (q (q (w 0x29fc26d83ed07de 0x3f40a98763042e 0x29d4154806b00e2 0x2c4c18f230506) (w 0x3d42d381010192 0x5c04a830f0046 0x19b4198814a80d7 0xd6411382171d6e)) (q (w 0x220c188827506ba 0x15f41e0407180d6 0x1ac00780951472 0x1c41428211042a) (w 0x2c00b806b0622 0x23ec10b4071812a 0x220c30a866d0193 0x85a07ec31100d6)))) (q (q (q (w 0xd741ac82570032 0xc4444185fd0c2a 0x25403580710016 0x1e844a088ee8203) (w 0x15f410c88870b5e 0x1ac444817906ba 0x136443d81010aae 0x222c2e480fd0cae)) (q (w 0x220c0bc85fd0c1a 0xc442d388890b46 0x1ac04a80710016 0xb5c01c89ec81fb) (w 0x121c757887b071a 0xd7c12b88870046 0xd741ac8a390afa 0x5e400780950aae))) (q (q (w 0x17c42d3806b1106 0x3dc36340398622 0x28e412b8019090e 0x220c04a835d06b2) (w 0x3f42f8803900d6 0x25400583110b4e 0x3adc30a80c88073 0xc4444180390bf6)) (q (w 0x25403580710016 0x8bc6684039802e 0x1cf408588890b8e 0xc43d88051a96) (w 0x5c007857d0046 0x1c641f806b02f2 0x17e402c860d1116 0x1ac4418eb71522)))))) (q (q (q (q (q (w 0x32601c8447002e 0x35c258860d15ed 0x4dc1b9873d1116 0x11c441f8003100a) (w 0x149c2c2882d1106 0x8c43d857d110e 0x236a06bc179002e 0xc142e4835906be)) (q (w 0x180c30682171116 0xb0c2fe82c9054a 0x35c05d8ef10502 0x8c443887b0a4e) (w 0x3242d388890afa 0x5c0bc8883088e 0x347a01cc06b0072 0x168c16482190f36))) (q (q (w 0xa0454882c3058e 0x2942064c5c90176 0x21f407bc85d072e 0x201432d86b9024e) (w 0x45408b81470cae 0x25430180c90016 0x20b444181790072 0x35c00b802310f6)) (q (w 0x32603585850afa 0xdcc09387ab01ed 0x51c32b88050cb6 0x5c0058c6b022e) (w 0x5e443d88870a4e 0x3f62238c0e81ef 0xe404a80c901ee 0x35c41680170046)))) (q (q (q (w 0x32603585850afa 0x195c0a8866d042d 0x2c63581170cb2 0x222c66d860d01fa) (w 0x25444480d70192 0x5c4418039001e 0xbdc45240c980d6 0x18344fb8a791676)) (q (w 0x3da06bceb90b4e 0xe404a8b3b088e 0x16142be882d0046 0x220c06480d71116) (w 0x39b201cc06b002e 0x85c03882270c12 0x35c44580390c2a 0x220c06485a71d72))) (q (q (w 0x227a01cc01700d6 0x3ca035c0050176 0x58c00b40718766 0x324411b8e40812b) (w 0x8e4033835a8177 0x1dec3a98eda80cf 0x1bec2fd40c98f02 0x3ce0998d8c81af)) (q (w 0x3de2f18a410d35 0x329a07ec3050339 0x25741a641018ed6 0x3ce13f80f28217) (w 0x141a089c2d3108d 0x242a08ac3fb0a4e 0x6d20a5c02b004a 0x15c0cd41518a5a))))) (q (q (q (q (w 0x106385804082af 0xa2c58085d91b29 0x199c684415b85c6 0x406080816c82c7) (w 0x26820b3c29703c5 0x83a032c06501ba 0x44c3f640dd846a 0x20c2089c82d1116)) (q (w 0x20944198837057e 0x1cec03c416d8ff6 0x79c367870504d6 0xfec5384079843e) (w 0x1fcc04c815e82e3 0xb6204cc47110a6 0x196400b415f8af6 0x66e2d38dca8313))) (q (q (w 0x1e20d9c5a70bd5 0x25c37c41b58146 0x73624c8206838b 0x5a0e8cbe7002d) (w 0x22dc10b41e599a2 0x233c2d941ed90be 0x2dd4097821903c6 0x20120f1c30f06b2)) (q (w 0x7a408e81371e4e 0x168c0f1835f03a6 0x21ec1fd882d01ea 0x4762be886d0046) (w 0x21341cf836703d1 0x47608e88828407 0x20b400080230406 0x84c4e78aee8407)))) (q (q (q (w 0x28fc187827f0f92 0x138405081e6840f 0x543a587811172 0x21341cf836714b6) (w 0xc040c98191040e 0xfec101818f032a 0x21ec4368889111e 0x15f40118641078a)) (q (w 0x5640c8001105a 0x20641e2811d1111 0x4fc06140a18002 0x1aac2d6883f0b46) (w 0xdc41f185c70592 0xd7c50f874b0d36 0x1c1445c851f1106 0x2a7453981e9100a))) (q (q (w 0x2134000857d115a 0x22241fd882d073e 0x20fa08ec02310f6 0xbe476783db036a) (w 0x393c1b887c91a4a 0x41af80d10a9a 0x306441f41919112 0x282445c82f500c2)) (q (w 0xc040c88a5b0e96 0x21341cf811d031e 0x8c00a882d078a 0x21b400088911032) (w 0x81c18040158afa 0x544168001031e 0x283c04881d2823b 0x36c46ec83b30323))))))))) (q (q (q (q (q (q (q (q (w 0xd7c00a811d04fe 0x16c1d981d28327 0x64c41f87470146 0x100c2d181e306be) (w 0x255c416820701ea 0x22142be8d771146 0x400a811d0142 0x5600088830046)) (q (w 0x401180f51105 0x2b3202dc0150b4e 0x136c05d83ef0c66 0x6746368cd11b5a) (w 0x8c0038d07046e 0x18cc16140a18b4e 0xa044f888fd159a 0x2af400583ed07de))) (q (q (w 0x169c186832f0616 0x8c6668d490456 0x169c0e783268177 0x64e0008882823b) (w 0x1b460e85d9042d 0xada0cac5a70046 0x1c1c135872d067a 0x4c4051806107ce)) (q (w 0x169c000802312ae 0x1862be8721107e 0x334451a82550e1d 0x18460e8195042e) (w 0x15f4011819300da 0x20b400a805b0b4e 0x2040018384802b 0x1b0c152861f1972)))) (q (q (q (w 0x8c10b8cbb05fe 0x1f7c00140238002 0x3540b18a3080b7 0x5ea030c4bb097e) (w 0x11240348d0900e6 0x19d47274073896a 0xc0c44440818702 0x21ec4ab80d5938e)) (q (w 0x328c33385c70382 0x20fc4cd863b1a56 0x15ec10b83210c22 0x5dc040848d0afe) (w 0x2062cd857d1aa2 0x1a54098c667002d 0x15f46a880810c6e 0xc1c75440818b36))) (q (q (w 0x85c15182a103b6 0x1a6c1b880150706 0x42be857f1456 0x2042cd859f0b2e) (w 0x98475482f282ef 0x15f421984c308b6 0x5de0bb80810a96 0x17120bdc64d15fd)) (q (w 0x34140bd865906a6 0x38ec20a800d028e 0x167c2cd857b0afa 0x193435a400d8866) (w 0x19f40068ab906ae 0xdfc0e080810002 0x5f421984c308ca 0x2b7c364400d8afa))))) (q (q (q (q (w 0x5ee109832f0676 0x10cc0bd854b0019 0x167c0be81c106fe 0x352006c0810b36) (w 0x594685883f1946 0x99c0c6818b0242 0x15f45d785eb002a 0x5dc246857f0002)) (q (w 0x255c2e38dbd0b3e 0x21ec2cd869b0a96 0x356040857b001a 0x130c22d84651675) (w 0x15f46de80810a96 0x35940c6417b81aa 0x5ec33e833b030e 0x393c6de80d517e6))) (q (q (w 0x2042cf859b0002 0x1a3c2d38abc81ab 0x169c51a417b8af6 0x2042be801702f6) (w 0x21d20bdc0d50af6 0x328c50e8099138e 0x15f44ab80c3107e 0x2662bd887b0afe)) (q (w 0x5ec1af848d0a96 0x3406a83810706 0x182006c08102ee 0x5c1b8801500e6) (w 0x165c2be857f001a 0x13a006c59b0b3e 0x199c5258a310336 0x1a41f8800500ea)))) (q (q (q (w 0x12d40308d73015a 0x42be84bf0976 0x13e006859b0b3e 0xab40ed827b035d) (w 0x20c18f40619896 0x547028061053a 0x18dc3088385017e 0x165c2bf857d1aa2)) (q (w 0x1a54027800d0b3e 0x1862cd8a4b042e 0x18455e854b0365 0x15ec34a8a4b0866) (w 0xf3400a40618b36 0x9e402280738afe 0x2060c980458afa 0x37cc04680090255))) (q (q (w 0x11a041cb2108ce 0x242c5f3883f04d6 0x106c67483f1011a 0x1c00480cb0342) (w 0x15fc00a825d0afa 0x11e2bd825719a2 0xe942fe854b1379 0x42be8d7318ae)) (q (w 0x1132056c59f0b2e 0x414181a319d2 0x11c09580ac8187 0x20c1ec80c30766) (w 0x540008597001a 0x85c12e857f0b3e 0x199c347804f0102 0x1dc397404780c2)))))) (q (q (q (q (q (w 0x20fc02e8ca30232 0x255c2fe899104d6 0x35cc02384b308ca 0x20c1d983d90186) (w 0x54668887b05b2 0x85c12b825d174e 0x184333868f0102 0x15fc000857b0afa)) (q (w 0x166c2cf8597091a 0x2c82023c04f001a 0x11c00b404f879a 0x46c018800a808f) (w 0x16d403f80d901c2 0x195c0ef81d90b6e 0x165c2bf80150caa 0x12fc51880170b3e))) (q (q (w 0x33419883330652 0x15fc006857b06f2 0x11c19a86950866 0x5400b40318b36) (w 0x130c23381df00bb 0xccc2cf85970afa 0x1a54219857f0662 0xc42cd8047066a)) (q (w 0x12cc6f9805c80c3 0xccc198803100c2 0x165c2bf8047042a 0x4c42a540318b3e) (w 0x11e018859b0d32 0x18604580870985 0x85c030804f1105 0x167c2cb80010afa)))) (q (q (q (w 0x19a40238dbd001a 0x166c01886990cce 0x362bf8017002a 0xfec04b82db0201) (w 0x20b444588890fda 0x17744ab85c70afe 0x1a6c006887b008e 0x362bd859b0062)) (q (w 0xc434c8163002d 0x2aba006c00d0b36 0xd72018c5a70522 0x4e009818516ca) (w 0x12e400b80311111 0x1dcc3858bde8063 0x12340188ca5008f 0xc6426809710f6))) (q (q (w 0x2cec41f81cd1111 0xd9c04c404f9322 0xa9410a8211099a 0xc4445804f137a) (w 0x1234000857d087e 0x213400b888f10f6 0x64c006857b0fda 0xc402384768063)) (q (w 0x21ec2468097109a 0x15fc41687ed0af6 0x25bc516403192ae 0x234c3c087cf14d6) (w 0x11e1b98017061e 0x2c4a68a45147d 0x4a4009814f028e 0x166c2cb84b90a96))))) (q (q (q (q (w 0xc3c2bf80150b3e 0x38b2009c0310326 0x2f0c0a38b591a0a 0x2492027c00101d6) (w 0x6840d18a7d1a0a 0x540098d51009e 0x34000857d0afe 0x4e00b80310326)) (q (w 0x33c49c85bb0b85 0x64c006857b0afa 0x2a027c031046a 0x354c1628d0b0196) (w 0xb244448235009e 0x387c43283fb107e 0xdcc04b81371352 0x223c3f688050a5a))) (q (q (w 0x15ec2be801310f6 0x255c018800d0afe 0x220a009c57f105a 0xa7c00a8c4701a6) (w 0x15f42bf86b50172 0x5c00984bf0002 0xc62bd887a802b 0x1d6a027c08f10f5)) (q (w 0x40c2e486290a56 0x1dfc43d888f07f6 0x222402787a10ee2 0x5c44586410b4e) (w 0x5468484df0b46 0x3400984bf12ae 0x2952006c57b091a 0x6aa009cb390cde)))) (q (q (q (w 0x265400b401586f6 0x1de2d3810e80c3 0x5a03fc305002d 0x19a400b40818616) (w 0x21e33680168107 0x5a047c655002d 0x169c00b40978ca6 0x2b648f80168133)) (q (w 0x5a05cc64d002d 0x135400b40c38cca 0x33e26b80168197 0x5a069c4d9002d) (w 0x28f400b40d58622 0x38655d801681b3 0x5a080cb39002d 0x237c00b410395ca))) (q (q (w 0x4a657e80168233 0x5a095c7d5002d 0x2cec00b41478fae 0x58e5d08016829f) (w 0x5a0bbcc0b002d 0x21fc00b417b9862 0x616583801682fb 0x5a0cdc42b002d)) (q (w 0x367c00b41ab955e 0x6ce6f88016835f 0x5a0dacbc5002d 0x381400b41c198da) (w 0x73e5b38016839b 0x5a0e9ceb9002d 0x3a8400b419d833a 0x77e60d801683b3))))))) (q (q (q (q (q (q (w 0x5a0ddc1bb002d 0x75c00b416182c2 0x78e1da801683af 0x5a01ec03d002d) (w 0x203c00b41e994aa 0x81e2e580168407 0x5a106c7af002d 0x36b400b421d8aee)) (q (w 0x88e51f8016843f 0x5a036c06d002d 0x29fc00b42258e42 0x8c61378016844f) (w 0x5a075c0eb002d 0x2f8c00b4027804e 0x2a60548016847b 0x5a11dc23b002d))) (q (q (w 0x52400b410f821e 0x8fe18680168293 0x5a0a9c153002d 0x22400b40fd81fa) (w 0x1be03780168113 0x5a07ac0f5002d 0x333400b415582aa 0x19603280168493)) (q (w 0x5a125cc03002d 0xdc400b41ed83da 0x5660ac8016849b 0x5a050c0a1002d) (w 0x47400b40bb8176 0x6560ca8016823b 0x5a011c023002d 0x11400b407380e6)))) (q (q (q (w 0x4e0098016808b 0x5e200bc077002d 0xd5a03bc84d06ce 0x85410983350846) (w 0x2dc1408c3e849f 0x3b2c4434251800a 0x966079876684a7 0x90212fc09901e5)) (q (w 0x92a132c21104e2 0x622125c60d07a6 0x8dc13941118222 0xb1a133c007042e) (w 0xfc2137c0bd046e 0x602029c55100a6 0x8142d0418185ce 0x149c5304205895e))) (q (q (w 0x122c2be84c884ef 0x17d4360888284fb 0x15f4001817f0296 0xb401580cd04fa) (w 0x335c01c8165004a 0x9f608b84db09de 0x24a13bc277111d 0x52c41f89c7059e)) (q (w 0x36c50088830fda 0x594016802b025e 0x9f426d84ef0072 0x24e416811719ae) (w 0x33fc06384210b19 0x5843ec818d03fe 0x9da063c24d028e 0x31c2fb848b091a))))) (q (q (q (q (w 0xc71b824d0592 0x5fc0a58887040a 0x24c10280031a16 0x335c26d84f109de) (w 0xb400f8025187a 0x59443d80cd0056 0xe408b84cb025e 0x83a049c58500fa)) (q (w 0x31e10a83791b6e 0x4ea066c07d0b0d 0xf9476682c90766 0x3374302411786ce) (w 0x26412f827f039e 0x58617182c48277 0x79a0bdc17b0435 0x1d4c38583e5048e))) (q (q (w 0x31e06381c682ff 0xcbc21180450629 0x11240ca8bc8831b 0x86c1f683ef02ee) (w 0x15f403e819d031a 0x8e408c825b0132 0x1400380db046e 0x15ec0c6819c82ef)) (q (w 0x96c04c817702fa 0x36c11c80070232 0x67410f80ba82ef 0x47205dc0990382) (w 0x20400b81471ca2 0x8ec6238217057a 0x411280bb0012 0x31d403e800d0afa)))) (q (q (q (w 0x36c08c825b0132 0x4440ee408182ee 0x3c40fc80d50406 0x11244ef85f50016) (w 0x1f407a8bc9188e 0x341466b8b108177 0x7741008b4a81ab 0x176c33f40f183b6)) (q (w 0x25c078812b1856 0x1d465980d701aa 0x3f402c821700d2 0x17405d800913de) (w 0x1f42bf857d0002 0x5dc08c825b0132 0x16606d8081046a 0x108c0ba86150201))) (q (q (w 0x2d54030822f069e 0x1a604c845f07e2 0x40455381ed04b1 0x136c03481c10002) (w 0x112410d8009033a 0x101c214842d0816 0x117c04481df07e2 0x172034c0590132)) (q (w 0x19142bf80c503ba 0x33c10f84f101de 0x8f4098806501ae 0x117c04480610206) (w 0x264034812b028e 0x2c22381aa80cb 0x8446bc85ef005e 0x2ab2040c0990c42)))))) (q (q (q (q (q (w 0x117c0ef80cb0afa 0x26403483ed00b2 0x29dc03e84148113 0x117c0308cb30afa) (w 0x26403483ed00b2 0x22603280890026 0x184044807d0101 0xfb402c845f03be)) (q (w 0x196032809900d2 0x194004857d0891 0x404c845f03be 0x1a62868d3a80cb) (w 0x6aa040c407178d 0x25c080857b0d1a 0x402c809900d2 0x1a3c1ad831480d3))) (q (q (w 0x624003802f005a 0x34ec20a81ab008a 0x2a9c2bd82170436 0x1a402c8099021e) (w 0x104c069800a805b 0xfac01681011a76 0x16404c8081159a 0x1940a780750002)) (q (w 0xfbc2be8acc808b 0x2f22022c099008a 0xbc3198195058a 0x10540d580051922) (w 0x15f41f6805900fa 0x17d400083ef030a 0xbe04c8065008a 0xb4080807d1a75)))) (q (q (q (w 0xb6017800100b2 0x67407a80090509 0x95415e84230ece 0x102c0c28ce90436) (w 0x2641f58b55085a 0xa7c2fa800100b2 0x260178065008a 0x26004857d0059)) (q (w 0x582016c57f00b9 0xe4066402f8456 0x13c48487a2808b 0x1664ab888b0146) (w 0xfb426d8a9700c5 0x3441680591446 0x3d42d185f30002 0x63c022800900fa))) (q (q (w 0x9e400580c70076 0x20fa000c27f107e 0x3b41af80d9023e 0x8b458b825d04c6) (w 0x253410b80270162 0x72c1e483cd105a 0x68400080af0386 0x2a000c19f0346)) (q (w 0x16614182791b6e 0x2c5c6708c2f042d 0x844055405d84fe 0x1a606783f080cb) (w 0x2634094805918d1 0x71c1be820f06b2 0x16610882130076 0x20fc02c809d1059))))) (q (q (q (q (w 0xe401d815310da 0xacc0c44059801e 0x5cc3c484cb116a 0x15fc1fd8887195a) (w 0x1f443d882d027a 0x1e04020880480eb 0xfec2c385070a9a 0x78428f887b08e2)) (q (w 0x26c04f82428083 0x20fc5ef834d1c02 0x1e0460c870b0e82 0xe3c5398507031e) (w 0x380402b82428103 0x1d0454e8bdf069a 0x42c1f140578e16 0x16bc26986270212))) (q (q (w 0x6244bd85a30eea 0x132c24d85590d66 0x1e8c28285930b1e 0x100402b87810f26) (w 0x255c443808107f2 0x21ec03a839f0082 0x864007838f00fa 0x1a6c28f81b31122)) (q (w 0x95c02c884d04b6 0x7c402a80d080af 0xbd469280f3107e 0x3c311888900ae) (w 0x1a5c34d81b30432 0x95c02c884d04b6 0x240cd8a8c80ab 0x1a5c098805504be)))) (q (q (q (w 0x96c12b81b30d36 0x156007862300fa 0x9a202bc5dd03c9 0x201421c81390ae6) (w 0x20fc0018a8d138e 0x1fb2040c84d10f6 0x2e417083a900e2 0x20413f80f30582)) (q (w 0x2244311807d110e 0x20b40af804080e3 0x1062bf89570a9a 0x1a5c020813100e1) (w 0x3c03e80590366 0x10602a80571112 0x1c642689c71911 0x201409c8d01107e))) (q (q (w 0x2061be8383109a 0x15c04080410d35 0x1f443d800f00aa 0x201409c80708083) (w 0x213403e887b0006 0xe7c0724081907e 0x255c41680a30746 0x263c41f80810afe)) (q (w 0x10442685c704c2 0x15402b888900b2 0x10603e887b001e 0x178c0068c4301ed) (w 0x250456a863e80ab 0xd2c4af873f0592 0x21344e380d10272 0x1d5202bc8050a52)))))))) (q (q (q (q (q (w 0x6cc4488b99035e 0x1f443d805706fa 0x20fc020888b0bc6 0x2e0c241870e80af) (w 0x26408c8255154e 0x1662f1807d03ca 0x154443800300ad 0x222c02c80411116)) (q (w 0xf0c07f40558082 0xd2444883bb077e 0x1d0407383e102d2 0x164c3c987530dee) (w 0x201406885290272 0x3423288871346 0x3a431d884d091a 0x178c02a82e3145e))) (q (q (w 0x21ec12280411116 0x8a4082404180fa 0x1561628a11028a 0xf64042846b03a9) (w 0x2a02bc2110426 0x9fc05e81f503a2 0x7f402a8cf680b3 0x10e10880430166)) (q (w 0x6ea040c07d02f5 0x216094803b10d6 0x176c13c845f07e1 0x5f43b382170262) (w 0x4fa044c0990082 0x4cc10b8b17090e 0x25e03e806d19fa 0x2640f289d7011d)))) (q (q (q (w 0xd241a582f50432 0x62047c73b11aa 0x1fc1ac8063152a 0x1ec58e4019810e) (w 0x4c04381e880f7 0x5c175832a8027 0x1042c281d90132 0x17ac07180328137)) (q (w 0x112410583eb1122 0xb2475482a50542 0xc84032888b120a 0x221c2c2809b04a2) (w 0x10410b80410afe 0x20140018051049a 0x221c2938529111e 0x147c2bf858310f6))) (q (q (w 0x276166820c80cb 0x17203dc07b0631 0x2f7c54e8091031e 0x28cc616883e80bb) (w 0x8d40aa409187ca 0x3b3445d8bde813f 0x2c600082228157 0x26a036c07d00d9)) (q (w 0x1f401e409b80a2 0x2ee154885a807b 0x3841bc87d31879 0x63c0c840c582c6) (w 0x341403140cb8766 0xbdc511824f07da 0x33e0068e2104ba 0x33c31e816f0225))))) (q (q (w 0x9ac13c85f3018e 0xec07a802d0162 0x7c0158025041e 0x342bf8007025e) (w 0x2415781930af6 0x3ac000802c803f 0x242a000c01f0326 0x441f8233004e)) (w 0x440b340018326 0x1dfc0b588610a0e 0x2b2439f86f50e12 0x11826a)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15100993671),(1,15033811097),(4,1892577),(6,1843409),(7,2039994),(8,1785067464219673320949038440480793),(9,136354945712309),(10,1085468127255666841),(11,16711999669),(12,9335016372234752319638),(14,3210102802481504575502),(17,76473745668155128287756456),(20,37222116291050888817349565011710836872),(22,1843356),(23,1085494515534733454),(24,1843286),(25,4612194978516963885104),(26,932341341542989970),(27,65288156192370657376477319),(28,1695927),(29,12550856883),(30,1040444775902552198),(31,65289410570967669760229511),(32,16711491698),(33,53199193184665240499003530),(34,15033884830),(35,6899906508825473310745),(36,6936818038314202529935),(37,36574175471427284128686105),(39,108208011476515440697294927),(40,115),(41,596756922666754781139208569008),(42,53199193184665240767504526),(43,623983744111036900022808690836),(44,842269348257194122),(45,8265105202213823848591),(46,10552379879505288159263),(47,139102583742645),(48,15839584426),(49,16376283314),(50,12215115865),(51,74962256293718160435232903),(52,116012168577171),(53,8486434621845811880075),(54,15168135349),(55,842269347921608838),(56,8486321991164136464406),(57,123707743232173),(58,6567549853629247963166),(59,12483739705),(60,465521975853646970280265039886),(61,139104396001486),(62,215),(63,12282405043),(64,16376414425),(65,16712114357),(66,102816686727327),(67,16980549813),(68,75264155509045917895737458),(71,15533198908101577072662),(72,1819630183867940916),(73,14161666199),(74,134153036587155),(75,15168135343),(76,1892579),(77,1121523313023508639),(78,842273746907799686),(79,1040432130981879955),(80,8523323605843847798919),(82,23575750664013640577925126),(83,7859263322892843270280),(84,139104932823213),(85,4464503911994332798990),(86,102816350814342),(87,103366643867818),(88,102816619511965),(92,16443531443),(93,1085497814874972333),(95,9187564033328226427053),(97,16980582645),(98,136903560454325),(100,12655029451044869046328),(101,6973657484915360620600),(102,15034073246),(104,10201014327),(110,1040434330609311919),(111,1441220608355950647),(117,102816619380886),(124,4169432588351825379375),(125,72846267156486791007436975),(126,1017931175812309138),(131,28110587807869520008265734),(138,103367622153040725921095702),(139,1441290985153699895),(142,76171477301773115932065964),(146,8117409665079062012051),(147,67707741789496453070553113),(150,534854175943384603354314457224),(157,131956899012783),(158,639006),(160,563016480116637752),(164,139104932823221),(165,102816082485383),(168,12618117929805699014681),(169,102816619552937),(171,34457485285851971472023567),(172,100617461899414),(173,8892371092703496495273),(174,129661463581753731118129226),(177,136903694672053),(182,5030631862444421202007187568058398),(184,31133418919791602167889937),(188,1523832),(191,15975668589030484992022),(192,616566985868110791848290877585),(201,1843386),(211,842272098110136459),(214,3383607),(218,136903292051637),(219,12618009843414642122777),(222,842269349196906635),(223,12550840499),(226,100949475365900790123454481),(230,103366643867821),(232,102815746965651),(233,139103724560565),(235,1099002566376079540),(241,15168151733),(244,16376455378),(257,15167873171),(259,846779546028187782),(270,846779546028277914),(273,102816619511962),(275,14094409909),(280,16376414429),(286,136904366006482),(287,9150625505335638876328),(288,8486322025807343861928),(292,1040449175492542598),(293,139104395632797),(294,136903694655641),(296,1035927981598695563),(297,136354474958935),(306,8486344547104082747565),(307,72846303838287613058605191),(310,1121528813870317752),(311,1040427732599824519),(313,8892118868581690892434),(323,1117025214175879373),(326,5030631862445970836599073125040158),(344,3288653839),(348,849264348114804446113095409689),(363,4464634536726975143992),(364,963870386419859479),(374,4464503924089027813401),(376,828762948696744074),(384,102265050619931),(400,132504977006765),(401,9298240001318822731949),(403,9298240001318822969516),(458,282281462375986494279235788823),(463,117659958239255),(531,824254950418882710),(549,1441254696841199672),(583,626472924513693461712236642456),(610,1139543210903273660),(615,270246766048395286),(676,136904298930380),(688,1695774),(689,4575211411229903487004),(782,9187564032779745624237),(816,102816485187731),(847,57128423450335020332531856),(869,4464580488031405129753),(870,130304208887976),(883,4169401058206027399182),(897,8892123369431062618246),(901,3547423),(903,1085494517749383337),(928,3547447),(937,3547457),(947,8560329705972183711912),(957,3383639),(970,1441278886633414716),(972,455612715245090992391564951686),(981,10588976095993111707704),(995,6899906536868456636566),(1005,846779546229530781),(1018,8597191663976556691608),(1022,136351656902713),(1032,4464548965584940269623),(1041,3209985700644520189978),(1056,75264635291046463315312792),(1071,1121528813870252205),(1077,102816283877515),(1089,2064570),(1112,1139544862318100653),(1134,36574286196931022402813969),(1143,1585333595798208599),(1146,3088743),(1147,846779546028318867),(1149,100617260703894),(1154,131955220553809),(1178,139104596893867),(1184,3514721),(1185,4169401058206027284527),(1187,3481935),(1190,102814874558598),(1194,1040432131049119914),(1195,1843278),(1202,2810143),(1204,842269349196734606),(1220,436899747295887408),(1221,842260551895695494),(1224,129755929600175),(1230,9187577545776241746090),(1235,1085494517078286505),(1242,132505715417264),(1245,13557538989),(1252,103366643761203),(1255,102816753819802),(1262,455616342022563348727372857480),(1273,544965794837430310),(1276,102816149790862),(1287,103915594293390),(1293,1085494518957596873),(1295,3449191),(1320,1288077324264357913),(1329,3579064714900986707990),(1335,614090803558139187331616596134),(1348,3579060207452397428761),(1352,124258706907275),(1354,121510397894811),(1358,1288077325875011610),(1359,13208413754460270772294),(1369,1040455772629491847),(1370,1040445325121503367),(1376,175929981108249),(1395,100615985488010),(1400,103366643826863),(1402,4464621029226359226415),(1403,8892393607397393498168),(1404,1585320400987488281),(1409,3247018815222519644185),(1419,102816082632846),(1421,508963937866678320),(1422,139104395952309),(1424,544757697290793403921059741836),(1469,132506319446221),(1472,1121523315976560841),(1474,136903761952921),(1479,175930249535544),(1511,132505111208081),(1513,134702725243034),(1516,9335169526510806311126),(1519,1288077325875011598),(1526,119311374639259),(1544,563003285641297949),(1545,563003285641232413),(1548,102816284008602),(1552,544988887400284185),(1555,1121528813870096557),(1565,1085463729074946190),(1566,119311374639250),(1567,8486322025257252274310),(1583,571996609764109550677930729494),(1621,12617969311018801094687),(1622,1585329197751664719),(1629,139100906021032),(1632,824256600088977543),(1634,4464634536726975152184),(1635,102816283992218),(1645,9335169526511208620205),(1647,139103388950701),(1653,36574175471427282584936465),(1663,138553498763357),(1675,9187577558973266985127),(1685,1121528814205984944),(1689,139104597450940),(1711,134702725243055),(1718,554662729721712285920464666768),(1721,114912791191690),(1736,711654513434615946),(1749,1085463728873529489),(1758,136903225057464),(1760,842270998598623371),(1817,1824026575072108616),(1819,98967926202513),(1841,963885233048445062),(1864,1139543209292456105),(1865,36574175471427284128694297),(1876,13557440685),(1880,1139543212715114672),(1903,1288072927291629590),(1907,436896997912944662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2084689 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xeb200fc2e300a9 0xc8a012c2990542 0x2643b3402799be 0x29611080a48057) (w 0x31e246894115f1 0x20644488c13110d 0xde436680ae819f 0x273c54a81b481a7)) (q (w 0x32ec36180d30046 0x1f443d40d580fa 0x221c402852901af 0x273c5e9869881b3) (w 0x9fc6af899c81b7 0x38e01880d881c3 0x38e071852d111d 0x253466340e5801e))) (q (q (w 0x58c01d802d042e 0x85a073c0410002 0x85a074c32101c2 0x1e4265822700e6) (w 0x35c1fd80a3003a 0xb740e287ec803b 0x90410b888b128e 0x9fc07080e90e0e)) (q (w 0x222400e883f00ba 0x4dc426886d0012 0x39c02080d70afa 0x38c072882d01cf) (w 0x14406c857f0a3e 0x11442b140d9900a 0x39676f883e81c7 0x45c57b80c70ea1)))) (q (q (q (w 0x641c640c78c1a 0x185413d80608033 0x140e9803d042e 0x20fc04f800a800b) (w 0x222c573894300ce 0x21b404c800500f6 0xe5453140058b0a 0x222c3068af7091a)) (q (w 0x1444483fb1d26 0x5e406b886d06e6 0x36402880450b0a 0x23ec00c40059106) (w 0x21ac573808501d6 0xf61af80848033 0x6603e803b0031 0x67c075828315cd))) (q (q (w 0x224460888190162 0x114002803d0032 0x1d4c560400581b2 0x131457c83b30f26) (w 0x183457b848d0952 0x3f411f401986e6 0x2642c2807d013e 0x29bc2c2807d02b6)) (q (w 0x8d42c2807d0132 0xe5c0dc8156807b 0x138c3858a5103ce 0x1a240938cc50f9e) (w 0xbb426581e90cb6 0xb5a030c13706e6 0xdcc0a08c210d5a 0x16002888680cf))))) (q (q (q (q (w 0x36403e80611059 0x6640cb80a480c3 0x33ac54e8bdf0d96 0x21743d580710b92) (w 0x213441680c71116 0x11c403088891106 0x5e402880cd05b2 0x1403e887b0ffa)) (q (w 0x23c3c5406181b2 0x222c0258cad1112 0x220c42680c70272 0x5e4030858510da) (w 0x1443d80d90ffa 0x26462f404b80fa 0x1c604c807a80c3 0x20fc05a8e3713f1))) (q (q (w 0x20fa03dc16d051a 0x222c3d58af500ba 0xfcc030888900f6 0xae400c81b700be) (w 0x223c033884d1122 0x14406c80cd05b2 0x12c1c7807d10f6 0x222200cc0050ffa)) (q (w 0x6dc08a83f300c2 0x21b442681390572 0x642c2888f00ce 0x1f443d805101b2) (w 0x143fe804b071e 0xf3410e4005910e 0x12e02e80e48033 0x15fc0c980471059)))) (q (q (q (w 0x14018888f109a 0x12c4b28150808f 0x20b4444886d07f6 0x4e42be857f0326) (w 0xc4023888f0012 0x3c002c805000a 0x9b46de8d6c8063 0x1403e885f0302)) (q (w 0x12e0f08044808f 0xc2030c07d0189 0x12c0168001013a 0x12e02880050082) (w 0x273c27587f50d2d 0x132c581818f01b6 0x36403e800f036a 0x30f2033c0050106))) (q (q (w 0x6d42ca859d024a 0x19c016800f01ce 0x35c028800500fa 0x30c1e7848e80cf) (w 0x272203dc00500fa 0x304440c8011079a 0x221c426889101a2 0x3c1c7807b04f2)) (q (w 0xe1410b80d701b2 0x144020804b00ce 0x22c2a44011800a 0x16542ce85431642) (w 0xb401880e700e6 0x10403382170022 0xd2a008c051000a 0xea2018c17f0432)))))) (q (q (q (q (q (w 0x6f416080ad0542 0x2fb4070404b84e2 0x1f40df81b51832 0x1ce008882c80cf) (w 0x3e203dc0170009 0x26c41f802b0b8e 0x20fa015c00501b2 0x22c44aa888b1286)) (q (w 0xf841f283b30592 0x163c1af87930ea6 0x2a449a85571082 0x1406c807d0186) (w 0x34c695408b910e 0xf945c782c910ba 0xd7c57c87930ea6 0x217c0238c27091a))) (q (q (w 0x221c06b80050082 0x217401d87da811f 0xecc1e283bb1032 0x32b43c987530f2a) (w 0x22c448808f1116 0x15fc443813d01b2 0x222c482802a8117 0x221c0458385008e)) (q (w 0x1cc2bf807b042e 0x14400880050082 0x210406a800e8057 0x1403e80c30152) (w 0x26ec6b9861c808f 0x73443580bf0542 0x18410b800f0076 0xca03dc0050082)))) (q (q (q (w 0xd7c03a86e70562 0x21401d888b120a 0x22441fd800f00f6 0x1f443d813d1112) (w 0x44023800501b2 0x10403082170056 0x1cc2bf8051000a 0xce039857f110e)) (q (w 0x3c0a480d51081 0x104002808300fa 0x38cc2c74047800a 0x3c3a987890122) (w 0x6dc77387810ef6 0x21341fd813906ca 0x11c448813d1112 0x15fc03e887b01b2))) (q (q (w 0x440158033105a 0x221c02880050636 0x11e008882d0afe 0x12344828bcf0fd9) (w 0xfec09c8a8902e2 0x36409e8889109a 0x44015803310f6 0x10403e8047042e)) (q (w 0x15fc4438051000a 0x442b08011105a 0x5c04d8088800b 0x2012008c051001e) (w 0x121c5074005800a 0xdfc06e40179376 0x121405d863c8057 0xce16f82710586))))) (q (q (q (q (w 0xd5a023c2df04c9 0x1411a837700fe 0x5600a800480c3 0x50c42e8391099d) (w 0xe403b884d1046 0x33403e887b0602 0x286c034800a8073 0x4c5488b7b1566)) (q (w 0x1d0401840138132 0xbc24489a68063 0x107400d810680d3 0x141c655834b0b26) (w 0x15740cc81ad1282 0x133c3a587510192 0xd9c1dd80df1022 0x107427180e28037))) (q (q (w 0x141c655859311de 0x6c01887810f26 0x2174447825306ce 0xc443884d073e) (w 0x6c403e887b000a 0x20b400780450072 0x27c13982168037 0x5611a8061002a)) (q (w 0x220c00d858500e1 0x21c11886c48063 0xfac20a403983c6 0x28401c811d064e) (w 0x18410a807d0132 0x6c2c280050006 0x8ac12440318062 0xf403e823f0142)))) (q (q (q (w 0x161400280030062 0x5340ac40318036 0x13b4113403d800a 0x2c7469982870aea) (w 0x1160188883010e 0x116022824b1105 0x85c1eb82e31d61 0xc4418cdb0c1a)) (q (w 0x1860228031000a 0x2c0908bd9030d 0x15405e80b703ee 0x336c10b82e31d22) (w 0x6c0fd800300fa 0x15c0464055800a 0x2cc005812103aa 0xf6405e80b703ea))) (q (q (w 0x16141908217003e 0x18402a800503f6 0x6c0028003008a 0x23d454f401f8062) (w 0x1dc2e483fb0d16 0x5e443688891116 0x168c01c8882808b 0xc42c2887b008a)) (q (w 0xf4032801f00fa 0x5743d040398036 0x168c2fe8a9f087e 0x9c13a861507f6) (w 0x5e443688891116 0x1f443d80050006 0x7c018801b0b0a 0x109c10b8887004f))))))) (q (q (q (q (q (q (w 0x6c0028003029a 0x38dc021403d8072 0x85c46e82510fda 0x9c0bc88891116) (w 0x75c32d80050006 0x7c03280450b46 0x21ec00d85850062 0x221c01c803d00fa)) (q (w 0x332007c00f1106 0x4e00280030026 0x1a40098033042d 0x33400780050006) (w 0x6e10487988027 0xc00780130275 0x2640364013800a 0x2ad4103401f801e))) (q (q (w 0x26d427b8052804f 0x7bc0fb818b0306 0xb7c6d58c3b0e06 0xe1c10b826704e2) (w 0xc00a800f00fa 0x2f47314015800a 0xbc17189a70e1e 0xc03e801f002a)) (q (w 0x560098585000a 0x9bc00581a503a1 0xbe0d3821704e2 0xbc115809914dd) (w 0xc03e8015003e 0x4c2c2800f000a 0x5605a801a8027 0xecc4c482c9058a)))) (q (q (q (w 0x1c04a81230b6e 0x147c61e869719fe 0x20c1c0805f0126 0x1f40da806d049a) (w 0x1440668041001e 0x1e00280030026 0x14402080c30045 0x331c06583a88037)) (q (w 0x1a6c34a835f0172 0x54507401f84e2 0xea46c881a9021a 0x1a5c05c8cc71b82) (w 0x1e4c3a9844b06be 0x16dc00f851f0b1e 0x85c1388ab50096 0x33fc02880cd0082))) (q (q (w 0xc01580070036 0x560078013000a 0x59409680a70479 0x74200fc00500fa) (w 0x1a4404040238406 0x824026801f0052 0x85c138802302ca 0x1400180510082)) (q (w 0x25a200fc07d001e 0x545c0801f00b6 0x1c10b8271156a 0xc015807d019a) (w 0x4c0208005001e 0x4c015801100a2 0x1e002800f0006 0x6d43308c3d0499))))) (q (q (q (q (w 0x332008c00500fa 0xc1e68271004e 0x1c0088217000a 0x1440098041001e) (w 0x85c1e6821d033e 0x4c02080070022 0x3c002800300a2 0x6a43e3806a800f)) (q (w 0x3064031811b0126 0x84c10a81bf1abe 0x5c0574011800a 0x23dc0d4401384e2) (w 0x1ac12080250542 0x4410b82710026 0x46c35d8062802b 0x1bc056899107b6))) (q (q (w 0x30424380490016 0x844008827f162e 0x33400a815300d6 0x1c00780050006) (w 0xcdc61e80368023 0xea4031800b0d3e 0x7d40f981eb058e 0x306413f8d5f034a)) (q (w 0x1403e81bf10d6 0x33044c582228017 0x277200bc0050076 0x7ac61f82c70042) (w 0x940d281f503e6 0x9c400b83870482 0x2c0d38005042e 0x8602c8b16803f)))) (q (q (q (w 0x44005801f034e 0x14001800f000e 0xc00a80cc8017 0x33a008c00f000a) (w 0x6c03282410592 0x9c400881a7002e 0x2c0208067042e 0x3c002800300a2)) (q (w 0xf24578400b800e 0x27cc4264011837e 0xbd447b80350432 0x223c00583cd0752) (w 0xc007801304e2 0x4c12082c9000a 0x4410b8271019a 0xc00780070016))) (q (q (w 0x128c58d4015800a 0xb74164888b0fda 0x23dc01a8d1706be 0x2e1434a85c7008e) (w 0x4c1208ea90886 0xf341d480b9019a 0x2c008821704e2 0x3c0028003000e)) (q (w 0xc0078097002a 0x25340374013800a 0x54c0358b170182 0x1c00580cd0026) (w 0x1e0028003001e 0x84009c019042d 0x44003819f034e 0x3c00280030016)))))) (q (q (q (w 0x1e0c98003910e 0xbc2004c0090005 0x2c4141809d06f6 0xc00280010076) (w 0x3ec17182168003 0x2e001800d008e 0x2c4ab804f1115 0x1742d18705143e)) (q (w 0x213403e887b012e 0xc01680110002 0xfa005c009000e 0x25340e483f10296) (w 0x168400985670ad6 0x44005854d0082 0xb40028201001a 0x1600380510006))) (q (q (w 0x1e41d980ab111d 0x21b40a180070146 0x213443d857d1112 0x1c001802d0002) (w 0x1441f800900fa 0x222400e89568017 0x1441f800b0082 0x443d884d0286)) (q (w 0x14403e802d0012 0x15fc41680070006 0x6 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h16 h45 h59 h61 h95 h96 h97 h109 h117 h119 h123 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u32 := (R (R (R Z4069 u45 45) u96 96) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have good : Claims4 f s2084689 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3928,(R u1 Z9 1),(R u1 Z9 1)⟩,Z816,Z1766,(R (R (R u117 Z2752 117) u119 119) u125 125)⟩,⟨⟨Z276,Z4120,Z276,Z276⟩,(R u117 Z1065 117),Z1988,Z3071⟩,⟨(R u1 Z417 1),(R Z1260 u17 17),Z2170,Z3460⟩,⟨Z610,Z1436,(R u127 (R u111 Z2425 111) 127),Z3724⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3959,(R u65 Z117 65),(R u65 Z117 65)⟩,Z937,(R u34 Z1802 34),(R Z2805 u114 114)⟩,⟨⟨Z318,Z4156,Z318,Z318⟩,(R u82 Z1113 82),Z2029,(R u63 (R u61 Z3128 61) 63)⟩,⟨Z486,(R u18 Z1297 18),Z2224,Z3521⟩,⟨Z650,Z1478,(R Z2487 u128 128),Z3791⟩⟩,⟨⟨⟨Z177,Z4025,Z177,Z177⟩,(R Z967 u81 81),(R (R (R Z1877 u33 33) u45 45) u53 53),Z2912⟩,⟨Z345,(R (R Z1177 u95 95) u119 119),Z2059,(R (R Z3224 u125 125) u128 128)⟩,⟨Z530,Z1349,Z2259,Z3579⟩,⟨Z698,(R u32 Z1514 32),(R Z2643 u119 119),Z3849⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4059,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1009 82),(R u98 Z1938 98),(R Z2989 u50 50)⟩,⟨Z392,Z1214,(R u34 Z2119 34),Z3339⟩,⟨Z561,(R u32 Z1395 32),Z2345,Z3641⟩,⟨Z724,(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),Z2690,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3934,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z827 u96 96),Z1779,(R (R Z2776 u50 50) u53 53)⟩,⟨⟨Z288,(R (R Z4127 u45 45) u109 109),Z288,Z288⟩,(R u18 Z1081 18),(R u111 Z2002 111),(R (R Z3094 u59 59) u64 64)⟩,⟨(R u1 Z426 1),Z1268,(R (R Z2196 u47 47) u59 59),Z3465⟩,⟨Z615,(R Z1443 u96 96),Z2435,Z3758⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3969,(R u65 Z127 65),(R u65 Z127 65)⟩,Z949,(R u98 Z1826 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z329,Z4164,Z329,Z329⟩,(R u82 Z1120 82),Z2043,(R u61 Z3182 61)⟩,⟨Z498,(R u82 Z1316 82),Z2230,Z3538⟩,⟨(R Z666 u109 109),(R (R Z1495 u95 95) u125 125),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3800⟩⟩,⟨⟨⟨Z187,Z4038,Z187,Z187⟩,(R u18 Z972 18),(R (R Z1900 u97 97) u109 109),(R u61 Z2931 61)⟩,⟨Z349,Z1182,Z2063,Z3317⟩,⟨Z542,(R (R Z1364 u31 31) u59 59),Z2266,Z3613⟩,⟨Z704,Z1532,Z2652,Z3861⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4064,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1021,(R u98 Z1948 98),Z2995⟩,⟨Z397,Z1227,(R u34 Z2137 34),Z3378⟩,⟨(R Z588 u16 16),Z1404,Z2369,Z3670⟩,⟨Z751,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2695 u114 114),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3944,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z906 82),Z1791,(R u117 Z2783 117)⟩,⟨⟨Z300,(R (R Z4132 u45 45) u109 109),Z300,Z300⟩,(R u18 Z1089 18),Z2014,Z3113⟩,⟨(R u65 Z441 65),Z1277,(R u111 Z2201 111),Z3491⟩,⟨Z619,(R u61 Z1454 61),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3763⟩⟩,⟨⟨⟨Z139,Z3975,Z139,Z139⟩,Z953,(R u98 Z1836 98),Z2897⟩,⟨Z333,Z1135,Z2047,(R u61 Z3186 61)⟩,⟨Z513,(R u82 Z1325 82),Z2240,Z3543⟩,⟨Z671,(R (R Z1499 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3823⟩⟩,⟨⟨⟨Z194,Z4044,Z194,Z194⟩,(R u18 Z984 18),(R u34 Z1916 34),Z2958⟩,⟨Z353,(R u32 Z1191 32),Z2080,Z3323⟩,⟨Z547,Z1370,Z2270,Z3618⟩,⟨Z713,Z1536,(R Z2671 u50 50),Z3866⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4108,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1051,Z1958,Z3003⟩,⟨Z402,(R Z1233 u96 96),(R u98 Z2152 98),Z3432⟩,⟨Z598,(R u32 Z1412 32),Z2375,Z3686⟩,⟨Z761,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u117 Z2732 117),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z3951 u45 45) u109 109),(R u1 Z103 1),(R u1 Z103 1)⟩,Z917,(R Z1796 u97 97),Z2793⟩,⟨⟨Z310,Z4139,Z310,Z310⟩,(R u82 Z1103 82),Z2021,(R (R Z3120 u123 123) u128 128)⟩,⟨(R u65 Z449 65),(R Z1286 u81 81),(R u111 Z2209 111),Z3500⟩,⟨Z632,(R u61 Z1465 61),(R u111 Z2465 111),Z3774⟩⟩,⟨⟨⟨Z173,Z3980,Z173,Z173⟩,Z963,(R u98 Z1840 98),(R (R Z2906 u119 119) u128 128)⟩,⟨Z341,(R (R Z1154 u31 31) u55 55),Z2054,Z3220⟩,⟨Z522,(R u82 Z1332 82),Z2253,Z3572⟩,⟨Z681,(R u32 Z1503 32),Z2630,Z3830⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4049,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z999 82),(R u34 Z1924 34),(R (R Z2964 u123 123) u125 125)⟩,⟨Z383,(R u32 Z1200 32),Z2106,Z3328⟩,⟨Z555,(R (R Z1390 u95 95) u123 123),Z2341,Z3633⟩,⟨Z720,(R Z1548 u96 96),Z2680,Z3874⟩⟩,⟨⟨⟨Z247,Z4113,Z247,Z247⟩,(R u117 Z1058 117),(R (R Z1983 u47 47) u55 55),(R Z3013 u114 114)⟩,⟨Z406,Z1238,(R u98 Z2160 98),Z3445⟩,⟨Z605,Z1424,(R Z2379 u109 109),Z3706⟩,⟨(R Z771 u95 95),Z1754,(R (R (R u117 Z2747 117) u119 119) u125 125),Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3929,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z818,(R Z1769 u33 33),Z2753⟩,⟨⟨Z281,Z4122,Z281,Z281⟩,(R u117 Z1069 117),(R u111 Z1989 111),Z3091⟩,⟨(R u1 Z421 1),Z1262,(R (R Z2191 u47 47) u59 59),Z3462⟩,⟨Z612,Z1440,(R u127 (R u111 Z2427 111) 127),Z3729⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3960,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z940 u17 17),(R u34 Z1811 34),Z2859⟩,⟨⟨Z320,Z4157,Z320,Z320⟩,(R u82 Z1114 82),Z2031,(R u63 (R u61 Z3137 61) 63)⟩,⟨Z488,(R u18 Z1299 18),Z2226,Z3524⟩,⟨Z652,Z1479,Z2488,Z3792⟩⟩,⟨⟨⟨Z184,Z4030,Z184,Z184⟩,(R Z969 u81 81),(R u117 Z1881 117),(R u61 Z2919 61)⟩,⟨Z346,(R (R Z1179 u95 95) u119 119),Z2060,(R (R Z3225 u125 125) u128 128)⟩,⟨Z531,Z1355,Z2261,Z3582⟩,⟨Z700,(R u32 Z1515 32),(R (R Z2645 u119 119) u123 123),Z3854⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4061,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1010 82),(R u98 Z1942 98),(R Z2990 u50 50)⟩,⟨Z394,Z1215,(R u34 Z2122 34),Z3341⟩,⟨Z563,(R u32 Z1399 32),(R Z2354 u45 45),Z3644⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z2691,Z3900⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3936,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z828 u96 96),Z1780,(R (R Z2778 u50 50) u53 53)⟩,⟨⟨Z293,(R (R Z4129 u45 45) u109 109),Z293,Z293⟩,(R u18 Z1083 18),(R Z2007 u119 119),(R (R Z3096 u59 59) u64 64)⟩,⟨(R u65 Z434 65),Z1271,(R u111 Z2197 111),Z3467⟩,⟨Z616,(R Z1445 u96 96),Z2446,Z3760⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3970,(R u65 Z128 65),(R u65 Z128 65)⟩,Z950,(R u98 Z1827 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z330,Z4165,Z330,Z330⟩,(R u82 Z1121 82),Z2044,(R u61 Z3183 61)⟩,⟨(R Z509 u66 66),(R u82 Z1319 82),Z2231,Z3539⟩,⟨(R Z667 u109 109),(R (R Z1496 u95 95) u125 125),Z2594,Z3813⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4039,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 Z974 18),Z1905,Z2946⟩,⟨Z350,(R u32 Z1184 32),Z2064,Z3318⟩,⟨Z543,(R (R Z1366 u31 31) u59 59),Z2267,Z3614⟩,⟨Z705,Z1533,Z2664,Z3862⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4103,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1023,(R u98 Z1949 98),Z2997⟩,⟨Z399,(R Z1229 u96 96),(R u98 Z2145 98),Z3385⟩,⟨(R Z590 u16 16),(R u32 Z1406 32),Z2370,Z3680⟩,⟨(R u111 Z754 111),(R u98 Z1735 98),(R Z2696 u114 114),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3945,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z907 82),Z1792,(R u117 Z2787 117)⟩,⟨⟨Z302,Z4135,Z302,Z302⟩,(R u18 Z1093 18),Z2016,Z3117⟩,⟨(R u65 Z443 65),Z1280,(R u111 Z2203 111),Z3493⟩,⟨Z620,Z1455,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3764⟩⟩,⟨⟨⟨Z141,Z3977,Z141,Z141⟩,Z960,(R u98 Z1837 98),Z2898⟩,⟨Z334,(R Z1150 u31 31),Z2051,(R u61 Z3187 61)⟩,⟨Z517,(R u82 Z1328 82),Z2242,Z3559⟩,⟨Z677,Z1500,(R (R Z2620 u55 55) u59 59),Z3826⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4046,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z985 18),(R u34 Z1917 34),(R (R Z2959 u123 123) u125 125)⟩,⟨(R Z374 u16 16),Z1192,(R (R Z2089 u33 33) u45 45),Z3324⟩,⟨Z548,Z1381,Z2271,Z3619⟩,⟨Z716,Z1545,(R Z2673 u50 50),Z3868⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4110,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1052,Z1965,Z3004⟩,⟨Z403,(R Z1234 u96 96),(R u98 Z2154 98),Z3434⟩,⟨Z599,(R u32 Z1413 32),(R Z2376 u109 109),Z3688⟩,⟨(R u111 Z763 111),Z1746,(R u117 Z2733 117),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3952,(R u1 Z104 1),(R u1 Z104 1)⟩,Z922,(R Z1798 u97 97),Z2794⟩,⟨⟨Z314,Z4140,Z314,Z314⟩,(R u82 Z1107 82),Z2025,(R (R Z3122 u123 123) u128 128)⟩,⟨(R u65 Z450 65),Z1288,(R u111 Z2214 111),Z3505⟩,⟨(R Z643 u45 45),(R u61 Z1466 61),(R u111 Z2466 111),Z3784⟩⟩,⟨⟨⟨Z174,Z4017,Z174,Z174⟩,(R Z964 u81 81),(R u98 Z1841 98),(R (R Z2907 u119 119) u128 128)⟩,⟨Z342,(R (R Z1155 u31 31) u55 55),Z2055,Z3221⟩,⟨Z524,(R u82 Z1334 82),Z2255,Z3575⟩,⟨(R Z692 u16 16),(R u32 Z1504 32),Z2636,Z3831⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4053,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1000 82),(R u98 Z1932 98),Z2965⟩,⟨Z384,(R u32 Z1202 32),(R (R Z2112 u97 97) u109 109),Z3333⟩,⟨Z558,(R (R Z1392 u95 95) u123 123),Z2342,Z3635⟩,⟨Z721,(R Z1552 u96 96),Z2681,Z3875⟩⟩,⟨⟨⟨(R Z270 u2 2),(R (R Z4114 u45 45) u109 109),(R Z270 u2 2),(R Z270 u2 2)⟩,(R u117 Z1059 117),(R (R Z1984 u47 47) u55 55),(R Z3015 u114 114)⟩,⟨(R u1 Z408 1),Z1239,(R u98 Z2161 98),Z3449⟩,⟨Z606,Z1428,(R u127 (R u111 Z2414 111) 127),Z3716⟩,⟨Z804,Z1763,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3930 u45 45) u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,Z821,(R Z1770 u33 33),Z2767⟩,⟨⟨Z282,Z4123,Z282,Z282⟩,(R Z1070 u81 81),(R u111 Z1993 111),(R (R Z3092 u59 59) u64 64)⟩,⟨(R u1 Z423 1),Z1265,(R (R Z2193 u47 47) u59 59),Z3463⟩,⟨Z613,(R Z1441 u96 96),(R u127 (R u111 Z2428 111) 127),Z3745⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3964,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z941 u17 17),(R u34 Z1813 34),Z2875⟩,⟨⟨Z323,Z4162,Z323,Z323⟩,(R u82 Z1115 82),Z2040,(R u61 (R (R Z3149 u45 45) u53 53) 61)⟩,⟨Z491,(R u18 Z1303 18),Z2228,Z3525⟩,⟨Z656,Z1481,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3794⟩⟩,⟨⟨⟨Z185,Z4033,Z185,Z185⟩,Z970,(R u117 Z1888 117),Z2922⟩,⟨Z347,(R (R Z1180 u95 95) u119 119),Z2061,(R (R Z3226 u125 125) u128 128)⟩,⟨Z539,(R Z1362 u31 31),Z2262,Z3591⟩,⟨Z701,(R u32 Z1516 32),(R (R Z2646 u119 119) u123 123),Z3858⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4062,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1011 82),(R u98 Z1943 98),Z2992⟩,⟨Z395,Z1218,(R u34 Z2128 34),Z3352⟩,⟨Z564,(R u32 Z1400 32),Z2367,Z3651⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),Z2692,Z3901⟩⟩⟩,⟨⟨⟨⟨Z88,Z3938,Z88,Z88⟩,(R u18 Z890 18),Z1781,(R u117 Z2781 117)⟩,⟨⟨(R Z296 u66 66),(R (R Z4130 u45 45) u109 109),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1087 18),Z2011,Z3111⟩,⟨(R u65 Z437 65),Z1273,Z2198,Z3488⟩,⟨Z617,(R Z1446 u96 96),(R (R Z2456 u47 47) u64 64),Z3761⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3971 u45 45) u109 109),(R u65 Z129 65),(R u65 Z129 65)⟩,Z951,(R u98 Z1828 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z331,Z4166,Z331,Z331⟩,Z1126,Z2045,(R u61 Z3184 61)⟩,⟨(R Z510 u66 66),(R u82 Z1322 82),Z2233,Z3540⟩,⟨(R Z668 u109 109),(R (R Z1497 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3816⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z4040 u45 45) u109 109),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z981 18),(R u34 Z1910 34),Z2947⟩,⟨Z351,(R u32 Z1187 32),Z2067,Z3319⟩,⟨Z544,(R (R Z1367 u31 31) u59 59),Z2268,Z3616⟩,⟨Z706,Z1534,Z2665,Z3863⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4104 u45 45) u109 109),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1037,(R u98 Z1950 98),Z2998⟩,⟨Z400,(R Z1230 u96 96),(R u98 Z2148 98),Z3395⟩,⟨Z595,(R u32 Z1407 32),Z2371,Z3683⟩,⟨(R u111 Z757 111),(R u98 Z1736 98),(R Z2697 u114 114),(R (R Z3908 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3949,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z910 82),(R Z1794 u97 97),(R u117 Z2788 117)⟩,⟨⟨Z308,Z4137,Z308,Z308⟩,(R u18 Z1094 18),Z2019,(R (R Z3118 u123 123) u128 128)⟩,⟨(R u65 Z446 65),(R Z1282 u81 81),Z2205,Z3495⟩,⟨Z621,(R u61 Z1456 61),(R u111 Z2462 111),Z3765⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3978,(R Z165 u2 2),(R Z165 u2 2)⟩,Z961,(R u98 Z1838 98),Z2901⟩,⟨Z336,(R (R Z1151 u31 31) u55 55),Z2052,Z3196⟩,⟨Z518,(R u82 Z1329 82),Z2247,Z3560⟩,⟨Z678,(R u32 Z1501 32),Z2623,Z3828⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4047,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z997 82),(R u34 Z1922 34),(R (R Z2960 u123 123) u125 125)⟩,⟨(R Z377 u16 16),(R u32 Z1197 32),Z2093,Z3325⟩,⟨Z550,(R Z1388 u95 95),Z2275,Z3620⟩,⟨Z718,Z1546,Z2678,Z3869⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4111,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u117 Z1053 117),(R (R Z1979 u47 47) u55 55),Z3007⟩,⟨Z404,Z1235,(R u98 Z2157 98),Z3437⟩,⟨Z603,Z1418,(R Z2377 u109 109),Z3697⟩,⟨(R u111 Z765 111),Z1751,(R u117 Z2736 117),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3957,(R u65 Z115 65),(R u65 Z115 65)⟩,Z934,(R u34 Z1800 34),Z2795⟩,⟨⟨Z315,Z4154,Z315,Z315⟩,(R u82 Z1108 82),Z2026,(R Z3123 u128 128)⟩,⟨(R u65 Z452 65),(R u18 Z1290 18),(R Z2220 u123 123),Z3506⟩,⟨Z645,(R u61 Z1467 61),(R u111 Z2468 111),Z3787⟩⟩,⟨⟨⟨Z175,Z4022,Z175,Z175⟩,(R Z965 u81 81),Z1850,(R (R Z2909 u119 119) u128 128)⟩,⟨Z343,Z1156,Z2056,Z3222⟩,⟨Z525,Z1337,Z2257,Z3577⟩,⟨(R Z694 u16 16),(R u32 Z1512 32),(R (R Z2641 u119 119) u123 123),Z3832⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4055 u45 45) u109 109),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1007 82),(R u98 Z1936 98),Z2966⟩,⟨Z385,Z1211,(R (R Z2115 u97 97) u109 109),Z3335⟩,⟨Z559,(R (R Z1393 u95 95) u123 123),Z2343,Z3637⟩,⟨Z722,(R u32 Z1617 32),Z2682,Z3881⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4115,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1063,Z1985,(R Z3016 u114 114)⟩,⟨(R u1 Z411 1),Z1247,(R u98 Z2163 98),Z3452⟩,⟨Z608,Z1429,(R u127 (R u111 Z2416 111) 127),Z3719⟩,⟨Z808,Z1764,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3931,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z826 u96 96),Z1778,Z2768⟩,⟨⟨Z287,(R (R Z4124 u45 45) u109 109),Z287,Z287⟩,Z1076,(R u111 Z1999 111),(R (R Z3093 u59 59) u64 64)⟩,⟨(R u1 Z424 1),Z1267,(R (R Z2195 u47 47) u59 59),Z3464⟩,⟨Z614,(R Z1442 u96 96),(R u111 (R Z2430 u109 109) 111),Z3756⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3965,(R u65 Z126 65),(R u65 Z126 65)⟩,Z948,(R u34 Z1814 34),Z2878⟩,⟨⟨Z328,Z4163,Z328,Z328⟩,(R u82 Z1119 82),Z2041,Z3177⟩,⟨Z497,(R u18 Z1306 18),Z2229,Z3536⟩,⟨Z658,Z1490,(R u117 Z2525 117),Z3799⟩⟩,⟨⟨⟨Z186,Z4034,Z186,Z186⟩,(R u18 Z971 18),(R u117 Z1894 117),(R u61 Z2930 61)⟩,⟨Z348,(R (R Z1181 u95 95) u119 119),Z2062,(R (R Z3227 u125 125) u128 128)⟩,⟨Z541,(R (R Z1363 u31 31) u59 59),Z2265,Z3602⟩,⟨Z702,Z1525,Z2647,Z3860⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4063,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1012 82),(R u98 Z1944 98),Z2994⟩,⟨Z396,Z1224,(R u34 Z2134 34),Z3355⟩,⟨Z565,(R u32 Z1401 32),Z2368,Z3661⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u34 Z1723 34),Z2693,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3940,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1789,(R u117 Z2782 117)⟩,⟨⟨(R Z298 u66 66),(R (R Z4131 u45 45) u109 109),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1088 18),Z2013,Z3112⟩,⟨(R u65 Z440 65),Z1274,Z2200,Z3489⟩,⟨Z618,Z1447,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3762⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3972,(R u65 Z130 65),(R u65 Z130 65)⟩,Z952,(R u98 Z1829 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z332,Z4167,Z332,Z332⟩,Z1129,Z2046,(R u61 Z3185 61)⟩,⟨Z512,(R u82 Z1323 82),Z2235,Z3542⟩,⟨(R Z670 u109 109),(R Z1498 u125 125),(R (R Z2616 u55 55) u59 59),Z3817⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4041,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z983 18),(R u34 Z1911 34),Z2948⟩,⟨Z352,(R u32 Z1190 32),Z2068,Z3321⟩,⟨Z546,Z1369,Z2269,Z3617⟩,⟨Z709,Z1535,(R Z2670 u50 50),Z3864⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4105,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1048 u17 17) u53 53),Z1955,Z3001⟩,⟨Z401,(R Z1232 u96 96),(R u98 Z2151 98),Z3397⟩,⟨Z597,(R u32 Z1411 32),Z2374,Z3684⟩,⟨(R u111 Z759 111),(R u98 Z1739 98),(R Z2699 u114 114),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3950,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1795 u97 97),(R u117 Z2789 117)⟩,⟨⟨Z309,Z4138,Z309,Z309⟩,(R u18 Z1095 18),Z2020,(R (R Z3119 u123 123) u128 128)⟩,⟨(R u65 Z447 65),(R Z1285 u81 81),(R u111 Z2207 111),Z3496⟩,⟨Z630,(R u61 Z1457 61),(R u111 Z2463 111),Z3773⟩⟩,⟨⟨⟨Z172,Z3979,Z172,Z172⟩,Z962,(R u98 Z1839 98),Z2904⟩,⟨Z340,(R (R Z1153 u31 31) u55 55),Z2053,(R Z3203 u64 64)⟩,⟨Z519,(R u82 Z1331 82),Z2252,Z3561⟩,⟨Z679,(R u32 Z1502 32),Z2624,Z3829⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4048,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z998 82),(R u34 Z1923 34),(R (R Z2961 u123 123) u125 125)⟩,⟨(R Z378 u16 16),(R u32 Z1199 32),Z2100,Z3327⟩,⟨Z554,(R (R Z1389 u95 95) u123 123),Z2329,Z3632⟩,⟨Z719,(R Z1547 u96 96),Z2679,Z3872⟩⟩,⟨⟨⟨Z244,Z4112,Z244,Z244⟩,Z1057,(R (R Z1982 u47 47) u55 55),Z3010⟩,⟨Z405,Z1236,(R u98 Z2158 98),Z3439⟩,⟨Z604,Z1423,(R Z2378 u109 109),Z3701⟩,⟨(R u111 Z768 111),Z1752,(R u117 Z2745 117),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3958,(R u65 Z116 65),(R u65 Z116 65)⟩,Z935,(R u34 Z1801 34),Z2799⟩,⟨⟨Z317,Z4155,Z317,Z317⟩,(R u82 Z1109 82),Z2028,(R u63 (R u61 Z3125 61) 63)⟩,⟨Z455,(R u18 Z1293 18),Z2223,Z3517⟩,⟨Z647,(R Z1468 u31 31),(R u111 Z2470 111),Z3789⟩⟩,⟨⟨⟨Z176,(R (R Z4024 u45 45) u109 109),Z176,Z176⟩,(R Z966 u81 81),Z1852,(R (R Z2910 u119 119) u128 128)⟩,⟨Z344,(R Z1176 u95 95),Z2057,Z3223⟩,⟨Z529,Z1341,Z2258,Z3578⟩,⟨(R Z695 u16 16),(R u32 Z1513 32),(R (R Z2642 u119 119) u123 123),Z3848⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4056,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1008 82),(R u98 Z1937 98),Z2978⟩,⟨Z388,Z1212,Z2117,Z3337⟩,⟨Z560,Z1394,Z2344,Z3639⟩,⟨Z723,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2683,Z3896⟩⟩,⟨⟨⟨Z275,Z4118,Z275,Z275⟩,(R u117 Z1064 117),(R u111 Z1986 111),(R Z3017 u114 114)⟩,⟨(R u1 Z414 1),Z1251,Z2166,Z3458⟩,⟨Z609,Z1430,(R u127 (R u111 Z2418 111) 127),Z3722⟩,⟨Z814,Z1765,(R (R u117 Z2751 117) u125 125),Z3924⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
