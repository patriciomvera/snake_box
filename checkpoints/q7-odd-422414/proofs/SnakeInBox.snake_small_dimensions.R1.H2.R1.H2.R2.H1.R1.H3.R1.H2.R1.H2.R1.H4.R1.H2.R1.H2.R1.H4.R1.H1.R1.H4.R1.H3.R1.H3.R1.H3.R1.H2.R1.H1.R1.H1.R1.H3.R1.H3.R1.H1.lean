import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2501412 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 401455) (lf 12617996333166656798742) (lf 3506497)) (node (lf 1187857) (lf 136901614297257) (lf 6510338135) (lf 3187075)) (node (lf 10404368996933625331722) (lf 127008023060679) (lf 129758144512202) (lf 126458870415456)) (node (lf 7046832169) (lf 12322848423588720590862) (lf 1711436585662906428) (lf 7046832169))) (node (node (lf 11208417415) (lf 3959873587) (lf 53332287332377) (lf 3490135)) (node (lf 10403094675) (lf 846779546229620890) (lf 123709823778976) (lf 95667175669776)) (node (lf 121508719730837) (lf 15638077641) (lf 139104127393965) (lf 121508719730837)) (node (lf 32438747488267) (lf 6510223433) (lf 3293443) (lf 32438747488267))) (node (node (lf 10403029131) (lf 12416622741) (lf 120960977551514) (lf 3457383)) (node (lf 47832446984211) (lf 139100905971869) (lf 1612345298024710182) (lf 138548935098396)) (node (lf 10625756950164750401552) (lf 113813212455051) (lf 203416228479026) (lf 10625756950164750401552)) (node (lf 3288703019) (lf 120410953392339) (lf 3227941) (lf 3288703019))) (node (node (lf 918820095555379338) (lf 1515577) (lf 123709890977949) (lf 3539313)) (node (lf 1253401) (lf 630857) (lf 8121032745) (lf 126456051843126)) (node (lf 56628540203047) (lf 7315529805) (lf 66528306077753) (lf 56628540203047)) (node (lf 1433647) (lf 14295916693) (lf 3408183) (lf 1433647)))) (node (node (node (lf 9799024774) (lf 401449) (lf 118211594469526) (lf 3195205)) (node (lf 82209907429036952849055752) (lf 833265998702641304) (lf 6376054863) (lf 3416479)) (node (lf 120407060603019) (lf 127007486173319) (lf 129207784521898) (lf 128658296356966)) (node (lf 12416524455) (lf 936862535504150670) (lf 139104597410012) (lf 12416524455))) (node (node (lf 92919001325703) (lf 100067639189650) (lf 103971162662587912732344344) (lf 3490139)) (node (lf 14161207443) (lf 4094124061) (lf 1859683) (lf 85772107743256)) (node (lf 8117414157133615939724) (lf 1663051) (lf 7315726385) (lf 8117414157133615939724)) (node (lf 10994736874783114616842) (lf 123709085573321) (lf 3449251) (lf 10994736874783114616842))) (node (node (lf 11476787339) (lf 16443154581) (lf 53332555817037) (lf 3359083)) (node (lf 100615582834835) (lf 1532087) (lf 127008828350631) (lf 1687630)) (node (lf 123705863905425) (lf 129207314800843) (lf 8121131061) (lf 123705863905425)) (node (lf 7315267629) (lf 119861130461395) (lf 3162407) (lf 7315267629))) (node (node (lf 43433863553039) (lf 8120639543) (lf 121510733389981) (lf 3473779)) (node (lf 101715094462601) (lf 1745101) (lf 136904835670185) (lf 117660227125306)) (node (lf 10847144912192706764806) (lf 14832738507) (lf 1693419988130136120) (lf 10847144912192706764806)) (node (lf 1360113478899417126) (lf 1098999269653364884) (lf 3211577) (lf 1360113478899417126)))) (node (node (node (lf 4764852231) (lf 97318457409704) (lf 53332287348821) (lf 3162439)) (node (lf 7674638247921714299016) (lf 33539064422427) (lf 53332287299617) (lf 3359103)) (node (lf 837755303000948874) (lf 1035945575462789254) (lf 7315742765) (lf 138554169589866)) (node (lf 11879653513) (lf 1712209) (lf 1139544861982818492) (lf 11879653513))) (node (node (lf 900812294115631238) (lf 7852171315) (lf 12765570287955624935450) (lf 3490145)) (node (lf 86321931657363) (lf 8389107757) (lf 1917155) (lf 123155503644696)) (node (lf 2214830105) (lf 58829979639883) (lf 202317388120112) (lf 2214830105)) (node (lf 102815948431499) (lf 123709085524113) (lf 3211535) (lf 102815948431499))) (node (node (lf 13624500363) (lf 1396146674501828646) (lf 68725718605853) (lf 3244397)) (node (lf 118209782161559) (lf 4094107697) (lf 127558852591782) (lf 1884262)) (node (lf 1482921) (lf 981897982156300426) (lf 68727597867061) (lf 1482921)) (node (lf 15906218155) (lf 1744981) (lf 3309867) (lf 15906218155))) (node (node (lf 96216999387275) (lf 8120639541) (lf 139103322218701) (lf 3342709)) (node (lf 828746454143238280) (lf 56630151028807) (lf 59930565173291) (lf 128655343566906)) (node (lf 127005338427527) (lf 14027432077) (lf 16712106168) (lf 127005338427527)) (node (lf 11879702699) (lf 48934106587159) (lf 3473723) (lf 11879702699)))) (node (node (node (lf 11208302727) (lf 1466419) (lf 53332287348761) (lf 3457359)) (node (lf 1204243) (lf 1414162721943142426) (lf 12986944728738332016672) (lf 3473791)) (node (lf 1286173) (lf 7047159881) (lf 13429788191944845393964) (lf 1286173)) (node (lf 1400875) (lf 5436465225) (lf 3187075) (lf 1400875))) (node (node (lf 5033287691) (lf 12685058227) (lf 120410684874907) (lf 3342691)) (node (lf 954862087250813074) (lf 139100906021045) (lf 57731273252903) (lf 102265050841116)) (node (lf 2214797329) (lf 12175328513094859710474) (lf 7852417075) (lf 2214797329)) (node (lf 129204361715851) (lf 1728595) (lf 3277083) (lf 129204361715851))) (node (node (lf 112709673787531) (lf 12416639127) (lf 68725718556701) (lf 3408241)) (node (lf 963853893275631750) (lf 175925887434800) (lf 7047274569) (lf 102266795671606)) (node (lf 30239724216359) (lf 5436448843) (lf 136905641074869) (lf 30239724216359)) (node (lf 12684992653) (lf 7852466261) (lf 3457327) (lf 12684992653))) (node (node (lf 113811198713999) (lf 94300641405253634983526424) (lf 139103053652125) (lf 3424633)) (node (lf 50031738724379) (lf 12027736546106405347334) (lf 1630362445917274154) (lf 138552290541646)) (node (lf 1035927981128999046) (lf 1695823) (lf 2072701) (lf 1035927981128999046)) (node (lf 1450033) (lf 52232641470487) (lf 3375425) (lf 1450033))))) (node (node (node (node (lf 1138823) (lf 3288719377) (lf 12617996332616565440534) (lf 3522881)) (node (lf 44532435656719) (lf 136901614297241) (lf 6510338127) (lf 3219847)) (node (lf 102814874558611) (lf 118210990497927) (lf 129758144512170) (lf 128657893703776)) (node (lf 7046897705) (lf 114912858300615) (lf 1711436585126035516) (lf 7046897705))) (node (node (lf 13355901063) (lf 3691405331) (lf 66526963769417) (lf 3211609)) (node (lf 14161191059) (lf 1548349) (lf 15101296800) (lf 100065222246416)) (node (lf 6936696433977169445004) (lf 14027399305) (lf 138554371817676) (lf 6936696433977169445004)) (node (lf 58827831894059) (lf 6510223377) (lf 3326211) (lf 58827831894059))) (node (node (lf 11476770955) (lf 16443187381) (lf 120410617757850) (lf 3539303)) (node (lf 47832446984199) (lf 139100905906333) (lf 128108608643271) (lf 1425454)) (node (lf 88521223381137) (lf 129207314784459) (lf 2007157) (lf 88521223381137)) (node (lf 4094009387) (lf 118211795902611) (lf 3260709) (lf 4094009387))) (node (node (lf 918828891648401546) (lf 3825655861) (lf 139103053766869) (lf 3359091)) (node (lf 48932092846089) (lf 178126521466952) (lf 13282196222757367775272) (lf 128655075131446)) (node (lf 56628003266567) (lf 7315628109) (lf 66527500640313) (lf 56628003266567)) (node (lf 26941189349415) (lf 16443482325) (lf 3424567) (lf 26941189349415)))) (node (node (node (lf 1105927) (lf 401425) (lf 14430126230) (lf 3227973)) (node (lf 114910844690577) (lf 1116994424628740264) (lf 1843297) (lf 3441021)) (node (lf 120409073885339) (lf 127008023044231) (lf 1941613) (lf 136354877866086)) (node (lf 11342766217) (lf 114363102478478) (lf 139104597409980) (lf 11342766217))) (node (node (lf 110511187370119) (lf 102266662445202) (lf 1794139) (lf 3318163)) (node (lf 14161240211) (lf 8389107771) (lf 7181492323) (lf 1245208)) (node (lf 8117414155484147122316) (lf 50033081294923) (lf 7315529777) (lf 8117414155484147122316)) (node (lf 10994736881380184383498) (lf 114912858284177) (lf 3482023) (lf 10994736881380184383498))) (node (node (lf 13624270987) (lf 1499191) (lf 68725987057755) (lf 3391851)) (node (lf 118207768879251) (lf 1532079) (lf 127558852821190) (lf 1753174)) (node (lf 88521156264080) (lf 120410416439435) (lf 8389566549) (lf 88521156264080)) (node (lf 7315365933) (lf 117661972979858) (lf 3211559) (lf 7315365933))) (node (node (lf 43433863536651) (lf 66524279136297) (lf 139103053766813) (lf 3506547)) (node (lf 6789122479188201341064) (lf 14228750536) (lf 128108541313192) (lf 119859250413626)) (node (lf 127005338443943) (lf 15906480331) (lf 1693419987324829752) (lf 127005338443943)) (node (lf 1360113478899417102) (lf 1761367) (lf 3359035) (lf 1360113478899417102)))) (node (node (node (lf 2617434119) (lf 97318457409680) (lf 66526426882133) (lf 3211591)) (node (lf 7674638256168252850316) (lf 1414163272303001642) (lf 12986944728738600517712) (lf 3383707)) (node (lf 981886983818403986) (lf 1646665) (lf 68726792478765) (lf 138555109113976)) (node (lf 15637815465) (lf 53331750412365) (lf 1139544861982818492) (lf 15637815465))) (node (node (lf 1138699) (lf 4094107701) (lf 12765570287405265141786) (lf 3514795)) (node (lf 117108257235091) (lf 8389107741) (lf 1892455) (lf 126454038577176)) (node (lf 2214830097) (lf 50033081278475) (lf 202317387923504) (lf 2214830097)) (node (lf 129205167038635) (lf 1008921229322191048) (lf 3490065) (lf 129205167038635))) (node (node (lf 7453250302387237781643) (lf 1396146674501828630) (lf 68725987057749) (lf 3342701)) (node (lf 118209782145171) (lf 4094107681) (lf 127008761233574) (lf 1917034)) (node (lf 1482925) (lf 1053955576194228362) (lf 13724936103172250435636) (lf 1482925)) (node (lf 12685025453) (lf 5973385299) (lf 3359023) (lf 12685025453))) (node (node (lf 113809185431691) (lf 3825541145) (lf 123709890863261) (lf 3252619)) (node (lf 828750302635278472) (lf 56630687948871) (lf 59930564976683) (lf 136351925076026)) (node (lf 127005875298439) (lf 15906611405) (lf 136905574121656) (lf 127005875298439)) (node (lf 11745452199) (lf 52232775721031) (lf 3522875) (lf 11745452199)))) (node (node (node (lf 10134610055) (lf 3691421747) (lf 66526426882121) (lf 3490127)) (node (lf 3422740499) (lf 12685107371) (lf 12986944727638820388896) (lf 3506559)) (node (lf 103914654638235) (lf 14027399367) (lf 139104127639757) (lf 103914654638235)) (node (lf 32438747504683) (lf 6510223439) (lf 3195139) (lf 32438747504683))) (node (node (lf 2885902347) (lf 12148170901) (lf 120960977617098) (lf 3359079)) (node (lf 954862087519248530) (lf 103916399599773) (lf 1612345848116297798) (lf 119857237147676)) (node (lf 53328528744465) (lf 12175328519691929477130) (lf 203417436569682) (lf 53328528744465)) (node (lf 129205167022219) (lf 5839167571) (lf 3293473) (lf 129205167022219))) (node (node (lf 95118293049483) (lf 101717107859607) (lf 123709890978005) (lf 3441009)) (node (lf 963870386017198226) (lf 175925887434784) (lf 7047274537) (lf 117659958689846)) (node (lf 56628003282983) (lf 6241755211) (lf 136355885252788) (lf 56628003282983)) (node (lf 15906349229) (lf 7852499029) (lf 3506479) (lf 15906349229))) (node (node (lf 113811198697611) (lf 101717107974297) (lf 8265136760400524181660) (lf 3449251)) (node (lf 50031738707987) (lf 118211393167559) (lf 1630361895557480490) (lf 126458199326806)) (node (lf 1384489) (lf 43435743043599) (lf 68727329366077) (lf 1384489)) (node (lf 3288719405) (lf 47834326425623) (lf 3408193) (lf 3288719405))))) (node (node (node (node (lf 1204359) (lf 401453) (lf 118211661586583) (lf 3547567)) (node (lf 44533509529617) (lf 136901614280857) (lf 6376087639) (lf 3375485)) (node (lf 120407060603027) (lf 127008023109831) (lf 129758144315562) (lf 136354475212896)) (node (lf 7046766601) (lf 114912858267791) (lf 139104664527069) (lf 7046766601))) (node (node (lf 13356032135) (lf 3959840787) (lf 53332287234073) (lf 3359067)) (node (lf 10403111059) (lf 4094124085) (lf 123709823778976) (lf 102264245534736)) (node (lf 8117288054694580748428) (lf 15638012041) (lf 130307833036972) (lf 8117288054694580748428)) (node (lf 58827026554891) (lf 123709085573325) (lf 3350935) (lf 58827026554891))) (node (node (lf 13624254603) (lf 12685058197) (lf 1810525) (lf 3309929)) (node (lf 10256632912558071889926) (lf 851282596235411612) (lf 128108608643239) (lf 1490998)) (node (lf 123705863938201) (lf 120410282221707) (lf 8389599349) (lf 123705863938201)) (node (lf 7315234859) (lf 120410819158163) (lf 3309861) (lf 7315234859))) (node (node (lf 918828892453707914) (lf 3825655849) (lf 121510733455517) (lf 3391859)) (node (lf 84122774184073) (lf 1679561) (lf 136904835915977) (lf 136351656640566)) (node (lf 56628540137479) (lf 6241755149) (lf 1693419988130267224) (lf 56628540137479)) (node (lf 26941189349391) (lf 14832803989) (lf 3473719) (lf 26941189349391)))) (node (node (node (lf 1543626759) (lf 97318524526737) (lf 14430027926) (lf 3293509)) (node (lf 6493974569610265067656) (lf 1531963) (lf 53332555800609) (lf 3473789)) (node (lf 120409073868947) (lf 963883583378350214) (lf 8389501035) (lf 138553901154406)) (node (lf 15637749927) (lf 114363102445710) (lf 139104597278908) (lf 15637749927))) (node (node (lf 92919001391241) (lf 1482805) (lf 12765570287955625001034) (lf 3375457)) (node (lf 14161436819) (lf 68723570860061) (lf 194620672491619) (lf 100065759117336)) (node (lf 8117414157133615890572) (lf 58829174317131) (lf 7047094321) (lf 8117414157133615890572)) (node (lf 96218878664843) (lf 123709085573265) (lf 3547567) (lf 96218878664843))) (node (node (lf 11476885643) (lf 31339772796967) (lf 53332555816989) (lf 3441003)) (node (lf 100615582834823) (lf 1499311) (lf 127558852821158) (lf 1785946)) (node (lf 160532187676712) (lf 129206509461643) (lf 8389566517) (lf 160532187676712)) (node (lf 11879686315) (lf 119860996235410) (lf 3162411) (lf 11879686315))) (node (node (lf 43433863536647) (lf 66524279136281) (lf 139103322218709) (lf 3539315)) (node (lf 720660063086346376) (lf 1630279) (lf 136355079848104) (lf 123157785346106)) (node (lf 100616656707719) (lf 14832771277) (lf 16712106216) (lf 100616656707719)) (node (lf 1360113478899384334) (lf 52232775721043) (lf 3391803) (lf 1360113478899384334)))) (node (node (node (lf 4764917767) (lf 97318457376912) (lf 53332287348809) (lf 3162443)) (node (lf 7674638256168252850312) (lf 1414163272303001626) (lf 12986944728738600517664) (lf 3408255)) (node (lf 981886983818403978) (lf 5973352521) (lf 8389501005) (lf 981886983818403978)) (node (lf 12416524425) (lf 5436465229) (lf 3129438) (lf 12416524425))) (node (node (lf 1812062219) (lf 7852204085) (lf 121510733439179) (lf 3162467)) (node (lf 99516339658901) (lf 95509714816837451367415836) (lf 57731273482311) (lf 136349643374616)) (node (lf 53328528777233) (lf 58829174300683) (lf 202317119488048) (lf 53328528777233)) (node (lf 102816082649227) (lf 941365585509941392) (lf 3277079) (lf 102816082649227))) (node (node (lf 86321394720907) (lf 1396146674501730326) (lf 68725987057741) (lf 3285391)) (node (lf 118209782145159) (lf 4094042145) (lf 1908841) (lf 2031736)) (node (lf 12081004712) (lf 1053962173263995018) (lf 139104933028053) (lf 12081004712)) (node (lf 11879686285) (lf 6241820755) (lf 3408175) (lf 11879686285))) (node (node (lf 96216999387271) (lf 8120639529) (lf 139103322218653) (lf 3375481)) (node (lf 828750302635262088) (lf 47834057990151) (lf 1630362445917470794) (lf 138550948364346)) (node (lf 819750800968704134) (lf 15906480269) (lf 16712007864) (lf 819750800968704134)) (node (lf 11745452175) (lf 52232775720983) (lf 3277117) (lf 11745452175)))) (node (node (node (lf 11208351879) (lf 3959857203) (lf 66526426882073) (lf 3359063)) (node (lf 5570224147) (lf 12685107355) (lf 123709890896033) (lf 3539327)) (node (lf 103914386186389) (lf 15638012103) (lf 139104127639725) (lf 103914386186389)) (node (lf 58827026571307) (lf 5436465169) (lf 3227907) (lf 58827026571307))) (node (node (lf 5033385995) (lf 16443154611) (lf 990912328639266970) (lf 3408231)) (node (lf 1237015) (lf 139100906021037) (lf 1612345848116297766) (lf 123155772080156)) (node (lf 6509830169) (lf 120410416455883) (lf 203417436569650) (lf 6509830169)) (node (lf 837765199746654346) (lf 6107619411) (lf 3178789) (lf 837765199746654346))) (node (node (lf 95118293082253) (lf 12282290327) (lf 123709890977997) (lf 3457393)) (node (lf 963870386017198214) (lf 175925887369248) (lf 66527500754985) (lf 119858981978166)) (node (lf 56628540153895) (lf 7315497035) (lf 138554908508340) (lf 56628540153895)) (node (lf 15906218125) (lf 14832804051) (lf 3522863) (lf 15906218125))) (node (node (lf 113811198697607) (lf 136901614297269) (lf 9298167940976408625308) (lf 3473785)) (node (lf 50031738707979) (lf 127007486189767) (lf 130307900334283) (lf 138552827412566)) (node (lf 3825541159) (lf 12322848423588720623686) (lf 1711436585663037532) (lf 3825541159)) (node (lf 3288719401) (lf 12617996333166656897094) (lf 3440961) (lf 3288719401))))) (node (node (node (node (lf 1204363) (lf 3288702993) (lf 14430126278) (lf 3178821)) (node (lf 82209907429036952849072136) (lf 136901614182553) (lf 6376087631) (lf 3391869)) (node (lf 102814874558603) (lf 118211393151111) (lf 1062978719843958954) (lf 138553498501216)) (node (lf 11879653543) (lf 114363102478534) (lf 139104664395965) (lf 11879653543))) (node (node (lf 84122371432583) (lf 102816485367955) (lf 66526963769369) (lf 3391835)) (node (lf 12013723795) (lf 4094124077) (lf 15101198496) (lf 126453501706256)) (node (lf 8117414157133615939732) (lf 1044949476249747592) (lf 138554371571884) (lf 8117414157133615939732)) (node (lf 58827831861259) (lf 114912858316945) (lf 3416479) (lf 58827831861259))) (node (node (lf 10403045515) (lf 16443220149) (lf 53332555817045) (lf 3342697)) (node (lf 10256777027746147745798) (lf 1135011022429913260) (lf 128108608413863) (lf 1523770)) (node (lf 123705863938193) (lf 129206375243915) (lf 8121131093) (lf 123705863938193)) (node (lf 4094042157) (lf 120410953375891) (lf 3326245) (lf 4094042157))) (node (node (lf 1171471) (lf 3825655833) (lf 139103053766861) (lf 3424627)) (node (lf 101715631349911) (lf 1745097) (lf 136904835915945) (lf 113262180548666)) (node (lf 10847144907794660253702) (lf 14027432139) (lf 1693419988130267192) (lf 10847144907794660253702)) (node (lf 25841409253391) (lf 16443416725) (lf 3522871) (lf 25841409253391)))) (node (node (node (lf 2617368583) (lf 97318524493969) (lf 118211594469526) (lf 3342661)) (node (lf 7674566190327676371080) (lf 33539064487979) (lf 53332555735073) (lf 3539325)) (node (lf 120409073868939) (lf 1035941177416278150) (lf 7315742797) (lf 136355146301546)) (node (lf 12416589993) (lf 113813011087502) (lf 139104060407996) (lf 12416589993))) (node (node (lf 110511187435657) (lf 3825639475) (lf 12765570287955625000986) (lf 3473761)) (node (lf 7748434236364146507923) (lf 8389107765) (lf 1884387) (lf 102264782405656)) (node (lf 1318945) (lf 58829979623499) (lf 202317388120144) (lf 1318945)) (node (lf 129204361732267) (lf 123709085556881) (lf 3383707) (lf 129204361732267))) (node (node (lf 13624369291) (lf 31339772698647) (lf 68725718605909) (lf 3457387)) (node (lf 118207768879239) (lf 12483739822) (lf 1044962122311188646) (lf 1835104)) (node (lf 1417385) (lf 129207314768011) (lf 68727597867093) (lf 1417385)) (node (lf 12684992683) (lf 119861130453138) (lf 3244331) (lf 12684992683))) (node (node (lf 9961593089371192508422) (lf 3825639449) (lf 123709890928797) (lf 3277173)) (node (lf 828750302635278484) (lf 47834058006599) (lf 1925227) (lf 126456320278586)) (node (lf 127005875314855) (lf 15906513101) (lf 136905574121656) (lf 127005875314855)) (node (lf 1360112928808026126) (lf 48934106587207) (lf 3440955) (lf 1360112928808026126)))) (node (node (node (lf 10134560903) (lf 97318323159184) (lf 66526963769431) (lf 3359055)) (node (lf 7674638256168252833928) (lf 1414163272302936090) (lf 12986944728738600452128) (lf 3441023)) (node (lf 981886983751221386) (lf 7047094345) (lf 8389500973) (lf 981886983751221386)) (node (lf 15637881001) (lf 53331750412361) (lf 3162371) (lf 15637881001))) (node (node (lf 2885804043) (lf 7852236853) (lf 121510733439131) (lf 3309923)) (node (lf 117108525703317) (lf 103916399665309) (lf 57731273482279) (lf 1277980)) (node (lf 6509830173) (lf 58829979607051) (lf 7852548147) (lf 6509830173)) (node (lf 129205167055019) (lf 1008921229187940496) (lf 3244315) (lf 129205167055019))) (node (node (lf 95117487743115) (lf 1396146124410372118) (lf 68725987057693) (lf 3375473)) (node (lf 819738705199775878) (lf 3825606689) (lf 8121032807) (lf 2064508)) (node (lf 1368103) (lf 1679437) (lf 139104933028021) (lf 1368103)) (node (lf 15906250925) (lf 7852433491) (lf 3440943) (lf 15906250925))) (node (node (lf 113809185431687) (lf 8120639513) (lf 139103053717661) (lf 3408249)) (node (lf 1269787) (lf 56630687883271) (lf 1630362445917470762) (lf 126457662455886)) (node (lf 1035923583082487942) (lf 8707854109071898132620) (lf 136905574121656) (lf 1035923583082487942)) (node (lf 792729753094504590) (lf 48934106488855) (lf 3350935) (lf 792729753094504590)))) (node (node (node (lf 13355835527) (lf 32439284424723) (lf 66526963769429) (lf 3424599)) (node (lf 5570256915) (lf 12550758555) (lf 15101296848) (lf 1179664)) (node (lf 121506572181645) (lf 13490512009) (lf 130307900154029) (lf 121506572181645)) (node (lf 58827831877675) (lf 6510223437) (lf 3260675) (lf 58827831877675))) (node (node (lf 9597722763) (lf 12685090997) (lf 120960977617050) (lf 3424615)) (node (lf 47832447000599) (lf 139100906021021) (lf 1612345848116068390) (lf 126454307012636)) (node (lf 6509830161) (lf 129206509478091) (lf 203417436438578) (lf 6509830161)) (node (lf 1417261) (lf 5839151123) (lf 3195173) (lf 1417261))) (node (node (lf 112710479126669) (lf 828762948696850582) (lf 139103322218715) (lf 3482023)) (node (lf 963870385950048390) (lf 175925618933792) (lf 8121032777) (lf 123157516910646)) (node (lf 30239724199943) (lf 6241787981) (lf 2039929) (lf 30239724199943)) (node (lf 8707709976289488486540) (lf 16443416787) (lf 3359031) (lf 8707709976289488486540))) (node (node (lf 783705509597364358) (lf 101717107875993) (lf 6510338139) (lf 3539321)) (node (lf 10404224881745549475850) (lf 113812943986823) (lf 129207851638955) (lf 126458467762266)) (node (lf 3825606697) (lf 12322848423588720623630) (lf 1711436585663037500) (lf 3825606697)) (node (lf 3288719377) (lf 12617996333166656897046) (lf 3473729) (lf 3288719377))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a8610582010d41 0x1c561cd848306f9 0x1c5e1c7831b0715 0x14d238cc2ed080d) (w 0x1a4c31d471b8d42 0x1c0426b87048e3b 0x1c8634985f88e3f 0xe2a391c04900fd)) (q (w 0x180a392c079074e 0x19ec33c46038b5a 0x196a394c5fd0e4f 0xb7a33cc6790cf6) (w 0x1a4c2e9472b8416 0x1cbe26b85648e5b 0x1cc62d786910b29 0x1a42399c6930ce9))) (q (q (w 0x165431687358d26 0x17aa39cc4990e6f 0xe8c34f45eb8d26 0x1cf62d586408e77) (w 0x1cd433a473f8982 0x174a3a0c5950e6b 0x1ccc2ef45d38e42 0x1d0e1a4843a8e67)) (q (w 0xe323a2c18d09d9 0x1a4c32b47478036 0xbaa3a5c6910e93 0x19423a6c3a70756) (w 0x14642e0874f8ce6 0x14643a7860a8ea3 0x18cc2d9460b85c6 0x1d3e0b081e88b67)))) (q (q (q (w 0xb7a3a9c72d0cad 0x1a6c2ca47558402 0x1d66067840c8eaf 0x1b3238dc4d70e35) (w 0x7aa3adc6cf08fe 0x1b0c363875d8346 0x1d862b185348ebf 0x18b432b82df0932)) (q (w 0x9a412847638bf2 0x1d9e15582d88ecb 0x18ea3b4c31b0819 0x175c0f6463b8e92) (w 0x1dae2d786848baf 0x1804318c6330c61 0x186632f86188c03 0x178a30dc6330c35))) (q (q (w 0x1a242fd45a98b52 0x121436645e38d0e 0x18b434986248edb 0x17b634485ec8c4b) (w 0x171c17185a50c1d 0x1dc61d482ea8edf 0x128c253847108da 0x1dd618283868ee7)) (q (w 0x16523b8c45d0ee1 0x11b417546978d2e 0xcf4220446d88e2 0x16ac2ec477788ce) (w 0x45400381128ef3 0x4561d282ea8227 0x1dee36484890d95 0x17e42efc6930bbd))))) (q (q (q (q (w 0x187a3bfc2550efb 0x1a4c30e461f8cf6 0x19823c0c6750c3b 0x1a623c1c5350b5a) (w 0x7b42ca85d90cbe 0x1e162d685dc8bb3 0x1b923c3c46705d5 0x1b6e36f86db082e)) (q (w 0x1a1a30ec61d0c59 0x9a438247898d12 0x1a0c2df46df8dbe 0xb8a2f4c14d0bd2) (w 0x16942e3478b8c0e 0x199429f45a5829a 0xd2c22045c78b4e 0x1e3e24086ce8f1b))) (q (q (w 0x14123c8c3c70815 0x1d440a64793836e 0x1e5611082948ea3 0x2ea313c6890c4d) (w 0x48612283e50242 0xe341c3804b00fd 0xf963b686ca848b 0x1b023b6c34b0875)) (q (w 0x1a42360c2ab0552 0x1a462ca82dd0e42 0x1afe37782a90d7d 0x14d2390c4d7097d) (w 0x17a413c47978c76 0x17a63c786ca84f3 0x1c0a3c7c4ab0da5 0xf0c20547998956)))) (q (q (q (w 0x1e7611e822a8f37 0x197234dc6330d35 0x1414258479f8b56 0x76c28247a1809e) (w 0xdbc29347a3839e 0xb9c17483b68f4b 0x1ea634986488f4f 0xc241c647ab8cea)) (q (w 0xab40d182968f5b 0x1ec60ff82de8f5f 0x17bc333c67b0ccd 0x1ece1b383548bdf) (w 0x10e02180490119 0x192629887490c91 0x1602349c6930cc5 0x178c16d47b58a8a))) (q (q (w 0x58437f47b78b02 0x1ea434246dd8dba 0x1a4c32b47b989ea 0x199434485e08f77) (w 0x1dae3b586628f7b 0x15aa3dfc197064d 0x1e2433b47c18cea 0x165a3e1c5670afa)) (q (w 0x42de87c58d02 0x6740d287c7829a 0x1f262a38568834b 0x19923e5c5450da9) (w 0x1ef412947cd8d12 0xfd412947cf8a7a 0x169c33a85e10ad2 0xfd633186650b5e)))))) (q (q (q (q (q (w 0xfb412987330ad1 0xfb61fa853f07f2 0x1b5a0f7c1a303dd 0x174c16e43f58f96) (w 0x165c00043f983d6 0xc6c18845978b32 0x169e011838c8b33 0xe2a2d7c5450a7d)) (q (w 0x17522ccc38f0b32 0x88412945d38d12 0x99c13486b48cc7 0x16b62d685f28ccb) (w 0x115e22b82ad0b01 0x17922f9c1610981 0x13c28447338b56 0xd241c747cb809a))) (q (q (w 0x1f4e3de853e8fa3 0x1f56024804b0a11 0xb7a3ebc54507d9 0x80c29a47d984d2) (w 0x1d2430b47db8746 0x16ae2d585fe8c2f 0x1d2636784830d91 0x16223eec75b0692)) (q (w 0x16ac32e47df8a86 0x163232ec2df0b57 0x1e1a3f0c5430546 0x1f8e21d878788c6) (w 0x1f7a193c4d5064d 0x10fa3f2c53b0a16 0x197c327410d821a 0x16222f8c5f10c9f)))) (q (q (q (w 0x190232fc58f048e 0x142c2c446418e66 0x1f9e344864a8e67 0x17c614b85f109ed) (w 0x163a3f4c3df0795 0x16b414947eb8a16 0x1d4e3a981ea8fdb 0x133a3f7c2030fb6)) (q (w 0x174c32544cf82ae 0x185634086148ba7 0x129c325c45b0ee1 0xd2422147718946) (w 0x1fce2aa858c8fe3 0x10323fac50d0b05 0xe0c20647f785f6 0x102c17583dd093e))) (q (q (w 0x143429947f98fee 0x18fe33d863e8ff7 0x110233dc305071d 0x11c1c547fd88ba) (w 0x200622e82ea8fff 0xe1a401c45d0875 0x294205480585f6 0x85e0a98216900f)) (q (w 0xbaa404c307081d 0x90c2ae480b87ba 0x2002406c56d0aea 0x53c109480188b6) (w 0xe0c2034213842a 0x1f963f284f4842b 0x203e25f864104a9 0x204626a85430ad9))))) (q (q (q (q (w 0xf32409c4d50ae9 0x65c275481587ba 0x12fa40bc56d0ae2 0x110a40cc5350c76) (w 0x1ee42c1481b869e 0x4561d481148f73 0x140428481d10f49 0x207e3bc81ea903b)) (q (w 0x181a2eec7830bb9 0x181e17180010f8a 0x135c0b087970979 0x102c1ee84a28f07) (w 0x1f1605583cc8f2f 0x128a410c1a30be1 0x532411c4a706da 0xd0c22048258ede))) (q (q (w 0xd241c3482788ce 0x20ae22f858c9053 0x20b62b681970ae1 0x1df6129877d05bd) (w 0x15a2417c4c9095d 0x151439ac5950e6a 0x125639b84949063 0x10b4419c6270d29)) (q (w 0x11fc22588358b2a 0xcac1998606906f 0xc8418d84d08657 0x20e60ed85888667) (w 0x10fc21d804f06a5 0x128c0a383b486a7 0x20ee17482e7093e 0x126241ec50d09e9)))) (q (q (q (w 0x103a200c4010c3a 0x13c3ff483f860a 0x210628d85008fff 0xe842974843867e) (w 0xf643b7484589b2 0xe6c297476f829a 0x212602a8052908f 0x5da1cbc3970931)) (q (w 0x1a6c310484b830e 0x1a542ca469b8b2a 0x1a1c3448694909b 0x183c17146878b2a) (w 0x1a26342857e8c1f 0x12ea2f1c5e30b05 0x188231dc52f0c76 0x16b434e46218c66))) (q (q (w 0x213e2ca82990d2b 0x1a742f3c6050bcd 0x102a302c59504a6 0xe1a428c4070046) (w 0xe3a429c38b003e 0x202640483070036 0x95a42ac2ad0529 0xc3c20348578bce)) (q (w 0x214c188485990a2 0xe6c299485b870e 0x1d063a0872e90bb 0xdcc42fc36f093d) (w 0x1d2e3a5859490c3 0x15d2431c4d70975 0x219627384cd0312 0x132c26680250619))))))) (q (q (q (q (q (q (w 0x21a618484d290cf 0x1d16265874509a5 0x200a435c01d0719 0x183417148038686) (w 0x7260e4860a8c1b 0x110a314c6330c51 0x1a542ca4633821e 0x21b626a84ba8d2b)) (q (w 0xd42437c0b707d1 0xd46281850100a2 0x10ba34ac6950529 0x1c52419c5951066) (w 0xc14203487185e6 0x21d613382de90e7 0x20ea3cdc0cb0f35 0x1204200483b88de))) (q (q (w 0x16862d080008803 0x22d1c5a30001 0x1674000459b8b36 0x62cf80008b3b) (w 0x5322cfc5bd0299 0x17040a645bd8b7e 0x17062e1814c8b7f 0xb8a0a6c5c50299)) (q (w 0x1a742ca42e38c12 0x165634c85948b87 0x18422e2c6810c69 0x1a042e446098d02) (w 0x173634085cc8b93 0x16f22cdc6830b35 0x1a0c17145bd8d06 0x1676339859c85c7)))) (q (q (q (w 0x22dfc6730b7d 0x19542e040018caa 0x16ee31585ba8b83 0x18322d0c62b0b41) (w 0x17dc2d1460d8c56 0x17de02687a08b47 0x159a308c0f910a9 0x19d4298857f05a2)) (q (w 0x2134398879f0f12 0x640bb462b8b2a 0x195615482da8c6b 0x17e218ac3151049) (w 0x1d2c29946738e62 0x1a0e2d585328d03 0x94a34cc33d10b5 0x12c1aa469d8bce))) (q (q (w 0x21561c683870f43 0x216e2c681db0a49 0x169243bc6a10a65 0xbbc30348798562) (w 0x16ac16e487b85ea 0x1a0c16e487d8556 0x21fe33982de8d07 0x1ca616f87290ad5)) (q (w 0x1354440c15709a1 0x22160cf88249107 0x10ea340c50d0d01 0x1a1c2c0488786ce) (w 0x222e30182da9113 0x159a446c67305b5 0x14e4217426d84da 0x1632308c5810c22))))) (q (q (q (q (w 0x744293488f87be 0x224e28085091123 0x101c4398383095e 0x225e05f83fe912b) (w 0xbd617a82ef0655 0x12a444cc5430a75 0x191630686449137 0x20f244ec3490881)) (q (w 0x1514255872f0f56 0x227e05280088f57 0x10e43ff88530011 0x228e1c884a49143) (w 0x2092452c0cf0011 0x14ba453c5170a2a 0x216c2c448a98e96 0x1102455c55510b7))) (q (q (w 0x1622456c32901ee 0xca421d48af8aaa 0xd2444948b18772 0x22ce2a185709127) (w 0x3e430848b584c2 0x16ac29a445188a2 0x91c2ad461185be 0x20d245bc5890b1e)) (q (w 0x11e417548358662 0x12a42a048b988ee 0x22f63c4857c9177 0x101a45fc50d0af9) (w 0xf32460c2ed0772 0x230e20684070152 0x132a462c2e70602 0xc2c3ac48c78602)))) (q (q (q (w 0x232e068840c9193 0x23361af835b06f9 0xdf401c800d0b45 0x9d40a648cf8702) (w 0x234e160815491a3 0xf1c46ac1090011 0xcea46bc43b0882 0xcee1c0837d0072)) (q (w 0x72246cc3c70011 0x135c297853506c6 0xd8c1ad84f48393 0x191e2d2864691b7) (w 0x110245fc545117d 0x133246ec10f069e 0x163a46fc4d3063a 0xc2c20648e1853a))) (q (q (w 0x239618182ea91c7 0x22473c5f905bd 0xf2a474c0cf0196 0x200c475c4410156) (w 0x23b6174845d0686 0x23be10482750ecd 0x1a42278c4f10525 0xbcc1fe48f18556)) (q (w 0x9d410482d891e7 0x16042a8854f114e 0xc6c461454f8b06 0xee429f48f585ce) (w 0xdbc17488b691ef 0x217e42f88b691f3 0x23ee1ce820b0a69 0xbaa3f0c7e105b5)))))) (q (q (q (q (q (w 0x224247ec46908ca 0x2246280850906e6 0x6a247fc5430add 0x125a0d4c5bf0b9e) (w 0x18543c545cf8e6e 0x1914271433b8676 0x1cde01281748c8b 0x11041dc83290fc9)) (q (w 0x1cdc26547e5887e 0xc042064737899a 0xb6c13085709203 0x24161cd84969207) (w 0x6f2483c2610add 0x1404284851f009a 0x242e27284ca9213 0x238a463c4e5118d))) (q (q (w 0xf1c203490d81aa 0x114c2088492921f 0x244e1f1880c9223 0x10ea44dc89b0ad9) (w 0x1e8c2c748eb91d6 0xaac16d47a38a3a 0x245e15582dc922b 0x15ba48cc3df06a5)) (q (w 0x21022b7c55704fa 0xae42c648418686 0x146c470491b8aae 0xc844064827904e) (w 0x12bc283491d85ce 0x1a5c333853a923f 0x248e26a84ca9243 0x163a492c2470ab9)))) (q (q (q (w 0x15d2493c51d0586 0xb407942818502 0x1402495c2871253 0xda424f492d895e) (w 0x21f429a492f86ce 0x13ac0a8855c90fb 0x12a42814931902e 0x141e19485069267)) (q (w 0x24d616082c302a9 0x1a6e34d83bd11e5 0x23ce1b9836b0875 0x15c249bc36d05d5) (w 0x17404649398506 0x114615684509277 0x224c44882e911d5 0x24fe18284ca927b))) (q (q (w 0x23aa4a0c329070d 0x7440de4943867a 0x15662ac8570928b 0x1d1e18387470819) (w 0xbac4a3c555102d 0x251e17389469293 0x224a5c073071d 0x253e03b894d80e6)) (q (w 0xce63c586150671 0x18561f183df0e85 0x169244bc419112d 0x22ac17549518412) (w 0x254e17489429157 0x255e3c389559156 0x22be3c388af05d5 0x110249ec3491279))))) (q (q (q (q (w 0x5417c495991fa 0x22da17cc3ff07fa 0x230a4adc2eb0a36 0xe2a4aec2e705f6) (w 0xd34284895f8092 0x258e17e838692c3 0x1d0c22080ab1141 0xf0443948a18692)) (q (w 0x2ce05980ae92cb 0x2542207c3b9081d 0x57425e4951840a 0x9342b3415d89ba) (w 0x259e194838a89bb 0xe2a4b4c31d070d 0xcfc1c3496b869a 0x1dd43d0838c92db))) (q (q (w 0xda440547a1860a 0x25be10c85409017 0x21a20d3c1a709f5 0xc24268486982e6) (w 0x2a4439497182e6 0x13424b9c305081a 0x29441f4187830e 0x108c0e4483f8156)) (q (w 0x25de12d857092eb 0x15d24bcc2a305b9 0x242a4bdc4e7050e 0xdbc175490b85fa) (w 0x25fe0e185a492fb 0x12642b5852d05bd 0x1cc431887270bf2 0xe324c0c7570d2e)))) (q (q (q (w 0xef41ff42ff85fe 0x26161de83fc9307 0x250a4c3c115093d 0x10d4203494388ba) (w 0x262e17d83871313 0x15c24adc46d12b5 0x16b414b498d8aae 0x264607c842e931f)) (q (w 0x2236fc6df0acd 0x265601089938152 0x6aa4cbc3070819 0x1b924ccc59f0b9a) (w 0xe9c1aa46e584ee 0xab42c14355871e 0x137c27088a69337 0x16ae2d587fa933b))) (q (q (w 0x7ee0fd81fd0b3d 0x11ce239846f05d5 0x11dc3f9499f893e 0x1c9619f872488ef) (w 0xe3a3f9c4af0a11 0xdbc28249a180f6 0x269611c858c9347 0x269e22080ab0875)) (q (w 0x1292160c2c10b19 0x135c39449a9875a 0x26ae0c681788e53 0x1a724d6c3c7100d) (w 0x12c4269469d817a 0x14140cc87ee935f 0xbac25884d506de 0x134c268869f0d86)))))))) (q (q (q (q (q (q (q (w 0x1dc03e83c10ed2 0x24404801b003a 0xc141c78067008e 0x1d242f4883f0eea) (w 0x1da44be47ef8eb6 0x1b1241fc8290a02 0x1f7c36b49b18592 0x198433687fb0a76)) (q (w 0x26d609a86b69367 0x26de3a489970bd1 0x163c2d682a3052d 0x7e40fb49b39366) (w 0x1fec36181571373 0x1c743cf87af0982 0x1a14346878f0bd6 0xab444a86d30fea))) (q (q (w 0xe14087804d0d8e 0x1adc368800905da 0x29420388510dae 0x1e1c47e80f70fde) (w 0x1b3c21d8443088a 0xbac1e0840b0722 0x8542f487490eb6 0x17a417583c10e92)) (q (w 0x1d241d383ab0eb6 0x1a361568820870b 0x22623d7c4af1121 0xa8c326858d0cce) (w 0x1a342f884f70dae 0x1b1c35b850b0346 0x10dc087810906ee 0xe2a1bbc3b901ee)))) (q (q (q (w 0x17c61c2874900e6 0x193618380770711 0x201c346c4430eb5 0x20862f4875b078e) (w 0x193441085f10011 0x17c61c287490bd2 0x193618380770719 0x7b2410c787087d)) (q (w 0x354004489582ae 0x101a44cc5e901a6 0x17a43a489bb85f6 0x1f9c3e687e4937b) (w 0x26fe32680088fcb 0xe142f489bd078e 0x17c43a4875b0696 0x270620385e8937b))) (q (q (w 0x270418388070011 0x1e1c1e089c3887e 0xcf42f489bd05d6 0x1d243ad85f10696) (w 0x1ee415986b6937b 0x1e3c21f844511fa 0x1b4400483c7135a 0x17a4182830705f6)) (q (w 0x1d243ad834b0652 0x1b4c4de86d70a1a 0x1eaa3dcc5f10fba 0x1eae36b86d5084e) (w 0xe142f4890f137d 0x17c43a4875b0696 0x29422143858f72 0xc1c3ad80090816))))) (q (q (q (q (w 0x17c62f487491382 0x115c2a1890307e9 0x190c31e86030f12 0x15b222bc6d7055a) (w 0x135c36a463d9226 0x115c25d84d50c7a 0x23f435b813505da 0x1d6c2f4874905f6)) (q (w 0x1e3c1c2869f0d9e 0x1d6c346810f0d8e 0x17c43b685f11382 0x1eaa22bc75b0e92) (w 0x1b4c1f184b3102e 0xbac3cd86ab0652 0xd2c00482fb067a 0x2704183875b08ae))) (q (q (w 0x17c636787490bd2 0x17c4321c807087d 0x1d6c22b834b0012 0x1d242f489c1060e) (w 0x17c6498880c88af 0x14ec346c7bb0a5d 0x1eae36a83f509ae 0x1ee603d807d0011)) (q (w 0x26da3ddc91d05d5 0xb942f848078036 0x17a43ad83c10f76 0x1d2419e83868f77) (w 0x250441e49038eb6 0x1d2429786570f52 0x1b3c1c2869f0746 0xd2c004490f8a1a)))) (q (q (q (w 0x243c1938017070e 0x1eec48182eb081a 0xf041e384b30e92 0xe1434f83a30f56) (w 0x1b4c36b850d0d9e 0xee42f4875b0f1e 0xbec2f847bb88ae 0xe8c28687ab0f76)) (q (w 0x115c1dc83c10f1e 0x1d6c3a485e90da6 0x12cc1c2869f0d9e 0xdbc4b044578dae) (w 0xc1c17d800905d6 0x1f743a485010bd2 0x1eac3d288288f57 0x12bc280850903a2))) (q (q (w 0x1d242f483c70782 0x1fca3ddc7dd0eb6 0x102c0528009009a 0x17a43ee84431012) (w 0x115c3dd875b0e92 0xbec3f144578966 0x12400447bb880e 0x1eac41f838f0036)) (q (w 0xf1c1e084af0a12 0x1d242f487dd0f76 0x26c43af47ab8eb6 0x198436a87850f06) (w 0x142c2c285330ada 0x12cc22b87ab0da6 0xe1434f86c30406 0xb74151858a8b0b)))))) (q (q (q (q (q (w 0x1b523c1c6610c06 0xe443c1871b0ada 0xb2411e82288f07 0x1e0e3c185870542) (w 0x144411881850edd 0x21c24d87db0a1e 0x195c27b853b0a82 0x1f9c3e685b30c62)) (q (w 0x68c2ea85db0e5a 0x16143c186c70ebe 0xc8435b81350406 0xbac222846b0626) (w 0x11c36187770882 0x201c004804900f6 0xe1c1c7839100ce 0xe1434f86cf0e92))) (q (q (w 0xf041e383b90da6 0x1eac2f4875b0f1e 0x14ca043c4b308ae 0x1ef412a41358a16) (w 0x150c13081858a76 0x26ca24dc56d0aea 0xddc1c8836f0406 0x68c02080f70772)) (q (w 0x1a7c220810f0d8e 0x1eac3c786d3070a 0xf1c18380090966 0xbec17584570f0e) (w 0x17a41e08749010e 0x5e40fb43778eb6 0x5e6162814f03a6 0x22dc2c782cd0aae)))) (q (q (q (w 0x1b0c3ff836f0b12 0x11c087810906ee 0x1e1c1758441009a 0x21c18382fb0012) (w 0xf1c22b84b30e92 0x21e3ad85e90782 0x1f942fd82670e55 0xe343b488990d8a)) (q (w 0x1eac3c786d300fa 0x10d421c84b308ae 0x243ac86ab0276 0xbac17d83c70696) (w 0x1d24043833d0782 0xe1434f85e90eb6 0x25e42c743778d9e 0xe8c10185330a16))) (q (q (w 0x1b0c3f285fb0cb2 0x1d64355813b06ee 0x10d4175800905f6 0x21c19e834b0872) (w 0x17a41e383c10f1e 0xe1434f86cf0e92 0x115c3d586d30eb6 0x1db44e140878966)) (q (w 0x21c3ad87490bd2 0x16164dd878686ef 0x1d6c3a485e906ee 0x1b42043c08708ae) (w 0x17a43a4808710e6 0x141432b813486ef 0x80c0f684b10e5a 0x1b0c0ab8135927e))))) (q (q (q (q (w 0x12403d83330642 0x19c3bb800905d6 0xe3c3f788070722 0xe1434f86cf0eea) (w 0x1d2404386d1060a 0x17a41bb83c1078e 0x265446f44578eb6 0xcf41a584b105d6)) (q (w 0xf0420684570fba 0x1b44182875b06ee 0xdde2f48749010e 0x115e20389950819) (w 0x1b4418284b109a6 0xd2c3ee85e9010e 0x23622edc7490eb6 0xc141c78407100e))) (q (q (w 0x176c04386d10e92 0x11f232cc5e90eb6 0x11041e0837311fa 0x134c25884070a0a) (w 0x1fbc3ba83770666 0x1964024875b0d9e 0x17a418285db071e 0xdde3a480870da2)) (q (w 0xdb417583210269 0x19c3ba83910882 0xe1434f8305071e 0x1243ad86cf0fde) (w 0xe3c32c807b0d86 0x1b442f483050bb6 0xddc0ab8749010e 0x17a404386d112ca)))) (q (q (q (w 0x1302043c75b0e92 0x13da09ac2550c82 0x193c29884bd03c6 0x7b21bbc79f0e7a) (w 0x68c3a943858bba 0x20f4383447d8ff6 0x176e133877c8983 0x24da2eec77f05bd)) (q (w 0x17a6221844107ba 0x1f1a320c7b30719 0x16ac48b46598386 0x99c2ee45ab8416) (w 0x134c0c681748bbb 0xc1420647498996 0x1d6e11082508ea7 0x1dbe154813305b9))) (q (q (w 0x7a23bec0b101dd 0xc842ba477f8402 0x1eae1b985268f07 0x1ece28489450a01) (w 0x134a2e9c5d309f1 0xc8c07647bb860a 0xe2c18d85e88f7b 0xc143a447dd871e)) (q (w 0x1fce1dc85408fdf 0x58e0b1815b0f8d 0x14fa3e3c4ab0a75 0x88429f48078bde) (w 0x20fe28585049013 0x167a44cc3290711 0x1e140f449038b9a 0x21d61008874921f))))))) (q (q (q (q (q (q (w 0x1032489c34d0961 0x78c1494931863a 0x161c49241e384a2 0x7440ee80528b0f) (w 0x7400f84d283a3 0x24de2358440924b 0x250622083dd0795 0x66441f46338c66)) (q (w 0x2504221483f8a66 0x25161c889669283 0x4523ebc2210fad 0x259e25184a708de) (w 0x11b24bcc3ad094d 0xc244d749ad85fa 0x26c62518086935f 0x1caa4d9c46d093d))) (q (q (w 0x107439449b78c06 0x12ac29e472984ee 0x140c1b58508937b 0x1b24034869e86d7) (w 0x27061ce8534937f 0x14c24e1c3430ff9 0x1fb42e149c58402 0x17424e3c2ab0fdb)) (q (w 0x10dc40a45d18b42 0x272e46f830c9393 0x140a015c02b01d9 0x273e0d789cd8a3a) (w 0x103418782e70799 0x2b6056822a93a3 0xbaa4e9c33106f9 0xdcc29249d58786)))) (q (q (q (w 0x276628686d293af 0x275e2c589d70b19 0xbaa4edc4450945 0x11ea1d7c3af0762) (w 0x22e41b6846d0f0e 0xd7c18a447b87c6 0x14bc0e3817f0466 0x71e298857f0afa)) (q (w 0xc561a781090881 0x8044eec4d70a61 0x278601780ec93bf 0x11ee2c5847b0b1d) (w 0x10fa2c5c5551059 0x1418749e38216 0x22a24f2c3cd1186 0x119c2c448a98a1a))) (q (q (w 0x27a60d184f693cf 0x13324f5c44b0d99 0x97420649ed89ce 0x27c61a4838a93df) (w 0x27ce1d680790715 0x16524fac5750da9 0x13b239fc4ab0e7e 0x107435849f78642)) (q (w 0x106438249f9882e 0x1aaa35ac9f90d6a 0x8f405649f9884e 0xb9c17483b4815b) (w 0x101c18e885893f7 0x27fe1ef83cc93fb 0x15d2500c1150715 0x1912501c407063a))))) (q (q (q (q (w 0xb2436342ef85de 0x1a7c09f86ce8c8b 0x1fae3f58532940b 0x1412503c51b0b1d) (w 0x11842514a098332 0x268e1b389a29417 0x283614280b501e9 0x27222c3c3e30b0d)) (q (w 0x12144c149c98156 0x244624089109307 0xbba34dc4870d35 0xb9434c42ef85e6) (w 0x36c00280dc8d33 0x376240889681b7 0x2412240c4851309 0x121c41a44858906))) (q (q (w 0x209e2338826906b 0x44244bc2a90d21 0x1eda482c003000a 0x20924c2c6f50566) (w 0x12ac25e4a0f8396 0x9426389aa9423 0x133446f84ec9357 0x1c3426b871289db)) (q (w 0x140402881bc9427 0x191c2714a158a06 0x140c1b5852689c7 0x191e4e584d286d7) (w 0x272e001834d0b31 0x17d250bc33109f5 0xf8c2f845f58b82 0x13ac19089689433)))) (q (q (q (w 0x286e26b856692d3 0x140250ec10b0881 0x25443074a1f8bee 0x288e02380089443) (w 0x15c2512c78f0a79 0x6c5114a278aaa 0x28a606886aa9447 0x140a515c7cd0a79)) (q (w 0x1a7a516c36b03ae 0x1a1c3da4a2f8406 0x1ed617986c88d0f 0x229c4ce841b0ac9) (w 0x267609784a68acb 0x1632518c5430f8d 0x201c14c48399072 0x110421d80f70772))) (q (q (w 0x68c2e9875c8533 0x201e0b0880e8ba7 0x1b22407c0f90d6d 0x243c2e14a33890e) (w 0x7a401b8658921f 0x19744ef465983da 0x6cc4e6465d8402 0x28d610082dc939b)) (q (w 0x149a10fc21f04ad 0x9f406b437586ea 0x9f60038003050a 0x1d9a404c3bd1011) (w 0x14344f445e38bc6 0x23c0c88210946f 0x9a443f41918126 0x28e6179838090ff)))))) (q (q (q (q (q (w 0x21e251dc4530c19 0x15143a04879855e 0x28fe01b81aa947b 0x114e22a84530c1d) (w 0x28fe0f48a3f03d9 0x28ea1cbc423072d 0x3c0b44a3b88aa 0x59a0b4c1e903d6)) (q (w 0x15842bf4a418026 0x42c44e4a438a62 0x167c2e48168913b 0x1eb603b87ac82d3) (w 0x13da305c3630c15 0xd244d34a458c9e 0x29261c88852948f 0x214a525c34b1329))) (q (q (w 0x22b427d4a4d8692 0xa5e2f587a9052e 0x15c22f5c16b13d9 0x4bc16e48ad850a) (w 0x263e4c785c293db 0x293e3bd834907c9 0x129c251846f075d 0x1a661d2869888df)) (q (w 0x129a4a1c2e91285 0x11344c84a51875e 0x154e1eb85529323 0x128a2e4c5c90b3d) (w 0x150c47b4a53828a 0x21c22f83e491ef 0x295e07b879494ab 0x173a52cc2210d29)))) (q (q (q (w 0x13a42bb4a5b889a 0x297610088f08aef 0x94252fc4e50ae9 0x1fb2135c26b02b2) (w 0x98412947ed8346 0x17142564a61817a 0x8040f64a638b3e 0x14f42a9854094cb)) (q (w 0x171433884ad0aa7 0x7a22e2c59f0b4a 0x80416c4a678336 0x1f5402687dc94d3) (w 0x75c2824a6b8a12 0x12ac2a04a6d839a 0x29c601780f094df 0x204e28588130a61))) (q (q (w 0x169411286710aa5 0x155c4eb422582c6 0x275e10086908ce3 0x297a539c2610ae9) (w 0x1f9c27d4a5f8506 0x1d1253ac4ab109a 0x5242534a778706 0x2046408857e94f3)) (q (w 0x261a529c47514a5 0x5242514987928e 0x29f603481ea94f7 0xad253fc2ed09a1) (w 0x147c28242b58bea 0x17d627485748a3f 0x2222540c4e709a1 0x1b9435648898896))))) (q (q (q (q (w 0x55c53f46658cca 0x2fe05f86aa8d5b 0x14d2372c5571159 0x5842ec474b8e96) (w 0x2a0e17684808bb3 0x2a160b082f30e7d 0x141242ec20110b9 0xf9c05d4a87869e)) (q (w 0x27ac36b4a898142 0x1b14134888c93d7 0xa140aa488d8daa 0x189c1ac84309517) (w 0xd66224884d0b9e 0x45a546c05d0251 0x492547c003000a 0xb0c5464a9180be))) (q (q (w 0x2a4e05b8124951b 0x2d4075446588ca 0x9fe13f8928952b 0x21fa494c0b501dd) (w 0x1540474a978402 0x16742db80fe9533 0x1676064800881ff 0x16de13484170ad5)) (q (w 0x163a54dc0b701dd 0xef42a04a9d88d6 0x4dc44b4a9f8442 0x2a8602e81de912f) (w 0x4920c5c18b0c69 0x16820ecc2c703b2 0x211a31ac0fb01fa 0xe22491c2ed1246)))) (q (q (q (w 0xeec3034aa380ce 0x2a9e0e68154954b 0x1a7a554c1611421 0x11f436b49b5936a) (w 0x4f4355447d8d8e 0x1abc21386f29557 0x1a7c09d86aa955b 0x2abe1a487b28277)) (q (w 0x1ce2558c7d51395 0x16c0954ab38736 0x2ad6084843c80b7 0x1dd24a5c34d1295) (w 0x27dc43988c51496 0x13b4182893f0e8a 0x21cc1ef88c29497 0x1cc43e04ab7860a))) (q (q (w 0x246255cc4d70f83 0x16342c7855b0a42 0x156e26b87da8a43 0x1d2a3edc02502ed) (w 0xe8c3fd474b89ae 0x5bc0c984cc9233 0xd0c44888ea9577 0x7741ba4abd85d2)) (q (w 0x9261248a8883bb 0x274a1bac4891471 0x11fc4c84487890e 0xe5e24183969323) (w 0x288a241c4891509 0xaac2f14489814a 0x11fe23f88888bc7 0xdaa3dac7b50da1))))))))) (q (q (q (q (q (q (q (q (w 0x19e4397488983b6 0x105c376467993ba 0x26d436746e98dd2 0x1c1c20b86fc936b) (w 0x71e45381c68dfb 0x1eec3a9818d1495 0xe7423e418d927e 0x1b4c517869f0d92)) (q (w 0x1da41da447d937e 0x1e5e3cb83ae93a7 0x288e36a87410da1 0x19e23afc75f0da5) (w 0x1ba437946798a16 0x1bce40786cc8dd3 0xdd23c8c0d30f21 0x28f436b43758736))) (q (q (w 0x21e43074a398da2 0x284c27085150d0e 0x124410085350a66 0xe7c5074a13891a) (w 0x9d413887630a62 0x17e43aa89d70ac6 0x108c20f87310cae 0x1cc432b8a130402)) (q (w 0x1b0c51c8423083e 0x1cc4e54a13859a 0x28f608489589473 0x1244525c74b0da1) (w 0x142c2c84a858402 0x1ddc1754a8993be 0x11145444abf85f6 0x1d0424a86570a86)))) (q (q (q (w 0x2a264eb82a30e62 0x283a4b5c07312d5 0x277c1cf827504e2 0x17e432b87630eaa) (w 0x277e100873113ae 0x283e544841f0846 0x64401788b91519 0x1cc43b14a89811e)) (q (w 0x283c3684ac18402 0xbaa507ca130d86 0xeac1d388b91526 0x2a2602a80731512) (w 0x2a24364839b1495 0x4dc5558a050d6e 0x122c507812f0402 0x1d02507c6c31426))) (q (q (w 0xe844ef841f0a8e 0x3aa4efc2010e96 0x1b0a075c0b10286 0x1afc4eb4a4b93be) (w 0x292e52586d09513 0x22e454688d3024d 0x234e058802d005e 0x281435b80c901d6)) (q (w 0x1f0413080091556 0x124426b812f0916 0x292c09b86d10e96 0x1b0c5098a0f0402) (w 0x105c20586ca941f 0xbc45c85909497 0x24c047819103a6 0x1d2c4ee83910a16))))) (q (q (q (q (w 0x1d522c8c7310cae 0x111c1d0860d11a2 0xd642fc82a7054a 0x1cc44eb84950e72) (w 0xe6c3ff86f691a3 0x1b0c4ef8ac10722 0x234437746f7941e 0x2a22468c6c313be)) (q (w 0x292c46886ff020a 0x277c00480a50156 0x1b0c1648a0f01ee 0x150c2c846f78dee) (w 0x281408986d11446 0x1b0c100848b1556 0x284c16486f7025e 0x164650780470082))) (q (q (w 0x1ada37fca850d85 0x1bfc09b85910212 0xce22c8ca0f0dee 0xf5e218842f07ae) (w 0x2435b81050d99 0x263c0d081a307ae 0xe6c1cf83a10c52 0x1d2c3ab82d3091e)) (q (w 0x1b443638a231572 0x80407b86ff0b22 0x283c37b81370d86 0x48a1ebc2cd0592) (w 0x4dc35b44318286 0x1bde235843e8b23 0x2237fc769061d 0x23a468c5910206)))) (q (q (q (w 0xf5c36a498f805e 0xf4c1178a2087af 0x12541ac86950742 0x3e452d899105b6) (w 0x17e4154844d112e 0x3e63ab86290e62 0x257a117c6730f61 0xef4537435980a2)) (q (w 0x19ce4e8840a889b 0x8ac44bc23d1349 0xc7e18f80f092bf 0x264602780470b31) (w 0xb12188c31f0621 0x41c468431f847e 0xd2c1c348d18b22 0x27461df8aa4934b))) (q (q (w 0x1b5a4efc90d07c9 0xe4423b8a0f90fa 0x12c4476882905d6 0x21c23089b1025e) (w 0x11844d8811b0402 0x21c36186c7120a 0x134c26a84e50612 0xb340b9830909a2)) (q (w 0x1dec48689df0592 0x16ac36949df921a 0x205c23b86150dae 0x127c1c881150752) (w 0x26c40a3869f025e 0x26c2509c08708c2 0x24142308a130236 0x1dec4ef80870d8e)))))) (q (q (q (q (q (w 0x1e2440883769427 0x143416e85fb0bfe 0x261a408c2010566 0x261e3bd808714aa) (w 0x1adc369878f1021 0x1dc404348118da2 0x284e1648a128ee3 0xbac2f8886108f5)) (q (w 0xb244824a21810e 0x127c2518a210236 0x103421b83c10606 0x21c50980d50816) (w 0xb24547443793be 0x12744294437886e 0x28da24ec0870882 0x245c2fc87a90f1e))) (q (q (w 0x1b444c386d70402 0x1b4c3bd8771025e 0x1dc4322849d149e 0x1dec16686c3086e) (w 0xd242f48828893b 0x28dc286864893bf 0x29543bb88aa8c93 0x277c36986490dae)) (q (w 0x139425486450402 0xc2426884d309aa 0x1b0c21b849d02e6 0x1ff224ec77b059a) (w 0xf0418182eb125e 0x127406a840b081a 0xf9421bc437010e 0x1dde51986cc893b)))) (q (q (q (w 0x3543fec40d060e 0x17e221bc437093a 0x1ca43554297852e 0x1276043812f028a) (w 0x16342c785430cf1 0xaa42fd89ec8cf3 0x241435b87e50946 0xbfc17545fb810e)) (q (w 0x12743b842ff822a 0x1e3c32486d70bf6 0x1b4426b82ff08b6 0x1b543bd80870d32) (w 0x26ba17fc2010da6 0x1dec21b82ff02e6 0x1b2c32282cd0d86 0x1c6c24e88a285ff))) (q (q (w 0xca4524449d810e 0x12a426a84fb0a6a 0x1274368892509a2 0x118400f8077003a) (w 0x17e432b876f0d6e 0x1d7c2ea872d0fce 0x19c03b869f03fe 0x21c36981a305fe)) (q (w 0x1b0c21b86d50ef6 0xbfe3658645059a 0x134441584d5141d 0x4bc08d81730612) (w 0x185448284a3095e 0x192c08a85e90402 0x2abc42983910752 0x1b0c32282ff0692))))) (q (q (q (q (w 0x1dec0018087059a 0xa8c1f9867885ff 0x180c38e82dd10c6 0xe4438d86610cae) (w 0x1ca43558149093e 0xbfa1f9c087025e 0x3544cb42ff8592 0xed22eac2ff093b)) (q (w 0x127c1e08303075e 0x17ee0438353081a 0x17542fd82e910bd 0x35421b808708be) (w 0xf04472443785fe 0x11f22fdc851081a 0xba4043849f075e 0x17ec22e82cd0d86))) (q (q (w 0x35404384370baa 0x242221bc2c905fe 0x21c2fd89c30686 0xbfc06a8437095e) (w 0xbfc48682cd0592 0x1ff221bc3e505ff 0x35621b80d505fe 0x1eda17fc9850d71)) (q (w 0x184217fc2ff0d82 0x21a21bc4d704ee 0x143432e447d9366 0xfcc3b845d584ee) (w 0x135c32486d714aa 0x8041f2877b0daa 0x118414b43f38d86 0x1b5c40882ab122e)))) (q (q (q (w 0xfcc3b88987025e 0x804322878f0346 0x1dec16686cb0d86 0x1b4c36883e5010e) (w 0x24f452a89a6852f 0x35400482970692 0xa5e3bd83e5095e 0x29543b687e910b5)) (q (w 0xf94043877b1286 0x43c31943f3800e 0x116c1e54633800e 0x21c22184410c93) (w 0xf94003834b1322 0xa5e3bd80d5052e 0xa5c3c880d50011 0x1fdc4ea840a8cf3))) (q (q (w 0x1a641d2849e8d33 0x34c3fb846d0e53 0x2414b80870eee 0x1f1a3b7c0d50cf2) (w 0x1c7434988631182 0x10ea3dbc4ab0d0a 0x127c08a83c1042a 0x17543614215810e)) (q (w 0x1ca22eac12f0da2 0xa5c043877701a6 0x17540a486aa8e53 0x208c166838b00fe) (w 0x1ca41b483a50dae 0x34c34c876f0da6 0x19e43bb80d50012 0x1b522eac087052e))))))) (q (q (q (q (q (q (w 0x1a6417485d50be2 0x1ddc00480d30fee 0xa5c06a876f0cf2 0xb2416687b28bab) (w 0x240698699067e 0x3542ea86790eee 0x2802069c297095e 0x1db422083c1008e)) (q (w 0x1756043845f0696 0x14940a981db0a41 0x117c1a983c1116e 0x127c47c81db810e) (w 0x16a290c08708be 0x2e40aa81090586 0x1c2b782810296 0x1104084814a80b7))) (q (q (w 0x16c19088ab068a 0x251c24f84a3075e 0x21c22f80d10a42 0x16e14b80d30baa) (w 0x103205cc85f03b5 0x175402d849f0dfe 0xa5c06a808708be 0x4543ff405b81a6)) (q (w 0x1db422083c1010e 0x76e069834b052e 0x21c08a880505d5 0x1edc45f4281852e) (w 0x34c1a582808a43 0x21c0ed845b08ba 0xa061a2843a83b7 0x195c3d484ab1079)))) (q (q (q (w 0x1f1a292c50d0a5e 0x195c21d86930772 0x1514292852f0652 0x15be369850d09ae) (w 0x24742f883c110b1 0x127c1c8856f0daa 0x15be36b86d1010e 0x17560ed805b052e)) (q (w 0x15c2290c5450a41 0xddc12c86691462 0x1b4436984ab0d86 0x15f43b587c686ef) (w 0x15c0d680528afb 0x52c13e807102aa 0xddc2be85430ae2 0xee44e4843501a2))) (q (q (w 0x27f449884e9094e 0x143431e891d09aa 0x34c22e82eb08c2 0x148436a808708b6) (w 0x1b5c36985d5088a 0x76c14b86d100b6 0x16e3e5844080af 0xd3c257808708be)) (q (w 0x16a0d6c0d300ae 0x34c02b834f095e 0x76e13b82fe80b7 0xd3c0d6889100b5) (w 0x15e06984af00ae 0xb7420582a3111d 0x1984355860301a2 0x454350871b086e))))) (q (q (q (q (w 0x127c0978391075a 0x1ddc16686d10ee6 0x15c36a8087052e 0x15c3bb895d08da) (w 0x1ada02dc087052e 0xb7435582b3028a 0x198430186a1086e 0xe441d6812f0a5e)) (q (w 0x21c166849f0946 0x6b628684d70eee 0x1b5213ec3e101d9 0x16c36b86d1035a) (w 0x14820d6c0570da6 0x6b417fc6d7088a 0x1b4414b86d500b6 0x45423e405b8da6))) (q (q (w 0x15d20d6c087128e 0xbb431d84d504b2 0x127c20584070722 0x17c428683e307be) (w 0x16c40b81ad0dae 0x257436886d30956 0x15c04382970eee 0x102c056858c80b7)) (q (w 0xb74068825f0546 0x98430186ab02ae 0x197433084371032 0x4bc38d86a109ae) (w 0x11b44a387730daa 0x6ec17685270d86 0x4540e8850b0372 0xe3c1c883ad074a)))) (q (q (q (w 0x1f543e585010a12 0x257402d834d12c2 0x34c02b86d10eee 0x15e2578087052e) (w 0x16e286868d0f8d 0x1102069c91d0769 0x21a0e8c345021e 0xc741874297893e)) (q (w 0x8042e9864486ef 0x19c28682cd0d86 0xe1c1c686d30652 0x1b5c17582fd1052) (w 0xa5c22f845d08b6 0x15c3bd83e5010e 0x10de4b98008876b 0xc1423ec38d0096))) (q (q (w 0xed402b80d50eea 0x241e3810c8ba7 0xa041a9410d83a2 0x4bc16481da83a3) (w 0x1aac2a28087094e 0xbac180840d01a2 0x117422d84610dae 0x1b5414b844508be)) (q (w 0x76e1da8057010e 0x116c17584e50c79 0x76c24f845f08ba 0x174c3bb8057010e) (w 0xa064f784d083b7 0xed61a9834f0875 0x11022e9c79d0ae1 0x1b4c285834f143e)))))) (q (q (q (q (q (w 0x243cf87fb0a66 0x4bc48b87910bfe 0x1dec0ed839101aa 0x80416486c70eee) (w 0x21c25182cd0d86 0xa8c32b87ea8bab 0x26fc3ae83f90e5a 0x7440d183c1075e)) (q (w 0x1dec1c880870da6 0x274a1fcc2010eee 0x14140a5886101a2 0xf040268109075e) (w 0xfe41a7843b0882 0x21c09787910012 0x3543bb877b03b6 0xb3436182c90d8e))) (q (q (w 0x21c25185d50dae 0xa06190828087f3 0x117422d82eb0602 0x21c3bd877707f2) (w 0x4521fcc1db00ae 0x245c36345d58782 0x76c4b281148cbb 0x21f233cc057010e)) (q (w 0x1a8409784d109aa 0xb34251864504ba 0xe4418286d7081a 0x76c1fc83ad00ae) (w 0x4bc3b8468d810e 0x2428585f68d33 0x224c29989a70882 0x17fc369879f149e)))) (q (q (q (w 0x1a7c34c865d0b56 0xb3416486a10d8e 0x35434683e50dae 0xfe41d283ad0722) (w 0x205232ec08703b6 0x15c4b988730c96 0xf92346c1db010e 0x76c043868d0c96)) (q (w 0x19e41fc468d87f2 0x142c15186828cf3 0x16242c686a10d07 0x1dcc55b812f059a) (w 0xeb41c880570cf2 0x1a3432e81db07f2 0xe0c4d34679810e 0x22ac1f987450012))) (q (q (w 0xea402b80d50962 0x21c0ed83f9074a 0x1a3432e867907ca 0x20ac341858880af) (w 0x1a8434c80570c2a 0x19e41f28115059a 0xeb41c8868d0cba 0x15e04381db07f2)) (q (w 0x135426740d58d8a 0x434185874483b7 0xd4a1fcc77b05ca 0xe442d54353910e) (w 0xf041d7869f0da6 0x4bc043877b06a6 0x2e605c8086899f 0xa8c29f85ef0f29))))) (q (q (q (q (w 0x279c2c780f70a86 0xbac1b388610882 0x19761108087118e 0x288422082a314ad) (w 0x198a33cc2e506ce 0x1da43c180bd04c2 0x179c2d6867905d6 0x1b4425585410cda)) (q (w 0x133c36b80b90cba 0x1b4c06a82210946 0xd4c1e083b90962 0x133e14b80870ef6) (w 0xbac18083210995 0x134a1fcc77b07f2 0x434471830b0042 0x15e42b783f901a6))) (q (q (w 0xd4c1e083af0962 0x1b1c04382970ef6 0x238422043f9899e 0x231c175836710c2) (w 0x3c22b7c77b010e 0x55406782870052 0xafc15e82490296 0x43451088170882)) (q (w 0x128c1d782e506ce 0x246c043877b052e 0x1f1c4db866c8053 0x1e0c2b682610a86) (w 0x1b4401482eb0642 0x128c05c812f0ade 0x133c36383f90dae 0x1a7c1dc84b10da6)))) (q (q (q (w 0x1dec1a983c1075e 0x227a014c087052e 0x102c401843f076a 0x2e63bd808710a2) (w 0xd9c4308a090531 0x9a406a410d810e 0x19b434e87688493 0x88408685af05d6)) (q (w 0xa7c28242998a8a 0x21c1b388611386 0x159c39385d6857b 0x26fc10184d702c2) (w 0xb2c26886c30da2 0x17ec190831b132a 0x237400482bd05d6 0x151412482990d8e))) (q (q (w 0xf1c1dc80d50daa 0x2e41e083af0d3e 0x21c14b877b0052 0x1aac10585da8533) (w 0x51405e8221057b 0xa7c08888e30d8e 0x17c4282804d0012 0x24741b388611386)) (q (w 0xebc34f829901a6 0x4bc05c83c70782 0x3543bd80870946 0x34e2bc8029052e) (w 0x81c26b854914c5 0x14bc29f85410302 0x17843cf87cd0a66 0x1da405e86630bca)))))))) (q (q (q (q (q (q (q (w 0x22dc4ad82490a16 0x1dec27783910daa 0x88404383af0d3e 0x1f7c086418181aa) (w 0x1f4a086c08710c2 0x15b413086630a86 0x1da41908783017a 0x8840c0810d05d6)) (q (w 0x2e41e083b901aa 0xa414b80d30dae 0x5842ee410d8ef6 0x1aac36186d10406) (w 0x265406782cb09a2 0x17ec190831b017a 0x2374413800905d6 0xebc34f810d0d8e))) (q (q (w 0x2e409783c70782 0xa406986d70946 0x3543bd8087052e 0x1c9c3f085668053) (w 0x2e6330865b0c06 0x15c36282690fad 0xa2069c6cb0d8e 0x151436b410d842a)) (q (w 0xea453b843a8303 0xa404382970962 0xe0c31980088407 0xd2c31942078612) (w 0xf141038744842b 0x12c408a83a90406 0xa40868087052e 0x1494458805a8533)))) (q (q (q (w 0x1b5c14b839109ae 0x16e36986d50302 0x16c368829901a5 0x16e08686d50dae) (w 0x1e143cf883f03d5 0x28bc29d866d0cd2 0x1f44033807d0d86 0x34c46e82070012)) (q (w 0x21c14b83ad0722 0xee40868a4f134e 0x12bc25480290e86 0x1b540c0805b127a) (w 0x16e08686d70052 0x1f636385ab0d3d 0x77c130855902a9 0x18436182130eaa))) (q (q (w 0x1f408582cb053a 0x180c3d484f90332 0x135429786610cae 0x10ec19483830996) (w 0xeb41c8876d087e 0x26c40978115074a 0x18604388650a1a 0x98426a820b0c21)) (q (w 0x1fa403ec5710ada 0x4541c88061078a 0x4bc36b83ad0d3e 0x1b4c258805b1362) (w 0xa5c1d28523021a 0x1b0a030c029010e 0x1fea069c2cb1022 0x20f43d486570416))))) (q (q (q (q (w 0xe4421d83290956 0xa5c36b83ad0d3e 0x1b4436980870052 0x1fa440b41df80c2) (w 0xea403081df078a 0x4340148297022a 0x1f2030c08700b6 0x26c409780610c2a)) (q (w 0x1a7c08a839100b6 0xa40438297075a 0x51405f82bc80b7 0xfb2030c12f010e) (w 0x2841f4854304d2 0x1b1c11080610222 0x1a7c08a80d50d96 0xa5c3b986d5075a))) (q (q (w 0xa4043810d00b6 0x9a405c4061887e 0x1b4426b82cb0e36 0x216c1ef80610406) (w 0xe941d6839107e6 0x4bc36a811501aa 0x43402d82970ee6 0x1502030c029010e)) (q (w 0x12a411087950bde 0x35436381110f96 0xa8c08d829d01ee 0x269c22083b90b1a) (w 0x293c3a1861500fb 0x43408a877300c2 0x21c02d8029052e 0x293c03e874280c3)))) (q (q (q (w 0x1844d888ab0aaa 0xe94086811500b6 0x21c01482970752 0x12f426e89bc8053) (w 0x196c38e86930e4e 0x135c255852f0cae 0xe440c6850d0da2 0xf9436984b1052e)) (q (w 0x1b542a280d50eee 0x1d1c21b405b8052 0x1a92030c775069a 0x1a843ec407d8e56) (w 0x35400d843700f6 0xf943bb8305081a 0x135413640a1825e 0x115c3ac84d10d56))) (q (q (w 0x25cc18280d50012 0x128a086c3e50eee 0x4341a6867b0142 0x19b434986030cea) (w 0x21cc25483b90a76 0x1b541f28087031a 0x1f2086c0290eee 0x21c3fc80bd0cc6)) (q (w 0x1b0c2808503036e 0x14bc29a850b145e 0x19f430185e70f3e 0x4bc12485670cfe) (w 0x12bc06a83e50946 0xe9408686d109ae 0x151402d8391075a 0x21c14b86d50dae)))))) (q (q (q (q (q (w 0x35a02dc0290eee 0x10342b8802101ce 0xc1455b89730f76 0x1f61f2877700ae) (w 0x1b0c086c2cb0d8d 0x88409a81610237 0x13542ba82610f9e 0x101c05e82ed0c76)) (q (w 0x12ac2a183df0816 0x143403e86d1102e 0x1b5c06a86d30962 0xf9408a8391123a) (w 0x1a8209ac777010e 0x19ec27f86111372 0x135426280d70036 0x15c42b6826101ce))) (q (q (w 0x2adc4b9807d081a 0x4bc1f28057060a 0xe0c40e41b78eee 0x12bc40b83df080e) (w 0xeb408a8135036e 0x127c48e84a30722 0x1ddc1f2808700b6 0x1c64431405b8052)) (q (w 0xf7c2b386750e3a 0x92408a885b0a86 0x1b4c255805b074a 0xf940c686d109ae) (w 0x21c14b86d50962 0x6b209ac0290eee 0xea43b9813500fa 0x16c3bb84b1052e)))) (q (q (q (w 0x21da03ec029010e 0x17fc21b879f1342 0x13f433d80a10036 0x2adc20685890a16) (w 0xeb41c8818d060a 0xf9403e82970ee6 0x1b543bb808700b6 0x2e429740a18052)) (q (w 0x4bc1c885010a16 0x135c25787730492 0xa5c36a80a10da2 0x1ddc043805b00fa) (w 0x222c33040b98052 0x163428582a30a5e 0x4bc20383df0b12 0x1b4426b80b90706))) (q (q (w 0xe4436a82490142 0xf9414b8773022a 0xa43bb808700b6 0x2840db81ac8143) (w 0xe441d683a90ee6 0x1ddc02d807d052e 0x1b2a014c0870052 0xd0421b405b817e)) (q (w 0x1b4203ec7750f42 0x150c272850d0afa 0x280c2b885750772 0xa422282490daa) (w 0x159a050c2610dae 0x179c393825503b6 0x22fc05e868f0d16 0xa42228301081a))))) (q (q (q (q (w 0x1b5c2a286d301aa 0x21c22f82fe8173 0x2e436986d10052 0x117422d82eb08be) (w 0x43209ac0870052 0x2440fc82110bc6 0x52c144815300ca 0x118422e844500ae)) (q (w 0xa4043845f0dae 0x39c06b80030036 0xf1c2be85430ae2 0x13a428686d10772) (w 0x13944fe8931064a 0x129c09a86d5101a 0x12c436b844500ae 0x116c17586d30142))) (q (q (w 0xa4043845f08ba 0x10d427287ae80af 0x92436a8a030aea 0x116c22e82eb08be) (w 0x98402b80870052 0x954441856680cb 0x19b434985e70cea 0x2f444884a90a76)) (q (w 0x101c20683b9086a 0x246043845f0602 0x46a050c2cb0d85 0x2f41768663100e) (w 0x224421a840b080e 0x21c01480d508be 0x135c2b3867f0bce 0x35404886d1095e)))) (q (q (q (w 0x15c22d845d05d6 0x117c36b854500ca 0x2242032c029010e 0x13944fe84af086a) (w 0x117c03286d5101a 0xa422d845d05d6 0xbaa02bc057010e 0x15c22d845d1316)) (q (w 0x2e202bc0870052 0x12a40c240658962 0x194268889102ae 0x101c1dc80d50052) (w 0x1b4a032c6d70a8a 0x1b4425785211122 0x1b5421a826900ca 0x1da448e8407017a))) (q (q (w 0x117c36b80d5088a 0x1174175831b0642 0x15c043802908b6 0x21c23086b680af) (w 0x143445e40658052 0x24f42b386d30cee 0x111436884af09ae 0x117c0c086d70ef6)) (q (w 0x24602b8029010e 0x132c28684d50f85 0xbf441484b10da6 0x11140c082490122) (w 0x1dec325845f0dae 0xa422d845d05d6 0x20f2048c057010e 0x1b5c4b483290f1e))))))) (q (q (q (q (q (q (w 0x1b4c27286d109d2 0x117c406831d1052 0x117417580910daa 0x1dec014864b08b6) (w 0x1b1a05cc057010e 0x1ea406986851336 0x19423084450172 0x1434253812f09ca)) (q (w 0x203418e88290da6 0x24436a877b0c96 0x1b5c22d845d05d6 0xa4043845f00ae) (w 0x63429086d080af 0x1b5422286d30962 0x1ddc4ae846d0dae 0x15c043802907ca))) (q (q (w 0x11b41b4889080cb 0x432048c0870052 0x19fc36185e70cc6 0x3541248567100e) (w 0x102c20380bd05da 0x135c04882eb07ba 0x151403086d1095e 0x1b54014846d0dae)) (q (w 0xf943bb895d00ca 0x1eba048c057010e 0xf7420388730706 0x11b40328091022a) (w 0xf94014808712ba 0x205a032c0570eee 0xa423680919432 0x194043874700fa)))) (q (q (q (w 0x1f602b83e50eee 0x11b403e80610121 0x15c1f287770052 0x1ddc4ae808700ca) (w 0x205a030c05707ca 0x4541ee83e310e6 0x1ddc03280610752 0x21c014805707ca)) (q (w 0x15e18184088053 0x15d2030c2b30fe9 0xc243e8406589d6 0x3cc12080ba80fb) (w 0xdbc280408781da 0x7c00d840c8173 0x2ee09d86ce803f 0x29e2069c6ad03d9))) (q (q (w 0xc0c3ac40d58762 0x46e2c886ce821b 0x4d605880cb01d9 0xa5209dc39b0d91) (w 0x199416f4181901e 0x1aac09886b6830b 0x1a9c0b086a2835b 0x5ae0b58a80836f)) (q (w 0x5c6185817109a5 0x1a7a0edc3dd10b1 0x20ca0efc6b70266 0x76c4f242038052) (w 0xa41fe420790b2 0x9b601484988493 0x10b214bc029085d 0xa424b42998052))))) (q (q (q (q (w 0xa7e0148492853b 0xffa15ec0290805 0xa421942ff8052 0xc960148762863b) (w 0xe021a9c02906fd 0xa41be437f8052 0xe06014849486fb 0x18121c1c0291061)) (q (w 0xa439843a58052 0xed601487348763 0x170a1f2c0290c55 0xa434b43ed8052) (w 0xfe6014884c87e7 0x16521fec0290ead 0xa446743ff8052 0x10b6014884e8807))) (q (q (w 0x2332217c02908a1 0xa419d44338052 0xbe601482f88677 0x1ce221bc02911e1) (w 0xa44e344518052 0x116e01488a888af 0x248222ec0290e7d 0xa42e744938052)) (q (w 0x125e0148740892b 0x1a5224cc0290d0d 0xa443f44bd8052 0x133e01487ec898b) (w 0x297226ec0290d01 0xa434844e98052 0x13e60148a7489d7 0x2232290c029121d)))) (q (q (q (w 0xa42ec45238052 0x14fe0148a968a4b 0x29622acc02913ad 0xa455c456f8052) (w 0x164601487c08afb 0x8ba1ebc02907ad 0xa4559422f8052 0x16ae01489808b2b)) (q (w 0x3e22e1c0290e95 0x16c36240298052 0x3e6194829880b7 0x183a2e7c0550249) (w 0xa22210c421084a 0x180413642438486 0x175e16686c2884b 0x1cc1c645d9946a))) (q (q (w 0xa741b185328bb7 0x17761cf862d0cae 0x15c412f82c90159 0x17861b383b2815b) (w 0x178e001800701b1 0x27e1ea809f0c0d 0x1ec20f4c17d03d1 0x245c28c43d5884a)) (q (w 0x60c27144258346 0x7a60f4816889c7 0xb622dfc2730b7d 0x16840a68263054a) (w 0x5640af819b0342 0x180c3c281ed03d6 0xff4318829e8bcb 0x16ec0a645ef882e)))))) (q (q (q (q (q (w 0x17c623a84a28b77 0xec430186850a9d 0x2a622a7c2ab07da 0x1e241fc45fb80e6) (w 0x180628d85048bff 0x28d2302c1a30859 0xcfc30046078566 0x1806320838e867f)) (q (w 0xc72101c3bd0405 0x8fc2c6431d877a 0x1b0a308c5570ae2 0x26b442a462b83da) (w 0x18ee1438a8a8c67 0x128a320c0671131 0xaf232dc475028e 0x27f42b6465d877a))) (q (q (w 0xf264f283c88cc3 0xa5a334c3b111cd 0x1e1c2c64677877a 0x19f61d885f88cf3) (w 0x4e4117467f85b6 0x14041b383508d03 0x219c18d84ca8d07 0x1a2e3cf83fe8d0f)) (q (w 0x182417cc3bd05f1 0x1a3610585328c13 0xffc334879f0ec1 0x1a4631082bc8d1f) (w 0x2522e3c5c707f1 0x1a563618075004e 0x15b234bc0b10249 0x54c10846998986)))) (q (q (q (w 0x90c2ba421182a2 0x193c1ff42438ada 0x1a261d886888d3b 0xeb453c46a38a1a) (w 0xe8e1d1829c8d4f 0x1ab653d80d508d9 0x9b237fc2010cd1 0x135447d47198736)) (q (w 0x16342aa81148e37 0x54c338471d893e 0x1ca610589188ce3 0x2272395c61b07f9) (w 0x17fc2c1472d91fa 0x104420a860e8e63 0x1cd615484ea8c1f 0xaac39841338266))) (q (q (w 0x13ee34e84fa8e63 0xfb234ec4810d99 0x66422b473990ae 0x10b6110842c8e7f) (w 0x1d063c28a2f03d5 0x1d162c781cf0a05 0x27823a5c34914d5 0x20ec1d947578286)) (q (w 0x1d861a487168eb3 0x1d8e23a81450949 0x13723b5c1030245 0x270434f476f8736) (w 0x1dde55586ce8ee3 0x1fea3bdc7990e01 0x276429847918402 0xbcc32e47958dae))))) (q (q (q (q (w 0x1e664a381148cbb 0x15c23d0ca2b07f1 0xd1c28247a993fe 0x1ec64f586ce8f5f) (w 0x46c50281070b9d 0xc842f047b7825e 0x4bc0468a048bc3 0x1eec489867a8f83)) (q (w 0x1b443c787a08f87 0x1f1e1ce837e8f43 0x15d23e7c31709c5 0xc4c847d38506) (w 0xe3c1b3838c8faf 0x1f6607b812486cf 0x5de0bb87db10d5 0x19e23edc46712a5))) (q (q (w 0x9b233cc2e70aaa 0xf0441047df882e 0x176c12247e185ce 0x1fae37b811a8fcb) (w 0x7422cec0cd0b39 0x210455e41d18eda 0x76e17381da8edb 0x1d623f2c0030fc9)) (q (w 0x714212475985ce 0xa609b8028884b 0x1d623f6c55f07ad 0x9a4362475985d2) (w 0x1c5c4be838a8fef 0x11c02585e88ff3 0x44c020812c8bd3 0x7640934041822e)))) (q (q (q (w 0x76602381168227 0x1fee09781290235 0x1b7a347c20b0d1d 0x1b5236fc7050e3e) (w 0x286c36a47058fee 0x9a448a471f8da2 0x82e105869e8ffb 0x1bd2057c0cb015d)) (q (w 0x1ae636086b90566 0x28f2020c041024d 0xd6c19d46c18696 0x7040d4433b86fa) (w 0x70614a82930076 0xd6e35582770da9 0x60635b82a90301 0x836106820f02a9))) (w 0x1daa107c5450d45 0x9c49d476b8162 0x7580ea 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(15,14429577351),(20,53332421337117),(21,7416311777694326096007),(32,544759510679549847462585991314),(33,6494024117452704669832),(43,968389382095683719),(45,117659959230487),(48,1711436585058926621),(50,1121522764475728040),(58,435807790716356108556700885127),(62,8671010166567827783815),(67,64078972100324597892792456),(72,1135044010731872456),(79,28110587807869520008265734),(80,1531950),(86,9187428909396083916950),(87,64987511238522682488291475),(89,64383048328715367900954771),(92,1058470171273437386),(93,123155504037921),(95,83568722632727),(105,91282459710525253729247246),(106,123708548259985),(109,117659959230615),(110,12618009843415447429145),(117,55616380669045303061651592),(124,1558357077675171922),(127,2139948428184489377798),(134,118210990121095),(137,623988277582909994478114914452),(138,123709286916303),(141,15033663521),(144,121508719665298),(153,32438814482449),(154,7932820613957418115208),(157,13825220689),(166,222104838832168),(174,13208413748962376736809),(177,31131758528153741401669642),(180,6125540256393235927987932551790632),(181,1121523314097250473),(184,1040455773166362759),(187,8486439136440018600103),(188,38219138714800128892264596842663231622),(192,1414216051008692274),(194,11807033199947459985440),(195,1044962120431968425),(197,126455515504777),(198,1117019716349255887),(200,62870562861605474578579596),(210,32340684347767820887670790),(211,13355924648406880313355),(212,32038452888361113923944458),(214,10470228001),(219,8486322008206566809616),(224,6368939076971017257972522568499240),(227,517290344743221004575411198405677370736680),(228,7464233779847474707328816963518536),(232,1053963273782313099),(236,981886983751221391),(237,1035949424760234190),(238,16913375373),(239,10470162465),(241,6369444156507045711141828766867503),(244,6125540257300004097690147737665578),(247,11142315338119445266446),(253,213308745850927),(257,50583642497050),(259,8486497689285240144072),(261,1179697),(262,98967926202513),(263,68727597785148),(264,12148154542),(265,11879694480),(266,986405980031377547),(267,99517681959056),(271,11437247068317056942099),(274,4125806661722667334278981204302932207502417930),(279,30789479956497),(289,1121523862779265176),(290,7674777888649368436870),(292,1540279456911474758),(309,11437526291494759424041),(310,1585320401054597152),(316,36269877760486248263516184),(318,7859263322892843270280),(319,6752269527285920612497),(320,8523364150886153109687),(331,1558296054712647706),(332,1558296054712647754),(334,1585320401323032608),(335,1585320401323098192),(346,37478951172067865624117276),(350,1540278906820018198),(352,1139544860908757149),(369,216059672625224),(375,297137346941367964621597106216),(378,27506272508047443628711954),(380,846849518089044367295929499720),(383,1540279456911474710),(392,569517102945257196904988704902),(394,1058466873409249419),(398,1558295504688332826),(399,851282596570955932),(402,15200662105623265411104),(403,936859236700323945),(405,27506161805062804009533446),(409,127007620407462),(412,32039633624114613744893962),(413,6774587279018832520536411041497158),(415,1139539912234213546),(424,8707921672962785788108),(425,1504246261309063182),(426,579421832554398342737652990090),(428,114363102224523),(429,16644243513),(435,113813212414094),(437,1135036313881641130),(442,12322888965331752706062),(443,1049465170840576134),(446,1504246261309063238),(447,1504246261309030414),(448,53332488683552),(449,68727597629496),(450,3837283081693209870350),(459,12987052816778052313120),(465,1585320401322639377),(466,30790016974870),(471,123709286916241),(472,413),(474,66528238829624),(484,8486484175187554713800),(490,29319698112930490037305361),(491,1117019163707097185),(498,563016481660305512),(502,432),(505,420),(506,16913465461),(508,416),(510,428),(511,424),(512,29319698144468883111936022),(513,123624987840968476690931730),(519,118210788769875),(528,1837521980254421017),(530,7383589410300383433029353218596896),(534,32439284351002),(535,114860719424487787185266717),(536,56825306493165181198278796),(537,1504253408134668358),(539,68723436552224),(550,13651072556336153288754),(552,53332220182560),(553,1837537373954220104),(555,68723436568618),(557,68726658236496),(558,58830784872486),(562,66196547657538609962229900),(566,139103322218696),(567,123705796829329),(569,123709890822301),(571,1139547609218121885),(573,1139540462124204220),(574,69823399119559065517736070),(575,563013731606028348),(576,1540281106246066246),(577,3948067150369521066031),(578,1585320401323024416),(579,12322906976431257542726),(580,10403111055),(585,7785431122),(586,53332488618016),(587,66528238952536),(588,68727597662268),(589,75264192001658714507755542),(590,118211393020039),(606,32989308665882),(608,109417084843002236905455690),(610,66524144861216),(615,481918149437308975),(622,68726658039856),(625,36271648864101102483046444),(628,68723436544032),(629,4026925088),(630,1117019716348870822),(632,94904698711896048877920306),(636,58830784905258),(637,58830449360938),(643,1062978719843696715),(655,1058458625931321514),(656,26391433527334),(657,136351656149024),(658,463901001410535438),(671,66524144853024),(679,563016480049397819),(681,112443752373287389384572978),(684,4026916896),(685,13577348630436500594705),(690,7626495532557135603380718192197672),(695,32989308706842),(699,1121530461124231337),(702,66527366414392),(706,9335047917225635365071),(707,16443482301),(709,139104932765865),(712,66527433523256),(714,53332220174368),(715,213856219643910),(716,8486466158039661658246),(717,216055242899462),(718,100615582834826),(719,213308745809960),(720,222652312666118),(721,224851335921670),(722,224853617901608),(723,936862532081139847),(724,3449143),(725,544988887131815968),(726,3547451),(727,1666400589724663858),(729,3514641),(731,13872496536165609562167),(733,158882920235048),(734,216057524879400),(735,1787960391637499929),(736,220455571390504),(737,66527366348848),(738,7504798598752546588746912274677800),(739,7785300018),(740,162181455118376),(742,3186987),(743,66496823744058005491163275),(744,164378196393990),(745,1121498574146134162),(746,8302021239699354034383),(747,1499182),(748,175934141857824),(749,936862535235281035),(750,1855536377958367264),(751,3383607),(752,1049461872507076811),(753,117657945956491),(754,130868396936808676827742222),(755,3547447),(756,986403230782185611),(757,1121523315976298665),(758,3416379),(759,544988887400505424),(760,139103321718941),(761,13208332681418425950255),(762,136902688047273),(763,129757607059595),(765,62871780292669494613074056),(767,381),(768,8634058125027579117706),(769,3547457),(770,481917599077490714),(771,1441220603389673501),(772,963220717485148571653146001480),(773,37480722275694266527842348),(774,222656742391880),(775,1837521980254511180),(776,139104932823221),(778,1103511116020621519),(779,3023183),(780,3481935),(781,3514703),(782,2892119),(783,3449175),(784,3514711),(786,2892123),(787,3416411),(788,3514715),(789,1360182748199043086),(792,3514721),(793,5132029055486026288220689879654604),(794,1824007880823758854),(797,136901614207129),(798,138555177107677),(799,3449191),(800,936862535234707471),(801,990912328974876819),(802,1499194),(803,8523413693231168536710),(804,8302030249097833373842),(805,1013431426891784399),(806,968388282986668167),(807,3481963),(810,1441184320109936669),(812,6125438744705404038538038238920710),(813,139103321694353),(814,12618036867212570648598),(815,139104060407989),(816,9187577553474702426318),(817,1396148323836420118),(818,136351656902713),(819,3449203),(820,3758489632),(824,1139547610627408053),(825,69521278376644494559953030),(827,1558296054712688666),(828,1139547609620979900),(829,1040449725315760270),(830,321),(831,4026990624),(832,30789479899153),(833,8707921672962785812686),(835,8560329705974331482318),(836,68727262249020),(837,369),(838,202317387923473),(839,544984488548237329),(840,1932092074401251350),(841,3383667),(842,62870636594534725597585454),(843,66496823744058005826723980),(844,1121530463137849543),(845,463920795304517711),(846,1540350925234430022),(848,11678122033),(849,68727262240828),(851,123708950913169),(854,139103321661585),(858,1117015863091470423),(860,138550948626493),(863,1035930179346415677),(864,986402131270672523),(877,9150593984536427307062),(878,8486484158686758821927),(879,113648177664786774172270688),(882,139104932503705),(884,9150593984536695742522),(889,119857236893723),(891,1139531116342124698),(894,9298167937122211668057),(895,3758481440),(898,16644489273),(906,1504255607157899334),(907,113813011112078),(908,1585320401054588960),(909,202325776523281),(910,9335174021314072142012),(911,1693489814769139768),(912,1612355193964904486),(913,783720353071489158),(914,1058459725644292241),(915,3449209),(916,1657393389530521617),(917,335),(918,8670956116774760177821),(919,1693419988130259032),(920,68726725247035),(921,139104597278829),(922,32438814507037),(923,8560329705972183711912),(924,30239925518358),(925,9664471121),(926,3481959),(927,94016633266226),(928,1950137806643085326),(929,1058466873409683663),(930,9335115480016877224109),(931,118211460325511),(932,8523413684433464967302),(933,1058470171944542347),(934,116562259992721),(935,11142297321521979711530),(936,37480722275684918531293224),(937,127008023109782),(938,175925618925600),(939,7416298266895443984529),(940,117112015798429),(941,1396148323836420134),(942,11142315338119512449038),(943,11142887365099632590862),(944,1058466322848489614),(945,1139534414742790297),(946,1396182408629731366),(947,1441220604195176496),(948,118211527385238),(949,56826413324833400894414988),(950,1058470171944599757),(951,563008783803605040),(952,1657403834689511472),(953,139103322103968),(954,1040449725382910154),(955,15033630753),(956,3481903),(957,1053968771675086944),(958,6789122481387425939603),(959,166029410254886),(960,3088727),(961,136903225057464),(962,3547439),(963,139103053766856),(964,3416445),(965,213310893555784),(966,990912328437547147),(967,15704318051),(968,1657393389530382383),(969,1062978718233223343),(970,1657463217041768496),(971,8302003221998886633617),(972,9335174024063186772175),(973,118211795427475),(974,134702658117778),(975,3481969),(976,128658296438834),(977,1139539913106604205),(978,138554371612844),(979,123159598211216),(980,1121516168144158866),(981,138554371711148),(982,1040445877024596103),(983,1062978718434410635),(984,138553499271261),(985,8670987639222433071242),(986,126457662332999),(987,8265132239754171080737),(988,113811198722191),(989,1040455773166624934),(990,7711644334306893152404),(991,7674750867052342616200),(992,8264934056631018258465),(993,8523364149784292212875),(994,119860996235419),(995,1504245710948802574),(996,1693419986251063352),(997,129207784136843),(998,3416435),(999,36271648864106050285371436),(1000,1058466322848465038),(1001,136904768413849),(1002,129207784038539),(1003,1035945575932190859),(1004,8117288054694178029595),(1005,1139531116610969805),(1006,986402131404865678),(1007,12987052816778589241376),(1008,1139531116678127770),(1009,1139531116342493384),(1010,936862535235518603),(1011,3416427),(1012,134704537428114),(1013,9335061428024181473313),(1014,1035928528602734689),(1015,69823804979453883109982342),(1016,1058466323049865370),(1017,203423811911730),(1018,1711436585058926652),(1019,12214804537),(1020,1067469673812541582),(1021,8265132240304329556001),(1022,11806479223651947700256),(1023,114363102093451),(1024,123709890977992),(1026,968388282987135177),(1028,13651113082135461191735),(1029,121510196502728),(1031,85768014356507),(1033,1657461567976308784),(1035,136905574105288),(1037,1058466323049431179),(1039,1914056233065988110),(1041,15101173920),(1042,3099395317540793450536),(1044,1058466322915647686),(1046,16712106153),(1047,15235342503),(1050,481935743771099215),(1051,563003285842837578),(1052,139104597278893),(1054,1630371791766306890),(1057,1139539913509298381),(1058,1657384043413250121),(1059,1657384043480358991),(1060,61057026490673648194666635),(1061,1035925232752582790),(1064,14430126215),(1069,1139544861848600780),(1070,1657384043010449455),(1073,1612355193965133894),(1074,136904701657257),(1076,1040455772629557383),(1078,1612416766616289350),(1079,9003002017000365203609),(1080,12322888965331752706122),(1081,127008023134415),(1082,1441182120482701337),(1084,224858516987944),(1085,26297235985448724523532298),(1088,127558852591655),(1090,264944558653512676857186967592),(1092,9298226495469085237418),(1096,1135036313882042570),(1097,9298217483321558556876),(1098,1360178899908419598),(1099,139102986346675),(1101,1666468766895857746),(1104,1058466873409667279),(1106,968358042658816138),(1107,4612176956971091918888),(1109,9335174026261874442440),(1110,136905573703833),(1111,9335174027361318961352),(1113,16711614581),(1114,16711065657),(1115,1139547061006074068),(1116,139103053611165),(1117,203424885522482),(1121,119861197570246),(1122,127008224501961),(1124,127008022667399),(1125,118210789040281),(1128,842258351462817825),(1129,626446022704158281875865084041),(1130,986374640459989126),(1131,8117553798961654112390),(1132,986406530055225478),(1133,1630361895557636173),(1135,127008761258150),(1140,118207768879242),(1141,990912328907784394),(1142,1058469622188785869),(1143,1441220608355950633),(1145,130306826453197),(1146,119861197545673),(1147,203426094538802),(1150,121510733349021),(1151,136904768422005),(1152,127008023060630),(1153,164380478373928),(1155,136905574121529),(1156,71032730754029767500349595),(1157,1121523315976560841),(1160,12987070831177098764368),(1162,1441220604195176480),(1163,1441220604195110944),(1167,1062978720112394410),(1169,111229698818180833809653831),(1171,1139539913106366621),(1172,6789217058629136621718),(1173,9187239745015581425809),(1174,129758144544970),(1175,15101173963),(1176,128107534688406),(1177,129758144053347),(1178,139100905865373),(1179,1139531115805253786),(1180,136905573720217),(1183,1044962122311327951),(1184,986405979695562898),(1186,113808983597131),(1187,139104932905173),(1188,1139547610359103688),(1189,1058459725174284427),(1190,932325396946477190),(1191,113809252556943),(1192,27447951409),(1194,626472924144740568590060216520),(1195,76473745623136726347800776),(1196,986399382491603098),(1198,119861197529289),(1199,1139531664487506066),(1201,1040445877025063113),(1203,123708950970525),(1205,1058460275534078091),(1206,1058460275534569670),(1207,203421664428114),(1208,1044962121035997319),(1210,61147003124510512802455687912059732048),(1211,1121530459916132503),(1212,123708950970513),(1213,136904701190297),(1215,1842005786189193256),(1217,1540281106246066198),(1220,995415928602190022),(1222,139104932528309),(1223,62871558931738411075223692),(1225,116008611299462),(1226,116009685147786),(1227,118211392749703),(1228,32038674276311596202786826),(1230,15101198369),(1231,123709018407069),(1232,932356186829086859),(1233,129206643695786),(1234,986402681496584331),(1235,120960977551507),(1236,1013430876330262673),(1237,128106460790951),(1242,123155772473377),(1245,118211594543305),(1247,113259361722383),(1248,1657381842778980369),(1250,202317388120111),(1252,14832787611),(1253,8671005660219421343883),(1254,1139539913509134509),(1255,1139539913509036205),(1256,3210107309380807507974),(1260,15704498285),(1261,15100805213),(1262,1657391190574424112),(1263,8670956116774760267930),(1265,990912328639144093),(1268,13355929156955920621615),(1269,138553095626845),(1272,1058466322915647630),(1273,1013423729169260689),(1274,15570763896),(1275,136355079921832),(1276,83571004678233),(1277,117112015798416),(1278,1049465171444646094),(1279,134704805863570),(1282,15033565217),(1283,1139539913106628796),(1285,123709756276893),(1286,9187293788211378331784),(1288,1612347497450889254),(1290,8707921672960638042284),(1291,13355924648408021327914),(1293,1693419988130259000),(1294,990912328102273181),(1298,1666460512773005362),(1299,139104932765880),(1300,118209782145048),(1302,1135036313881682090),(1303,9664077871),(1306,175925887361056),(1308,8671005660219421368459),(1309,1824026575072108616),(1311,747805852612901954708832616486),(1312,10847144907794660253719),(1313,940945655644524568167362011184),(1314,1914089222441812010),(1315,1058466873409659027),(1318,1058466322915647623),(1320,123709286514833),(1321,139103321694361),(1327,1121523314298642585),(1328,1396217599444312114),(1330,166029410222094),(1331,11142099159290017587238),(1332,175925887434799),(1334,129206173704365),(1336,7416419864085382987921),(1337,16712007737),(1341,123709823328401),(1342,11142189231282564972561),(1343,127558852329543),(1345,1540340480075300951),(1347,1062978719373934731),(1349,1121498023584923801),(1350,76472675437228434505547921),(1352,66498483964537087903039633),(1354,55617266144289887205113992),(1357,7859141725703172726934),(1358,1139540462795194525),(1359,13651032017342168522807),(1360,71333560125763489681875089),(1361,936862535504150543),(1363,98967926169768),(1364,13208350699117684908079),(1366,9150422813660022513722),(1367,71032730817082911062605962),(1368,8671005666816961405067),(1370,8117553796212875042955),(1371,1103508916930273487),(1373,1040455771018895529),(1375,76472638732920062094139546)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2501412,get4 s2501412 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2501412 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17642a189390359 0xec43c485f90b02 0x176635b82b307f2 0x103420584c70159) (w 0x1762056c0d10506 0x11b436b8473088a 0x17661598498898f 0x131c36a86d70d6e)) (q (w 0x131e239846d088a 0x1b4c1d8868500c1 0x1b5c23986b7088a 0x25e40ef406188da) (w 0x11142ec86d49007 0x11cc35b846d0dae 0x11b415986d68bb3 0xb62159c4730d6e))) (q (q (w 0x15043bf8201049a 0x141425486c30332 0xa6419488910f26 0x1f343c285f90d8a) (w 0xfe4313842f0d8e 0xfb42d688010d9a 0x160c28584730d6e 0x1841d886850566)) (q (w 0x111423686d7098e 0x15c4530840a80c3 0xee41de85390d96 0xacc2c0854300c2) (w 0xfb434285e70bb2 0x200436684450762 0x11b436b84c70d8a 0x3cc12080ec80c3)))) (q (q (q (w 0xace05483ce8483 0x14ca217c39d0d19 0x23c10944c78402 0x107435541d583aa) (w 0x11f43ba42138daa 0x299c2cf441d8e8e 0x7ee131826503f6 0x1d1210fc0c1043d)) (q (w 0x4dc358447d8a3a 0x4c435e45398d52 0x1bba098c539027a 0x114229cc6f10956) (w 0x68c3a74581882e 0x1a3606a88008bb3 0x14d21a6c34d1341 0x1dec260468b8d16))) (q (q (w 0xfd438f44c18e06 0x1b3422686d28d7b 0x1f7c380471f8da2 0x1b4237dc6fb0e16) (w 0x1c0636a82010b86 0x33412f80050ba5 0xbaa2e9c2c90506 0x3c43c1857107ce)) (q (w 0x334078c17706ce 0x5cc00e82cd0506 0x174c00c802502da 0xf9e37f86c282ef) (w 0x97a20cc4190d55 0xe3401285d392be 0x11441c08391088a 0x11441c885a7000a))))) (q (q (q (q (w 0x6c00e85d28e17 0x10641c084450e16 0x5dc16486cb000a 0x1b3c2ac82ab0dae) (w 0x106616686c30c8a 0xb3420c826107cd 0x1066100868a87cf 0x13541c882cd0d86)) (q (w 0x16fc35545d392e2 0xa9c1b085190ca2 0x195c32289170a62 0xec433482330c06) (w 0x13bc100855907da 0x1b0c20c88690962 0x13540bb8777059a 0x24e40a545bf92e2))) (q (q (w 0x129c24f899f07c6 0x16fc4b687ad05d6 0x21a427284b10ba6 0x3c22dfc30912e2) (w 0x740b680250032 0x3342df82cd04be 0xa0c2b8879d0506 0x51c2374019800a)) (q (w 0x127c23a86b6803b 0x1b5c2ac87990552 0xb3436185bf09d2 0x259c0d640258d8e) (w 0xb2400c8025025e 0x9600d85a68033 0x3c600c849d07cd 0x6407881770eed)))) (q (q (q (w 0x3c613d8a948033 0x23c3a680b701d9 0x9fc0aa416d80ba 0x9c08d80f102da) (w 0x3340978a0500ee 0x20e4162416d8eee 0x2943f841778b1a 0xa044ef40a58152)) (q (w 0x19ec1828775008e 0x1e5c253427b8692 0xa0608d81df025e 0x46a162c1ad01a2) (w 0x77c08d83ad133a 0x1641ac8052860b 0x16603987ff0682 0x10dc24a852b0e61))) (q (q (w 0x85e0a8821687cf 0x14ae16c85290afd 0x9c413a8563038d 0x158e4448502838f) (w 0xa6222dc45b0dad 0x1a6420345a78c4a 0x174e30b89c08b7f 0x143427b853708ad)) (q (w 0xaac35183ff0c9e 0x14dc18b88848a6f 0x1374298826506be 0x180c1ff879f0ece) (w 0xaac35183db07da 0x2aba18bc50d0e62 0x11ac50e45378e96 0x7f413986688c2f)))))) (q (q (q (q (q (w 0x10841b2808883fb 0x16cc24a845101c6 0x109c1ea408987fa 0x16aa071c13d04ee) (w 0xd843a8413d884e 0x1a8c11a867e84e7 0x61a11ac95110f2 0x174c3e341878326)) (q (w 0x284429485208327 0x121a1b2c3ff0e7a 0x15642eb43d58e56 0x109e2f881ac8843) (w 0xf7c42d4487825e 0xab615684bc8a53 0x16ce24683f1052d 0x111e22384490f15))) (q (q (w 0x78a224c4a9153d 0x117c31941e38442 0x189622f843e8ba7 0xdfa319c4ab142d) (w 0x82c334464594fe 0x174a34cc7050ca3 0xb5c2c845d388e2 0x195c26f83990a6a)) (q (w 0x229c521470b8762 0x1cae16c827104ea 0x1b1a3a2c06114f5 0x1aaa3a8c6d70ece) (w 0xd4a09cc69f0272 0x98c0e042f585ea 0x21220bfc17f0442 0x23f455a41c180e2)))) (q (q (q (w 0x27e436a477b8696 0x18ae350862a8f27 0x15d2346c68d14f5 0x99c33f46a1815a) (w 0xffc2558a448f2f 0x1bc422e86ee8f33 0x1b3c39d85328f3b 0x1b4c3c789e88fbf)) (q (w 0x135c50848078da2 0x14cc3e78530901b 0x1bbc55486d88f9f 0x19bc2a948118de2) (w 0x206611083a4902b 0x13aa302c2210c09 0xd0c475481d8546 0x119c475482185d2))) (q (q (w 0xfca413c2e90686 0x20c64c1882b8c3e 0x3d216cc67d05b1 0x74c163467d825e) (w 0xa2e11f828a858f 0x14f2419c44b0929 0x1d6c363483b849a 0x2106151867e907f)) (q (w 0x94e1298a4104a1 0x55c0b088df0da1 0x213620b857c9093 0x1dda427c5e707d9) (w 0x182429c1ad08ea 0x77c429885581aa 0x21660af825690af 0x1faa42bc8570235))))) (q (q (q (q (w 0xf6c24946258c4a 0x34c1bf43bb8776 0x1fae15385c481a7 0xb6a30ec61d04d9) (w 0xef42e342db84d2 0x17fe2ff87f490bf 0x6aa430c2a3041d 0x3340794867838a)) (q (w 0x21840944869804e 0xffc0ff881e90c3 0x21ae033894f0d3e 0x1d0243bc94d1409) (w 0x1cec137808912fe 0x1a041f6855903fa 0x1a7c09f81ff00ce 0x2a43dc86c31452))) (q (q (w 0x7b40ad82788113 0x13ac0e187790466 0x21ac07083ff045e 0x1b443f6808901b2) (w 0x7fc00d824b00ce 0x4fc05487b90d86 0x25041e740898d3e 0x2a4004804b0912)) (q (w 0x2adc2b8422f8036 0x38c36a827b04b2 0x1dd41c8869f1452 0x8bc36180090096) (w 0x2a43dc80890036 0x55c26a838481c7 0x12c212cc7bb127e 0x1dd41c8825901c6)))) (q (q (q (w 0x6c11780090096 0x1b0c34f81ff0112 0x22603380a90f72 0x247c25c850b0a61) (w 0x1de436982bd03da 0xffc0d186570c3e 0x7fc43583b107e6 0x1a7c36187230096)) (q (w 0x6c4a787b90012 0x2a41dc80bd00ce 0x84a071c6cb0da2 0x8be004859d0032) (w 0x1dcc3bf84b90f29 0x178c36981450346 0xbfc15e822f1396 0x195c30f87790d6e))) (q (q (w 0xec41f983ff0266 0xee405e86c303fe 0x38c36586d10152 0xf3a071c69f0d8e) (w 0xf3a099c9a10696 0x4cc0714215842a 0xfcc30f82bd05da 0x85405e83b90d96)) (q (w 0x38e2ce86a70152 0x251c2b984d508b5 0x176c1c8874d07be 0xfcc30f82bd05da) (w 0x1b2c1dc8a390da6 0x2a43d383ca8267 0x187c15e82ed071a 0xa0c099808907e6))))))) (q (q (q (q (q (q (w 0x2f436787ed0daa 0x167406686cb0772 0x20ac17f40e381c6 0x38c2f1822f0267) (w 0x1b2c05483b9017a 0x1b5420b813281c7 0x1e042b541338d96 0x1b541ad84d505fe)) (q (w 0x364117801912e2 0x2a41dc80bd0bc6 0x106206cc0e30d96 0x1b0c3f282158722) (w 0x1a3c018867c845f 0x1a7c36a816f04b6 0xeb43e984d107c2 0x13541c883a9022a))) (q (q (w 0xaf4176822f0fca 0x3341f9861f05fe 0x38c06c859d059a 0x38e05e83b90d96) (w 0xbb41c7894f0111 0xd2c1f9861f057a 0x2f407186cf0566 0x167436580a90772)) (q (w 0x269446140d981b2 0x12740048405022a 0xd6a071c0a901b2 0x175a117c2610ae2) (w 0xeb409c822f0dfe 0x38c1ef83dd093e 0x1f0a071c0d901a2 0x1cc117c81712ee)))) (q (q (q (w 0x1b541ad813c84b3 0x964044822e827b 0x1ddc3678a29027a 0x38c17383df01a2) (w 0x364054849d0012 0x8be2d3829c827b 0x2409e834b0799 0x96606c80a9093a)) (q (w 0x38c3678089071d 0x22606c840504b2 0x38e039874d0711 0x2409e82590112) (w 0x2a406c849d080a 0x4bc09281de8113 0x134c3e884b081b3 0x7409c413d8036))) (q (q (w 0x96e3bb8259835a 0xfe023803f01b1 0x366022804f0249 0x1a441fe4125828a) (w 0x9e60a185ce84df 0x9ee1c48435093d 0xe441d6820b0b85 0x37c36a86d1004a)) (q (w 0x8409e80890152 0x22405480df0046 0xf7c07385708567 0x9ec32581150946) (w 0x6c01180db0566 0x9ee04480a901be 0x941e582e7076d 0x8c00d836704f6))))) (q (q (q (q (w 0xace04480a901be 0xf2c3f482e7102d 0x1bf438943858152 0x7dc0fc84ea8833) (w 0x105c30e82fe8913 0x130224ec70f0e06 0x1b5409382bf082e 0x98433186e90236)) (q (w 0x1b6c365812f01ea 0x20f442d84188983 0x130424e86fb0956 0x18842f387e705fe) (w 0xff41f683f90c5a 0x1d341f083df0762 0xee405e83850566 0x1f4400b80db0d96))) (q (q (w 0x941c8836704f6 0xe3c21a84390652 0x2a406f801b0046 0x8c010813d0112) (w 0x5e04480a901be 0xe3c1c88329045d 0x8600d8023004a 0x5e0548017079d)) (q (w 0x1b3c36689eb0041 0x35c3d387468043 0x101446180a90112 0x1ee41224025802e) (w 0x9406787a7071a 0x5c20288c30152 0x5c05488a4804b 0x35c1dc802081b7)))) (q (q (q (w 0x86054808901b6 0x251c3dd84fd0b11 0x199433186c4827b 0x8be05e82cb155a) (w 0x8bc36186650dfd 0x1b3c22883ed0bce 0xe441c78021027a 0x36c06b864d0036)) (q (w 0xf7405489ff0112 0x9400b84051186 0x36c3bb4021932a 0x1014012894b0042) (w 0x28bc3ef4021802e 0x1b3c14e862f0f3e 0x53c3d2846b136a 0xccc222850b02ea))) (q (q (w 0x12bc36184410a0a 0xd3402380490bd2 0xe443e883490e96 0x6c3a680091052) (w 0x841e087d11052 0x5c20280890152 0x2a400d80088043 0x5c202838f004b)) (q (w 0x1b5426a849a81b7 0x156c34584ab02c2 0x1b3c39d8a2f0da2 0x195c36286d30d3e) (w 0x268436187ef0762 0x2f406d800301c6 0xf0420280890772 0x36e01080170962)))))) (q (q (q (q (q (w 0x150c4ec885b0dad 0x1e3c3f3849309ea 0x1eec36986d107f2 0x10d419e834b132a) (w 0xee425880db0652 0x1b5206dc021002e 0x1b5a09ec2610ae6 0x1f9c41b84f50e66)) (q (w 0x158409e422f87f2 0x584554825509aa 0xca41c787b90d86 0x1e3c1ee8493045e) (w 0x1b4c1dc88c313fe 0x18fc1f685e70d9a 0x2a405e86d107e6 0x36c0108017080a))) (q (q (w 0x4f636780890d8a 0x1b4c0c688ab08b5 0xba4258895d0722 0x12c41ee84cb09aa) (w 0x101409e841d1186 0x8606d8021002e 0x36609780d90235 0xd04022898f05d5)) (q (w 0x1163a6807301c6 0xe3206dc0a90f71 0x36c071c6010baa 0x36e0108017080a) (w 0x6c06b86a700fd 0x22405480db01c6 0x6e0108017080a 0x28b4243881d0b19)))) (q (q (q (w 0x36e25781f703f2 0x52c33288410255 0x6bc03184a3025e 0x202c1d6881701b6) (w 0x4541ef83e10752 0xa242b889f680c7 0x13fc0fb8217030e 0x45c03184d10f76)) (q (w 0xd9c1c787d10596 0xe3408a83df075a 0x134426a821480c7 0x80409c818481b7) (w 0x205c1d885f9075a 0x33c03186c301b6 0xea408a83df1326 0x265400d8025071a))) (q (q (w 0x5c20280890152 0xeb434c401b8042 0x18e38286fe804b 0xf74251812f0049) (w 0x6c20287e5022a 0x9600b80210112 0x5c00d84050fc9 0x1ea407384a281b7)) (q (w 0x36c08a83c107ba 0x35c0108017004a 0x2a4044801b0006 0x77c092838e804b) (w 0x15c434c403f807e 0xf7c01f84a301ce 0xeb408a880b07c2 0x1ec4d0838d0752))))) (q (q (q (q (w 0x6c00180d7004a 0x22400b84050042 0x6e20380178152 0xf32010c78507d9) (w 0xdfa012c2e908d2 0x82c16e403f85ea 0x2a612786688113 0x35e43980170ea5)) (q (w 0xaac48a817f122d 0x38e39e83fe81b7 0x22aa073c1c31331 0x174c24f411788c6) (w 0x4ae2728242824b 0x4f62e388b50749 0x12ec2a082ed081d 0xd2405c8a4c8297))) (q (q (w 0x269c08840b99126 0xf0c05941118882 0x1b403585968167 0x6361618aa0830b) (w 0x25aa10ac5810da9 0xa0c350422f8e9a 0x4d40ca80ee8487 0x1d720cac0b1028a)) (q (w 0xf1417540218042 0x91647e843f1042 0x129a0a2c14512cd 0x4d40ca80310646) (w 0x656065840a8063 0x97a13dc1091281 0x27dc0a881970456 0xb7414881ea82a3)))) (q (q (q (w 0xc1435c8420832f 0xace1a587dc8513 0xe1a17ac9bb0ef5 0x1b0417d82ff8ed2) (w 0x25041a582f5002e 0xbd6084834b000e 0xd061a580071281 0xa2616482f50511)) (q (w 0x5c3c38abf05fd 0x250422184410fc2 0xbd6144834b000e 0x156217fc9c90b09) (w 0x1c5c3fc847b0546 0x5c1e082810ffe 0xa241a582ff0876 0xbd402381090d86))) (q (q (w 0x132429b885a85ff 0x5dc11c823f04be 0xf7c3ed81090b1a 0x5c3eb838f11d6) (w 0xb2417f82890876 0xbfe17a80470696 0x11c17f87170f0d 0xb34144834b05ea)) (q (w 0x197c0bc858e8513 0x1f8c3c383c10ff2 0x13408482cb0e2e 0xc1a5867b0512) (w 0x15bc362417980f6 0x122417681570f3a 0x3dc4d084af0e96 0xc1416581790d72)))))))) (q (q (q (q (q (q (q (w 0xd2c33d8289009a 0xd2c3ee810900f6 0x26ac244417980f6 0xbd63f4856d0597) (w 0xbd40e882cb0c79 0x42435c804d000e 0x5e414489a1021e 0x424182834b00f6)) (q (w 0xd2c03d871712ae 0x1d3434c41d182f2 0xba429442cb8716 0x1c5c3f187870596) (w 0x424182834b00f6 0x1b3a165c28903a2 0x1ae429142f58802 0x43c14481d10596))) (q (q (w 0xbd20e8c109060a 0x22c077805b0d6a 0xf8411f821713e6 0x1f8c3c3858d02ee) (w 0x1854536856d0a4e 0x20bc1b787f903ee 0x7443a585050986 0x26841768717060a)) (q (w 0x1664365838b0722 0x424026834b00f6 0xc00380df021e 0x1ec3ee81790512) (w 0x181c35b404d8696 0xe8c367405b8dae 0x1c3a03dc3fd0c62 0x1c4437186f10ffa)))) (q (q (q (w 0x1c00188768117 0x11840ef40df8566 0x10f42ea84a482ef 0x4bc1a080df02ee) (w 0x37e15980730696 0x110c00386490f19 0x200432588050696 0x18aa0bbc34b0f1a)) (q (w 0xfb43c2807b036e 0xacc03980670d86 0xa24026817701be 0xd2c220844501ae) (w 0x1ce1a580071282 0x1b5c25487f30fc5 0x1b4c15686670e96 0x1b1c302822107e6))) (q (q (w 0x13436186c50d6e 0x1c5c087810901ee 0xa2403980470696 0x1345238008809b) (w 0x1ee0ff8a7c80e7 0x183a06fc0e31421 0x3041fb84030866 0x43e105875081c7)) (q (w 0xa520bbc335034d 0x10c20bcc2930076 0x4b20d3c20d016a 0x3d20dbc05d0586) (w 0xd943cc41d1850e 0x85e246820283ff 0x1ec20dcc1b9150d 0x27d2144c4450b1e))))) (q (q (q (q (w 0x1a2c192826109aa 0x138a14ac3b10cd2 0xb7c38c82330632 0xab62fc862d05ba) (w 0xab2159c4b70a79 0xb2e29a85330396 0x90606780270481 0x1a2c30d84d50c89)) (q (w 0x23d423942f587fa 0x2c40db815485ff 0x21c13e840a836f 0xae067802a810f) (w 0x532182c34512b1 0x8437643199476 0x16d406340218e06 0xdc404640c78002))) (q (q (w 0x11cc2514325812a 0x55418187be866b 0xc0e02f805d05d6 0x4bc013801f011d) (w 0xd2e2538a048683 0x1dda1a0c12f0682 0x4bc1a0834d894e 0xd36097834c8683)) (q (w 0x1284239811f0055 0x3b405b83028057 0x2814013824101e6 0xd041a680cf0056) (w 0x129c08d402b825e 0x77a015c12f0056 0xc8c0978a05066a 0x740d6411f8056)))) (q (q (q (w 0x9c191c7770607 0xf3402b411f823e 0x2dc251846108e6 0x96406780ed000a) (w 0x33c043811f025e 0x47c002812f04b2 0x13744d186d280af 0xdbc1c8858f0dae)) (q (w 0x5540e98aa703f2 0xc9412080f3031e 0x2dc00f810d05d6 0x1ddc08f80cf01da) (w 0x4bc502802b0236 0x2144175802500ae 0x3b405b8005021a 0x1ddc08f812f019e))) (q (q (w 0x1b4a00fc0570236 0x15418a810910c2 0x96502811b025e 0xae1e381050879) (w 0x15e08d801f11ad 0xdfc29a82ed064d 0x23c04b806703f2 0x7b444086d0810f)) (q (w 0x33e1f687850a4a 0x33c033873f00a5 0x281408d80550402 0xa4c15181a680a7) (w 0x1b0c0e081990086 0x21c190831b00a6 0x195c30d85ad0736 0x1b3c1d883fd07da)))))) (q (q (q (q (q (w 0x154363812f0442 0xbc08d801f0012 0x14e3648a050eee 0x14141eb80210d85) (w 0x75c033807103f2 0xa0c0478097039a 0x3cc3b481550602 0x344078827f081a)) (q (w 0x15409780530d8a 0x28143bb88fd005e 0x240848057009a 0x23f2010c11b003e) (w 0x8406580b10eae 0x281408d877700ae 0x41431286d68043 0x1b5a029c11b078e))) (q (q (w 0x14c0048109126e 0x8608d801f0042 0x1b1411088490e71 0x1b0c07980bd01a2) (w 0xbc046820d031e 0x2a3425882eb02aa 0x12c1a280b5016e 0x15406c8109069e)) (q (w 0x14c36b800908d6 0x46c3bb801f025e 0x14e01086c7140a 0x9e409480b5058d) (w 0xc6c4c4805780aa 0xbac017808f011a 0x154025834508ca 0x281408d8777025e)))) (q (q (q (w 0xbc09a404b8af2 0x8e4089407191fa 0xf1c0578071024e 0x4bc02580090162) (w 0x281408d8777003e 0x414004404b8af2 0x84029804b0212 0x128a010c01f0236)) (q (w 0x12e0108461025e 0x14e0d6868d03bd 0xe2a010c0210096 0xbfc251404b8e9a) (w 0x3b4016828a80e3 0x1bcc2b7408781de 0xb1436286c7011b 0xc0c356801d0d72))) (q (q (w 0xb4c40c40af8042 0x4bc03840cf8ade 0x2be05781df0042 0xdb41b886970799) (w 0x2ac46940d985d2 0xdbc1d9410d826a 0x47e05b82788227 0x15c02480e50f81)) (q (w 0xecc1b689a304f2 0x1ddc09786830bee 0x24502811b00aa 0x7c01081130196) (w 0x69e05787770636 0xba406cc7c501b1 0x4bc0d3840b0766 0x8418d811b0eee))))) (q (q (q (q (w 0xf5436941a7815e 0x843668391034e 0x5520d3c2ed0d92 0x22e4372892712f6) (w 0x7043ac88b68383 0xbb445c83d50da6 0xc3c36686c90722 0x1ddc08d831b003e)) (q (w 0x69c0898021015e 0x33a089c0af0636 0x101c05e83dd0fb2 0x230a0d3c12f081a) (w 0x69a0e0c1130042 0x2402a81c1016e 0x1b1c502811b003e 0x1ddc08988cb0d8a))) (q (q (w 0x36417541a7815e 0x4d4204802f0786 0x4bc08981a70196 0x281408d87770042) (w 0x5c04340af815e 0x1b5c45c859310de 0x286c2a7850b0a86 0x19d424684230a5e)) (q (w 0x135c1d885910cae 0x4bc36a83d70e0a 0x46c3bb80b7140a 0x150c40b40878da2) (w 0x251c36b82ab08fe 0x35c366801f010e 0x1b1c1d5874d0d9e 0x2bc1c88021140a)))) (q (q (q (w 0x4e40a281de810f 0x21e0578087075a 0x2672057c12f0695 0x1e436140d9810e) (w 0x1e6c02f82ea8227 0xd640f880090126 0x1e408d801f025e 0x140c3c741a7815e)) (q (w 0x7dc0fc85310a16 0x218c0ab84a9034e 0xe3417684d70e42 0x18fc1d8865700f2) (w 0x1b5404380af07e6 0x1b3a03cc0d90da2 0x7c16781a78fda 0x1e606c86d500f2))) (q (q (w 0xbc2fd81350011 0x4bc06c811b00f2 0xc8c04380af003e 0xf9203cc087015e) (w 0x23a43be40af8a8a 0x14041a883470012 0x286c13080af0a16 0x96c00f812f09ae)) (q (w 0xec433a811b095e 0x151403c86d10042 0x2be36b80d90daa 0x70636182cd0d89) (w 0x18cc29e81a30442 0x1f343f386d30956 0x2bc36a854507f2 0x1e436486d10dae))))))) (q (q (q (q (q (q (w 0x2be36380210d9a 0x14f42a485471049 0x232c362822102ba 0x144443182ed05e2) (w 0xfcc31f84ab0a1e 0xc3c086840882bb 0xd1c172800911d2 0x7c097850106a2)) (q (w 0x13d2086ca050236 0x576255833102ba 0xf6421482e30c45 0xe541cc857d0ace) (w 0x211c4ee852f05ae 0x574369810d0a16 0x12bc07083eb09ae 0x19d432b86d50d9a))) (q (q (w 0xfe43e687e70762 0x1b1c05786c90da2 0x8403c825b01b2 0x257445c809080f3) (w 0x2be09784a70236 0x34413088190d89 0xddc3398575017a 0x76c01788c3026a)) (q (w 0x46c00f80af040e 0x4bc2538777140a 0x1ea44fe8574815f 0x344362881904c2) (w 0x43600f8673017a 0x1e6c20587570791 0x46c08680cb0162 0x2a42086c777140a)))) (q (q (q (w 0x1e6c20582eb0156 0x15b20aec0cb0162 0x10344ff82ed10da 0x24d416341cd8816) (w 0x3942b88041048e 0xfcc31f81cd01d2 0x24c369802d0956 0x21dc02a896b0bf6)) (q (w 0x4344ae815d0012 0x1b44502811b003e 0x129c36380af0eee 0x840438079025e) (w 0xb1c0ec809280f3 0x24e02a804104f2 0x25c04781d900ad 0x1414369405780aa))) (q (q (w 0x8fc0aa81cf106a 0xb41dc80ab0246 0x4bc09a840b01de 0x8436680b10196) (w 0xdcc1b480d70d92 0x1e43cd82eb00be 0x4bc3ab815d088a 0x281204bc0b10196)) (q (w 0x7c09780970062 0xc606582810196 0x6a204bc4990da9 0x7142a682010412) (w 0x11fc2ff868b08ae 0x2b436282210e62 0xaac222863d09aa 0x1b3c24c86d50276))))) (q (q (q (q (w 0xcc36686c70556 0x111400f80310012 0x35c46288b90dae 0x36408d80790042) (w 0x2b610686c28157 0x4b420580b70799 0x15bc06782a3017a 0x39420540af825e)) (q (w 0x2dc49a83cd00ae 0x2bc07b82790252 0x4bc4bd82430d8a 0x15436380870042) (w 0x46c00f80310012 0x1e406c80ab140a 0x3ec00980c680af 0x9a405787650cc6))) (q (q (w 0x3841f586c50442 0x2402a80330d8e 0x281408d801f0062 0x1b341f685e70156) (w 0x24a009c0d90042 0x3bc020823f126a 0x9fc20583cd016e 0x21c010812f01a2)) (q (w 0x3640048a050236 0x86055801f0062 0x8402b80130da9 0xadc091401384b6) (w 0xbec1754021816a 0xce11482a08063 0x41c0d880578592 0x17415d876b0012)))) (q (q (q (w 0x4c00f812f02a6 0x176502811b0eee 0x4bc009802100ad 0x1ebc285868880af) (w 0x1e62a2820f0da6 0x55403c882d0da9 0x34413f407980ba 0xba42ae8078810f)) (q (w 0x2dc3db40798dae 0xafc3bb85870aba 0x111404b40938236 0xb409787b703a2) (w 0x1b7a04bca050eee 0x126436688c50896 0x962af8545004a 0x9436a82870aed))) (q (q (w 0x48417583b10cea 0x1e40498097016e 0xa8c15f86d7010e 0x5540038a0500ae) (w 0x1ddc08d81070042 0x1e02e812f0026 0x1b5c36886171189 0x1b1429084dd02c2)) (q (w 0x1ddc009812f010e 0x961c88a050236 0xbac1b6829b0ff5 0x63c07a80b7004a) (w 0x1b0c369808f03f2 0x6ec02880490086 0xb40038199036a 0x4bc083802102aa)))))) (q (q (q (q (q (w 0x281408d87770026 0xb4076400780ba 0x32c058802102aa 0x4bc00380090206) (w 0x46c3bb8013003e 0x2ca003c05d140a 0xb41758155044e 0x40c06580b10eae)) (q (w 0x15402f8009026a 0x46c502805d000e 0x4c00f812f0eee 0x4e2958566800f) (w 0x200a00fca0b00e1 0x86097825b028a 0x96c2f886ad03bd 0x21540ef4025825e))) (q (q (w 0x10e097825b0946 0x4bc253801f000e 0x8e40914007800e 0x65c01a8162803f) (w 0x1e141d885f90a42 0xc241aa404987da 0x182a001c0030f5a 0x4422e40518336)) (q (w 0x17d41754011801e 0x1760b586c280af 0x7a202fc2ab0f2d 0xa9c16e4071854e) (w 0x1b2434d86cc80f3 0x1baa043c6cb0da2 0xa62047c221077a 0xb440bf4093865e)))) (q (q (q (w 0x24a2055c663012f 0x24c30740af850a 0x1c142d54093891a 0xb5414940b38daa) (w 0xf6419540b78442 0xec42fc80da818f 0x13a4065c3f90bda 0x1ec415585fe81a3)) (q (w 0xa435b40d98dae 0x36e2e482528053 0xe1a072c0d70d95 0x19c0f740e99506) (w 0x3ee269838d02ae 0x3be05880c901dd 0x5741e683e10081 0x1060a1840b118a))) (q (q (w 0x26a2072c41701c9 0x14d2083c475028e 0x9e2086c39b055a 0x115414e40b5816a) (w 0x32c37c41218726 0x4a632b810c8247 0xa9c152820901b5 0x17e403c812881b7)) (q (w 0x4b60ab877e80f3 0x4d6400864b12c5 0x5c4508a4702a1 0x1cc0b989710e86) (w 0xe1a09ac349026a 0x9f20a2c2fd0756 0x23f40394147804e 0x54e09785f082a3))))) (q (q (q (q (w 0x14f41dd821d0ac9 0x199c1d886750a8a 0x248c219415d87e6 0x36c16d416386c6) (w 0x195c20f897482d7 0x9a429f816a82ff 0x17e43708221098a 0x5ae1f985a90762)) (q (w 0x63e0cf851309ed 0x9ca0cbc84508a5 0x277429a819f8396 0x135c138827505a2) (w 0x16540bf84948363 0x104c0e3417f8762 0xb841af81c8836b 0x1b2c20d870a8393))) (q (q (w 0x154400941cd800e 0x51c004401384e2 0x4bc5058052828f 0x6d60da849680a7) (w 0xb7a0e7c55505d5 0x20cc37a41d18412 0xe6c37341d38dd6 0x74613281d083af)) (q (w 0xc120ecc8910881 0x32c38841098212 0x77e22b870c83b7 0xec432b82cb09d5) (w 0x55c1dc849a83d3 0x24042688407017a 0xc7a0f7c4e50602 0xfa428e8571023a)))) (q (q (q (w 0x155433c87e10782 0x4763c382eb115e 0xee442d88f30b11 0x7de29e85410a86) (w 0x215a0cbc235032d 0x28c3de41f988d6 0x5143f888290176 0x4bc47e810505fa)) (q (w 0x29fa051c0a50692 0x13e2052c15709aa 0x72424a40bb8652 0xbdc0d24105873e) (w 0x136c111821b03fe 0x204412b879d0393 0x1bc436c86ef02c2 0x81e1f9863f0b52))) (q (q (w 0x4161d886570209 0x826037859b0b61 0xcea106c3bd106d 0x10441cd848505e6) (w 0x75c0e9420f882a 0x75e09d821483a7 0x1f2a0cac3c70329 0x10ec22083b91176)) (q (w 0x8560ca8009069e 0xe0210ec3c70c85 0x18dc51d860d07a6 0xfd42d7853d095a) (w 0xfcc33386d5072e 0xff431886d70242 0x105400889d08243 0xee433086cb06ea))))))))) (q (q (q (q (q (q (q (q (w 0x236c29e85410a86 0x1654242878f02ee 0x1b1c36486d10442 0x199c1fe86310c36) (w 0x89e1fc87e707e6 0x205c36885431449 0xfcc333895d01ae 0x1b444648214846b)) (q (w 0x1b540eb817f0d96 0x11141f986670d92 0x15e4277813b092a 0x75e256854082ff) (w 0x15143ad82b30acd 0x2f40a542158442 0x179c3c782210cc6 0xfcc333863f07da))) (q (q (w 0x28bc4df85248297 0x8fe28585068473 0x1b0a0bac1e102e9 0x78403f41af835e) (w 0x6f60f081bc80ff 0x1b0a120c1e1059d 0x7d436141f383e6 0x7c60f886c283eb)) (q (w 0x2422121c1e10e6d 0x1c94361424783c2 0x9660f087b284a7 0x64212dc1e10e91) (w 0x78450a419183c2 0x9e60f0875e84e7 0x212a13ec1e10a6d 0x7840c5427f83c2)))) (q (q (q (w 0xa062f586c28317 0x1b0a0b8c1710d85 0x7841084285939e 0x1d603a86c28423) (w 0x18aa0eac1e103a9 0x6e436141e183c2 0xa2e00386ca8373 0x20e042808303d9)) (q (w 0xe0a042c3bd0279 0x73c2b8413d882e 0x8dc0a641cf89ca 0xb6c082860d040a) (w 0x108c16f81d10ace 0x17e433a828b083e 0x135c1d8884d0afa 0x1b4436a86cf09de))) (q (q (w 0x4162bc824b0e0a 0x126433f848d0705 0x41436386d70556 0x1b3c36a824b0e0a) (w 0x1a4c3938214820b 0x1ff42fc85fd0bbe 0xa6e32d86b6840b 0x1c1433f86510552)) (q (w 0x81436b429d8496 0x1b443638105053a 0x852102c24b0e0a 0xfb43e686750bce) (w 0x9436b83f90762 0x81412587050da2 0x41636a86c7020a 0x15d42b888f713f9))))) (q (q (q (q (w 0x1d840fa8508840b 0x251c175895d0692 0x15a0fac4af1086 0x2bc23b81550c76) (w 0x2f405f820b0286 0x1b1c32a86630d6e 0x17e433f86690546 0x15e1f685e70762)) (q (w 0x44c25a89f10d39 0x9b43ef85310722 0x194c30785530a32 0xa9c2e085a50cde) (w 0x1b4404b85dd09d6 0x98c36382210d9e 0x7d4365805704ca 0x13bc25782851086))) (q (q (w 0x1f342f685790abe 0xec432b862d07f2 0x85608283fd0c42 0x55420588f71059) (w 0x11140558611017a 0x1b2409d8485052a 0x1f342f684ef0d9e 0x179c1d8862d07f2)) (q (w 0x12bc142810507da 0x2ae10a86c70442 0x121410780e30cb9 0x1b44364813b0b2a) (w 0x13bc05586cb0d9e 0x188430d83b10c5a 0x552055c21507fa 0x1b32057c0af1256)))) (q (q (q (w 0x33c07b8625010a 0x4bc05780bd002e 0x33e14282210516 0x66428580b70a65) (w 0x21c419485090a02 0x1b3c06786c90276 0x1ddc502828b095e 0xfe42f6811b0d8e)) (q (w 0xff430d83b10cae 0x2ae08280ab0da2 0x95c10f80c30cb1 0x25744a440b782c2) (w 0x1d3c01b80e6819f 0x1712071c6ef0a4a 0x38c11082a7016e 0x15640e886ff0466))) (q (q (w 0x1e141d885f90402 0xfcc33383ed0bce 0x1a2c0cf8530816f 0x195c2bc8a7309aa) (w 0x1bfc11982010762 0xec42fc855903a2 0x41405580e789de 0x6ac04d85d0833f)) (q (w 0x95401b800d0386 0x14943a7875b04a2 0x5642e2409b82c2 0x884153875b054a) (w 0x804534809b0dde 0x3d4058800882b3 0x664409850281eb 0x17120d5c2010e9e)))))) (q (q (q (q (q (w 0x1bbc11082930336 0xb4c13282630356 0x15e4277815904c2 0x1e141d886570bf2) (w 0x199c1f685ad0bce 0x2ac257819f07e6 0x29a2055c1050abe 0x1aea04dc2010136)) (q (w 0x1c7423a845f0302 0x25c27582a30552 0xfb42d6822100ae 0x7d442186cb0d8e) (w 0xa14055810509de 0x24c42b64057895e 0xee42e38543102e 0x98433180bd0816))) (q (q (w 0x179c3638221040a 0x4141f9866707da 0x1ab405f405780ae 0xfb42f386630ca2) (w 0x1adc52986aa817f 0x99c04b84eb0552 0x1b1c1f685ad017e 0x2ac27780570d96)) (q (w 0x38a02bc0ab004a 0x8042ac81d104c6 0x1e141d885f90dfe 0x39c02b40bf87da) (w 0x940554057820a 0x342cb405780ae 0x584292821f04ae 0xa4c0cd85c50b3e)))) (q (q (q (w 0xb4c132826302f2 0x884145820102b2 0x171c26a88fe8157 0x102c17683b9097e) (w 0x179c12b80bd081a 0x38e1f9863f07da 0x39e27780cb0dad 0x1ca0cdc6c700ae)) (q (w 0x2e61a480b91122 0x1b2a0cfc4e90dad 0x2dc0b080e381c6 0x1bfc27482610e1a) (w 0x2fc0d5c2210abe 0x15c08284ef0336 0x1cc40cc823e817f 0x1b3c3d88457106e))) (q (q (w 0x1b5c14586cd077a 0x11143fd419b8442 0x158c28581dd0e62 0x15bc0cc80f70a06) (w 0x88436b82ab08ae 0x2fc25780570d8e 0x18e41df81d683bb 0x75e2d2859f0b2e)) (q (w 0x43c2a18321120d 0x1b3442f84a300c2 0xec42fc846f094e 0x18636b82ab011a) (w 0x15c363822100a6 0xa2c097810503ba 0x30c0bc859680af 0x2360fd8257043e))))) (q (q (q (q (w 0xce202bc057017d 0x83437540bf882a 0x16e2082c6ed0dea 0x30406181010002) (w 0x16b41d284bd02f2 0x105c059410187da 0x1b2c087c6d50d9e 0x2ce05986ce83bb)) (q (w 0x35c0eec24b03b9 0x5fc02041f580ae 0x1e4c05e86b7088a 0x48415182a9092a) (w 0x4ec0598651074a 0x1fdc36786c90a46 0x12cc277824b0daa 0x7d4363822100ae))) (q (q (w 0xa6c36b404183ba 0x148c32880d10552 0x92c36a87f70d8e 0x19a2020c04109de) (w 0xfb42f3867f01b6 0xa9c0bc40b38442 0x59c2e5859b0b7a 0x3042708549107e)) (q (w 0xed42f685e70186 0xfe41f683a50b22 0x28c52340db8442 0x1b3c20b80da8147) (w 0x10414584b30243 0x1b1c12586d50fee 0x9436b416780ae 0x36c3e683f10b5e)))) (q (q (q (w 0x1fdc14583f9074a 0x59c36382210496 0x10402b84b30daa 0x168401a842c8083) (w 0x9ac2f2814d03ce 0x30415382a50eb6 0xa2c16c85e70186 0x80411083ed074a)) (q (w 0x1b543fb86c70dfe 0xd244a040358496 0x16b40f1876681b7 0x59e15586030bce) (w 0x216201ac0350081 0x59c36b40418186 0x2cc363417f87da 0x92c02b82410966))) (q (q (w 0x9844c6815483bb 0x904140828503ba 0x776125803500ae 0x15c01a81ef0239) (w 0x554185805c823b 0x44401587a30012 0x119c1a181b90cbe 0x15c120811d0a36)) (q (w 0xae254824b006a 0x176272851d115d 0x552088c4b30165 0x1b944bd857500ba) (w 0x44413082670d56 0x90401588270d8e 0x774125803500ae 0x20e41ee85be80bb))))))) (q (q (q (q (q (q (w 0x44646282eb0aaa 0x15d208ec58b05d5 0x99c05941b9839e 0x73e25986e50d56) (w 0x12cc2738a730165 0xda4493802883c7 0x14740d781110a0a 0x1b340e781e302aa)) (q (w 0xa2407c85048053 0x55428e81af0586 0x37435586e512f6 0x16b431086290302) (w 0x11241de866d0cd6 0x1b3411080290d96 0x9040ee805d0d8e 0x1b3c125803500ae))) (q (q (w 0x176462811c8053 0x55428e81af0319 0x46c37280ad12f6 0x15c01a8a050eee) (w 0x214c16040298052 0x3e62ab86e50262 0xa612582410051 0x199c29e808f0925)) (q (w 0x1394236408f87e6 0x155c308856d023b 0x90a098c86502aa 0x53c142847d023a) (w 0xccc175411d8262 0x20b424f81890aaa 0x23b2098c4e70aea 0x4740aa81310056)))) (q (q (q (w 0xa422f86110496 0x20fa015c03500ae 0xccc1308157109e 0xbac272849f0aea) (w 0x20e43d185550686 0xd4014845f0056 0x1b94095402b80ae 0x4ae0aa861108da)) (q (w 0x1b2c098c543011d 0x474254805d105a 0xd4015824b0052 0x98433f405d80ae) (w 0x281c15184e70aea 0xa4095805d08e2 0x6261258057006a 0xac254808f0d95))) (q (q (w 0x11c428d85890a86 0xd408e812b00ba 0x176014824b00ae 0x17602e80070311) (w 0x1b2c25481311071 0x474015805d0222 0x92c02b80350052 0x1394098856c8257)) (q (w 0x444365812b08da 0xd4014811d0952 0x174015824b00ae 0x11c449787a28057) (w 0xa6014805d0056 0xa9c05982650b89 0x1b1c11082930196 0x157c02b84b309de))))) (q (q (q (q (w 0xfcc33383ed0b5a 0x2544307402b806a 0x1ddc34a864680bb 0xac0978007140a) (w 0x554266822d0bc2 0x140414081f303e2 0xdac293819904e6 0x15c01480350172)) (q (w 0x91c0b880088057 0x76444889a70f96 0x15c01583430eda 0x8040f4402b8052) (w 0x44601480e68173 0x2a2c2b8411d8d8e 0x1ddc29e854312f6 0x12a4363811d0442))) (q (q (w 0xfcc33380570056 0xae1258241006a 0x4ae0cd84490d99 0xfcc33380290222) (w 0xe3c08983b68223 0x15cc27284c3070e 0x12a431d808f0a86 0xca406e85010d5e)) (q (w 0x1bb43758105077a 0xac1fe86210222 0x35c36580290a4e 0x1bb2047c03500ae) (w 0x37601480e703a6 0xa2a047c08f0056 0x39e1f986670256 0x23c36380290056)))) (q (q (q (w 0x94c502811c811f 0x1e4383408f811e 0x2cc2d680cb012e 0x25e1d883ed0246) (w 0x32e363802901cd 0x23e015808f01ba 0x3763638029033d 0x15640e882630fd5)) (q (w 0x372073c2210dfe 0x13a407340dd8196 0xac06e808e81cf 0x28fc2bd883a8057) (w 0x1e1433385cd0f9e 0xfb41f9859f0cae 0x156413182650762 0x13bc37a86ff0402))) (q (q (w 0xd42af80570966 0x199c073408f8052 0x23c1d883f30bf2 0x47406e827d0952) (w 0xd42af84b309de 0x23e01581bf00ae 0x1be41cd80b9012d 0x25e27780968173)) (q (w 0x1b1a068c0d10e0d 0x23c259855f012e 0x13a402b80350052 0x13bc36380d10172) (w 0x15c01a855f0966 0x6a2047c08f0052 0x40401d826304ca 0x1b5c1558457097a)))))) (q (q (q (q (q (w 0x4dc215828b09de 0x1040bc81d68077 0x199c169826304ca 0xfcc0bf85e70b5a) (w 0xa2c277803b07da 0x12cc36386cf0442 0x23c01581bf0052 0x32c047402b80ae)) (q (w 0x90408e402b8056 0x2941bf403b8496 0x4bc030404183da 0xac36380530442) (w 0xa401d828b006a 0x1b2c26b814a8053 0x1b443638705021e 0xae014824b0daa))) (q (q (w 0x12ea01ac2e7022d 0x1adc1f787350a5a 0x111423584950702 0x1e3c2a0863f03ee) (w 0x1b4a01dc3f30cce 0xac01486cf044e 0x265c183801a80a7 0xd401884068037)) (q (w 0xb9419e87e28063 0x24410e40318062 0xca435281130e2e 0xc437a883d0e52) (w 0x1bc43768009078e 0x1f9c1d886570a72 0x6c026802907f2 0x1acc0cb86b0806b)))) (q (q (q (w 0x143402f84370e62 0x17e40ed81d10dae 0x240ca83b10cae 0x6c01a88d90062) (w 0x6e026802b0052 0xa4368803b0d9d 0x1b1c110801b0d96 0x63c42283188037)) (q (w 0x1b5c4ec83e70a9a 0x1b44367878f0f42 0x195c2fc81db03a2 0x8841fc87e70762) (w 0x14c01486c70036 0x1c7c11a86ca8037 0x1b1c110801b0056 0x14c01483f30cce))) (q (q (w 0xc5c16b81008037 0x14f454f854d0556 0x8841f986670956 0x7e40fb402b8516) (w 0x2a7c366802b0dae 0x46c25582210232 0xa2c36986d10d8e 0xa41f986670036)) (q (w 0xae01486d28037 0xac018c4ab0da1 0xfcc333845f03ee 0x1b1c110801b0052) (w 0x1b5c02f86aa806b 0x1b5c15580888077 0xec42fc803b0d1a 0xd601a86c70036))))) (q (q (q (q (w 0x150c365895d102d 0x60201dc53d089a 0x92c34c86cd020e 0xee01d86cc80a7) (w 0x1b4401584ab00a6 0xfcc33383ed0b5a 0x1b1c11080350036 0x14f401d83f48057)) (q (w 0xfcc33386d10956 0xac01a822103b6 0x1b2a015c6c70052 0xfcc33382210e3e) (w 0x150c14e86610077 0xc42a0853d0772 0xfcc33382210da6 0x6c01a86c70056))) (q (q (w 0x19841fa40538052 0x150429e83b90a86 0xfcc33380310076 0xd401581db0442) (w 0xae363802900a6 0x6a018c12f0ee5 0x27a01ac02b004a 0x1fd4196816509b2)) (q (w 0x20f422e84bb0ade 0x1b5c3da81770556 0x1a1425585410d92 0xfe43f3863f0762) (w 0xfcc33382210516 0x6c01086d30da2 0xa401580350d8e 0x170411188148037)))) (q (q (q (w 0x70c008802b834a 0x28d41318a650efe 0x1bfc0b084d709b6 0x1bbc29c88110de2) (w 0x1e141d885f90496 0xfcc333863f07da 0x38a01ac01b0052 0x56405b816104c2)) (q (w 0x179c1d885f90e12 0x6c01a86670442 0xa41f6878507e6 0x6c29f870f0abe) (w 0xb443ad403b8052 0x88426781610bb2 0x18d454e86dc80a7 0x1f3c0a6815f0a16))) (q (q (w 0x80437f81d10efe 0xa9c029816b0d7e 0x181426782a3054a 0xd4110803b0346) (w 0xec432b85f90496 0x6c1f685e70f0a 0x8c424940358af2 0x1dfc1fd81a50a82)) (q (w 0x17cc26d80c30182 0x2044378820702c2 0x1e1412586ef0a72 0xfcc333863f07da) (w 0x26a01dc01b0052 0x17e438480ab04d2 0x16b42f387850762 0xa41f9866707da)))))))) (q (q (q (q (q (q (w 0xa2c01d85790036 0x14c3684057806a 0xd4145803b00ae 0x6c1f685e70f0a) (w 0x19c1c486e6806b 0xbb4194837b0722 0x17cc41e879114ca 0x14e437886f502c2)) (q (w 0x1e141d886570dde 0x1f9c1f9863f07da 0xd400d802907f2 0x92c0d5808a8077) (w 0x6c01483b10bf2 0x77a02bc03b006a 0x14e11081a300a6 0xaac0b0808d0515))) (q (q (w 0x1c44384805702ce 0xd401d822100a6 0x1e142f385ad0036 0x1c1200dc02907da) (w 0xd625980b30496 0x211c03c82d109e1 0x15c42a1853d0cae 0x135436486d30d9e)) (q (w 0x16b41d880d714e6 0x8841f9866707da 0x12cc059826904c2 0x6c36380350052) (w 0x1b3445988088077 0x1b2c1f986670fb6 0x1c6402e807880a7 0x6e41ab80530d92)))) (q (q (q (w 0x18b401d86cb0d9e 0x98c13482610762 0x1b1c01a84b30166 0x454092403b8036) (w 0x15d438d869e80a7 0x14c35586c90d5a 0x99c01483b10cae 0x98401a803b144e)) (q (w 0x6c25986c70166 0x1b5438281208077 0xa2c00d84b30496 0x168a029c03b0d8e) (w 0xa2c04985b301fa 0x13c08f874c80af 0xbb41c7838d0c02 0x30436780570d3a))) (q (q (w 0x1b341de80850186 0x14c48588b912aa 0x281408d87770226 0x1c00d84b10da6) (w 0xff431486210516 0xa401d86c70442 0x2352027c03b0042 0x5540568a8d00ea)) (q (w 0x1b340fc80f9036e 0x1ddc08d8a05025e 0x1c540b1887a80af 0xc741ed86cf01fa) (w 0x21419888350182 0xa0402b83bd1012 0x12c436980530d92 0xec432b828b0036))))) (q (q (q (q (w 0x8841fe86290c36 0xfcc333803b0d8e 0xec012804f0052 0x1434459857e8077) (w 0xec434286d70556 0x98401d802903b6 0x1b1c01a84b30166 0x10ac06c401b8036)) (q (w 0x153418b82d70202 0x46c08c828b0d46 0x1b4c11086d70556 0x6c363803b0052) (w 0xaac4ed87f4806b 0x1b1c01a86d30dae 0x1a1400d812f0076 0x92c12080290762))) (q (q (w 0xf8405883ca8037 0xa623586f7024e 0x98c15886570f9d 0x80437f85590762) (w 0x13cc1a940358a7e 0x1ec2178069073a 0x13e00d81c08077 0x71a029c01b0d89)) (q (w 0x1af4397844f0836 0x203c0a983f50dae 0x1b341de831d0532 0x1b5414583290692) (w 0xec434286750cae 0x15e1fe86290da2 0x6c202ec16d034d 0xec42ac86ff0cae)))) (q (q (q (w 0x1b5436386d109d2 0x24b202fc04f09de 0x17428586c700ae 0x1b54368820113ba) (w 0x13c02f83b10cae 0x50c079405780a6 0xf5c39d8027019a 0xe4435b87630d9e)) (q (w 0x170c39a826106b6 0x1b4410086ff033e 0x14c02786d50d8e 0x135c3b9879480bf) (w 0x1b54368820100ba 0x17c1d88657025e 0x15e027805700a6 0x109202ec0bb0b31))) (q (q (w 0x15844e2868b06c2 0x18e432984ad0a7a 0x199c0b485a5051e 0x9d42fc86570f0a) (w 0xfb41f982a5054e 0x8042ac86ff0762 0x12cc02784ef00bf 0x6c36386d500ae)) (q (w 0x1e14152807080c3 0x8041f685590dfe 0x68c038c4b300d3 0x15c02780610da6) (w 0x1e2a030c6c70036 0xd8c26f86cd0c12 0x17bc345815107a2 0xe441d5874d098e)))))) (q (q (w 0xff4310820106f2 0x203ac3b10cae 0x19c2da81eb0342 0xbb400a838d018a) (w 0x28c36688310902 0x1d44b580090132 0x281436780e101ca 0x12cc3bb811b02da)) (w 0x15c14586c70daa 0x1e141fe86210402 0x1b14030804f07da 0x18036)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1117021915238228154),(1,70730683825116388485349511),(3,1761313),(8,58830784421895),(9,114861826256153809535860789),(11,14161666199),(12,136903090692231),(13,1523767),(14,15100780689),(15,54710497992602620552970380),(16,15101190177),(18,16980385825),(20,626463856463079548295373340825),(21,4125806661722748463916186885165013367534190598),(24,139103322103841),(25,56826413423925238221193362),(26,4612172463265928306720),(29,111233499189733038693408785),(31,826971452515142071626267508750),(32,6775072593222726550616138966229006),(33,15100772385),(34,64080706283422559432220811),(36,17115007236657680241898577332734746642),(37,954876934013198478),(38,14698537099),(39,1523758),(40,2515288693821337037996725352390699),(41,1523894),(43,136354878578874),(44,936862535705043083),(45,1441290429693026336),(46,569517103240215940451745456170),(47,36573917212485760168878112),(48,136353334902816),(49,136351656042528),(50,1121522764475728040),(52,3763401533104731799584),(56,8522661504121796116512),(57,1058466873409659014),(62,8671010166567827783815),(63,648596970684858415),(65,11142198237931459846161),(66,9186888424105894625302),(67,1035947775425626200),(77,792375328035974368406157058095),(80,1531950),(81,581901642195339221187691700257),(84,247724370401951767),(87,75261978671634284522160273),(90,66497598507309101627875467),(95,2150175605256508026951318419103754),(99,289705475539051487867500118022),(103,76473745605121778149613772),(105,6775072593529606585026371066912782),(106,123708548259985),(107,15503909071),(109,8670956120623520366738),(111,58830852251686),(116,103370832354941637258575959),(117,55616380669045303061651592),(119,6789226065828391362707),(120,55315034689386229911437448),(122,55616491367525792491831430),(125,6125859696912937899834266526113839),(127,2139948428184489377798),(132,986401031759044747),(134,8357263916844940415671103060803616),(141,15033663521),(148,1020098863909314469026653896736),(150,166037463359530),(153,1117010361842286614),(154,614089292400860168194367111351),(156,10201727009),(157,13825220689),(158,563016480385065016),(162,1040445326933696657),(163,527426233476203905599208038538),(174,309521583849220023222610124840),(180,6125540256393235927987932551790632),(186,819747502366441519),(194,1751943688910684175),(195,127006882013353),(197,126455045496879),(200,62870489020577737673375791),(201,3837278590188277342222),(207,138542424907808),(210,32340684347767820887670790),(214,10470228001),(218,7708226811039945298479468128043065),(220,1139547610426212536),(222,837764100167647279),(228,2170477826132028573551424950362150),(230,66525755678753),(232,175925551767584),(234,62870673546573516261883951),(240,1360166255457517582),(254,25841274978329),(255,481941788131934246),(257,50583642497050),(260,2877773149089082458118),(261,1179697),(264,12148154415),(265,136349643120727),(267,3579078226799849906202),(274,4125806661722667334278981204302932207502417930),(279,1058462474557333643),(284,927820694988185647),(289,8560329705972183662639),(290,71032472540144030755012755),(292,1540279456911474758),(300,8670987639222432776239),(301,8523413684433464639535),(311,47834259308566),(316,11142887365091176865806),(317,8080637785666252587147),(318,8670987648569691291695),(319,1035925232282550319),(325,704545),(330,53331683049504),(331,1558296054712647706),(332,1558296054712647754),(335,1585320401323098192),(346,37478951172067865624117276),(350,1540278906820018198),(364,4026990640),(369,216059672625224),(375,297137346941367964621597106216),(378,8523143403577723453454),(380,846849518089044367295929499720),(392,569517102945257196904988704902),(398,1558295504688332826),(412,32039633624114613744893962),(415,1139539912234213546),(429,16644243513),(435,113813212414094),(446,1504246261309063238),(449,68727597629496),(471,123709286916241),(472,413),(477,53882311598165),(502,432),(505,420),(506,16913465461),(508,416),(510,428),(511,424),(531,1139534411521523745),(539,68723436552224),(547,1747449987975569480),(550,13651072556336153288754),(558,58830784872486),(567,123705796829329),(571,1139547609218121885),(575,563013731606028348),(576,1540281106246066246),(577,3948067150369521066031),(588,68727597662268),(610,66524144861216),(611,202317387923503),(629,4026925088),(630,1117019716348870822),(636,58830784905258),(637,58830449360938),(655,1058458625931321514),(656,26391433527334),(658,463901001410535438),(671,66524144853024),(679,563016480049397819),(684,4026916896),(690,7626495532557135603380718192197672),(702,66527366414392),(724,3449143),(729,856683826994317094600625569815),(731,13872496536165609562167),(733,158882920235048),(738,7504798598752546588746912274677800),(755,3547447),(759,544988887400505424),(769,3547457),(780,3481935),(781,3514703),(784,3514711),(787,3416411),(788,3514715),(792,3514721),(793,13355924651156800397354),(799,3449191),(800,936862535234707471),(803,8523413693231168536710),(807,3481963),(812,6125438744705404038538038238920710),(814,12618036867212570648598),(819,3449203),(820,3758489632),(824,1139547610627408053),(827,1558296054712688666),(835,8560329705974331482318),(837,6979977264),(846,1540350925234430022),(849,68727262240828),(854,139103321661585),(860,138550948626493),(862,1693492015001288760),(895,3758481440),(896,136354877538351),(898,16644489273),(906,1504255607157899334),(907,113813011112078),(917,7708226869975226601152781841039408),(918,8670956116774760177821),(920,68726725247035),(926,3481959),(930,123708481151121),(934,116562259992721),(935,11142297321521979711530),(936,1441290431706366000),(938,175925618925600),(944,1058466322848489614),(951,563008783803605040),(952,1657403834689511472),(955,15033630753),(956,3481903),(959,166029410254886),(961,136903225057464),(962,3547439),(963,139103053766856),(964,3416445),(965,213310893555784),(967,15704318051),(968,1657393389530382383),(970,1657463217041768496),(975,3481969),(981,138554371711148),(982,1040445877024596103),(983,1062978718434410635),(984,138553499271261),(986,126457662332999),(992,8264934056631018258465),(995,1504245710948802574),(996,1693419986251063352),(997,129207784136843),(998,3416435),(1002,129207784038539),(1011,3416427),(1019,12214804537),(1027,13356496678129605500975),(1030,1612355194233610278),(1037,1058466323049431179),(1039,1914056233065988110),(1041,15101173920),(1051,563003285842837578),(1054,1630371791766306890),(1057,1139539913509298381),(1065,139103053217825),(1070,1657384043010449455),(1071,63777782030386),(1075,10994750418568285085706),(1076,6789226065828122861703),(1082,1441182120482701337),(1098,1360178899908419598),(1099,139102986346675),(1101,1666468766895857746),(1110,136905573703833),(1128,842258351462817825),(1129,626446022704158281875865084041),(1143,1441220608355950633),(1150,121510733349021),(1153,164380478373928),(1157,1121523315976560841),(1160,12987070831177098764368),(1171,1139539913106366621),(1177,129758144053347),(1180,136905573720217),(1184,986405979695562898),(1186,113808983597131),(1195,76473745623136726347800776),(1196,986399382491603098),(1206,1058460275534569670),(1207,203421664428114),(1217,1540281106246066198),(1233,129206643695786),(1247,113259361722383),(1254,1139539913509134509),(1256,3210107309380807507974),(1260,15704498285),(1265,990912328639144093),(1268,13355929156955920621615),(1269,138553095626845),(1277,117112015798416),(1282,15033565217),(1286,9187293788211378331784),(1299,139104932765880),(1306,175925887361056),(1308,8671005660219421368459),(1311,747805852612901954708832616486),(1313,940945655644524568167362011184),(1320,123709286514833),(1327,1121523314298642585),(1330,166029410222094),(1332,175925887434799),(1336,7416419864085382987921),(1341,123709823328401),(1357,7859141725703172726934),(1358,1139540462795194525),(1361,936862535504150543),(1364,13208350699117684908079),(1368,8671005666816961405067),(1373,1040455771018895529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2501412 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x15fc24c844f0ac9 0xfd4155801311de 0x4d436680310dae 0x17e433a86850002) (w 0x1b1436386d50762 0x15c030828b0036 0x2541c8868a8003 0x133455d802d09aa)) (q (w 0x137c171401589da 0xe441e885b10d16 0xd741c5804b00de 0x13ec4f483290072) (w 0x281404080150952 0x4bc36a83790eee 0x55c10083f90fce 0x68c3bf800f00ce))) (q (q (w 0x1a8a007c3ed0f0a 0x1e543a882ab0ac2 0x9e400780310dae 0x1b1c36a80570402) (w 0x1e141d886570bf2 0x13c00086d307da 0x600d86c500c2 0x12c424082ed01f5)) (q (w 0xa9c1488048801f 0x156418e8099054a 0x1b4436680090402 0xfe412c86270652) (w 0x210c06786cb1562 0x9f400080530032 0x56363804f095e 0x1e1c3b0814500fd)))) (q (q (q (w 0xc6026834900e6 0x1a40cc833f0371 0x12cc00d86ff04c2 0x6e201cc04f0002) (w 0xe436340498506 0x12e0cf86c68073 0x12c01c804f002a 0x25b41754015809e)) (q (w 0x2a6c01783110e9a 0x2406480eb0162 0x1c09780191472 0x1ddc1418a050236) (w 0x1340518008805f 0x14c017811b0032 0x249c0de40398002 0x11e419f83a700b2))) (q (q (w 0x126000804f0092 0xce41d08415053d 0x152c1ae863101fa 0x20dc39883fd0406) (w 0xaac36789eb08fe 0xde41de80490dae 0x46c3bb828b09de 0x14c01786c7140a)) (q (w 0x5401c86cd0002 0x1ada00ac0150042 0x201c154850b153a 0x15643f382a30d8e) (w 0x12c027801507f2 0xcdc112402f809e 0x8cc153815b0f9a 0x13ac29083f909f6))))) (q (q (q (q (w 0x1b4c10081a30cd2 0x1b1c368878f0d9a 0x54000855f0af2 0x1c40cf802f009e) (w 0x5436981a30036 0x1b42017c6c7009e 0x68c029801900ba 0x9e403386c70da6)) (q (w 0xbc00383ed0f0a 0x13c10080150002 0x124400786cc8033 0x1e5434589570722) (w 0x6448584cd09aa 0x195c310878502ae 0xec41fe83ed0a42 0xa2c00380010962))) (q (q (w 0x1b4c0d18201005e 0x1b3c363804f002a 0xa52000c02f0042 0x1b3c364839b0402) (w 0x17a007c001009e 0x15f200ac0690346 0x6636a835b0426 0x1f1a017c0d50e89)) (q (w 0x1a7c3b881e10972 0xaa435b801d137e 0x1b4436482010ab2 0x1e7c3bc86190d8e) (w 0x13c000800f07fe 0x129c51383ae8073 0x156437f86b904c2 0x12cc00a4049803a)))) (q (q (q (w 0x13c00d86d50d8e 0x52435440158072 0x7b44df801d0092 0x1de400081fd02fa) (w 0x171437f820107fe 0xaa415381a3051e 0x156421b8069054a 0x3c00d82010d8e)) (q (w 0x199c2af80390966 0x3e027801507e6 0x13a00ac1930d3d 0x4367813b0e02) (w 0x1b5c0da86bc8073 0x19d434286ad07ea 0xec40e680190cae 0x1b2400786d50516))) (q (q (w 0x6601c86d10002 0x6436489bf0029 0x1b4426b804f0402 0x1b54007828b0f6a) (w 0x57402840158002 0x55c25485210776 0x92417684d10996 0x34c035806d13a2)) (q (w 0x1a2c1b184d509c2 0x1884027820110ba 0x17bc32b87790c32 0xec41ff83fd039a) (w 0x4ec36486c709de 0xa2c36784170002 0xa9416c4019801e 0x1444270816904e2)))))) (q (q (q (q (q (w 0x80442e81a30d16 0xffc3cf8779009e 0x1b3c09d80190da6 0x1b2436386d50036) (w 0x6600a84b30002 0xe609786ad084d 0x11640a085170b75 0x4c39582771486)) (q (w 0x1d44155854f11de 0x13c10080390dae 0x17e432b86750d0a 0x3c36a83b1039a) (w 0x20400086c90d8e 0x2252009c0190916 0x26fc1ff82f50ef2 0xe741058015009e))) (q (q (w 0x436480130d3e 0x62c13f87c08027 0x1b341dc881a802b 0x1884179865d04de) (w 0x7a00cc28b07fa 0x2f412f822b0476 0x1f2c3ea80150032 0x46c00086c9025e)) (q (w 0x1b143bb82830da2 0x5600484af0036 0x13e4366832904f5 0x5436981a30c66) (w 0x1b24003800900aa 0x193c363811b0002 0x4bc43486d107fe 0x3c36287770506)))) (q (q (q (w 0x19200ac0130036 0x2c40758a71005a 0xa0c08d80150192 0x6c00786c50eee) (w 0x294200ac04f0026 0x6b449c8a7b07c6 0x4bc00a801988de 0x6c00786c50026)) (q (w 0x1e0c41182ea802b 0x4e4253828313f6 0x4c0978001140a 0x7e00d800f0d8a) (w 0x191c12f84a912dd 0x55402380b48073 0x147c28d87ab0322 0x1dfc0cc87af1346))) (q (q (w 0xef401c815702de 0xbac1a381090d9a 0xa0c003812f1536 0x199c1ff8779009e) (w 0x297c000828b07e6 0x4c00a801b0d8a 0x3c08d80550eee 0xe6c3674039803e)) (q (w 0x134410084d50d16 0x13c004803904ba 0x1b1452f830d0d92 0x7c00980150036) (w 0x3c00380010eee 0xa0c08d812f01de 0x1ddc009801b0d8a 0x3c41154039801e))))) (q (q (q (q (w 0x5cc066802704be 0x6c362812f000a 0x68c09684d2800b 0xc3401c86d30962) (w 0xffc3bc8a5f000a 0x46c00f8015000e 0x1ddc14180010d8e 0x4c00d800f0d8a)) (q (w 0x4bc00f8019009e 0x6c00786c50026 0x2002c28d0003 0x6cc000400f8572) (w 0x560dd80008027 0x200cc10b0001 0xa84000401b8206 0xe615f8000803f))) (q (q (w 0x2023c2c90001 0xaec00040498142 0x13e4f180008097 0xad2028c005147d) (w 0x1407f4053800a 0x166468800080af 0x202ec72d0001 0x14433405f939a)) (q (w 0x60198000800b 0x1b4436a87f70135 0xfcc2fc87790b52 0x1b1402483b107fe) (w 0x404c86588067 0x70c481805080c3 0x5843a781d100a3 0x17e427786d10d8a)))) (q (q (q (w 0x1bfc11983ff0ef2 0x1241d882010ab2 0x664008806080cb 0x5843a7852503a2) (w 0x19436886c50da6 0x1bfc10082a30466 0xffc2fc87790ab2 0x552030c0490762)) (q (w 0x240c002405f80be 0x2a8c3644005838a 0x86c131825080d3 0xb405380ea80d7) (w 0x98402f801f0002 0x13bc3bf809b0332 0x1de41d885f9095e 0x28141f985a907fe))) (q (q (w 0x58408d80390eee 0x636280250da2 0x117406f81c90899 0x58436680010da6) (w 0x1ddc36880390052 0x1c09780250236 0xfe43e686c50516 0x1a7c01786ce8003)) (q (w 0x131c2c18083091e 0x99401b86ab000a 0x1dfc0f6826705a6 0x58404d820100d6) (w 0x1b1427786d10dae 0x195c2fc83f90f12 0x16a41ff87790762 0x1902002c04907e6))))))) (q (q (q (q (q (q (w 0x7b417687b50722 0x11743c88201107a 0x1b4c36b878f02c2 0x1de400080050da2) (w 0xec41ff87e70cae 0x1b14145804907f2 0xe4014400180c2 0x4bc012811b0eee)) (q (w 0x1443bf4029800e 0x8042ac875504ca 0x8b43688161005f 0x1de41d885f90002) (w 0x1b14277804907fe 0x95c04e854080a3 0x149400881a50446 0x2aa426d82010efe))) (q (q (w 0x1b44369878f02c2 0xffc39e8779045a 0x1b141f986670b52 0x146000804900a2) (w 0xffa02fc1610a41 0x140284061903e 0x214c4568032800b 0x13bc00f823d112e)) (q (w 0x1440028001001e 0x664100805e800b 0x1b443628049000a 0x1e444a286c8800b) (w 0x1e3c36b8483107a 0x193c1d886570da6 0x1494033828b07fe 0x1b1402480050da2)))) (q (q (q (w 0x146024820100a2 0x584019880d0da9 0x14400786d10ce2 0x1b1400283ff0e7a) (w 0x1a2000c0490002 0x1494194837b0722 0xbb4100883d0f22 0x1e3c36b816108ba)) (q (w 0xec432b86d10da6 0x12403283ff0c9e 0x19a40c1802a800b 0x199c00881e5098a) (w 0x6741f9863f1552 0x179c0b0806b03fe 0xfb43c28a6507da 0x1b44369878f02c2))) (q (q (w 0x19402480050af2 0x80432c40058d8a 0xec42fc855903a2 0x7b2007c3ed0f0a) (w 0x4a436740118152 0x7ac34f819d0d5a 0x80429f803b0d56 0x195c2fc804910ea)) (q (w 0x1e141d880050966 0x1b4c1fe861b07da 0xce12680848057 0x255c0f680110d9a) (w 0x18c3aa82011216 0xac36480d70d96 0xec42fc84b1000a 0x4602483ed0f0a))))) (q (q (q (q (w 0x1ab4367813b0529 0x17e443a82010d56 0xae02489bf0762 0x304007403b8022) (w 0xbb415e800d049e 0x1b340dc83bd06ce 0x242c4ab826104c6 0x35c36580630eaa)) (q (w 0x188400880670076 0x1241d883fd0bf2 0x3636284b1000a 0x70c017824d0b89) (w 0x98c2fc87850cce 0x15641f9806104ca 0x131433483b107da 0x15e425980490402))) (q (q (w 0x3e002800d09de 0x1f401840118056 0x1b2c05480328057 0x17e43c280d7005e) (w 0xec41f6806304c6 0x4401586cd0cd2 0x124100800f00ce 0x36002800d09de)) (q (w 0x3e1a780150a09 0x14f2006c00d0d89 0x7b412681991266 0x1564285857b00c2) (w 0x1e1401a82010dfe 0x461f9866707da 0x3425980490dae 0x4343674015800a)))) (q (q (q (w 0x28d4100801d0562 0x26fc259855f00b6 0x195c02486c90dae 0xec41f6860300c6) (w 0x54002800d0092 0x12cc4ec8034802b 0x54024802b800a 0x1c5a00ac00d0dae)) (q (w 0x16c008805d00ce 0x1241f686030966 0xd24002800d0dae 0x93442f4011802a) (w 0x1bfc157857b005e 0x1e143018035146a 0x1b2c00886cd07da 0x54259804901ae))) (q (q (w 0x13bc002800d0dae 0x12400686d70056 0x46a002c0470d8a 0x1401280290032) (w 0x640a28958801b 0xf1400b81468023 0x4bc47e82eb009e 0x1ddc08d8a05009a)) (q (w 0x5e0238000802b 0x1400380a301b5 0x13fc00f40258032 0x2412d801b0962) (w 0x1143a687ad070e 0xe404284770432 0x46c502812f0092 0x9bc17686c50eee)))))) (q (q (q (q (q (w 0x6e002828b077a 0x4e009804b003d 0x1e2a001c0770005 0x26412281850626) (w 0x61c0aa401f8032 0x552014c09503aa 0x8a4177801302f6 0x9c1948a0d0e2a)) (q (w 0x34c00f80091282 0xa2c003812f0abe 0x135400c8049000a 0x1b54382813c8027) (w 0x142c28a800f0026 0x1e1432b891110ba 0x1a2c369861b0c62 0x1dbc1fe83ed0762))) (q (q (w 0x1b3c145800d0dae 0x143bb811b140a 0x31a007c0490402 0x9241be83130446) (w 0xbb4186853b0a82 0x5d412184d10952 0xff4310861b077a 0x3d2009c3f30cce)) (q (w 0x4bc024819100aa 0x1c44d8686803f 0xfcc33386cd077a 0x7a015c0050516) (w 0x4c0a78287005a 0x1ddc08d8a05000e 0x1b401580670d9a 0x186c1f6878501a6)))) (q (q (q (w 0xa2c34584d507fa 0x1b2409d800f0402 0x1436780490d8a 0xa401180ae8027) (w 0x9c04a821103aa 0x2814097802b0026 0x34c03387770236 0xff430d83ed0f0a)) (q (w 0x14007868b09aa 0x1b2410086cf0276 0x61401f40138092 0x17bc3e480c1088e) (w 0x1c1409981cd082e 0x186c33a80130daa 0x1b341de83fd0762 0xa2c00386c5001e))) (q (q (w 0x4ec3648049000a 0x21a007c0470d9e 0x3dc00c86cd042e 0x52003c28b000e) (w 0x9419e84b11216 0x1408d8a050022 0x2c446980ec8023 0x8bc3d680590012)) (q (w 0x6c05e84770e9a 0x2814367812f0072 0x1b3400287770236 0x145405f40098022) (w 0x4e2998911053e 0x4c1c8849101d1 0x20dc14b8329007a 0x13bc00486d70f62))))) (q (q (q (q (w 0x18a431082010d9e 0xec432b83fd0c62 0x1b341de83790092 0x26002828b0022) (w 0x16cc02b83370531 0x1a7406080c3091a 0xc12d82ed057a 0x1b1400484b10da6)) (q (w 0x18843678137140a 0xef402483fd0c52 0x1414580110d9a 0xe7c1714003808e) (w 0xbe40e586130a66 0x8dc00686cd00a6 0x1f2427084df0dae 0x16dc53483830ad2))) (q (q (w 0x80409b86c50e0a 0xfb430183fd0c42 0x1241d886750cae 0xa2c36a841706f2) (w 0xc02386cf000a 0x5a001c4b3001e 0x1408d86cf000e 0x3044c140078006)) (q (w 0x2c33b8209091a 0x6402c80370d9a 0x4292805f01ee 0x1b3c09f811b0d8a) (w 0xff431486210402 0x1b44002828b0092 0x11c00383790006 0x1dc41c880408003)))) (q (q (w 0x10c00e84a7137e 0x186c1008001025e 0x195c1f6878507fa 0x1b2400280490762) (w 0xe00280010042 0x7402382390d89 0x1400080490086 0x1401080030da2)) (w 0x2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h32 h55 h56 h57 h59 h61 h79 h95 h96 h97 h108
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2501412 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u56 (R u32 Z1191 32) 56),(R Z2195 u59 59),Z3618⟩,⟨Z353,Z1429,(R u63 Z2388 63),Z3866⟩,⟨(R Z640 u15 15),Z1780,(R (R Z2747 u119 119) u125 125),Z4135⟩,⟨(R u18 Z983 18),(R Z1983 u55 55),(R (R Z3200 u61 61) u64 64),(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1248 57),Z2236,Z3722⟩,⟨(R u65 Z437 65),(R Z1498 u125 125),(R (R Z2483 u108 108) u111 111),Z3900⟩,⟨Z716,(R u98 Z1837 98),Z2799,Z716⟩,⟨Z1037,(R u56 Z2028 56),Z3325,Z1037⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1328 82),(R (R Z2326 u111 111) u125 125),Z3789⟩,⟨Z528,Z1545,(R (R Z2620 u55 55) u59 59),Z3960⟩,⟨(R Z799 u15 15),Z1882,(R (R (R u57 Z2938 57) u59 59) u61 61),(R Z799 u15 15)⟩,⟨(R u18 Z1077 18),Z2091,Z3491,(R u18 Z1077 18)⟩⟩,⟨⟨(R Z295 u66 66),Z1394,Z2359,Z3832⟩,⟨Z565,(R u34 Z1719 34),(R u56 Z2665 56),Z4044⟩,⟨Z935,(R u34 Z1917 34),Z3086,Z935⟩,⟨Z1129,(R u98 Z2152 98),Z3574,Z1129⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u56 (R u32 Z1200 32) 56),(R (R Z2218 u108 108) u111 111),Z3633⟩,⟨Z379,(R Z1441 u96 96),(R u63 Z2399 63),Z3875⟩,⟨Z653,Z1791,(R (R Z2752 u119 119) u125 125),Z4153⟩,⟨(R u82 Z998 82),(R Z2006 u111 111),(R (R Z3224 u125 125) u128 128),(R u82 Z998 82)⟩⟩,⟨⟨Z175,(R (R Z1285 u81 81) u121 121),Z2245,Z3739⟩,⟨(R u65 Z447 65),(R u32 Z1503 32),Z2488,Z3918⟩,⟨Z721,Z1852,(R u56 Z2872 56),Z721⟩,⟨(R Z1046 u17 17),Z2042,Z3333,(R Z1046 u17 17)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1334 82),Z2331,Z3801⟩,⟨Z541,(R u127 (R u95 Z1592 95) 127),Z2636,(R (R Z3969 u15 15) u79 79)⟩,⟨Z821,Z1892,(R u57 Z2969 57),Z821⟩,⟨(R u18 Z1089 18),(R (R Z2111 u97 97) u121 121),Z3498,(R u18 Z1089 18)⟩⟩,⟨⟨Z310,(R u32 Z1401 32),Z2364,Z3839⟩,⟨Z599,(R u98 Z1739 98),Z2693,Z4054⟩,⟨(R Z941 u17 17),(R u98 Z1936 98),(R (R Z3094 u59 59) u64 64),(R Z941 u17 17)⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2166 u108 108),Z3582,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1230 u96 96) u120 120),Z2224,Z3642⟩,⟨Z402,Z1455,Z2453,Z3880⟩,⟨(R Z665 u79 79),(R Z1796 u97 97),(R u56 Z2757 56),Z4161⟩,⟨(R u82 Z1008 82),Z2011,(R Z3228 u125 125),(R u82 Z1008 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1297 18),(R Z2300 u61 61),Z3762⟩,⟨Z486,(R u32 Z1515 32),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3931⟩,⟨(R u32 Z789 32),Z1866,(R (R u56 (R Z2881 u55 55) 56) u64 64),(R u32 Z789 32)⟩,⟨Z1057,Z2055,Z3384,Z1057⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1363 u31 31) u59 59),Z2339,Z3813⟩,⟨Z548,(R u32 Z1617 32),(R (R Z2645 u119 119) u123 123),(R (R Z3975 u15 15) u79 79)⟩,⟨(R u82 Z907 82),(R Z1900 u97 97),Z2978,(R u82 Z907 82)⟩,⟨(R u82 Z1109 82),Z2117,Z3524,(R u82 Z1109 82)⟩⟩,⟨⟨Z329,(R u32 Z1407 32),Z2369,Z3849⟩,⟨(R Z615 u108 108),Z1752,Z2707,Z4060⟩,⟨Z962,(R u98 Z1944 98),(R (R (R Z3120 u108 108) u123 123) u128 128),Z962⟩,⟨(R u95 Z1157 95),Z2174,Z3594,(R u95 Z1157 95)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1235,Z2230,Z3684⟩,⟨Z406,(R (R Z1473 u31 31) u61 61),(R Z2460 u64 64),Z3884⟩,⟨Z671,(R u34 Z1813 34),(R Z2778 u50 50),Z671⟩,⟨Z1023,(R u56 Z2017 56),Z3318,Z1023⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1319 82),Z2320,Z3774⟩,⟨(R Z509 u66 66),Z1533,Z2604,Z3945⟩,⟨(R u32 Z794 32),(R Z1875 u33 33),(R u57 Z2922 57),(R u32 Z794 32)⟩,⟨Z1065,Z2064,Z3446,Z1065⟩⟩,⟨⟨Z277,(R u95 Z1373 95),Z2348,Z3827⟩,⟨(R Z560 u79 79),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u56 Z2653 56),Z4034⟩,⟨Z922,(R u34 Z1906 34),Z3007,Z922⟩,⟨(R u82 Z1119 82),(R u34 Z2131 34),Z3540,(R u82 Z1119 82)⟩⟩,⟨⟨Z336,Z1418,Z2375,Z3860⟩,⟨Z628,(R Z1769 u33 33),(R (R Z2724 u55 55) u61 61),Z4113⟩,⟨(R Z967 u81 81),Z1958,Z3177,(R Z967 u81 81)⟩,⟨Z1182,Z2183,Z3614,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u56 Z1192 56),(R Z2196 u59 59),Z3619⟩,⟨Z362,Z1430,(R u63 Z2390 63),Z3868⟩,⟨Z650,Z1781,(R (R Z2748 u119 119) u125 125),Z4136⟩,⟨(R u18 Z985 18),Z1985,(R (R Z3201 u61 61) u64 64),(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1251 57),Z2240,Z3726⟩,⟨(R u65 Z441 65),Z1500,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3901⟩,⟨Z718,(R u98 Z1838 98),(R (R Z2800 u114 114) u120 120),Z718⟩,⟨Z1038,(R u56 Z2031 56),Z3327,Z1038⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1329 82),(R (R Z2328 u111 111) u125 125),Z3792⟩,⟨Z532,Z1546,Z2623,(R (R Z3963 u15 15) u79 79)⟩,⟨Z814,Z1886,Z2965,Z814⟩,⟨(R u18 Z1081 18),Z2094,Z3493,(R u18 Z1081 18)⟩⟩,⟨⟨(R Z296 u66 66),(R u32 Z1395 32),Z2361,Z3833⟩,⟨Z585,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2671 u50 50),Z4045⟩,⟨Z936,(R u34 Z1922 34),Z3091,Z936⟩,⟨Z1130,(R u98 Z2160 98),Z3575,Z1130⟩⟩⟩,⟨⟨⟨Z88,(R u56 (R u32 Z1202 32) 56),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3635⟩,⟨Z399,(R Z1442 u96 96),Z2435,Z3876⟩,⟨Z654,Z1792,Z2753,Z4156⟩,⟨(R u82 Z999 82),(R (R Z2008 u111 111) u119 119),(R (R Z3225 u125 125) u128 128),(R u82 Z999 82)⟩⟩,⟨⟨Z176,(R (R Z1286 u81 81) u121 121),Z2276,Z3756⟩,⟨(R u65 Z450 65),(R u32 Z1504 32),(R u57 Z2499 57),(R (R Z3919 u15 15) u79 79)⟩,⟨Z722,Z1854,(R u56 Z2875 56),Z722⟩,⟨(R Z1048 u17 17),Z2044,Z3335,(R Z1048 u17 17)⟩⟩,⟨⟨(R u65 Z233 65),Z1341,Z2332,Z3803⟩,⟨Z542,(R u127 (R u95 Z1594 95) 127),(R (R Z2641 u119 119) u123 123),(R (R Z3970 u15 15) u79 79)⟩,⟨(R (R Z824 u79 79) u96 96),Z1893,(R u57 Z2971 57),(R (R Z824 u79 79) u96 96)⟩,⟨(R u18 Z1094 18),(R (R Z2114 u97 97) u121 121),Z3500,(R u18 Z1094 18)⟩⟩,⟨⟨Z316,Z1403,Z2365,Z3840⟩,⟨Z612,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2696 u114 114) u120 120),Z4055⟩,⟨Z950,(R u98 Z1937 98),(R (R Z3096 u59 59) u64 64),Z950⟩,⟨(R (R Z1153 u31 31) u55 55),Z2170,Z3589,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1232 u96 96) u120 120),Z2226,Z3644⟩,⟨Z403,(R (R Z1469 u31 31) u61 61),(R Z2456 u64 64),Z3881⟩,⟨(R Z667 u79 79),Z1799,Z2762,Z4167⟩,⟨(R u82 Z1009 82),Z2013,(R Z3229 u128 128),(R u82 Z1009 82)⟩⟩,⟨⟨Z194,(R u18 Z1299 18),(R Z2302 u61 61),Z3763⟩,⟨Z489,(R u32 Z1516 32),Z2594,Z3934⟩,⟨(R u32 Z791 32),Z1867,(R (R u56 (R Z2883 u55 55) 56) u64 64),(R u32 Z791 32)⟩,⟨Z1058,(R Z2058 u120 120),Z3397,Z1058⟩⟩,⟨⟨Z244,(R (R Z1364 u31 31) u59 59),Z2341,Z3817⟩,⟨Z554,(R u32 Z1618 32),(R (R Z2646 u119 119) u123 123),(R (R Z3976 u15 15) u79 79)⟩,⟨(R u82 Z910 82),(R Z1901 u97 97),(R Z2991 u50 50),(R u82 Z910 82)⟩,⟨(R u82 Z1113 82),(R u34 Z2119 34),Z3536,(R u82 Z1113 82)⟩⟩,⟨⟨Z330,(R u32 Z1411 32),Z2370,Z3854⟩,⟨(R Z616 u108 108),Z1763,Z2710,Z4063⟩,⟨Z963,(R u98 Z1948 98),(R (R Z3121 u108 108) u123 123),Z963⟩,⟨(R u95 Z1166 95),Z2175,Z3596,(R u95 Z1166 95)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u57 Z1239 57),Z2231,Z3686⟩,⟨(R u1 Z420 1),(R u95 Z1475 95),(R Z2461 u64 64),Z3885⟩,⟨Z700,(R u98 Z1826 98),Z2787,Z700⟩,⟨Z1025,(R u56 Z2019 56),Z3319,Z1025⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1322 82),(R (R Z2323 u111 111) u125 125),Z3784⟩,⟨(R Z510 u66 66),Z1534,(R (R Z2615 u55 55) u59 59),Z3951⟩,⟨Z795,(R Z1877 u33 33),(R (R (R u57 Z2933 57) u59 59) u61 61),Z795⟩,⟨Z1069,(R u57 Z2067 57),Z3473,Z1069⟩⟩,⟨⟨Z281,Z1375,Z2356,Z3828⟩,⟨(R Z561 u79 79),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u56 Z2654 56),Z4039⟩,⟨Z924,(R u34 Z1910 34),(R (R Z3015 u114 114) u121 121),Z924⟩,⟨(R u82 Z1120 82),(R u34 Z2134 34),Z3542,(R u82 Z1120 82)⟩⟩,⟨⟨Z342,Z1423,Z2377,Z3861⟩,⟨Z637,Z1777,(R (R Z2726 u55 55) u61 61),Z4118⟩,⟨Z970,Z1971,Z3195,Z970⟩,⟨(R u32 Z1184 32),Z2185,Z3615,(R u32 Z1184 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u56 (R u32 Z1197 32) 56),Z2211,Z3620⟩,⟨Z373,Z1436,(R u63 Z2394 63),Z3873⟩,⟨Z651,Z1789,(R (R Z2750 u119 119) u125 125),Z4139⟩,⟨(R u18 Z986 18),Z1991,Z3220,(R u18 Z986 18)⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1254 57),Z2241,Z3733⟩,⟨(R u65 Z443 65),(R u32 Z1501 32),(R (R Z2485 u111 111) u128 128),Z3902⟩,⟨Z719,(R u98 Z1841 98),(R (R Z2802 u114 114) u120 120),Z719⟩,⟨Z1039,Z2039,Z3328,Z1039⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1331 82),Z2329,Z3799⟩,⟨(R Z533 u15 15),(R Z1547 u96 96),Z2624,(R (R Z3964 u15 15) u79 79)⟩,⟨Z816,Z1887,(R u57 Z2966 57),Z816⟩,⟨(R u18 Z1083 18),Z2097,Z3495,(R u18 Z1083 18)⟩⟩,⟨⟨(R Z298 u66 66),(R u32 Z1399 32),Z2362,Z3835⟩,⟨Z593,(R u98 Z1735 98),Z2681,Z4048⟩,⟨Z937,(R u34 Z1923 34),(R (R Z3092 u59 59) u64 64),Z937⟩,⟨Z1132,(R u98 Z2161 98),Z3577,Z1132⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1211,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3639⟩,⟨Z400,Z1447,Z2448,Z3877⟩,⟨Z663,(R Z1794 u97 97),(R u56 Z2755 56),Z4157⟩,⟨(R u82 Z1000 82),(R (R Z2009 u111 111) u119 119),(R (R Z3226 u125 125) u128 128),(R u82 Z1000 82)⟩⟩,⟨⟨Z184,Z1288,(R Z2297 u61 61),Z3758⟩,⟨(R u65 Z452 65),Z1510,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3923⟩,⟨Z723,Z1855,(R u56 Z2878 56),Z723⟩,⟨Z1052,Z2046,Z3339,Z1052⟩⟩,⟨⟨(R u65 Z237 65),Z1343,Z2333,Z3805⟩,⟨Z546,(R u127 (R u95 Z1597 95) 127),(R (R Z2642 u119 119) u123 123),(R (R Z3971 u15 15) u79 79)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1894,(R u57 Z2972 57),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1103 82),(R (R Z2115 u97 97) u121 121),Z3517,(R u82 Z1103 82)⟩⟩,⟨⟨Z319,Z1404,Z2367,Z3841⟩,⟨(R Z613 u108 108),Z1746,(R (R Z2699 u114 114) u120 120),Z4056⟩,⟨Z951,(R u98 Z1942 98),(R (R (R Z3118 u108 108) u123 123) u128 128),Z951⟩,⟨(R (R Z1154 u31 31) u55 55),Z2171,Z3591,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1233 u96 96) u120 120),Z2228,Z3661⟩,⟨Z404,(R (R Z1470 u31 31) u61 61),(R Z2458 u64 64),Z3882⟩,⟨(R Z668 u79 79),(R u34 Z1810 34),(R u56 Z2767 56),(R Z668 u79 79)⟩,⟨(R u82 Z1010 82),(R u56 Z2014 56),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R u82 Z1010 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1303 18),Z2307,Z3765⟩,⟨Z497,Z1525,Z2597,Z3938⟩,⟨Z792,Z1868,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z792⟩,⟨Z1063,(R Z2060 u120 120),Z3427,Z1063⟩⟩,⟨⟨Z275,(R (R Z1366 u31 31) u59 59),Z2343,Z3823⟩,⟨Z558,(R u32 Z1620 32),Z2647,(R (R Z3979 u15 15) u79 79)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1903 u97 97),Z3003,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1114 82),(R u34 Z2122 34),Z3538,(R u82 Z1114 82)⟩⟩,⟨⟨Z332,(R u32 Z1412 32),Z2371,Z3858⟩,⟨(R Z617 u108 108),Z1764,(R (R Z2721 u55 55) u61 61),Z4064⟩,⟨(R Z964 u81 81),(R u98 Z1950 98),(R (R (R Z3122 u108 108) u123 123) u128 128),(R Z964 u81 81)⟩,⟨(R u95 Z1169 95),Z2177,Z3602,(R u95 Z1169 95)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u57 Z1242 57),Z2233,Z3716⟩,⟨(R u1 Z421 1),(R u95 Z1476 95),Z2476,Z3886⟩,⟨Z703,(R u98 Z1828 98),Z2788,Z703⟩,⟨Z1027,(R u56 Z2021 56),Z3321,Z1027⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1323 82),(R Z2324 u111 111),Z3786⟩,⟨Z512,Z1535,(R (R Z2616 u55 55) u59 59),Z3952⟩,⟨(R u32 Z796 32),Z1880,(R (R (R u57 Z2934 57) u59 59) u61 61),(R u32 Z796 32)⟩,⟨(R Z1070 u81 81),(R u57 Z2076 57),Z3488,(R Z1070 u81 81)⟩⟩,⟨⟨Z287,(R u95 Z1384 95),Z2357,Z3829⟩,⟨(R Z563 u79 79),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2656,Z4040⟩,⟨Z926,(R u34 Z1911 34),(R (R Z3016 u114 114) u121 121),Z926⟩,⟨(R u82 Z1121 82),(R u98 Z2148 98),Z3543,(R u82 Z1121 82)⟩⟩,⟨⟨Z345,Z1424,Z2381,Z3862⟩,⟨Z638,Z1778,Z2732,Z4123⟩,⟨(R u18 Z972 18),(R Z1979 u55 55),(R (R Z3198 u61 61) u64 64),(R u18 Z972 18)⟩,⟨(R u32 Z1187 32),(R Z2191 u59 59),Z3616,(R u32 Z1187 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u56 Z1198 56),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3632⟩,⟨Z378,Z1440,(R u63 Z2396 63),Z3874⟩,⟨Z652,Z1790,(R Z2751 u125 125),Z4140⟩,⟨(R u82 Z997 82),(R (R Z2005 u111 111) u119 119),Z3222,(R u82 Z997 82)⟩⟩,⟨⟨Z172,Z1267,Z2242,Z3735⟩,⟨(R u65 Z446 65),(R u32 Z1502 32),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3912⟩,⟨Z720,(R Z1850 u108 108),(R (R Z2805 u114 114) u120 120),Z720⟩,⟨Z1043,Z2041,Z3331,Z1043⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1332 82),Z2330,Z3800⟩,⟨(R Z534 u15 15),(R Z1548 u96 96),Z2630,(R (R Z3965 u15 15) u79 79)⟩,⟨Z818,Z1888,(R u57 Z2968 57),Z818⟩,⟨(R u18 Z1087 18),Z2103,Z3496,(R u18 Z1087 18)⟩⟩,⟨⟨Z300,(R u32 Z1400 32),Z2363,Z3837⟩,⟨Z597,(R u98 Z1736 98),Z2682,Z4053⟩,⟨(R Z940 u17 17),(R u98 Z1932 98),(R (R Z3093 u59 59) u64 64),(R Z940 u17 17)⟩,⟨Z1141,(R u98 Z2163 98),Z3579,Z1141⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1214,(R (R Z2222 u111 111) u123 123),Z3641⟩,⟨Z401,Z1452,Z2450,Z3879⟩,⟨Z664,(R Z1795 u97 97),(R u56 Z2756 56),Z4160⟩,⟨(R u82 Z1007 82),(R (R Z2010 u111 111) u119 119),(R (R Z3227 u125 125) u128 128),(R u82 Z1007 82)⟩⟩,⟨⟨Z185,(R u18 Z1290 18),(R Z2299 u61 61),Z3761⟩,⟨Z455,(R u32 Z1513 32),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3924⟩,⟨Z777,Z1860,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z777⟩,⟨Z1053,Z2052,Z3341,Z1053⟩⟩,⟨⟨(R u65 Z238 65),Z1349,Z2335,Z3806⟩,⟨Z547,(R (R u95 (R Z1600 u79 79) 95) u96 96),(R Z2643 u119 119),(R (R Z3972 u15 15) u79 79)⟩,⟨(R u82 Z906 82),Z1898,Z2977,(R u82 Z906 82)⟩,⟨(R u82 Z1107 82),(R (R Z2116 u97 97) u121 121),Z3521,(R u82 Z1107 82)⟩⟩,⟨⟨(R Z322 u15 15),(R u32 Z1406 32),Z2368,Z3847⟩,⟨(R Z614 u108 108),Z1751,Z2700,Z4059⟩,⟨Z952,(R u98 Z1943 98),(R (R Z3119 u123 123) u128 128),Z952⟩,⟨(R (R Z1155 u31 31) u55 55),Z2172,Z3593,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1234 u96 96) u120 120),Z2229,Z3680⟩,⟨Z405,(R (R Z1471 u31 31) u61 61),(R Z2459 u64 64),Z3883⟩,⟨(R Z670 u79 79),(R u34 Z1811 34),(R u56 Z2768 56),(R Z670 u79 79)⟩,⟨(R u82 Z1011 82),Z2016,Z3317,(R u82 Z1011 82)⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1306 18),Z2309,Z3773⟩,⟨Z498,Z1532,Z2598,(R (R Z3940 u15 15) u79 79)⟩,⟨(R u32 Z793 32),Z1872,(R u57 Z2921 57),(R u32 Z793 32)⟩,⟨Z1064,(R Z2063 u120 120),Z3445,Z1064⟩⟩,⟨⟨Z276,(R (R Z1367 u31 31) u59 59),Z2345,Z3826⟩,⟨(R Z559 u79 79),(R u32 Z1623 32),(R u56 Z2652 56),(R (R Z3980 u15 15) u79 79)⟩,⟨Z917,Z1905,Z3004,Z917⟩,⟨(R u82 Z1115 82),(R u34 Z2125 34),Z3539,(R u82 Z1115 82)⟩⟩,⟨⟨Z333,(R u32 Z1413 32),Z2374,Z3859⟩,⟨Z618,Z1766,(R (R Z2722 u55 55) u61 61),Z4108⟩,⟨(R Z966 u81 81),Z1955,(R (R Z3123 u108 108) u128 128),(R Z966 u81 81)⟩,⟨(R Z1178 u119 119),Z2179,Z3613,(R Z1178 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1247,Z2235,Z3719⟩,⟨(R u1 Z424 1),(R u95 Z1487 95),(R (R (R Z2482 u108 108) u111 111) u128 128),(R (R Z3897 u15 15) u79 79)⟩,⟨Z715,(R u98 Z1829 98),Z2789,Z715⟩,⟨Z1032,(R u56 Z2025 56),Z3323,Z1032⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1325 82),(R (R Z2325 u111 111) u125 125),Z3787⟩,⟨Z522,Z1536,(R (R Z2619 u55 55) u59 59),Z3955⟩,⟨(R u32 Z797 32),Z1881,(R (R (R u57 Z2935 57) u59 59) u61 61),(R u32 Z797 32)⟩,⟨Z1076,(R u57 Z2080 57),Z3489,Z1076⟩⟩,⟨⟨Z288,(R Z1391 u123 123),Z2358,Z3830⟩,⟨(R Z564 u79 79),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u56 Z2664 56),Z4041⟩,⟨Z934,(R u34 Z1916 34),Z3071,Z934⟩,⟨Z1126,(R u98 Z2151 98),Z3572,Z1126⟩⟩,⟨⟨(R Z347 u79 79),Z1428,(R u63 Z2385 63),Z3864⟩,⟨(R Z639 u15 15),Z1779,Z2745,Z4127⟩,⟨(R u18 Z981 18),(R Z1982 u55 55),(R (R Z3199 u61 61) u64 64),(R u18 Z981 18)⟩,⟨(R u32 Z1190 32),(R Z2193 u59 59),Z3617,(R u32 Z1190 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
