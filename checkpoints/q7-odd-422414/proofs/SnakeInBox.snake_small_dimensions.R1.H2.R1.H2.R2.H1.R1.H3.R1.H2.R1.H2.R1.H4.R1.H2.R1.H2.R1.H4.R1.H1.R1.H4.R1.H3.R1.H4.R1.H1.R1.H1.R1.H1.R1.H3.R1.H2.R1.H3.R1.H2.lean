import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2573931 : Store4 := (node (node (node (node (node (lf 155655) (lf 12416622771) (lf 66526426865689) (lf 3424567)) (node (lf 32437673615379) (lf 846779546229620890) (lf 6510338135) (lf 3539303)) (node (lf 1417385) (lf 5973352521) (lf 1630361895557480490) (lf 100065759117336)) (node (lf 12684992683) (lf 5436465229) (lf 16712114393) (lf 119860592590926))) (node (node (lf 1663131) (lf 101717107957927) (lf 123709622395033) (lf 3522881)) (node (lf 981886983952629915) (lf 103916399665309) (lf 12986944728738332016672) (lf 3359091)) (node (lf 127005875314855) (lf 58829979623499) (lf 15906717900) (lf 119857237147676)) (node (lf 1360112928808026126) (lf 63228026216531) (lf 3162371) (lf 126458870415456))) (node (node (lf 113811198828687) (lf 66524816023577) (lf 990912328639266970) (lf 3457359)) (node (lf 1302559) (lf 12953559217) (lf 1892455) (lf 3219847)) (node (lf 11879653513) (lf 1679437) (lf 1666395641519685682) (lf 100067235512366)) (node (lf 4362477613) (lf 6241853525) (lf 3326235) (lf 4362477613))) (node (node (lf 14362787998) (lf 1531963) (lf 6510321693) (lf 3293533)) (node (lf 53328528777241) (lf 47834057990151) (lf 7047274569) (lf 1294366)) (node (lf 12550774955) (lf 44535523139599) (lf 8121131061) (lf 113262180548666)) (node (lf 11289920815357093109778) (lf 1540282755513507910) (lf 3326247) (lf 11289920815357093109778)))) (node (node (node (lf 4765048839) (lf 12685090997) (lf 103972048106303450790821912) (lf 3277113)) (node (lf 10404224882845128286226) (lf 35738222026797) (lf 6376087631) (lf 3391851)) (node (lf 1368103) (lf 14564270279) (lf 129758144512170) (lf 117657945423896)) (node (lf 12684992653) (lf 6510223437) (lf 7852630109) (lf 133054732320846))) (node (node (lf 11611119757) (lf 1515577) (lf 1794139) (lf 3227973)) (node (lf 103914386186389) (lf 864795044787683500) (lf 123709622460577) (lf 3506547)) (node (lf 126456052383911) (lf 1486246157188956235) (lf 7315726385) (lf 136349911810076)) (node (lf 792729753094504590) (lf 12470512451469814947858) (lf 3293443) (lf 128658296356966))) (node (node (lf 5570453523) (lf 106115288719541) (lf 1810525) (lf 3162451)) (node (lf 1288081172622204942) (lf 12953460897) (lf 1612345848116068390) (lf 3441021)) (node (lf 8560118009301034123400) (lf 7315529805) (lf 134706483585203) (lf 128654538260526)) (node (lf 97318457409704) (lf 14832804051) (lf 3490079) (lf 97318457409704))) (node (node (lf 14563877013) (lf 32439015923739) (lf 123709890977997) (lf 3408225)) (node (lf 88521357631641) (lf 12027736546106405347334) (lf 8121032745) (lf 1572928)) (node (lf 15772016811) (lf 12322848423588720623630) (lf 136355885498580) (lf 126456320278586)) (node (lf 133603213631667) (lf 14430134471) (lf 3326251) (lf 133603213631667)))) (node (node (node (lf 1171597) (lf 16443154581) (lf 123709622509769) (lf 3391803)) (node (lf 120407194837147) (lf 4094124077) (lf 6375989279) (lf 3539307)) (node (lf 56628540203047) (lf 15638077641) (lf 1941613) (lf 128653061865496)) (node (lf 1433647) (lf 123709085573321) (lf 208914994790460) (lf 126458199326806))) (node (node (lf 43432789794823) (lf 35737953558553) (lf 51133398278171) (lf 3162439)) (node (lf 121506572181645) (lf 35738222010401) (lf 63229100089443) (lf 3252619)) (node (lf 3825606697) (lf 129207314784459) (lf 202317387923504) (lf 105563719991326)) (node (lf 96768768655502) (lf 133605361361107) (lf 3482023) (lf 136355146301546))) (node (node (lf 116560313417877) (lf 101717107875993) (lf 53332555816989) (lf 3424599)) (node (lf 87971601793166) (lf 1745097) (lf 127008828350631) (lf 3383707)) (node (lf 58827831877675) (lf 15906480331) (lf 134156727763122) (lf 105565330604086)) (node (lf 1466419) (lf 16443449557) (lf 3195173) (lf 1466419))) (node (node (lf 14563877001) (lf 1414162721943142426) (lf 123709890928797) (lf 3539297)) (node (lf 123705863954585) (lf 127008023060679) (lf 128108608430249) (lf 1835104)) (node (lf 3288703019) (lf 114912858267791) (lf 66528306077785) (lf 117660629778496)) (node (lf 133053390700723) (lf 66526426882133) (lf 3440943) (lf 133053390700723)))) (node (node (node (lf 1269903) (lf 1396146674501828646) (lf 119311441666201) (lf 3408193)) (node (lf 12550660251) (lf 4362575901) (lf 53332555735073) (lf 3441009)) (node (lf 10847144907794660253702) (lf 8560262142083443769480) (lf 893005) (lf 100066027552796)) (node (lf 25841409253391) (lf 123159329734856) (lf 2040033) (lf 126458467762266))) (node (node (lf 1216014783430647814) (lf 35737953542169) (lf 12765570287955624935450) (lf 3162443)) (node (lf 8117414157133615939732) (lf 1441187618913452064) (lf 133606435250403) (lf 3449251)) (node (lf 12416524455) (lf 14698537163) (lf 64329148424243) (lf 126454441230366)) (node (lf 3288719405) (lf 133055538430163) (lf 3260685) (lf 3288719405))) (node (node (lf 14429905055) (lf 136901614280857) (lf 6510321749) (lf 3391835)) (node (lf 35736342749209) (lf 47834058006599) (lf 127558852591782) (lf 3506559)) (node (lf 1342130966965354539) (lf 14832738445) (lf 66528306159669) (lf 126456051843126)) (node (lf 32439284424723) (lf 1761367) (lf 3326245) (lf 32439284424723))) (node (node (lf 32437673631771) (lf 846779546229620890) (lf 1008927827197264028) (lf 3359079)) (node (lf 1008911880453062808) (lf 126458200129735) (lf 59930564976683) (lf 2031736)) (node (lf 7315267629) (lf 114363102445710) (lf 1693419988130267224) (lf 128655746220096)) (node (lf 7852171315) (lf 66526426882121) (lf 3162419) (lf 7852171315))))) (node (node (node (node (lf 17314234374) (lf 12685058227) (lf 66526963769417) (lf 3506487)) (node (lf 50029859659795) (lf 102816283967642) (lf 6510338127) (lf 3309929)) (node (lf 1482921) (lf 7047094345) (lf 130307900137643) (lf 102264782405656)) (node (lf 15906218155) (lf 53331750412361) (lf 16712114361) (lf 123159127523406))) (node (node (lf 1663147) (lf 12416639155) (lf 136903761928345) (lf 3547567)) (node (lf 1286173) (lf 103916399599773) (lf 15101305049) (lf 3391859)) (node (lf 127005875364007) (lf 58829979639883) (lf 15906717868) (lf 123155772080156)) (node (lf 97318524510375) (lf 50033618214931) (lf 3187075) (lf 128657893703776))) (node (node (lf 113261375897743) (lf 94298575369917379513745432) (lf 120960977617050) (lf 3490127)) (node (lf 18144022454287) (lf 12953559201) (lf 57731273482279) (lf 3375485)) (node (lf 15637815465) (lf 5436448843) (lf 1666395090623021106) (lf 113261375242286)) (node (lf 4362477609) (lf 7852466261) (lf 3359007) (lf 4362477609))) (node (node (lf 1253401) (lf 33539064487979) (lf 6241820701) (lf 3342685)) (node (lf 53330676293661) (lf 56630151012359) (lf 7047274537) (lf 1425454)) (node (lf 129205167038635) (lf 44535523106831) (lf 13724918087124272185396) (lf 117660227125306)) (node (lf 102816619602099) (lf 1540282755446358086) (lf 3162411) (lf 102816619602099)))) (node (node (node (lf 110512261243017) (lf 16443187381) (lf 123709622509781) (lf 3309881)) (node (lf 10404369013426366930962) (lf 35738222026781) (lf 6376087583) (lf 3441003)) (node (lf 30239724216359) (lf 15638012103) (lf 129758144315562) (lf 119856968712216)) (node (lf 15906349229) (lf 6510223433) (lf 7852630077) (lf 136353267253326))) (node (node (lf 13758603405) (lf 35737953558581) (lf 52233044189267) (lf 3260741)) (node (lf 121508719730843) (lf 864795044384964764) (lf 15101206689) (lf 3539315)) (node (lf 126456052433063) (lf 120410416455883) (lf 7315529777) (lf 95668115193886)) (node (lf 96768768688294) (lf 12470512453668838203410) (lf 3326211) (lf 133056342933606))) (node (node (lf 99516339658901) (lf 136901614297269) (lf 53332555817045) (lf 3342675)) (node (lf 1288081172555055118) (lf 869298094524989600) (lf 1612345298024710182) (lf 3473789)) (node (lf 1400875) (lf 7315628109) (lf 133605898215603) (lf 133052584837166)) (node (lf 105564995961004) (lf 16443416787) (lf 3522847) (lf 105564995961004))) (node (node (lf 10805780617) (lf 1414163272303001642) (lf 123709890977949) (lf 3440993)) (node (lf 106113677910173) (lf 12027736550504451858438) (lf 13282196222757367775272) (lf 1687630)) (node (lf 15772115115) (lf 12322848423588720590862) (lf 134706416484532) (lf 128655343566906)) (node (lf 102266796671155) (lf 118761685926086) (lf 3375405) (lf 102266796671155)))) (node (node (node (lf 1269901) (lf 9002857885867424759956) (lf 136904298930391) (lf 3522875)) (node (lf 12550643867) (lf 4094124061) (lf 1843297) (lf 3285391)) (node (lf 56628003266567) (lf 14027399305) (lf 893035) (lf 133051108442136)) (node (lf 26941189349415) (lf 114912791199944) (lf 208914994659388) (lf 128657222615126))) (node (node (lf 43433863536647) (lf 66524816023607) (lf 51133398212635) (lf 3211591)) (node (lf 121508719730837) (lf 35738221944865) (lf 194620672491619) (lf 3375481)) (node (lf 7046832169) (lf 14698520779) (lf 202317119488048) (lf 113260301500446)) (node (lf 96218677297294) (lf 133605361377491) (lf 3514795) (lf 136355683172466))) (node (node (lf 12282224793) (lf 136901614297257) (lf 6241869909) (lf 3490135)) (node (lf 1318945) (lf 1745101) (lf 127558852821190) (lf 3408255)) (node (lf 58827831894059) (lf 14832771277) (lf 133605831098546) (lf 113261912113206)) (node (lf 32439284441139) (lf 16443482325) (lf 3227941) (lf 32439284441139))) (node (node (lf 14564139161) (lf 103916399648939) (lf 123709890863261) (lf 3162467)) (node (lf 106113677893785) (lf 127008023109831) (lf 136355080093896) (lf 1884262)) (node (lf 4094009387) (lf 114363102478534) (lf 66528306077753) (lf 119859653066816)) (node (lf 1482805) (lf 53332287348809) (lf 3457327) (lf 1482805)))) (node (node (node (lf 1400975) (lf 170428060852274) (lf 136903762043033) (lf 3440961)) (node (lf 14698143899) (lf 106115557187765) (lf 12986944728738600517712) (lf 3457393)) (node (lf 10847144912192706764806) (lf 1663051) (lf 892973) (lf 102265050841116)) (node (lf 1360113478899417126) (lf 1728595) (lf 2040001) (lf 128657491050586))) (node (node (lf 11745353871) (lf 66524816023605) (lf 12765570287405265141786) (lf 3244363)) (node (lf 8117414157133615939724) (lf 1441187618913386528) (lf 15705358563) (lf 3473785)) (node (lf 11342766217) (lf 15772278987) (lf 63228563054643) (lf 128653464518686)) (node (lf 35737416622121) (lf 133055538446547) (lf 3211535) (lf 35737416622121))) (node (node (lf 12215107736) (lf 106115288604825) (lf 53332555767837) (lf 3473755)) (node (lf 53328528793625) (lf 56630151028807) (lf 127008761233574) (lf 3539327)) (node (lf 102816082665643) (lf 15906480269) (lf 7852679253) (lf 128655075131446)) (node (lf 63225878470707) (lf 48934106587207) (lf 3162407) (lf 63225878470707))) (node (node (lf 50029859676187) (lf 103366643826858) (lf 995415378645057692) (lf 3424615)) (node (lf 368681) (lf 1646665) (lf 1630362445917470794) (lf 85772107743256)) (node (lf 7315365933) (lf 113813011087502) (lf 1693419988130267192) (lf 133053792796736)) (node (lf 4094107701) (lf 66526426882073) (lf 3309875) (lf 4094107701))))) (node (node (node (node (lf 2617368583) (lf 12148170901) (lf 53332287234073) (lf 3522871)) (node (lf 50031738740763) (lf 1548349) (lf 6510338079) (lf 3342697)) (node (lf 1482925) (lf 7047159881) (lf 129207851638955) (lf 105563317338136)) (node (lf 12685025453) (lf 5436465225) (lf 16712016057) (lf 126457662455886))) (node (node (lf 909820593553129612) (lf 12282388647) (lf 9150593986187843240136) (lf 3178821)) (node (lf 33537319477275) (lf 106115557138589) (lf 15101305041) (lf 3424627)) (node (lf 100067236446375) (lf 1486237360290627659) (lf 15906472108) (lf 126454307012636)) (node (lf 97318524477583) (lf 63227757748243) (lf 3195139) (lf 133055940280416))) (node (node (lf 3422773267) (lf 94300641405253634983526424) (lf 120960977551514) (lf 3539279)) (node (lf 1288081172622204954) (lf 12953526449) (lf 1612345848116297798) (lf 3391869)) (node (lf 15637881001) (lf 6241755211) (lf 134706483716307) (lf 119858445107246)) (node (lf 106114751783085) (lf 7852499029) (lf 3408159) (lf 106114751783085))) (node (node (lf 10268876937) (lf 33539064487963) (lf 105180088500219139439820828) (lf 3318163)) (node (lf 53330676293657) (lf 56630687883271) (lf 66527500754985) (lf 1490998)) (node (lf 12550791339) (lf 43435743043599) (lf 136905641320661) (lf 119859250413626)) (node (lf 133602945179827) (lf 14564384979) (lf 3244331) (lf 133602945179827)))) (node (node (node (lf 13423018121) (lf 12685058197) (lf 136903762043093) (lf 3326265)) (node (lf 10671595675) (lf 4362575931) (lf 6376054863) (lf 3457387)) (node (lf 56628540153895) (lf 13490512009) (lf 1062978719843958954) (lf 123155503644696)) (node (lf 15906218125) (lf 12396644407632502292552) (lf 7852499005) (lf 119861129461846))) (node (node (lf 1171471) (lf 66524279136309) (lf 52233044189259) (lf 3293509)) (node (lf 121508719763613) (lf 1581121) (lf 1013430876934635680) (lf 3309941)) (node (lf 1384489) (lf 129206509478091) (lf 202317388120144) (lf 100066161770526)) (node (lf 792729753094504590) (lf 120410953392339) (lf 3350935) (lf 136354877866086))) (node (node (lf 117108525703317) (lf 106115288719529) (lf 53332555817037) (lf 3359063)) (node (lf 10805829787) (lf 178126521466952) (lf 128108608643271) (lf 3539325)) (node (lf 32438747504683) (lf 14027432139) (lf 134156727894226) (lf 136351119769646)) (node (lf 105564995961000) (lf 14295916693) (lf 3244321) (lf 105564995961000))) (node (node (lf 14563942553) (lf 1414163272303001626) (lf 121510733455517) (lf 3490145)) (node (lf 123705863954589) (lf 118211393167559) (lf 136904835915977) (lf 1753174)) (node (lf 1053944579064430763) (lf 12322848423038629232654) (lf 136355885252788) (lf 136351925076026)) (node (lf 133053122248883) (lf 1777753) (lf 3359023) (lf 133053122248883)))) (node (node (node (lf 1400973) (lf 1499191) (lf 123709622509721) (lf 3350935)) (node (lf 14698127515) (lf 4362575925) (lf 53332555800657) (lf 3375473)) (node (lf 56628540137479) (lf 15638143177) (lf 7315742765) (lf 136349643374616)) (node (lf 26941189349391) (lf 123159329751244) (lf 208914457788476) (lf 136353804124246))) (node (node (lf 43433863667727) (lf 66524279136297) (lf 12765570287955625001034) (lf 3293511)) (node (lf 6936696433977169445004) (lf 35737953509409) (lf 194621209362531) (lf 3408249)) (node (lf 7046897705) (lf 15772262603) (lf 1990771) (lf 119857371365406)) (node (lf 1450033) (lf 119861130461395) (lf 3547567) (lf 1450033))) (node (node (lf 14429708441) (lf 136901614297241) (lf 6241869901) (lf 3211609)) (node (lf 35736342749213) (lf 14228750536) (lf 127558852821158) (lf 3441023)) (node (lf 1342104577880981547) (lf 15906513101) (lf 2007157) (lf 119858981978166)) (node (lf 63225610018867) (lf 14832803989) (lf 3260709) (lf 63225610018867))) (node (node (lf 7969822190145161560200) (lf 103916399648923) (lf 1008927827197329612) (lf 3309923)) (node (lf 123705863938201) (lf 117661570236615) (lf 136355079848104) (lf 1917034)) (node (lf 7315234859) (lf 936862535504150670) (lf 66528305946681) (lf 123158187999296)) (node (lf 3825639475) (lf 66526963769431) (lf 3506479) (lf 3825639475)))) (node (node (node (lf 1663119) (lf 170428060852262) (lf 123709622493337) (lf 3473729)) (node (lf 120409073901723) (lf 106115557187757) (lf 12986944728738600517664) (lf 3482023)) (node (lf 100617059377319) (lf 50033081294923) (lf 7315497005) (lf 105563585773596)) (node (lf 1360113478899417102) (lf 50033618231379) (lf 1843393) (lf 133055537627226))) (node (node (lf 13892837519) (lf 35737953443865) (lf 121510733439179) (lf 3342667)) (node (lf 8117414155484147122316) (lf 1441187618644951072) (lf 16242229475) (lf 3539321)) (node (lf 15637749927) (lf 15772377291) (lf 1666395641519816786) (lf 133051511095326)) (node (lf 3288719401) (lf 5973385299) (lf 3244303) (lf 3288719401))) (node (node (lf 14362591384) (lf 136901614182553) (lf 6510321741) (lf 3490139)) (node (lf 53330676293663) (lf 56630687899719) (lf 1908841) (lf 1245208)) (node (lf 11745468587) (lf 8707854109071898132620) (lf 7852679221) (lf 136351656640566)) (node (lf 63225610002451) (lf 12617996333166656897094) (lf 3211559) (lf 63225610002451))) (node (node (lf 32437539397651) (lf 103366643826842) (lf 1008927826794610844) (lf 3457383)) (node (lf 434221) (lf 5436416071) (lf 1630362445917470762) (lf 86871619387416)) (node (lf 90673421238059478307651596) (lf 1712209) (lf 1693419988130136120) (lf 136352327729216)) (node (lf 7852204085) (lf 66526963769429) (lf 3359031) (lf 7852204085))))) (node (node (node (node (lf 4764852231) (lf 16443154611) (lf 66526963769369) (lf 3211577)) (node (lf 50031738707987) (lf 35738222026805) (lf 6376087639) (lf 3359083)) (node (lf 12081004712) (lf 14027399367) (lf 129758144512202) (lf 113259898847256)) (node (lf 15906250925) (lf 6510223439) (lf 1121530463204868280) (lf 128656685744206))) (node (node (lf 147339658625037) (lf 101167352135846) (lf 9150593986187708924056) (lf 3195205)) (node (lf 51129505521691) (lf 106115557073053) (lf 15101304993) (lf 3473779)) (node (lf 126455515512999) (lf 1486246156383649867) (lf 7315726417) (lf 128653330300956)) (node (lf 96218744414351) (lf 12470404365078758055954) (lf 3227907) (lf 136354475212896))) (node (node (lf 5570256915) (lf 94300641436780481642561560) (lf 120410617757850) (lf 3244369)) (node (lf 10551960966121102983182) (lf 12953526433) (lf 1612345848116297766) (lf 3416479)) (node (lf 15637749897) (lf 6241787981) (lf 134706483716275) (lf 126455514972206)) (node (lf 106114751783081) (lf 14564368595) (lf 3473695) (lf 106114751783081))) (node (node (lf 12416393365) (lf 33539064422427) (lf 123709890978005) (lf 3375457)) (node (lf 10625612834976808796184) (lf 12027664488512367419398) (lf 8121032777) (lf 1523770)) (node (lf 129205167055019) (lf 12322848423588720623686) (lf 136905641320629) (lf 123157785346106)) (node (lf 133603213615283) (lf 14564384967) (lf 3309867) (lf 133603213615283)))) (node (node (node (lf 13423149193) (lf 16443220149) (lf 119311441764505) (lf 3359035)) (node (lf 102815008792731) (lf 4094124085) (lf 6376054815) (lf 3506539)) (node (lf 30239724199943) (lf 14564335817) (lf 129207784521898) (lf 126454038577176)) (node (lf 8707709976289488486540) (lf 123709085573325) (lf 208914994790492) (lf 123159664394326))) (node (node (lf 25840603750407) (lf 35737953558569) (lf 51133398278219) (lf 3342661)) (node (lf 103914386137229) (lf 35738222010417) (lf 1859683) (lf 3342709)) (node (lf 3825541159) (lf 13893214411) (lf 202317388120112) (lf 102265185058846)) (node (lf 96768768688270) (lf 133605092925651) (lf 3449251) (lf 133056611369066))) (node (node (lf 116560313385109) (lf 106115288719513) (lf 6510321755) (lf 3408215)) (node (lf 10805829775) (lf 1679561) (lf 128108608643239) (lf 3359103)) (node (lf 58827026571307) (lf 14832738507) (lf 134156727894194) (lf 102266795671606)) (node (lf 105564995944616) (lf 14832836821) (lf 3178789) (lf 105564995944616))) (node (node (lf 12416393353) (lf 1414163272302936090) (lf 121510733389981) (lf 3514795)) (node (lf 106113677910169) (lf 127007486189767) (lf 136904835915945) (lf 1785946)) (node (lf 1417261) (lf 114912858300615) (lf 2039929) (lf 113262583201856)) (node (lf 133053390684339) (lf 53332287348821) (lf 3408175) (lf 133053390684339)))) (node (node (node (lf 1663117) (lf 31339772796967) (lf 136903762043081) (lf 3375425)) (node (lf 120409073885339) (lf 4362575917) (lf 53332555800609) (lf 3408241)) (node (lf 10846928735012546469894) (lf 15638012041) (lf 7315742765) (lf 86871887822876)) (node (lf 26941189316623) (lf 123159329751240) (lf 3129438) (lf 123159932829786))) (node (node (lf 1216014782356905990) (lf 66524279136281) (lf 12765570287955625000986) (lf 3342663)) (node (lf 8117288054694580748428) (lf 1441187618913452080) (lf 194621209395299) (lf 3424633)) (node (lf 11879653543) (lf 129207314800843) (lf 64329148555315) (lf 123155906297886)) (node (lf 35737416622125) (lf 133055269994707) (lf 3383707) (lf 35737416622125))) (node (node (lf 14429905049) (lf 106115288703129) (lf 6241869853) (lf 3359067)) (node (lf 53328528793629) (lf 1630279) (lf 1044962122311188646) (lf 3473791)) (node (lf 1342130966160048171) (lf 15906611405) (lf 8121131123) (lf 123157516910646)) (node (lf 63225878454323) (lf 16443416725) (lf 3309861) (lf 63225878454323))) (node (node (lf 1269787) (lf 102816351084699) (lf 1008927827197329564) (lf 3342691)) (node (lf 1008894837821505688) (lf 126457663258823) (lf 1925227) (lf 1982578)) (node (lf 4094042157) (lf 114363102478478) (lf 66527500640313) (lf 126456722931776)) (node (lf 4094074931) (lf 53332287348761) (lf 3522863) (lf 4094074931)))) (node (node (node (lf 1400987) (lf 170427993702438) (lf 136903762026649) (lf 3506497)) (node (lf 14698373275) (lf 106115557187741) (lf 12986944728738600452128) (lf 3506545)) (node (lf 127005338443943) (lf 58829174317131) (lf 130307900154029) (lf 113260167282716)) (node (lf 1360113478899384334) (lf 63227757764691) (lf 16644833472) (lf 136354072559706))) (node (node (lf 13892968591) (lf 66524816023593) (lf 120960977617098) (lf 3359055)) (node (lf 8117414157133615890572) (lf 12953559225) (lf 16242262243) (lf 3187075)) (node (lf 12416589993) (lf 1053962173398221003) (lf 1666395641519816754) (lf 136350046027806)) (node (lf 4362477615) (lf 6241820755) (lf 3244315) (lf 4362477615))) (node (node (lf 14362787992) (lf 7084382990303170461848) (lf 53332555702301) (lf 3244381)) (node (lf 35736342732825) (lf 56630687948871) (lf 8121032807) (lf 1277980)) (node (lf 129204361732267) (lf 1695823) (lf 8121131093) (lf 105565599039546)) (node (lf 11289920813158069854226) (lf 1540282755513507922) (lf 3309863) (lf 11289920813158069854226))) (node (node (lf 50031738724379) (lf 103366643761306) (lf 6510338139) (lf 3506535)) (node (lf 160532187676712) (lf 5973286983) (lf 1630362445917274154) (lf 95667712540696)) (node (lf 11879686315) (lf 53331750412365) (lf 1693419987324829752) (lf 117661569302606)) (node (lf 7852236853) (lf 53332287332377) (lf 3408183) (lf 7852236853))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b8c3dac1bf0dd1 0xe1c24183668f6f 0x1eee18782d48f73 0x1ef61bd830706ed) (w 0x14ca3dfc2d707d5 0x1b4433c47c18f6e 0x170e36885c28cf3 0x1ae42f847c38c2e)) (q (w 0x1e8426f87a68be3 0x1f1e203870e8f8b 0x1b4430b47c989be 0x1f363e182ba8f97) (w 0x1b72310c5b50c41 0x1f1c3d047cf880e 0x16cc30f47c78f5a 0x9f23e8c5c9057a))) (q (q (w 0x1ae435b47d380ee 0x1be23eac61b0d6f 0x2143b347cf8f9e 0x1f6625c84d28faf) (w 0xb523edc01b0a15 0x121425047dd8832 0x137c2bc47df81ba 0x1e6404287688fc3)) (q (w 0x1f962e186668fc7 0x1b642cb47e78192 0x3242e485b30fd3 0x16dc36785968fd7) (w 0x199a3f7c6b30fdb 0x1b4436747f18da2 0x1fd62cb87f38cce 0x1b4430747f78942)))) (q (q (q (w 0x19f62d8867c8c1f 0x1fbc3f047f98996 0x17b63e585ec8ff7 0x13d23fec337087d) (w 0x4f427a47ff8622 0xde41a687ba9003 0x1b3c36886949007 0x201e1ae82d4900b)) (q (w 0x20261bd87bd05f1 0x6ca2e5c5b50b95 0x4440cd480b82ce 0x203e0f4827a901b) (w 0x15f2408c1bf0579 0x1a742e347ef8fde 0xb5c1bc48138be6 0x6cc09b8128902b))) (q (q (w 0x200c1bd4817835e 0xdec00c84449007 0x51411348198672 0x1f0240dc12109b2) (w 0x54c0ce47c189be 0x207e06e86f0903b 0x1e622bbc5770a65 0x17e2410c78d05e6)) (q (w 0x77c2e785f98d7e 0xa3415b41df81fe 0x82e105856c9047 0x20962b0828f0b21) (w 0x209e0de84e90a5d 0x20a60d7801d0a15 0x7aa3e9c2850fa5 0x1ac4314482b8402))))) (q (q (q (q (w 0x1194166865f0c53 0x20b609184d48cbf 0x34212bc257020d 0x19bc336482f8082) (w 0x127c419c61f1063 0x190634e8640906b 0x17d4321c66f0c85 0x16be2d786008beb)) (q (w 0x186241bc7e5093d 0xaec41cc6c50d8e 0x20f636886569077 0x1b1c308483f8cce) (w 0x1d92420c5c50c23 0x1b0a421c093012a 0x16b43174845907a 0xb52423c5d9059a))) (q (q (w 0xbcc1b948498722 0x213623488489097 0x95a36ac6d50b2d 0x103c3ee425784b6) (w 0x213e1d983ea8fbb 0x67c428c5b10be5 0x8a410e48538c3a 0x215e1c782d490ab)) (q (w 0x15f242cc6d10bf9 0x216430b47d58faa 0x9b242ec21d10b7 0x16cc301485f83a2) (w 0x194635c86508c07 0x1acc326c6d10c99 0x17cc34e86d690c3 0x218e0cf85f38b2e)))) (q (q (q (w 0x199a2fbc5b50bed 0x1b1c36248658c9a 0x17262d985c890cf 0x1d5c3ba82330f4d) (w 0x181c36085d090d3 0x19b424f460781fe 0xf406845b38b66 0x41a436c09910d7)) (q (w 0x1040d7486f838a 0x21ce31282cc90e3 0x16b607f85ad0bb1 0x11122ecc03f0365) (w 0xec06848758672 0x21be0e3886e90ef 0x21e622383e906f5 0x21ee13e801f04f5))) (q (q (w 0x142a43ec8330575 0x12e4284487f82ce 0x214e42982ba9103 0x199c31fc6d10c7d) (w 0x221636386589107 0x19042e3464f8c9e 0x17c62f886008c83 0x8341ea80b300a1)) (q (w 0xde400e837280a3 0x221e09184d88c03 0x8c444c1230365 0xde41bb82f91117) (w 0xe843cc488d807e 0x1f2c367488f8f56 0xa64448c5970576 0x22560b281b29127)))))) (q (q (q (q (q (w 0x225e2cc84df0ef9 0x1e7a44cc2990e4d 0x132244dc73f0916 0x12443c5489d89be) (w 0x1f44064489f8e7e 0x228630382448fa3 0x1cf4451c4b10e75 0x229e25887a2914b)) (q (w 0x1e5a454c46f016d 0x6ba455c72300f6 0x322456c03f02ca 0x1c92457c19f1026) (w 0x22c63b4873900f2 0x9ea36cc66f0db1 0xe62459c29b03c6 0xde41bd830f069a))) (q (q (w 0x16c62d8869a916b 0x1a6e39184570f2d 0x22de0c0818b0a15 0xe6245cc3550a49) (w 0x1a1a45dc2d105a6 0x22fe35988bd8da2 0x1a82352c6b90d49 0x1f2c34346a18da2)) (q (w 0x1f2e23f86ee8da3 0x164c460c8390571 0x1d5408887989187 0x231e24286e0918b) (w 0x1a52464c8bd0d85 0x1b1c2ff48cb8d42 0x231c37845ff8d46 0x2336359857e918f)))) (q (q (q (w 0x9f2467c37d06f1 0x1ad2468c2010412 0x15ec2c786b590ce 0x23560bf810691a7) (w 0x6cc0ad813f020d 0x1afc2d048d78362 0x3fc00185cf11b3 0x1cfa0a7c14f11b7)) (q (w 0x1b1c35148dd8aae 0x237e0a981a08d47 0x23863d882330ef1 0x238e0ce85ed0575) (w 0x16862d185a10005 0x168e2db868709f9 0x1502343c8670d2d 0xf2423e48e58aae))) (q (q (w 0x23a6150810691cf 0x23ae11882330e29 0x184a476c20303d9 0x155c2c945b58b6a) (w 0x132e08884ca8c27 0x163a477c60f0d85 0x8428748f188c2 0xcdc1bd48f3803e)) (q (w 0x6c00e850e91eb 0x23e626f857e91ef 0x1cc23e5c7cb0de1 0x6c06848fb8466) (w 0x1bc247fc01f11fb 0x86a480c6eb0906 0x1a74346490390b6 0x6040c281ae8d1b))))) (q (q (q (q (w 0x241609b81ae8d3b 0x7aa344c6c70d11 0x16d413549078406 0x242e08882189213) (w 0x1894324c6bf0c91 0x243e02086e2921b 0x213231cc6bf0c71 0x121c377484d88ce)) (q (w 0xc3418581489223 0x245628985949227 0x1df248bc56d0a9d 0xecc2234919846e) (w 0x247628985309237 0xdea33dc6b90cf5 0xbb416a46b985e6 0x248623482d4923f))) (q (q (w 0x342491c2930e39 0xb52492c1af003e 0x4140e74927879e 0x102c20882d49253) (w 0x24b61e482d49257 0x72a497c4671241 0xa0a0e5c1cd0202 0x12c43bc41cd83a2)) (q (w 0x129c06849318eee 0xdbe1b783ea9267 0x24d6499802106ed 0x13fa49bc1690365) (w 0xe4442b49398d1a 0x1bac24486ee90af 0x16dc36185949277 0xc46c8624927b)))) (q (q (q (w 0x76446d4625859a 0x83c2b648d983a6 0xa415380b4927f 0x250e0f482829283) (w 0x1baa4a2c29d04fd 0x211c07f4947891a 0x251e4a386ec908f 0x76c3d581110e95)) (q (w 0x16dc2fe821b043a 0x1bfa2dbc2bd0c2e 0x1c3a37fc7410462 0x87c37f82310222) (w 0x115c2ca46ff8436 0xc2417a47418a26 0x252e43e849c9293 0x11de23b82d308f1))) (q (q (w 0x1a7a23cc02106f5 0xf4c2a6469f8cde 0x253e1d88443129b 0xaf24a8c33706e5) (w 0x1eda4a9c21b10b6 0x12724aac1b5035e 0xd3c22149578fca 0x7a42a94959888e)) (q (w 0x257626884bc92b7 0x1fba4afc6c70b89 0x1fd424e49618aae 0x258e44286d28feb) (w 0x113c4b2c597086a 0xc74312496788fe 0xc4418384d892d3 0x110c010843e92d7))))))) (q (q (q (q (q (q (w 0x25be14c82b892db 0x9f23eac7d50571 0x24f432b4971813a 0x144c27d4657886a) (w 0xf8443284a0927b 0x25ce04280c490cb 0x191a32cc95f0cb1 0xe361c682cd0c52)) (q (w 0xe761d1839d0c49 0x1076210841d05a9 0x18a6191807b0871 0x191e103820f04f5) (w 0x6ca4afc44f0871 0x16741554905920a 0x8400c837692eb 0x10dc41f849c92ef))) (q (q (w 0x19b634f866c907f 0x153a34fc1c30a5d 0xe2c296497983d2 0x13a434f497b89c2) (w 0x25f604880d08d3f 0x14b2301c6030ca5 0x5ac4a1497f870e 0x260e1c184a09303)) (q (w 0x194a4c2c4070939 0xf8436cc5970db2 0x26263698596930f 0x1fd24c5c4610fe9) (w 0x1b1c369498d889e 0x1b1e2cb86c58d8a 0x18bc16646d38b1e 0x263e36185908c5f)))) (q (q (q (w 0x143a2fec7f10bf9 0x126a4c8c5250306 0x194a367c6cf0fe2 0x1b142ca46538cde) (w 0x3c402f46c58b2e 0x264e2da86da8fe3 0x1812138c59704e2 0x86c36d86058c46)) (q (w 0x7406846238b2e 0x265e11b8622932b 0x9b24ccc0e50fe9 0x414292499b8526) (w 0x267e302821e933b 0xfaa17bc2f707d5 0xbe41b949a187da 0x26961c385309347))) (q (q (w 0x49a4d3c127044d 0x82c2b682270206 0x20164028596824f 0x13124d4c253020d) (w 0x93411349ab89be 0x26be09084d4935b 0x7942a749b189de 0xbd426949b38ace)) (q (w 0x134c40084da936b 0x215c19689a29003 0x11a421f49b785aa 0x21421c49b98662) (w 0x18b631682cc9377 0x15324dec48b0b2d 0x81c2b649bf895e 0x158a4e0c54d0aa6))))) (q (q (q (q (w 0x1b3c2cb46ad8d5a 0x243648682cc8d9f 0x111a32ec66f0cb9 0x264c2cb466f813e) (w 0x270e16983929327 0x141a4e2c40b05ed 0x89a4e3c5090046 0x264c13649c98212)) (q (w 0x26f43f9849e9327 0x1dc21b47f3889e 0x165c4b18436937b 0x272e23387fc92c7) (w 0xd9a4e6c29f04f9 0xb7c3dc49cf85be 0x26d627a89b493a3 0xaf24e9c2f307d5))) (q (q (w 0x167444b49d58462 0x275e15687b6912f 0x25ca4ecc3d3127d 0xec49b49738916) (w 0x257e23f895e93b7 0x24d24aac2ad12a9 0x12044324935807a 0x263623f898c90cb)) (q (w 0x1fca41fc47f107d 0x16a400147f3890a 0x16ae2d580028b53 0xa2d2c5a50005) (w 0x173c07f40038b4e 0x173e2e880fe8b4f 0x3fa2e8c5d301fd 0x175c07f45d38baa)))) (q (q (q (w 0x5f62f5817c81ff 0xb322eac6270599 0x1b6c2cb42cd8c56 0x165e36b85968baf) (w 0x18c22f5c6bf0ce5 0x1afc2ed46278d7e 0x178e35f85e28bb7 0x173a2d2c6c10b49)) (q (w 0x1b042ea45cf8d82 0xe35880028bab 0x16e22e8c6b10ba1 0x1a4c2e945b98d26) (w 0xb3634982cc8ba7 0x1982315c6650c69 0x19942d446318cca 0x18b6332862c8b53))) (q (q (w 0x17822e0c6150b81 0x18542f445e18c2a 0x183630a860c8bd3 0x3122d5c6150b55) (w 0x123c4c34615891e 0xfe41f8862c8c6b 0x19961be87c08cc3 0x19ce36a865107c5)) (q (w 0x266a349c323139d 0x88c41546b180fe 0x1644157857a8d7f 0x16c443386b30a5e) (w 0x1b062cb89890fda 0x185a36bc301108d 0x201429846db8fda 0x17ee2d485fa8f83)))))) (q (q (q (q (q (w 0x268a4c3c3330889 0xf244a6499b8656 0x153c1e58552929b 0x273e34685969347) (w 0x18924eec2970b59 0x2da4efc2e105b2 0x278604680d10022 0x13a4dfc39b137d)) (q (w 0x83605b80bb041a 0x192a4f1c6db0579 0xe6c2a849e58b56 0x27a608484d893cf) (w 0x54442349eb89ba 0x1b1628986c493db 0x110a3e0c5130f81 0x27be1ef80770736))) (q (q (w 0x27c63f485c90189 0x164a4f9c845086d 0xc8c32b49f58d86 0x1b6c15c46578a26) (w 0x1fc4f985928db7 0x14e421b49f38526 0x14924fbc5930d62 0x264428349f98306)) (q (w 0x27f616c896893f7 0x18b434149ff85c2 0x1f8445f893c9403 0x205245fc5570962) (w 0x27ca40ac3e1005a 0xa9408349f388ae 0x146c28c88469407 0x2816402852c908f)))) (q (q (q (w 0x27ea503c5130a59 0x1fc4fb49fb866e 0x20ec3a049f788ae 0x115c21b47418532) (w 0x74413e483b80f6 0x24341d44a0980ee 0x243619189648753 0x1892175c00705d5)) (q (w 0xe1c36749658062 0x283625785429417 0x15ea507c39b0869 0x284627485330262) (w 0xfaa509c5130b1d 0x1ee421a82d70736 0x285e1dc83ea942b 0x14fa50cc251020d))) (q (q (w 0xbc42694a1b8966 0x287e14b80fe943b 0xbae1b482eb06cd 0x141a510c4b91381) (w 0xd141b34a238972 0x7940834a25868e 0x14f402483a6944f 0x19d425943a78a7e)) (q (w 0xca619483669453 0x28ae1a5834509f5 0xfaa342c5ad0d09 0x20cc24e4a2d85e2) (w 0x28c64a689c0945f 0x246a519c5571425 0xcf42224a35812a 0x46251cc09f146f))))) (q (q (q (q (w 0xc2c26a4a3b8bbe 0x16a451d4a3d89b6 0x28fe25c89c69477 0xa0c476c8ed04fd) (w 0x20de41b80c49483 0x9fa521c6170579 0x291e0b58a458126 0x292616983b71371)) (q (w 0x110c2a8807710bd 0x70c11f88229497 0x293e1468890949b 0x164a507c31b141d) (w 0x70c15b4a51850a 0x15842af8847047e 0x9fa529c5950b26 0x14b252ac29d02c6))) (q (q (w 0x29661c08a578a32 0x296e16882f1142d 0xf8a52ec1e9044d 0xb5252fc4430736) (w 0x27e2530c46f08da 0x27e6283850f06ae 0x17962e885e502ad 0x18e44394a6382e2)) (q (w 0x16cc3f443298652 0x280650084ea8b67 0x1352532c02d01a1 0xe941f14a67824a) (w 0x105c20682d494d3 0x28762768a1c94d7 0x29b622c83ef0935 0x29be211841f05a9)))) (q (q (q (w 0x1eee1e783530f75 0x41a538c3b7087d 0xa3415c4a7384ba 0x29de295859494eb) (w 0x29e62d385e302a9 0x29ee36a86a50a79 0x143253ec4dd09a5 0x78c0834a7f8636)) (q (w 0x18fc41e8a149503 0xd5c1a8843e942b 0x280e1538a029507 0x9f2542c35305a9) (w 0xe1c5034a8783d2 0x159c0f38550940f 0x2a2e0f489a69513 0x169a546c4b91439))) (q (q (w 0xa4c4fb4a8f8bd6 0x27e41698a7093ef 0xbcc2694a9193f6 0x21cc31c83269527) (w 0x2a561fb83de8c73 0x161a54bc01d06f1 0x2a6e2aa8a998452 0x9f2548c3371521)) (q (w 0x2984222420f841e 0x2a7e1d083de953b 0x143c550c01b06ed 0xbbc1b94aa38676) (w 0x2a9e4bb8444954b 0x1754004863305cd 0x175431942e7898e 0x7040e185ac8c67)))))))) (q (q (q (q (q (q (q (w 0x139408684c69553 0x13961f28586821b 0x1ab2555c31b06ed 0xd3c49346ad8c5a) (w 0x2ab626e84d8924f 0x2abe0ff83c30d59 0xdda558c09f1301 0x15942a64ab38676)) (q (w 0x163a55bc3af156b 0xdca557c595155e 0x2a5c425432d865a 0x109255cc2f3152f) (w 0x342212c2cf05a6 0x24b255dc37b0042 0x16f401c492d869e 0x19b425040398006))) (q (q (w 0x134c18a88008b7b 0x2afe32986a8957b 0x14ca560c35505a9 0x137c2994ac38cda) (w 0x10d432783e2958b 0x2b1e17683ea8c9f 0x41a564c5b504dd 0x4140e44acb8536)) (q (w 0x157c4234acd8206 0x12e44004acf8ac2 0x26764ce856c95a3 0x2b4e2d385e302b1) (w 0x142a56ac0f901a1 0x59413f4ad782d2 0xa64230894a95b3 0x2b76120875c95b7)))) (q (q (q (w 0x143a56fc1670505 0xa4c2ca4ae18972 0x139c274884695c7 0x2b9e0b5828295cb) (w 0x16aa574c2a311d1 0xa5415c4aeb8102 0x7f42c94aed8476 0x2bc614a82b915df)) (q (w 0x2bce0db81bb0b4d 0xb5257ac0830b51 0xae257bc47308e2 0x3fa57cc2870472) (w 0x111a0dbc1b70376 0x80c1414afb813a 0x1c6257fc27f15fb 0x9fa580c4730532))) (q (q (w 0x12bc53e4b03812e 0xf441e3854c94fb 0x2c160b3827e87a3 0xdea1e8c4b907a1) (w 0xf1c1da4b07807e 0x257629a895c878f 0x342490c3cf1241 0x2c2e0478b0981da)) (q (w 0x9ea586c04106f1 0x12e44c84b0f83ce 0x159c2a749919446 0x15c42c74b1183ce) (w 0x26fe4df893c9627 0x2b2a58ac11f0355 0x122c0634acb853a 0x106c3864b1780f6))))) (q (q (q (q (w 0x1ba258cc23110d2 0x42426d4b1b8576 0x232e465852c963b 0x18ea58fc5550b0d) (w 0x64c27e463b8ba2 0x19f4346852f098e 0x8c43864b218b62 0x2c9610182aa9647)) (q (w 0x8c44a94b27830a 0x217642e82bc92a7 0x111c22283c91509 0x153410381ea950b) (w 0x7c40b4b298aa6 0x2cb60c181069657 0x342597c5170b21 0xecc2a94b318136))) (q (q (w 0x153410385529667 0x7ac2a942078766 0x290259ac3b3040e 0xc1c5424b3782ca) (w 0x2cee1f484469673 0xddc1798023102d 0x8c442e4b3d86f2 0x2aee01e8aba967f)) (q (w 0x134c26d813d0249 0x2c6658c87569683 0x9fc141829b03d9 0x2d161ab85249687) (w 0xdda5a3c2f309b5 0xb5259cc37b1672 0xbcc5a04b4985e2 0x1bac01e88c69697)))) (q (q (q (w 0x1f2c59886f10906 0x12c429e4b4d918e 0x2d3406688c6969f 0xc6c288850a96a3) (w 0x2d562f185a696a7 0xe625abc59b0dd1 0x1a8c2a04b5986a6 0x2d762fb819a96b7)) (q (w 0xda5afc1db0431 0x275201bc5a50b76 0x17b40cd45bb837e 0x2d4419c88788bdb) (w 0x923e5c9010f96 0x14920c1c183031a 0x155c2bd48798316 0x1f2c0678b4c9203))) (q (q (w 0xa3437347cb918e 0x27560cf86e2918f 0x1f2e24087cb0dd9 0x19bc1db83c90889) (w 0x1f2e3e586f0969b 0x16425a8c14d11b5 0xf241db46b58d6a 0x2d8e08887a096c3)) (q (w 0x2d960e9828f04d5 0x164217cc30b05f1 0x12c429f4b678a26 0x14241a8850e96d3) (w 0x2db601a86e096d7 0xb7c1b54b6f8dd6 0x17ce2f981a096e3 0x1dca5b9c0350fd5)))))) (q (q (q (q (q (w 0x2d8c3ab4b75931a 0x2dde14c872296c7 0x1ba2485c90b0dc5 0xe1c1b44b79903e) (w 0x2df60df876e96f7 0x2dac284887904fd 0xc3c188858690f3 0x242648485d696ff)) (q (w 0xd43984b81851a 0x16a42f34b838ede 0x2741414b8582aa 0x1aa641886a8970f) (w 0x41a5c4c019035d 0x26413f4b8b82b6 0x2e3e5c4827e971b 0x2e4e0838b9182b6))) (q (q (w 0x15ea5cac5eb096d 0x268c10546b58d6a 0x28f417a420b8a9e 0x2e6625c84da972f) (w 0x2e6e3bb82df0ee1 0x9ea5cec4b909a9 0x4e40d54b9f8412 0x2e8e0838ba1827e)) (q (w 0x6ca5d2c2d709b5 0xf241da4ba7803e 0x56c34e827e9753 0x2e7a5d5c10702b7) (w 0x2643b342018402 0x1ca420386fa973f 0x1e7c203870a975b 0x2ec633b84b4975f)))) (q (q (q (w 0xc8c1b34bb38b5a 0x2ede04e827e976b 0x2ee646881ed04f9 0x2eee22784610e41) (w 0x1bda5dec5570f11 0x6c13f4bbf8aae 0x23525e0c09901a2 0xb7c3ac4bc3827e)) (q (w 0x2f1e00e891a978b 0x11ea4f3c55513cd 0x1a6a5e4c2cf05a2 0x144c39d469b9776) (w 0x62c0c38b909797 0x7ec1a386d69723 0x163c29681770262 0x111236bc52f0b22))) (q (q (w 0x2f3e19e8bcd812a 0xe561ca82cf072d 0x14ba1cbc387093d 0x2f4e0df8bd189be) (w 0x266624987cb1331 0x10e25eac3230e69 0x25c2214bd78646 0x28162898a0497b3)) (q (w 0x1cd25edc15309f9 0xc243ec4bdd889e 0x13bc26a4bdf862a 0x2f8e2fa819e97c3) (w 0x2f96072823113c5 0x1fe625887f90b2d 0x1c32327c3a10c9d 0x1e9a5f3c3f507f6))))) (q (q (q (q (w 0x2fa65f3871507ee 0x1c263c784070e11 0x1e524e1c2d11385 0x1dfa3cacbe90e12) (w 0x14b25f4c70707ee 0xc2c17b4beb8d2a 0xfdc3884bed87d6 0xfdc3d24bef8f46)) (q (w 0x6c0d54bf18e26 0xc9e31d832697e7 0x1cda0f7c1ef044d 0x166c2ce873f080e) (w 0x1b9231dc7310dfa 0xfc59e4bf580a6 0x20a60b48828967b 0x6c25f9cbf30361))) (q (q (w 0x1a6a5fbc143027a 0x28025fcc4490886 0x207c3704a0185b2 0x2fee1c38752903f) (w 0x1d4a5fec04b00e9 0x10444904bff806a 0xf1e1f283c69243 0x1c2240fc81f0dd1)) (q (w 0x129449a470997ce 0x26ee24589ba926b 0x2a7a5f3c48f07bd 0x12243144a9f890e) (w 0x1a4e24486928c53 0x29b241dc48b1075 0x123c5344a6d8902 0x300624780c894d3)))) (q (q (q (w 0x2b6a58cc2ad1631 0xb7c5004adb81c6 0x1bfe10a86fe9403 0x19ca4cdc2cf1335) (w 0x120454a46738922 0x2a562418b7a8903 0x282a1cbc483072d 0x12244864a0b8906)) (q (w 0x193e243864e921b 0x245a5bdc28b1121 0xa6446149179346 0x301622484429807) (w 0x41a603c2f50fb1 0x12c42634bf797ee 0x302e19b8b389813 0x6c2606c2df0991))) (q (q (w 0x26a2607c02d0212 0x8c40449a98496 0x304e0d786e29823 0x13d260ac01f1711) (w 0x221a60bc4d5147a 0x34260cc4dd05ae 0xec4924c1b811a 0x307601181ae924b)) (q (w 0x45a60fc54b0979 0x1a1427541178bba 0x308614986128d0b 0x308e2848b6b0a49) (w 0x30963d584df0f65 0x309e3d484df0f61 0x1dd25cbcb9709b5 0xcec4044c298b32))))))) (q (q (q (q (q (q (w 0x1e5c54f878e9857 0x1be2617c7a5185b 0xc8c2804c318b36 0x22cc00f827c9867) (w 0x7a410548b38536 0x245c09084ba986b 0x30e6239892a986f 0x2a2e545813714b9)) (q (w 0x1e7a1e5c3cb0ad5 0x29e261dc72908ae 0x8413f4c3d82e6 0x310626f857a987f) (w 0x1112621c3b30a99 0xcf43374c45812e 0x2454343891c988f 0x9fc1518a808d0f))) (q (q (w 0x78c13c4c498506 0x19b448e4c4b8542 0x313e554862e989b 0x15aa55fcabf0a81) (w 0x1a722b5c1e903c6 0x312a628c2830032 0x314413d4c4b8126 0x314e090810698a3)) (q (w 0x142262ac6a30a7d 0x111a62bcc23030e 0x48c1134c598636 0x30161cd8c0498b7) (w 0x184a62ec121172d 0x279c2c94c5f8d8e 0x197436189e7886e 0x2c52630c7e90fda)))) (q (q (q (w 0xb7c3994c63838e 0x27d63f689f498cb 0x211c57283f90af1 0x31a60ed821a98cf) (w 0x25e25d1c2011745 0x8c48d420f841e 0x10f41b94c6b803e 0x742234c6d87d6)) (q (w 0x1e14088875298df 0x1b9408886f298e3 0x31d603c872098e7 0x1e5a63bc1530de9) (w 0x31d263cc7830646 0x4a45f94c75810a 0x31f607086dc98f7 0x31fe03f80850e2d))) (q (q (w 0x18a2640c68909fd 0x36c3784c83910a 0x321e203849a990b 0x1eb25aecb5d0bad) (w 0x1892644c75d0222 0xbf402383bf068e 0xc2c18a884e9917 0xc1c187884e8617)) (q (w 0x133419c8bec862b 0xb54493894d109e 0x110c4ac891b0616 0xd43f34bed8766) (w 0x307c1414c8d872e 0x19bc04f816b0a1e 0x30d42c18978983f 0x323e0df82ba986b))))) (q (q (q (q (w 0x1492648c1d9043d 0x7f407f435b86b6 0xd43c14c93825e 0x325e01a88ae992b) (w 0x1ea264cc653185d 0xdac1b482df0646 0x1d6c08887a89937 0x2f6a64ec19f103a)) (q (w 0x8cc4f14c9f8a26 0xa740b0880e93c7 0x29ce12c8a729943 0x16ea651c1e90aa1) (w 0x305a481c2311206 0x11643164ca58212 0x277614a89dc994f 0x1aba52bc38914ad))) (q (q (w 0x29dc2d94ca99552 0x117422c862e94ef 0x7f465485629957 0x32b61a3862c9953) (w 0x66a657c33d0a1d 0x5ac3234cb182b2 0x32ce4bc81e9122e 0x329a4c1c4031305)) (q (w 0x19d425a4ca788ba 0x155c2b08bb2996b 0x32de0918bf29767 0x46a342c1350d09) (w 0x46e0cd819d000a 0x48c60b8143196d 0x2c4c24d4cb9905a 0x8d411685ac9627)))) (q (q (q (w 0x31460b28c509977 0x32f629785730b21 0x14ba65fc0ed1781 0x46a660c57b0b16) (w 0x176208dc5a70bb6 0xb45554cc382d2 0x23dc0b481ae9557 0x331e14282ca998b)) (q (w 0x6ba664c68d09f9 0x30641b54ccb807e 0x307e19e8c1e9833 0x2e3a666c33906ed) (w 0x2f82667c2c30592 0x33242cb4be1823e 0x2b242eb4cd18a26 0x334e17f84c49593))) (q (q (w 0x33562a989a30769 0x13e62ca84f90871 0x279e433888513cd 0x3fa4cdc38f1335) (w 0x4240d44cd7994e 0x214227883699b3 0xe246274485890a 0x313e0208c1a906f)) (q (w 0x2d663de8b5906ed 0x208a66dc4510b65 0x42c10c4cdd837e 0x7641384cdf846a) (w 0x42c46d4ce18102 0x9ac148821f021e 0x16d43028b6519c2 0x2042d04ce18bae)))))) (q (q (q (q (q (w 0x19dc6498a1a99c7 0x22e45514a1b8b52 0x339e201849a99cb 0x2422674c44f0b25) (w 0x17ac259490982a6 0x156429f4ceb8b4e 0x33b633a80ff0966 0x66a677c02f0b51)) (q (w 0xc0c2754cf1829a 0x5dc0bd85310a5e 0x204e409819c89d7 0x33ce227808513cd) (w 0x2e5a67ac03115d5 0x7c59c4cf78972 0x33ca67cc50f11ee 0x102242fc08510be))) (q (q (w 0x142a204c5d50caa 0x9aa2eac17f030e 0x12c4668465582a6 0x33ee258854299e7) (w 0xdd24d7c145135d 0x1a242804cfd8636 0x89a67fc4b11312 0x1312101c2030412)) (q (w 0x6fc527420985b6 0x340e08e81ee9a03 0x1c62555caab09fd 0xe844724d058466) (w 0x17ee2fd81e09a0f 0x1282684c44f0f3d 0x2bd407f47e78fce 0x34360b28a449a17)))) (q (q (q (w 0xe00185bf0115 0x6dc31683490b29 0x2fdc37145bf8456 0x22c2e0864a97ef) (w 0x1b8a045c0470756 0x4240cb8d0f8362 0x17ea688c1b5005a 0x113c37745fb808a)) (q (w 0x34560d586e29a27 0x1c7a28fc51f0a15 0xb7c2654d178532 0x346e11585a69a33) (w 0xa68ec15b0dc5 0xa6436f4d1f8062 0x1b8c5c187ea9a43 0xfd437c4d238e62))) (q (q (w 0x1b7a693c49d1a4b 0x349e6938d2988c2 0x1b8a695c3870dd5 0x5941414d2d90de) (w 0x34c627784d89a5f 0x1bda699c02f15e9 0xf4c2b54d3583ce 0x34e60b286e29a6f)) (q (w 0x1cb24fac44f13e9 0x2b743804bff97fe 0x24643824add91d6 0xfdc36e491991d6) (w 0x34f64c686ee9a77 0x32269fc8890dc5 0x6fc4484d41806a 0x201640285329a87))))) (q (q (q (q (w 0x1892431c11110c5 0x8cc37c4d45805e 0x194c21883de9a8f 0x10c63f487f513e2) (w 0x352637c82330dc9 0x142a4d2c1bf1349 0x188458d4d4b867a 0x19b41cb4b1b8ce2)) (q (w 0x2b0c1cb466d934a 0x20cc4084ac3870e 0x116c3174d4d872e 0x8fc4ee445b88be) (w 0x353e04289f088bf 0x2f8e0888be316e1 0x264a6a8cd130939 0x4840f74d5383a2))) (q (q (w 0x355e04186249aab 0x31a6acc2ff05d1 0x27746554d5b95ea 0x357e14c87289abb) (w 0x2dba6b0c0850dcd 0xc0c3564d638182 0x359e0df89e29acb 0x2e926b4c51117a5)) (q (w 0x76c4c94d6b895e 0x35be07186de9adb 0x339a6b8cb6f0339 0x4446064ce78706) (w 0x8cc1fa857e981b 0x35d628987869ae7 0x1e2a682cd050e51 0x1c7a6bbc7530466)))) (q (q (q (w 0xe842a14d7981c6 0x113c3cd4d7b83b6 0xaa40c480b69afb 0x360604385a89aff) (w 0x1892303c607048d 0x35c38e4d83873e 0x361e0888c089b0b 0x135263bcc770dcd)) (q (w 0x1b7a6c4c143026e 0x262c36f4d8b81ae 0x363e6c586e09b1b 0x5226c8c8670b25) (w 0xd4397406b80d6 0x4240a44d938ec2 0x365e36287269b2b 0x26ea6ccc4b117b5))) (q (q (w 0x366e377865d1a26 0x367606e80db0e09 0x367e06e80e50df9 0x1b72218c3f70861) (w 0x101c3c54da181b6 0x2143b64da38e0e 0x101c3b64da58f3e 0x1f3e3e7849c9b4f)) (q (w 0x1c0a63ecc7d0dbd 0x11843944da79b4e 0x36ae230871e9b53 0x1c3a6d0cda10dc1) (w 0x38438f4dad87ee 0x344c36740e18e0e 0x36be24987951a56 0x1652070ca0b01c1))))))))) (q (q (q (q (q (q (q (q (w 0xf540274db19aea 0x25ca6d9c0b50176 0x27ba4abc44f12ae 0x27be36a89f10ca2) (w 0x1b543f586511029 0x18ce31982e8902b 0x1adc36985270af1 0xdf440a45278daa)) (q (w 0x255c3c04db58fee 0x34ac3f349578ec2 0x11244f747e796de 0x27be1fb80db0fea) (w 0x30aa6dbcb730f01 0x12e46594db991ee 0x36c4c68db69967 0x36c4f78db507ee))) (q (q (w 0xe1c3fb49ef87ee 0x36ee45c850a9b6f 0x36f66d38485175d 0x926dfcd130f9d) (w 0x368c4ab4dc1869e 0x368e20386f892af 0x35426e1c9730ddd 0x2143774d519b46)) (q (w 0x3146b086ee9b8b 0x40c61b89ac9b8f 0x36c5b787ea935b 0x372604a8440986f) (w 0x113c6d48bcf0f3d 0xce44254dcb8892 0x2af440087ff14b6 0x35423ffc2f31526)))) (q (q (q (w 0x35461bc83e90886 0x36626aac1031aa9 0x1bd437b86e70a26 0xb403b8d509b33) (w 0x112406d80c9018a 0x1fd41be85c91062 0x166c61b87f70fd2 0x27be4f780db0dda)) (q (w 0x27be4f784071861 0x1be43798bbf0fc1 0x308a61bc7ed0d66 0xbc2d54d5182d6) (w 0x373e0b5850e9b9b 0x137c466c7ed1199 0x374e17988029ba3 0x2faa4f7c9ef0dc1))) (q (q (w 0x1fec50587ed0b12 0x3fa5f5c38709be 0x149c24d4dd58372 0x1b72293c7e91062) (w 0xf9c4a44dd793de 0x3cc50182ca9bb3 0xb3c02b89b49bb7 0x12e445c85251546)) (q (w 0x1f9e6da87e6936b 0x37766eb80570dda 0x26d40c581870595 0x32924dac4b9138e) (w 0x54c6688b5d095e 0x1b9c6ed81b5194b 0x34c4da8d8b0dea 0x26d62cd8dd71bba))))) (q (q (q (q (w 0x12e44e38ce518b9 0xa3c5474c5d8202 0x334448484b50522 0x317437a86e702a6) (w 0x484113805703a2 0x14d46eb89b5025a 0x144c67649b58982 0x90c07e882503ae)) (q (w 0x139c2748ca70c16 0x1acc36186a30af2 0x25843f689890a4e 0x1c0c38987150aae) (w 0x67c19b8b6e81fb 0x42429388511a26 0x17540f785570b2e 0x72456686f70df2))) (q (q (w 0x280c16581b50322 0x166c07e80f31aaa 0xab44f784c1136a 0x118429341d7842a) (w 0x149e37c86df177e 0x75e4da859b03ae 0x6d43738ca50de9 0x280c0798d550596)) (q (w 0x26d42cd80fd1aaa 0x85415689ef0982 0x26d42cd852703ae 0x75e69286ec81fb) (w 0x1db4394807913e1 0x258602b86ec8c17 0x27bc37c83f50dba 0x366a07ec59b01fa)))) (q (q (q (w 0x41a4dac31b066e 0x280c0f282cb0baa 0x146c0be45d5934e 0x9c0a682910372) (w 0x90c30485b90ba6 0x295c4da85d5025a 0x2fac2d885610dd6 0x165c3f687e90ff6)) (q (w 0x1be437384df119a 0x27bc15682150de6 0x375c07980a30322 0x75a013c0fd0b36) (w 0x375c013817d80ae 0x363c6c640278b36 0xfd430541d7804e 0x363c0eb80570dda))) (q (q (w 0x9e2cd8dd7004e 0xb2c0e4817f18ad 0x2acc6b141d79406 0x52c00d88b90342) (w 0x7bc61189c70212 0x3cc0eb81030202 0x17dc25e8dd70a4e 0x3f42cd80270bae)) (q (w 0x166c6eb817d0322 0x199c69386ec804f 0x137c40241d78fda 0x1bd42898bd083df) (w 0x1bcc3f686950487 0x1be415382cb036a 0x166c4d381e5020e 0x1bd2293c0f30322)))))) (q (q (q (q (q (w 0x90a2dcc6e71212 0x174e3f68695036a 0x174c16582850b71 0x1bcc4d686f903a2) (w 0x3f407985270b36 0x3632293cdd7004e 0x375c6c7859b02fa 0x3664379417d8a4e)) (q (w 0x1ea42ab8b668a4f 0x1a2429345b98f56 0x5f407e80271312 0x93c36e40278dc2) (w 0x41a013c9ef004e 0x144c36940fd9942 0x26b445980fc82fb 0x135207ec1e91966))) (q (q (w 0x2512293c1210286 0xb2c0e4817f0126 0x12fc2938191053e 0xa7c07982cb148e) (w 0xfd43f345d3849e 0x375c61880570dda 0x315c0b181c88bab 0xa7c07982ca82c7)) (q (w 0x182e0808d508393 0x3f454581c91b15 0x182c0b140fd849e 0x174c25e86f30486) (w 0x7240da87ed0d2a 0x175407e824f1b1e 0x9c618856f1bae 0x2eb2013c6e10322)))) (q (q (q (w 0xde469540fd88c2 0x2fbc3c9416386fa 0x1756046886a8ba7 0x182e38183f70ec5) (w 0x1b3a3f3c7951b19 0x34ac6d784450892 0x234068803d003a 0x124c07580590f2a)) (q (w 0x1f9a402c59b004e 0x166c013849300b2 0x2aca3f3c80518fa 0x3843fa4805807a) (w 0x9c02987e681c3 0x6360c6835a804f 0x2ed21adc48d16e1 0x124464b448d8912))) (q (q (w 0x83e0f1820e8fcf 0x326a435c4831305 0x120c6464487890e 0x3ee07d84ea9167) (w 0x31ea275c49116e5 0x11fc42f49458202 0x260e075897c90bf 0x2f5a241c48319cd)) (q (w 0x11fc4fa44898912 0x26b600e8b4c88ff 0x26d603b8a651039 0x1e8a367cd2b0d9d) (w 0x9c37849ef8a26 0x2a2e632873893eb 0x9e2547c0790dcd 0x115c38d4acd83a2))))) (q (q (q (q (w 0x1a6c62f4b678eca 0x2c0a5b8c7a70f4a 0x16744fa4b73853e 0x2ed62ce86f093eb) (w 0x2a7c5ebc2df0f31 0x62c6114bef87c2 0x31760e386e29863 0x305a612c5571849)) (q (w 0xfd43b34c658246 0x3cc38447638ec6 0x34c69581d70fee 0x1e441fd870e83af) (w 0x16e614985b898f7 0x15ea646cc650dc5 0x32dc3714c978dae 0x32866c786f09937))) (q (q (w 0x1bca652c03f1855 0x1fb434a86f90486 0x4bc0fd8c3c99cb 0x131c27e85910af6) (w 0x19e445e88670d6e 0x14bc34a86970d32 0x137c28984b10aae 0x1d343a3874b0e92)) (q (w 0x1da42dc87248d2f 0x1a661d782f68b73 0x1ffa3a3c1031a05 0x1d265498b47027a) (w 0x9b23a5c3b3087d 0x28b416a426d80f2 0x28b60e38cb68fff 0x199c561863f1831)))) (q (q (q (w 0x1bc46df8d2b12ae 0x115c61049578dc2 0xecc518896c9833 0xa140a5826a9843) (w 0x1bb440a86e099cf 0x20563fb837d1a56 0x1b723b1c7630ed9 0x340e2038ced80ae)) (q (w 0x1b8a693c149020d 0x59466749f593ea 0xb141248b92999f 0x9ea124c2bf049a) (w 0x71c54082270346 0x333c165424d838a 0x4745f9424d849a 0x9341608acb1503))) (q (q (w 0x3392124c9f50492 0x5a462b424d836a 0x93625e89f5049a 0x1be41fa86d907bd) (w 0x21bc0f285530736 0x12ec12689f50dda 0x247412187a88db3 0x1be40da85970b62)) (q (w 0x89c1f481a502c6 0x1b6443781e50aa6 0x1b6612689f50976 0x289e0e381c5144d) (w 0x2b2e0298c1b18f9 0x2e4009c013017d 0x126c2248acb1942 0x15440b182110fee))))))) (q (q (q (q (q (q (w 0xf7c1f0839b05ae 0x16743f486531062 0x89c08381a50592 0x71c0e2824d144e) (w 0x1be437683f513ea 0xdf45598d2a817f 0x1f1c3e484c68423 0x1f2636a87f70cf6)) (q (w 0x2aca565c5b31b96 0x2b2a559c33b1b76 0x308c25782111b42 0x89c08481a50346) (w 0x2fc02c8a2700ae 0x16740e2824d0db2 0xfd461b40bf93ea 0x30da0d1c6ed0df2))) (q (q (w 0x1b660d1824d9a06 0x2fc4fa822517e5 0x1ecc67987b0944f 0xb40d7814b0db2) (w 0x1b8466287eb0de6 0x34c4fa81a300b2 0x68e25e80bf0596 0x34ac01f8c1d06ed)) (q (w 0x3ac37047b386fa 0x34c0eb8d8d1b6a 0x2fc165859d07ea 0x36f20ebc6f90dda) (w 0x1f2431d84af1666 0xcf448d463b8fee 0x1e7c59980950976 0x18ec3b6873f090a)))) (q (q (q (w 0x15c02c80f70f66 0x289c113810903ae 0x27d4124859d055a 0x68c05f82cb01a6) (w 0xb0c4928814817f 0x2fc16086ed07ea 0x280a07bc6f913ea 0x3dc6508bf3023a)) (q (w 0xb04161859d124a 0x93407bc9f5017e 0x2e245e341a38df2 0x1bf20ebcc6b035e) (w 0x101c02b870b0fe6 0x75c3d980590fee 0x2fc16080f70346 0x368205fc6f913ea))) (q (q (w 0x3dc02c80bf00ae 0x15c4ab40bf976a 0x11144438bbb05ea 0x1494167835709ea) (w 0x7405a850b1942 0x330c01680110032 0x167449b89db02d2 0xb240da8a2d0492)) (q (w 0x12fc10282c1038a 0x89c65b886f03ca 0x2fc4fa81231972 0x14fc351898881ef) (w 0x3dc3d387a50aae 0x744257886f03ca 0x48c1138cb9196e 0x2fe4fa859d017e))))) (q (q (q (q (w 0x12bc3d98da10f91 0x249408482210416 0xb1c16289f517e6 0x1b642ce80bf049e) (w 0xe1c1ad40f78df2 0x3dc1628cb68347 0x2fe5da80bf13ea 0x3de6ce8d9f0e61)) (q (w 0x75e3af80e50e05 0x260425d820f122d 0x61c45c420b83d2 0xfc0d7850b06ee) (w 0x2a720c3c1690676 0x2fc2cf4221812a 0x35c37042498926 0x93e12086dc849b))) (q (q (w 0x9f40a5828511c5 0x24c38b42c58506 0x17b415d42c78132 0x12162de85328593) (w 0x32ba2decd850e61 0x37438b45ed82d2 0x1cca2dec5bd01c6 0x1ce231dc76f01ba)) (q (w 0x29da351c77701ba 0x1b0c527828d089e 0xf5c05e46d98fda 0x1f2616f87888f67) (w 0x33ea40ac0231541 0x114439248878742 0xf843e487aa91c7 0x315c66247ab953e)))) (q (q (q (w 0x8c5a647c982d2 0x2e6c3b74925976e 0x27d6230871c92af 0x289e01080191011) (w 0x25e400f8647122d 0x28b607286dc8c8f 0x11d253bc0930b79 0x35bc3744aa1929a)) (q (w 0x2e4e02c89249597 0x217a5cdc3a51b05 0x1bb25dac611051a 0x1bb2247c6e1091e) (w 0x16643e54c379222 0x32be2ce87ca98af 0x1e1265bc92b0f95 0x1baa661c7390922))) (q (q (w 0x1c1a662c6e10922 0x1bba667c6fd0922 0x1112672c6e10916 0x1f2c04d8339126a) (w 0x33ee4a38cf3891e 0x30863e585991841 0x15b408285250a15 0x119c635855118ae)) (q (w 0x12ec4dc833d087e 0x33ec1d987cb1842 0x142c6b486e89a07 0xbb466187cb0b3a) (w 0x358e0d986e29aa3 0x26ac33c86951aa2 0x8941118587113e 0xb5c2578d030a8e)))))) (q (q (q (q (q (w 0xc2c48d801918d6 0x119c16a82ed1986 0x164427833d087e 0x308425d89b91256) (w 0xc2e67d83b30f96 0x1cae3a2848b0e55 0xc2c61b805919c9 0x26e642b83728617)) (q (w 0x104c20583c71381 0x1acc66082b69843 0x1a0433c86210d2a 0x33ee02780bc8d03) (w 0x325a681c4ab0f95 0x22f435b86950d86 0x22fc49e84010d16 0x1006258851309be))) (q (q (w 0xeda345c09f1699 0x1f2c223844508ce 0xeb41f489b8917f 0x2d363e589b9887e) (w 0x15e416b839b1341 0x1a8435b89ab169e 0x12c436186c90cf2 0xdbc21f46c989be)) (q (w 0x26865df857a86df 0x2d3619c8b4d091d 0xdca364c6c91465 0x325e25289771676) (w 0x2d3419c848f0f96 0x24ac199843e969b 0x1e226a8c7cb07ca 0x22942588d698922)))) (q (q (q (w 0x14b434a88bd127a 0x12443c34d6f8a26 0x35a439e44918e76 0x1a841cd8b4e9ad3) (w 0x14b418d8695087e 0x144c26f85571ade 0x2fca6b7cd690922 0x131c37181b50212)) (q (w 0x188433c8b21057a 0x1af435986bb01a6 0x9041be857b095a 0x1ba426f85571ade) (w 0x333c2cc859d113e 0x123c3e580571aa2 0xc2c6b484b10a26 0x19e65a68cc30922))) (q (q (w 0x227a35dc5570d91 0x19e422486bb0b32 0x2d3466184911ad2 0x1246247830b0f96) (w 0x1f2c551838f13f5 0x1244662830b097a 0x122c39e449199ca 0x232c5a7448b8f3a)) (q (w 0x26c43a46798a26 0xb4c1a88a708d93 0x26c19c88be86a3 0x124402c830b0922) (w 0x30dc2488059128e 0x261a185c49100b2 0xce455344918136 0x21d60df819e8f3b))))) (q (q (q (q (w 0x227e4a38cf3186d 0x26c45fc9950889 0x227c55c830a9197 0x6fc2974987998a) (w 0x227c02c8986932b 0x27ee1d68856930f 0x16c40cf89eb0a65 0xc2c35586a70bee)) (q (w 0x274a353c98706fa 0xe3c42b892b075a 0x1aae18587cb130e 0xb439587b70d4d) (w 0xcec29e86b9160e 0x226c25784bf0aae 0xbcc2cc859d0e92 0x24ac4e9839b0916))) (q (q (w 0x33143e58987071e 0x123c66286ab0616 0x24ac1d789d28917 0xe3c18586a790ae) (w 0x122c3e58987198a 0x3552185c059091e 0xc2c44f448b935e 0x1aae46085908617)) (q (w 0x24aa395c39b11c9 0x76c372489b8656 0x8cc088885c913f 0x261e3ce8cc49183) (w 0x261c1c78cb706dd 0x261c4fd8cc50f96 0x1a2a1b7ccc50f96 0xdbc24749878672)))) (q (q (q (w 0x31a4373436f99ca 0xa646448852935f 0x214e18587290e9a 0x11a4251891f18d9) (w 0xdbc66287cb08ce 0x331442687ca923f 0xdbe247891f06de 0x3392247c41d0db9)) (q (w 0x24b44fc436f86de 0x131a48fc94d1382 0x137c08881bf0d02 0x2efc3ea46818466) (w 0x1f5406f86dc8fab 0x10541f686df0532 0xf944ac492d8f96 0x24ac1b7892d0122))) (q (q (w 0xecc4b6492d8f96 0x246449d86f9125a 0xc2c2ce86e50dd2 0x1f2a496c7cb082a) (w 0x24b6496893b1242 0x1f5606982990fa9 0x144c25983a70f5d 0x21cc35585eb0c92)) (q (w 0x110a1d3c57109be 0x2efc3554649819a 0x12441b746ab81a6 0x1926324836e8923) (w 0x19241d6849105a9 0x24bc49687cb095a 0x12464a3893b0f96 0x1b7a3d7c3fb0e0d)))))))) (q (q (q (q (q (q (q (w 0x12ec610492d81be 0x25ba4f5c7cb1096 0x1f2c06980f115ba 0x234a4b7c36f0616) (w 0x1c9c392851309be 0x230e5df88c30532 0x234e1b783e71619 0xc2c4fdcb3d0dc5)) (q (w 0x1b943da88c094e3 0x1f2c2ce86e90616 0x2a9e55c80d30de6 0x1e7c3d887410e51) (w 0x1ba453887b5154e 0xdbc07680d30b3a 0x230a3a0c4910f96 0x348435a48c388ae))) (q (q (w 0x1bcc26f8513177e 0x1ad63e5859d0dd2 0x1ad439388c30f35 0x1ad63e5859d0dd2) (w 0x1f2c1b789350959 0x24ac19789ea9187 0x1d043e584911186 0x27ae02a836e9187)) (q (w 0x1ba4119892d0d69 0xc2c37287cb0b3a 0x27ac36e86f90d6b 0x1d243a084ad15ee) (w 0x230c25f87cb0922 0x1ad635a86dc8e83 0x15fe2be8c250afd 0x32fc3798d990dc5)))) (q (q (q (w 0x275c35a82b7050a 0x1f2c2ce86e906de 0x1af43598621117a 0x246425f87490afe) (w 0x1f2c2ce830b0dca 0xfb420a88d30df2 0x1f2c24888c30e82 0x2efc60186de8aff)) (q (w 0x15fc402836e8d6b 0x24bc3ce457f8922 0x15fe24887cb0afe 0xdbc35ec92f0d91) (w 0x1bb448884910f96 0xbb430044918afe 0x24ec48884910dda 0x1d34644885c8aff))) (q (q (w 0x1be23a0c30b0eba 0x23042dc474d8d6a 0x16dc0e886970506 0x28f40d986ff0e82) (w 0x1864084885910ce 0x255415e885d0c2e 0x33406784450046 0x3c456e80ed01a6)) (q (w 0x129c185836f0dca 0x19241d984bf0f96 0x28da067c7cb094e 0x28da066c36f019a) (w 0x33406745b78136 0x32bc374857f094e 0xdba066c7cb0922 0x1ad442940cf8136))))) (q (q (q (q (w 0x111c06f83e91682 0xec00e86df13ae 0x24cc0168bc7097e 0x15456e86dd019e) (w 0x1f2c23584490616 0x16c429740cf86de 0x137449682bd0c3a 0x1494080812509b2)) (q (w 0xfa425e850b0a22 0x111c4fc89d70036 0xcf443b89331236 0x33c56e86dd0136) (w 0x334256846b00aa 0x1f2c2088caf0dd2 0x1244167836f0616 0x2452066c9470afe))) (q (q (w 0x129c36440cf8532 0xdbc06687cb0afe 0xdbc49a87ca8823 0xf4401457f819a) (w 0xdbc3e584ad0612 0x1044066849105a2 0x45446d40cd8afe 0x10465a4884e8613)) (q (w 0x124638d80cf0ed5 0x1f2a066cc570199 0x1d322bfc0cd094a 0x1ba22dccadd125a) (w 0xe3c3534649995e 0x33234bc7cb019a 0x26459446a79a06 0x1a9c1b7830b01a2)))) (q (q (q (w 0x24ac1d783eb06e2 0x1f2c066838f10ae 0xdc649d86970976 0x1bcc35d842d0801) (w 0x1bd437786f7177e 0xdc425f87490df2 0x10ac33c44019276 0x1c4c26f85570d76)) (q (w 0x1c54387870b0e22 0x33425f874906fa 0x15449d83710802 0x166448886ed06de) (w 0x59440b43718f96 0xecc497896c8803 0xdc406687cb062a 0x10ae465836e862b))) (q (q (w 0xe9a216c30707d5 0x184c273851908c6 0x10a44d087d50d56 0x1b7c14c80d306e2) (w 0x1be43e5836f01da 0x219c30b86a10dee 0x25bc30d86b70c32 0x3b41858add0dbe)) (q (w 0xf643e5836f01e2 0x1542dc86dc874f 0xc2c3e5844908d6 0x118e18a837106de) (w 0xe9c231842b06e1 0x1f2c2cc8649062a 0x119c4248315928e 0x3341a987cb06e2)))))) (q (q (q (q (q (w 0xdc4364836e874f 0x1d2a18ac315074e 0x12ac2154371867a 0x15fc49d80cd0f96) (w 0x10ae47b80d0874f 0x43c08588d90ed1 0x24b44a98b3f0222 0x1c54340870e88c7)) (q (w 0x12bc559816f08c6 0x1b8c4eb88f3003e 0xf40c380d11836 0xdbc18586e50956) (w 0x1a5c18a80cd0f96 0x16641d38caf0dd2 0xec44e5430b8f96 0x244419b8991136e))) (q (q (w 0xe3c18a830b0dda 0x3343e583a70722 0x1ae425e88f28617 0xdbc01e833b01a2) (w 0x3343e584ab062a 0xc2c1d389110dda 0xe9c1c8836f0d7a 0xdba185c0cd0f96)) (q (w 0x1a9c1d3830b10da 0x1b22185c6ed13d6 0xe9c1858911109a 0x336066836f0f96) (w 0x1fb2185c92d0db9 0x24643a84315819a 0xcfe1a7833e86df 0x10dc1d3c9150f35)))) (q (q (q (w 0x118e0668867110a 0x1cea2bfc0d50dbd 0x16e639a8733121a 0x186e0668085086d) (w 0x192606680d3093d 0x36843868c850e6d 0x1ea401a88628cf3 0x1a06066873b0eb6)) (q (w 0x1de231dc63b0f05 0x1dca34bc7a301ba 0x1cea350c73501ba 0x35439046a78d2e) (w 0x99c48a46ab8e6a 0x197436184ff0912 0x165c3f487ed0d1a 0x1c4235ac0cd0a26))) (q (q (w 0xe9a35dc77901ca 0x1fd235ec773051a 0x354c63046ff819a 0x253423d4713819a) (w 0x1d0651f84b906ae 0x11d23a6c0cd149d 0x1bc23cec2cf05a2 0x1f5602a87cb945a)) (q (w 0x33464380550e09 0x21414687129093 0x217632c848890a7 0x17ce06681110be5) (w 0x2a82350c6a10f2d 0x230651f84b906ae 0xdfc1c18af10d59 0x16cc31088670786))))) (q (q (q (q (w 0x175c4c4847f131a 0x12bc5184383819a 0x1dbc1468db09187 0x1ad619186b49197) (w 0x262443388cb0dea 0x195a465c0cd0892 0xbec5294657819a 0x1b1c35e48d395ee)) (q (w 0x1af606684491196 0xfac31f82d70919 0x195c48a839b0d86 0x1fc3894911870e) (w 0x167435e492d8526 0x321c02a87108d7b 0x1ad43d187b1070e 0x24ce06687e91062))) (q (q (w 0x9c4065803502ad 0xea431780490bd2 0x217c1fe831d0522 0x120c04289bb0c36) (w 0x1e8c3d8873b1416 0x20c437589330d6a 0x1fa42e585b5110a 0x14d41ec85d71312)) (q (w 0x12622486bd019a 0x282c0be85711409 0x1bba0abc0cd070e 0x234c38f40498092) (w 0x2624496862110ce 0x33414684490bae 0x1c621d4c76f0f16 0xb6c02c84c90612)))) (q (q (q (w 0x21c63f851b0ac2 0x16542c98a5309be 0xa3452687250e26 0x1241d4871d0e82) (w 0x175c3108449125a 0x1b5433d898910ce 0xbec4234309819a 0x43235aca4d15ee)) (q (w 0x2b3c43986bd972a 0x1d443bb8af705f6 0x15842af8a3f0d6a 0x16542c985110a32) (w 0x188427b85350892 0x19ec4c488670bae 0x264242fc0cd0daa 0x234e0668a21141e))) (q (q (w 0x16b2499c05506dd 0xf0c31788730d7a 0x29644998dd10af6 0xbec469877709be) (w 0xa3c148875115ee 0x14d4224885f051a 0x221402483a909ee 0x1fb435986951312)) (q (w 0x11cc23886d50cf6 0xea602c80cd0612 0x15842af86b50e61 0x1c4c2ca8593010a) (w 0x219c2eb86210892 0x26aa35ac0cd1312 0xfac4e082d7095e 0x234c30d87770736))))))) (q (q (q (q (q (q (w 0xea435a828d0e62 0x1124184847108e6 0x19ec4c488850092 0xc2637c80cd0daa) (w 0x1e841d4c483159d 0x1af608a889c8d6b 0x120c16d8d810eae 0xc9c35a8acf01fe)) (q (w 0x16417b839b086a 0x33428c851b0ac2 0x1ccc1d4873685b7 0x212216dc08505b6) (w 0x1dbc3ba8731070e 0x164c04282db149a 0x175c31087130b2a 0x20c44c48867110a))) (q (q (w 0x33436a867b0fd2 0x211c2c58a1085b7 0x282c241897f07fa 0x1ddc3ba84df070e) (w 0xb6c146828f0ede 0x1fb441886950d66 0x1c5216dc0cd0fd2 0x2ed4072873f00aa)) (q (w 0xc9e06689890db2 0x1df21d4c669072d 0x230416d87a7064e 0x13dc22483090f3a) (w 0xc262ce82db8092 0xc6c07588ff0a15 0x221417b839b086a 0x1af2193c0cd1312)))) (q (q (q (w 0x120c1fe896905c6 0x1ce4399872d17d6 0x21c1ab83270e6e 0x186c21b843508ea) (w 0x2fc17b839b0792 0x1e7423b82db0892 0x1fa44188989110a 0xc2446086d50cf6)) (q (w 0x1bbc37c80cd0092 0x1d0457b88c08093 0x21e02488cb151a 0xb6e3b788530e65) (w 0x3a41c18b2314e9 0x3342eb862101a6 0x142c47e86e90dd6 0x10d418d856f0dca))) (q (q (w 0xe6c21b807700b2 0x3344c4888505ee 0x192447e850a8613 0xa343b78775070e) (w 0x1dc18d83570612 0xf2421b843508ea 0x14d422482f70736 0x1fa44188989110a)) (q (w 0x16643ce84771196 0xc260668049010e 0x7e435683050411 0x142c257814b04d6) (w 0x282c23f83c30a0e 0xc6c18e8357051a 0x11d439c87310e6e 0xe6c1e4861b086a))))) (q (q (q (q (w 0xbdc066856f0892 0x16643ce830905b6 0x16d4442867b1196 0x21c2eb89890daa) (w 0x33402485350892 0x281c16b8a7c810f 0x22f42d8848d09f6 0xe1c36186cb0c7e)) (q (w 0x7e619189150a26 0x82648a88450911 0x1bbc024859b010d 0x21e0668a148093) (w 0x1b3a16dc4a30091 0xe1c3c04309819a 0xb6e16d86f0864f 0x12416d83ed0611))) (q (q (w 0xc8c49e40498892 0xdbc311875085b7 0x26143884383819a 0x243441887a30f62) (w 0x1e8a241c0cd0fd2 0x21c33344898d76 0x35439b463f872e 0x16f62de87750e46)) (q (w 0x1b8a35ac3870e65 0x1f2c37446bb82d2 0x1b2e0df82b68d7b 0x12e4367c2f11681) (w 0x7ac4158bfc8db3 0x1c566bc876e8e27 0x20ae3b789990e0d 0x3343fa8a0b0e29)))) (q (q (q (w 0x211656e82bc8e2b 0x49a424c0cd1121 0x1cfa093c97903d2 0x1e2c39487b10c52) (w 0x2c0430b89e3107a 0x3342248add057a 0x1cc464189888c53 0x3343b787790e3a)) (q (w 0x270425782da90a7 0x195c361839b117a 0x1c6c3af82990922 0x1b6a248c7610ed6) (w 0x1de236dc0cd15ba 0x1b1606686db0d8a 0x3345808d671abd 0x2f2c01a82c48db7))) (q (q (w 0x279c6d8859500ee 0x6fc15d861910ce 0x1ec104485f819a 0x1dbc3bc871d0e62) (w 0x2434393420990be 0x221421b807b0e3e 0x217e06685b91312 0x16436282851781)) (q (w 0x144c64089889123 0x345c14c87270646 0x6d43718b8f0296 0x1b1431486db050a) (w 0x18a6066844910a6 0x48c628820312e9 0x82437146c590f6 0x7a443d82850d8a)))))) (q (q (q (q (q (w 0x124423d88910c52 0x11dc25384490092 0x7a4323820a8413 0x82425d88910c52) (w 0x1124024849108f6 0x1ba2104c477094e 0x82610484918616 0x36c2314c4a708ed)) (q (w 0x27c2323c0cd0d8e 0x1ec6cb46c5819a 0x1b6e06686e10d8a 0x70c3448bb31279) (w 0x278c191898902fa 0xa643948727052e 0x214c36d8b011a2e 0x15c06684770892))) (q (q (w 0x217a465c0550982 0x2f2446582f70736 0x82402a841508f6 0x33a42fc44908ee) (w 0x33406a873b0d8e 0x1a242aa89be9197 0xc8c4c4817d121a 0x232c38f872711a7)) (q (w 0x217c393c0cd10a6 0x826224820900aa 0x1d7c16d88c9019d 0x33e3b0876b0e36) (w 0x1c6242fc89100b5 0x1b6c14c8d050c46 0x33442f805510a6 0x15418583828db7)))) (q (q (q (w 0x328c31486db0e4e 0x154425781d1019e 0x8241e483d3129a 0x1b9a067c0490892) (w 0xf244e242098092 0x18a642286e88707 0xd5c1a7816b0a15 0xe0c104847b0db7)) (q (w 0x2f2423b80cf0e82 0x33446940cf8dde 0x11dc2ce80ce8707 0x7360e6821a819f) (w 0x163a23dc839191d 0x17cc3a847279aea 0x33a3a0cb830eee 0x92067c4770b32))) (q (q (w 0x79c5c544778076 0x214e0478876908b 0x211613f884504f9 0x2176066885d018d) (w 0x217e407801f150d 0x1daa448c7d50dd1 0x232e2248761121a 0x234e42980ad1a19)) (q (w 0x242a47fc90d0f45 0x154c2d78b1903a2 0x23fc1cd86d505ee 0x12ec3ba87a10eae) (w 0x2944543490b819a 0x217441e80770d86 0x1cdc1918035086a 0x217606687830f46))))) (q (q (q (q (w 0x24ce14f80eb1781 0xb6c2c7869f1765 0x20f42d8868d0d86 0x195c21a82970cb6) (w 0x196e06685130646 0x11c42398c390ffd 0x1b0c5898a068d3f 0x1a3c45e88310d2a)) (q (w 0x20f606683870a26 0x1d9c41e88c305b5 0x1db432d839b0d3e 0x11243b0876b0ebe) (w 0x22144de465b8982 0x191c142898904fa 0x1f4c52948c3819a 0x22144338617086e))) (q (q (w 0x1ec43bc89890fda 0x2bdc17d88c3121a 0x3341cd84490a96 0x47c5748d0c8fa7) (w 0x1ffc3e98af7147a 0x128e23984710946 0x2bda34fc7d30d3d 0x128e34f84a30d9e)) (q (w 0x128c4bc89d910bd 0xe0c3d144a38d3e 0x1b3e1c187788d3f 0x33c32d84a30b3d) (w 0xacc48e44a38092 0x22f44188695072e 0x55232dc3870d1e 0x12d4347c6770bd2)))) (q (q (q (w 0xa5c32d893d09fe 0x1d9c19181f90a26 0x13043b0876b0ebe 0x70453c47d38322) (w 0xae415d84fd0456 0x1b0c0968621117a 0xa8c6d881070d9a 0x6445448d0d050a)) (q (w 0x1b366ba8787095e 0xa0c361814b0b45 0x343414280ab1b62 0x1d4c31d86cd0a96) (w 0x12bc3b787871aea 0x14d42cc87d311a6 0x232448a45a38892 0x161a366c7a305b6))) (q (q (w 0x33a4016855511ae 0x19a42e588670192 0xc8c39d83970ce2 0x1b3440f80cd0c7e) (w 0x343426884cd050a 0x16642248a8907d6 0x34ba31fc8d3095e 0x152c68687ff8156)) (q (w 0x230c31f85a29187 0x112429a85990fa6 0x11de04784768b47 0x1544686827300b6) (w 0x106c535858106b2 0x16643e988c30b46 0x29722d1c4490a6a 0x168c65181230b06)))))))))) (q (q (q (q (q (q (w 0x14d42cc87d31186 0x35d427e45838892 0x47c69845a38f0e 0xa8c5f081068c7f) (w 0x1f4c2c18b111a1a 0xcfc02485350892 0x160e06784a30b32 0x6fc1c3865b0d0d)) (q (w 0x1d7c3b386e305b6 0x16ea32dc7610ed6 0x1a44383862101ca 0x52c2c385a304ba) (w 0x24c43d827f0a8e 0x2912348c107095e 0x1dbc3a9869102c2 0xfac2668a890f06))) (q (q (w 0x1bc2348c85f0dc6 0x36cc06986e91a9a 0x151c2c3822904ba 0x41c049887b002a) (w 0x29140b086e31512 0x196c1f584cd0d22 0x33c2cc8583095e 0x1a4625184490092)) (q (w 0x1c1c0728a2f0b75 0x3343c1876f0ea6 0xb6c36888108fa7 0x1b463d187751632) (w 0x1de43ad85bb0e21 0x199c31088bd1866 0x34c368849d0ce2 0x24c13f8db30296)))) (q (q (q (w 0x1b4606683ed095e 0x230e066838706d5 0x17d646185f50339 0x217c37186d10fa5) (w 0xfb454485990892 0x1a4453583590836 0x16642c184af0cb6 0x112402480cf0946)) (q (w 0x1b46049827c8d23 0x101430c8867155d 0x1c1c3e9863b0b76 0x1e0c3b78d750ea6) (w 0x1a442a586d09193 0x16642c184af0cb6 0x112402480cf0946 0x6fc69586868d23))) (q (q (w 0x1e0c3b787870e86 0xadc48887788d0f 0x8a446186450c42 0x151c1f5858705ae) (w 0x6c14187b50a96 0x12bc36680d1005a 0xb1437446d18dc6 0x151c3da881f16de)) (q (w 0x1b4402d825d0b0e 0x196c34384ef0dc6 0xb1622484af0092 0x7a44d48121044d) (w 0x12bc32d82c50da3 0x1b32162c4490092 0xfb420d87d30612 0x2b40558285058a))))) (q (q (q (q (w 0xa8408386d10dc6 0x12bc32d86910546 0x112402480cf0b32 0x21a162c5830946) (w 0x19b434a81d70836 0x6fc1c38513123a 0x1d7c3b386e30646 0x16ea043c7610ed6)) (q (w 0x1c1c0698d2b106a 0x75e06680551782 0x161c36185550e4d 0x41c53988bd09de) (w 0x9fc0a581610b46 0x11ee23d89148613 0x19dc083812d13b9 0x9fc18484b502c2))) (q (q (w 0x11ec26085350126 0x1d4c0eb88c90c76 0x1e0c588856f0a6a 0x217c3a187870ede) (w 0x75c142868683af 0x36520ebc5990892 0x17dc15e819b0452 0x34ac32486710c42)) (q (w 0x1ba408384ef0de2 0x1ed4006814b02c2 0x2f0413f80d30396 0x36371808f00aa) (w 0x1ed440f87e70dc1 0x41c27784d50212 0x1664049827f02c2 0x6fc56143099622)))) (q (q (q (w 0x2c4400683088c93 0x11242cc808703ae 0x11ea184c6e30682 0x196e3d187750faa) (w 0x1a460668b1b093d 0x34ac34889110911 0x1b8c02a87b50cb6 0x1dd440f847a8cb7)) (q (w 0x1bd2348c6e30f46 0x196c34886cd9222 0xd040eb8309050a 0x75e2248599010e) (w 0x1cdc0df80350fa1 0xc2606687751632 0x24c6d980d31416 0xfb437187d31622))) (q (q (w 0x2c44006841b10be 0x1c3406c8308801b 0x32184c7750e6e 0x361ac85990892) (w 0x4240cf8d910bdd 0x1ed4277855509ae 0xf9c1e381070a9a 0x1b8c58880d1005a)) (q (w 0x323c48a87788bdf 0x19c4334862110ce 0x17bc18480f7093a 0x1a1c20d83ed0dc6) (w 0xf1c4ad4309819a 0xa8c0568309078f 0x75c00682850156 0xb144a68475010e)))))) (q (q (w 0x128c2cc879d0b06 0x3606780490892 0x1bba043c831072d 0xe0c3b5400d801a) (w 0x5cc34740ab8ec2 0x20f449e84ff096a 0x1d9c191851303f2 0x11243b0876b0eda)) (w 0x75e0c884c10a6a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,3320675157441081655302),(6,601709589776533446840353931456),(9,8117414157133615947924),(19,869295339906777135),(27,351297264817397766),(28,351306060910419974),(36,8966113035201688485947),(40,14832607381),(53,70124486732194071539097753),(67,1932097572630552608),(69,34457706651298201522634779),(85,73450877545659002428022842),(95,136352395354206),(102,95),(103,8966113035201688486044),(112,62265435778904875860721752),(123,864778000075071521),(125,13578425000093626638381),(126,9150287705671201431641),(127,222104838832168),(134,13208413748962376736809),(139,14462490573459618586630),(141,6125540256393235927987932551790632),(147,614091710215610409055291891886),(167,32340684347767820887670790),(171,544994385294229583),(173,842269349196808334),(177,108861181403217),(190,63778855829596),(193,1067464173972308110),(195,15772278959),(198,1941645),(209,12322888965331752706062),(219,1819489987075645487),(228,7121285486749087408281),(229,12886352046),(230,11437823592299063869495),(235,337600488032598765835948075746033247412282),(239,34456378341592113233592338),(247,544992186069549104),(256,102816753819818),(257,103916131229862),(259,1094498968963571893),(260,8966113035201688486074),(261,9150679561725776683162),(262,66498742218954119836795020),(263,8966135536155247419546),(264,129202146517073),(272,120410080870557),(289,1657453313853808688),(292,136351723561054),(294,86867928424477),(295,83571004416057),(299,106115288629401),(310,11584825526706189361181),(312,423370803921633306),(355,102814739316764),(356,19647258394225192691089440),(358,220457719136328),(365,1630361895557619791),(371,59485062437019035034756677438475403335),(373,6775131975356348764950071230414920),(379,8486475169637500305608),(380,128108541427911),(389,85772108046369),(394,413),(403,981897974974726225),(404,55497418992198156086805039802011418694),(406,1058460275534569670),(415,1053963823470985419),(424,8929291605748087439565),(429,12322888959833724805134),(439,9150449851754151936057),(440,1094503916833038551),(449,1094433539497877583),(454,3542153209056389070920),(458,15034097870),(459,1585320401323024416),(462,3357699280217553043462),(467,14020579458185006104636),(468,1873550777474736160),(483,8966135553199959400631),(485,134706416476340),(488,1094503917571219669),(512,1035930730847658126),(516,36271058496239748084465688),(520,73450766923757856256327884),(526,123709622419609),(530,1117015867454570701),(533,1058470167984726170),(534,972895731106586825),(536,29319919523416011876589593),(557,1837521980522823709),(559,1842038772410589241),(561,126039150752886889338339354),(571,61057653761045744644759692),(572,113812742299790),(573,3948017598677716951072),(575,63778184716348),(576,1540284404713799705),(577,5030617005349453946106411597029408),(578,31435650401717407048925216),(579,827014676888993628745944915982),(580,8634085138375918829601),(581,8929264587446643253417),(582,12322906976431257542726),(583,123709622419480),(584,105563586494497),(613,13208332681418425950255),(626,9187577554574214062264),(629,43433863675935),(636,7708172336237054321208571025776666),(655,1058458625931321514),(659,1040455771018895529),(693,1103498469489172659),(699,13577348622738778431536),(703,85766269313055),(715,3473502),(720,26105495558),(721,13356496664934795034666),(722,26373931014),(723,213308745809960),(724,27179237382),(725,27447672838),(726,224853617901608),(727,3449143),(728,3481969),(729,436900847076114464),(730,3547451),(731,129207382007967),(732,70730204155700334916419614),(733,11806208971389616259097),(734,1008911880251736097),(735,517244485545700965753035444333808472956975),(736,3350811),(737,3383583),(740,3514655),(741,3547423),(743,216057524879400),(744,218256548134952),(745,8634085150470546735193),(746,113810192195741),(747,3539038),(748,113811198918822),(749,3186983),(752,3350823),(753,3186987),(754,3910943956098768789544),(756,3350827),(757,3187043),(758,129207784661167),(760,2548015),(761,463901001343385614),(762,29319366026496768945242126),(763,3547439),(764,3186995),(765,4206118886174890352646),(766,2892087),(767,3039543),(768,13960339654),(769,2810167),(770,3547447),(771,36270136028414079079350296),(773,7896044216647773003834),(774,3350841),(775,3383611),(776,3416379),(777,1711434386572542012),(778,1288077324331507738),(781,12765561280206010277919),(784,3547457),(785,51680805052466),(786,378344154972962822),(787,3187015),(788,96723216019022088128299040),(789,3318087),(790,222656742391880),(791,224306009833544),(792,3318109),(793,30830707804499984368852998),(794,48384350666783),(796,3911088088881178435656),(797,8265069192108837552161),(799,1121523314097250473),(800,2744607),(801,3514703),(803,1053955568677011516),(804,31435650392705258985218080),(806,3383639),(807,4243165518152533098566),(808,3449175),(809,3514711),(810,11585037196439035723823),(811,3948017612972844769340),(812,2842911),(814,3514715),(815,29017651170518961222123548),(816,1824024375511933004),(818,13577744996137144623207),(822,32644576212319888159924256),(823,120410617757883),(825,391858252860145695),(828,123155906756641),(829,3449191),(830,3481959),(832,579425458335512279681155334191),(834,36271648864101102483046444),(835,579423645832379733047050354748),(836,3416427),(837,1089991520709853371),(838,3481963),(841,100949254004974105169363023),(843,8634085138372831223839),(844,73450730016758360065032392),(845,123159933321309),(846,103915594293390),(847,73450877626674317697441871),(848,8265123235304366096417),(849,8486367051903113371681),(850,3449203),(851,8634085138376321482785),(852,3039585),(853,8043492070646436339745),(854,36272091640008665385730100),(856,1414180314733232157),(858,927828391167139870),(859,3449209),(860,1040449725315760270),(861,15771983918),(862,123158188458017),(863,12483764403),(864,4464634542775094460481),(866,2147737626),(867,3121246),(868,120960977592479),(869,1441187618913452079),(870,579421228312354010070828834876),(871,73450877482556930531123264),(873,63778922938460),(874,3440734),(875,940945655312424625848357388345),(876,73450914551753090765602990),(877,129207449002171),(895,53332488683552),(900,1008923974476701785),(905,534846318737317434148089176200),(906,7600923335265207681112),(917,1666447868724928562),(928,569514684835354546158457708586),(931,8929061902373466005673),(932,9150675058678522634447),(933,1094495670428688586),(934,35738087718944),(945,9150593984536695742522),(970,1117015867252736089),(974,123160135155913),(981,846824135369716860208856891479),(983,7600743172038122463310),(985,74054823978158554413744268),(986,12885303343),(987,12886327345),(988,1504255607157899334),(989,14832836817),(990,113813011112078),(991,118761685925959),(992,58830180974640),(993,2629919),(994,1117019166458323040),(995,9150621011629736509529),(996,15772434607),(997,123155503390753),(998,1292568831210160160),(999,106394622395748403294994464),(1000,28412155089901337406857230),(1001,4543769840549314392580200191344687),(1003,8264979067335235330075),(1004,1094503917638443206),(1005,129758144315535),(1006,119311441690777),(1007,12986944725439260139551),(1008,1693419988130259032),(1009,8486484160886587252763),(1010,2892063),(1012,3506270),(1013,51679194243086),(1014,3383390),(1015,544999332895195192),(1016,1013427576117665951),(1017,436899197002973215),(1018,436900847076180000),(1019,436900846807679008),(1020,4243233078744483151910),(1021,544999333499224152),(1022,1058466873409683663),(1023,8154312163725478846621),(1024,1117019716349132998),(1025,977397681265098894),(1026,129206576603295),(1027,71334740879533037279838348),(1028,1035945575932575886),(1029,1058448728514674830),(1030,11142297321521979711530),(1031,1094478076094898346),(1032,1441187618644942880),(1033,1292559484488859662),(1034,13960339627),(1035,1035927981598785678),(1036,120960977592518),(1037,1040440377856114857),(1038,11142315338119512449038),(1039,123158188507169),(1040,8043712770668483002454),(1041,1441187618846343216),(1042,1711434386102509621),(1043,1657391190573965353),(1044,129758144102575),(1045,62266763944478182814187598),(1046,1044962122311065775),(1047,932341340871843994),(1048,3514721),(1049,2892097),(1051,29319550543490297289408561),(1052,3121473),(1053,1558295504352436253),(1055,29319845736440270149648410),(1056,2580767),(1057,86322065391674),(1058,8965964399368870363290),(1059,490938543704014888),(1060,35738154827808),(1061,1040449725382910154),(1062,1013431426891784399),(1063,1094495120471548102),(1064,3481903),(1065,842269348324434077),(1066,170436717895718),(1067,123709286916303),(1068,3383607),(1069,2629943),(1070,181855564669571467906597499837793400978122083418890272),(1071,133603280773303),(1072,3088727),(1073,3800452647788931833870),(1074,3579064714900986708000),(1075,3416445),(1076,9150593972441799458873),(1077,12987052816778052313120),(1078,113812004143263),(1079,106114953126063),(1080,932341891634380959),(1081,213310893555784),(1082,1360122824748220430),(1083,96218006151322),(1084,1058470169796755610),(1085,12617998514),(1086,1589806406616612896),(1087,1062978718233223343),(1088,1094504467595583658),(1089,2892111),(1090,3416411),(1091,111829881547431942942285874),(1092,1040432130981970062),(1093,1040443126635159694),(1094,7896143326083057901743),(1095,8929260079443331440723),(1096,1008924526917181473),(1097,423374102322216989),(1098,102816082608270),(1099,123702105399360),(1100,1053928081825734717),(1101,8302021240799134081227),(1102,1612355193964904486),(1103,100063276130355),(1104,36269877760486248263516184),(1105,8633787858466026315806),(1106,8929278060856559296542),(1107,8634085096041432768608),(1108,66196252509633430609363084),(1109,8265123215508995563547),(1110,113812004274351),(1111,28411527860064937077628942),(1112,8486340030308973068315),(1113,3579082724899234775071),(1114,1008925627435761806),(1115,129206173802669),(1116,15906513068),(1117,15034130641),(1119,990912325283471514),(1120,8966176092743901356250),(1122,8486484158686758821927),(1123,12482781245),(1125,70730314836180170269409338),(1126,544992735825428536),(1127,113812742193233),(1128,102816753819802),(1130,98967926169768),(1132,2176963526717732093958),(1133,234211372563578886),(1134,1116979576859156510),(1135,11142315338119445266446),(1136,9150639008432972570679),(1137,8486204891529866879067),(1138,1666398390298755122),(1139,1008927826727501980),(1140,851283145454321821),(1141,1116976274834137143),(1142,8929066404873313271962),(1143,3121467),(1144,1711431637323751453),(1145,15772434587),(1146,1058466322848465038),(1147,15772434575),(1148,1693419987257720888),(1149,7084261359569871495198),(1150,94018982895770),(1151,70730425021196976469459023),(1152,1693419988063158328),(1153,2398324455052692160537),(1154,96218677321870),(1155,103916332564659),(1156,3948026603128125538351),(1157,181855564736498208485372261509795526104777395792470095),(1158,481935743771099215),(1159,113810124955694),(1161,7416487435123968778406),(1162,208914390679612),(1163,1117026313418735794),(1164,1116998270905163831),(1165,1094495120404332698),(1166,202317320814640),(1167,9150679564477173309640),(1168,1013431426891849943),(1169,864776894657568827),(1170,73148092724463036754288794),(1171,121510599155912),(1172,105565264421032),(1173,123709622509772),(1174,1094425293093298205),(1175,123709890977992),(1176,8634112159971199967296),(1177,106115422740637),(1179,129204361674894),(1180,1914089222441615402),(1182,199018786078794),(1183,136355885252797),(1184,7121222423158889595028),(1185,1094477526070542490),(1186,1035927981665935533),(1188,119311374598343),(1189,240188780772721979183956623392),(1190,133605831188693),(1191,1094498968963555482),(1192,1058466322915647686),(1194,93468018352177),(1195,8486466157489234174016),(1196,120410617782426),(1197,1094498968359362743),(1198,124807925784691),(1199,1558298803491651610),(1200,12282175574),(1201,423388948615282714),(1202,25390357139784014957264911),(1203,53332421525578),(1204,27506161805062804009533446),(1205,127007620407462),(1206,14765744338),(1208,986391685037965471),(1209,1288079525166710815),(1210,1013413832088191132),(1211,13960339611),(1212,1099011914909311159),(1213,1657384043413250121),(1214,986376289995956366),(1215,1657384043480358991),(1216,1094503914618151066),(1217,986394431937814670),(1219,1089991520709894331),(1220,3407966),(1221,436900846807285789),(1222,53332421574688),(1223,226507180834876),(1224,1094503917571113162),(1225,423371354281492506),(1226,1657384043480096815),(1227,544987235649732633),(1229,8486515704233438339277),(1230,1117027413668823244),(1231,238047958810662),(1233,133605831123122),(1234,13577290080341602082863),(1235,8486331036855090659496),(1236,136901614297260),(1237,1612355193965133894),(1238,8929210537654111912079),(1239,1396218146784215095),(1240,1121523315976364201),(1241,1121529913046130869),(1242,747764146627700804244639965211),(1244,8302025745498273079498),(1248,1117026313418997970),(1249,14295900366),(1251,15839617250),(1252,101167352135719),(1254,869297544366366874),(1255,2973790),(1256,12322888965331752706122),(1257,1040450275608510671),(1258,1360182748199043086),(1259,11677474865),(1260,136355885326525),(1261,129204361674911),(1262,224854490456104),(1263,3210111814629971255314),(1264,990879889623326868),(1265,4464535439940503601184),(1266,22750052358),(1267,1032515441575013017177448480794),(1268,127558852591655),(1270,264944558653512676857186967592),(1271,128657893728352),(1273,4280068013498871275549),(1274,864776896872423488),(1275,940939013525358918276846411805),(1276,129207784677578),(1277,968388282986971182),(1278,225331384385924658206408327174),(1279,27506272508047443628711954),(1280,297137346941367964621597106216),(1281,106115557032093),(1282,58830852178000),(1283,1657383493724545103),(1284,103366642786331),(1285,53332488683599),(1286,1666456664415027250),(1289,208914994782300),(1291,8929206035155875692742),(1292,833266548458487961),(1293,555402301942516203269331313979016284880902),(1294,1121523315976626377),(1295,1819489987679649832),(1296,9150679564477508780242),(1297,1094504467595583690),(1298,12322848430735546228806),(1299,126458200187035),(1300,222108463186019),(1301,1630361895557636173),(1305,1711434386572664924),(1306,1094495120404332701),(1308,129207382007995),(1309,3763342978612457521158),(1310,127008761258150),(1312,1089973926376063130),(1313,1855518784363036704),(1315,129205234262173),(1316,8929282601297611768013),(1317,777500098112323837167787278395),(1318,1441218405574598697),(1321,114859759324583082989199420),(1322,1058452027854921882),(1323,202317119627341),(1324,202317119479885),(1325,8929264583050610270409),(1326,1094477526137757862),(1327,103371275130816213738512454),(1328,121510733349021),(1329,3910943957748170448936),(1330,87971601793039),(1331,8560329705972183711912),(1332,12618090908207934595091),(1333,136903762043084),(1334,1585320400987529296),(1335,136903761952921),(1338,1441187618846343200),(1339,7084391984306607366177),(1340,2140056525022651834408),(1341,522480785271013458),(1343,1062978719843696715),(1344,100617126535337),(1345,130306826453197),(1346,986403230916870298),(1347,1094478076094898330),(1348,1121529911972421813),(1349,8486430102296889712670),(1351,102256661995547),(1352,8929282601847367581903),(1353,1044962122311327951),(1354,1504255607157899278),(1355,1040449725382910150),(1356,1121530463204868153),(1357,1121523865060548665),(1358,986399382491603098),(1359,1540294300586934359),(1361,129207784571087),(1362,1040445877025063113),(1364,224854490382385),(1365,109415461452963107158966287),(1366,127006881923177),(1367,940870701837821535947617566792),(1368,1094503916765667511),(1369,1058459723429658766),(1370,1121529913046376658),(1371,1121529913046393045),(1372,127008023118031),(1373,113812742340767),(1374,1117019716349272262),(1375,1544798451580682290),(1376,130306356682952),(1378,1657391190238691376),(1379,972895731106570441),(1380,423371354281426970),(1381,105563586043937),(1382,846779545692618803),(1383,544999883657510952),(1384,9150679564477508681926),(1385,3910970980995067895848),(1386,67706930164301651246252174),(1387,129758144315567),(1388,103366643802266),(1389,3579091737047499931677),(1390,1116992773347090489),(1391,1058448728716075162),(1392,1094503917571096746),(1393,1711427238203187229),(1394,544995485342662708),(1395,129205167079578),(1396,103916399558813),(1397,1842004685268148230),(1398,1441218405574549536),(1399,1711418439962665013),(1400,14020966698481915174944),(1401,1747432393037717551),(1402,1824007878944710662),(1403,123709890822301),(1404,11806208973589042167833),(1405,986403780672577695),(1406,851283146058317978),(1407,102816485294234),(1409,986391685037899933),(1410,1058449279075868826),(1411,113813011087535),(1412,1013397337870123150),(1413,1013412731167154318),(1415,1094478076094881962),(1416,1121529913046163637),(1418,1040428282691272873),(1419,10551947455322220896270),(1422,127008761233447),(1423,1121523865061097589),(1426,864795044317855900),(1427,864795044317896860),(1428,1094498968359354550),(1429,1035927981598662798),(1430,130304208887976),(1431,1711431637256339501),(1432,120407261962382),(1433,1094498968963571890),(1434,8966135553749580988598),(1435,1089973926376104090),(1436,986402131404865678),(1437,986406529451745434),(1440,1040455772025569454),(1441,8929093429220057890970),(1442,15906611372),(1443,1040455773166624934),(1444,1040449725651321031),(1445,8523413693780991590574),(1448,17833574512392270791196678),(1449,129204025663563),(1450,164380478373928),(1451,2039872),(1452,1008927826459050126),(1453,1878064824006098994),(1454,423364756406353958),(1455,11437499272096421175334),(1456,133055739773139),(1457,8486511180284925698087),(1458,1414162722278776874),(1459,981886983817895994),(1460,13651113095330943262770),(1461,129207784546474),(1462,86866720579599),(1463,113260301246479),(1464,614091407762758516924031418428),(1465,986394433816969373),(1466,8043645160598039691296),(1467,1008892084880941117),(1468,123158187483167),(1469,3468280652271989293085),(1470,927847081589481519),(1471,1121530461661241528),(1472,423374103060561962),(1473,7600923336362504347663),(1474,2140029502325308669958),(1475,986391134678106271),(1476,96768768688283),(1478,103366643761311),(1480,130304678682797),(1481,73148092607368896418406554),(1482,213862662881379),(1483,1040455773099507878),(1484,1094503917571063974),(1485,4243142995755611521030),(1486,1094503917638443174),(1487,1008893738108059706),(1488,101716571013289),(1489,842274846889312426),(1490,127008760971335),(1491,96218408771726),(1492,121510666354899),(1493,6899893027718841974926),(1494,9150287705671201398812),(1495,9150566928848098377817),(1496,224308023312483),(1497,4464639043075850993704),(1499,986391685037899935),(1500,8929070911222122463386),(1501,119857237205085),(1502,1089984367642452046),(1503,16241336437),(1504,103366643679391),(1505,101716906614955),(1506,8486321976872633163830),(1509,128653464543262),(1510,120960977551517),(1511,129207382007965),(1512,1657391190574424112),(1513,13577348633185682464815),(1514,8043492043707663343646),(1515,8486484108109022879815),(1516,990912328639144093),(1517,13355929156955920621615),(1518,981871586695684126),(1519,1094503917571219657),(1520,1121523315976298665),(1521,2089320948200596116642836349575182),(1522,3579091724402445123609),(1523,1540279456911474719),(1524,7896134288640320413774),(1525,4464575989931953553487),(1526,1094502817254269082),(1527,846820508149126330986011484239),(1528,8929233021562488823895),(1529,11812593830),(1530,10671562806),(1531,1049437680767713326),(1532,1008921775722152029),(1533,927841585306673206),(1534,65288783476248604570755208),(1535,7600878300365559554063),(1536,1288077324331507726),(1538,120406858768467),(1539,73450914556265487358607560),(1540,13208386729564038815782),(1541,1058466322848104590),(1542,108202698242195238399959087),(1543,96768767614991),(1544,1035945575932321934),(1545,96768432914478),(1546,11812593819),(1547,1117019716348870822),(1548,14020070494802197045277),(1549,87971601817742),(1550,111612242813070),(1551,129208053096635),(1553,129207784276138),(1555,1117021365884239977),(1556,136902083346496),(1557,1058472370632253582),(1558,103371422700298190545748056),(1559,103372086810108647520862296),(1560,1067482319471222954),(1561,13355924648408021327914),(1562,1094498966815842487),(1564,1013431426757615773),(1565,1117012564825276509),(1566,2250764014361342468136),(1567,111613048217770),(1568,1693419988130259000),(1569,1099011914909573335),(1570,990912328102273181),(1571,129207314825403),(1572,6899906535768945041562),(1573,842273747780321437),(1574,194070983606320),(1575,932341340871843997),(1577,1040432131317530791),(1578,1878064824006230066),(1580,120410617364555),(1581,1040432681274720431),(1582,106114751733806),(1583,544998783139414076),(1584,73448811005867911578877978),(1585,1040437628540108969),(1586,9150625516330956480680),(1587,930967483828784874551069016104),(1588,1396179110363332663),(1589,133605361377451),(1591,120410617364623),(1592,8486430115490425069607),(1593,126456051392551),(1594,981870484633411611),(1595,128655343083563),(1596,8265123242997524987979),(1597,8486466127797655748697),(1598,85772108308513),(1604,9150620988537844391975),(1605,3431468241014034227206),(1606,9150625516330956423214),(1607,1441187618913378336),(1608,1396148323769171987),(1609,1819518574713471015),(1610,8265069139324829949967),(1611,8302030249097900449994),(1612,129666223386726832070721624),(1613,127005875372078),(1614,747786514375139103323181146126),(1615,1630361895557357615),(1616,123155906789409),(1618,1058472370632253615),(1619,222657614946376),(1620,36272091640008664647409713),(1621,224306882388040),(1622,1824008982013550664),(1624,747805852612901954708832616486),(1625,9150679564477508575415),(1626,222109000056931),(1628,1117019716348993711),(1629,1842038771873669164),(1630,114861530212022954393804848),(1631,1013413282802032797),(1632,113652604392406126262943792),(1635,869295894964731965),(1636,1914089222441812010),(1637,113811266068650),(1638,120410483581070),(1640,58830449524778),(1641,13208337187768711716937),(1642,1094498968896454834),(1643,3579087224650907090984),(1644,792729753094307879),(1645,3579091738697773875229),(1646,1441187618846343215),(1647,11437526291494759424041),(1648,28411933724469953783218207),(1649,1751932692720738310),(1651,1414234198319259698),(1652,1711431636585504828),(1653,3911169165217732329512),(1654,14429904920),(1655,1823983689688825871),(1656,11142099159290017587238),(1658,15089792469102649106447),(1659,8966176092743230144678),(1660,1058470171944542410),(1661,544757697290793402271590973580),(1662,936862535235256395),(1663,4243233078744483184682),(1664,423374103060537376),(1667,13651135613328006242354),(1668,1117012562409168989),(1669,27504981055796855435386886),(1670,103366643802269),(1671,96768164479022),(1672,3288653839),(1673,14630527069),(1674,96768433111086),(1675,927827290380312637),(1676,108202661326189092844003375),(1677,14314966166514163875880),(1678,842268248410013742),(1679,222853085496267777941774155791),(1680,10469515325),(1681,62266764043590909855006752),(1682,136345952133207),(1683,70124486750212318741971080),(1684,10469777501),(1685,13825220689),(1686,106114953125934),(1687,102816284008602),(1689,14942272553111431372815),(1690,102816485367922),(1691,1103503417291497651),(1692,12550758446),(1693,83569393999959),(1694,119853277708320),(1695,1040432130646196270),(1696,10551960991960700026911),(1697,423374103127646240),(1698,25390246441291430295126031),(1699,136343804387383),(1700,136351656190009),(1701,129758144454826),(1702,29319845682384428492775456),(1703,423388396711575583),(1707,27506161791550353108590598),(1708,12027736552154121953286),(1709,1002817873485658199672035065862),(1710,3579087224651779645480),(1712,102260688543771),(1713,93469629595694),(1714,297140974715045566830726447156),(1715,4464535439940503592992),(1717,127004733890631),(1718,4243174508307478405146),(1720,11142761248908447703082),(1721,113643491624268673533354039),(1722,128656685768782),(1723,9150512902143969075257),(1725,111829881506892948957519927),(1726,1053962166686457949),(1727,4462605538907061055616509398958228),(1728,1824007880823758854),(1731,108203104088588605979025455),(1732,127008761061545),(1735,86871888371745),(1737,7600896314764337471503),(1742,864774697848676383),(1744,86871619936289),(1745,136345952133145),(1746,9150566947541339070491),(1747,9150422813660022513722),(1748,1116978477548707933),(1749,927827291655610446),(1750,8486186877131357364311),(1752,14020579451587936239676),(1753,56826155070416369027842188),(1755,436900846807670816),(1756,1058472371437617359),(1757,1058460824954568874),(1759,106394622693016215472554016),(1760,8154384211972057055372),(1761,1288149344155074591),(1762,119850727104539),(1763,10552519497141520171039),(1764,990912328639266973),(1766,1841998088198307855),(1767,129207784521915),(1768,544992186069614648),(1769,8523373161384681005198),(1770,1819482840048721960),(1772,14564311239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573931,get4 s2573931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x75c0fcc29f1a19 0x273c2d141d78b3a 0x2dbc2fa42c5819a 0x96c16b81c9036a) (w 0x9fc0a5805b07d6 0x2d2184c6e3053e 0xf3c21380f300d2 0x152c162869f0612)) (q (w 0x52c13e8449095e 0x2bd2184c29f04fe 0x19d421b821f021e 0x1b5425a88850b5e) (w 0x1ccc3a982c51312 0x3cc24142c5819a 0x36240e4442781a6 0x9fc00a8db304b6))) (q (q (w 0xa7c049827d03ce 0x27041cd82c5084e 0x14d42248309129a 0x9fc00a814b0982) (w 0x1b8c049827d03a2 0x41c14f885f1266 0x9f40f3827f02c2 0x75c055829f0126)) (q (w 0x1124024859d0f3a 0x1e5a055c0cf001a 0x1e7c2ce81d782ae 0x112405587810f36) (w 0x36006859b001a 0x27041cd8d0d1195 0x33c00684bb129a 0x2b3c3d840ab8092)))) (q (q (q (w 0xbec09685950b26 0x2bdc0838867121a 0xa8415189890c8e 0x27041cd8449050a) (w 0x4b606684bb129a 0x1e2c6ba8bd30f09 0x6fc34041e78ede 0x79c48686cf058b)) (q (w 0x49c37187ed0d2a 0x4b465f84490156 0x25344e0839b1196 0x33c024800d0976) (w 0x2ae2cf859d019a 0x1d4a096c25b0391 0x1d6a0f3cc71043e 0x243401a87a90be6))) (q (q (w 0x9f40a581d103ce 0x16bc21b807704fe 0x1b8c4c486d5110a 0x24cc0fc81270b72) (w 0x112446580ab053e 0x27041cd80cf0092 0x33400684bb129a 0xa1436383a68157)) (q (w 0x1d520f3c0cd0892 0x49c01a81bf10c6 0x32fc68687350e8a 0x25342ce877303ce) (w 0x75c06687990976 0x1e043b2879b0f3e 0x33c02484490156 0x11241c140ab801a))))) (q (q (q (q (w 0x1de2093c7610ed6 0x166405541d7858a 0x1fd402a863a83cf 0x1a544bd8aaf1056) (w 0x1e144c487ed10ce 0x7e606687831aea 0x1e8a162c16508ed 0xc261f683831416)) (q (w 0x1a5c1c1c3870fe5 0xe6c47f85b9121a 0xcfc162830905ee 0xd040fc83590f3a) (w 0x79c25d894d08ea 0x2ac2b78049024e 0x112429a80cf001a 0x1fa42448086858b))) (q (q (w 0x21e1cd80cd121a 0x21c2a6430985ee 0x12ec02a83090b02 0xbdc1f68a0a810f) (w 0x21c0eb890d0736 0x7e416286e31216 0x2ac2b785350892 0x79c23a83410f3a)) (q (w 0x21e00684bb129a 0x75e0f487ff10bd 0x1a1c40f86cd10b9 0x1554224885f050a) (w 0x1b8c4ad839b12f2 0x1641e384bb03ae 0x1240678127010e 0x166c00684bb03ce)))) (q (q (q (w 0x138455740498156 0x26245058a0510ce 0xd0406683870a26 0x11240f384750f2e) (w 0x1e042b7894d0a6a 0x2ac02487990f36 0x1d2006c00d0976 0x2e8c0eb805b0016)) (q (w 0xa8405982a3020e 0xb5425388531a1a 0x33c23884731256 0x21fa024c00d02ce) (w 0xbda043c357069e 0x11d4055c3c9079e 0x1243ce88c1010e 0x247a024c209001a))) (q (q (w 0x3302043c4b90db2 0x35dc52981bf09be 0x185c4c488670f0a 0x3343f686b30d2a) (w 0x322401a8874824f 0x7320ebc78b0e7e 0x154372891911fa 0xa1452341cd811e)) (q (w 0x340678233056e 0x3340df87ed0c2e 0x44c6ad80fe83cf 0x33040cf823f0562) (w 0xa5c14a84df006a 0x79c3ac872d14a6 0x8242248127037e 0x219c3718af705f6)))))) (q (q (q (q (q (w 0x185c3f485c91312 0x21443f686b30d2a 0x3402480870b2e 0x1b8c0eb80cd019e) (w 0x124043859710a2 0x21e2089c0cd001a 0x44426384af0126 0x1ddc3a888970296)) (q (w 0x129c0e681130e82 0x82436a85af0cf6 0x1b8c067800d010e 0x1262ce80cd0092) (w 0x12465980930415 0x126104800d019e 0x82405586db08e9 0x124460879d010f))) (q (q (w 0x1bc2024c599001a 0x230404340ab872e 0x1bbc024879d001a 0x12606686d4801b) (w 0x21e3d380dd0e7d 0x1cea067c0cd12c5 0x15fc370411397aa 0x7365de878a824f)) (q (w 0x75e60c88ef0d61 0x322062c0cd0189 0x3341ee40c9819a 0x7e606684a083cf) (w 0x31a104c0cd0939 0x33406540c7819a 0x82e06684388197 0x10d2162c0cd086d)))) (q (q (q (w 0x33424f4309819a 0xe9e066849a86b3 0xf8a1e3c0cd07c1 0x3341ef43cf819a) (w 0xf7e066843a87bb 0xdaa1b4c0cd06d1 0x3341b3436b819a 0xdb6066836c86cf)) (q (w 0x22ba1f0c0cd0fd5 0x3343e843e3819a 0x10d60668892884f 0x188a21bc0cd1295) (w 0x3344cb4439819a 0x11de06689f28877 0x1b02241c0cd0fdd 0x3342eb4489819a))) (q (q (w 0x127606689888937 0x165a24fc0cd0fd1 0x33417544a1819a 0x9c6066827085d7) (w 0x2892251c0cd13ed 0x33452f44a7819a 0xca606683288b03 0x2e022c1c0cd0fed)) (q (w 0x33456d4597819a 0x175e0668a048b73 0x29ea2f7c0cd0ff1 0x3345f245f5819a) (w 0x191e0668b7a8c47 0x1fea2d9c0cd0b65 0x334369465b819a 0x1a1e0668c5e8d03))))) (q (q (q (q (w 0x3182347c0cd1325 0x3344f14691819a 0x1a7e0668cd08d2f 0x242227cc0cd09f1) (w 0x3343e046c1819a 0x1b360668d008d8f 0x3382367c0cd13cd 0x33466d46d1819a)) (q (w 0x1b560668cfe8da7 0x353a36cc0cd16b9 0x33443146db819a 0x1d060668be28e4f) (w 0x2b223a1c0cd1a45 0x3343e74745819a 0x10c606684308f83 0x350a3e7c0cd1acd))) (q (q (w 0x3346b647d1819a 0x9e06680268fab 0x5f23f3c0cd1ba1 0x3345f5417d819a) (w 0x1fae0668b708fd3 0x371a3f6c0cd17dd 0x3346df47ef819a 0x1fd606688cc8fe7)) (q (w 0x3823fbc0cd1315 0x33405f40e1819a 0x12160668484817f 0x1eaa124c0cd0491) (w 0x3346db47ab819a 0x7be06681ee8ff3 0xf1a066c0cd1a81 0xb7c1e747fb8ca6)))) (q (q (q (w 0xc8c24387928fff 0x59c61f850e890f 0x20d6195884a9057 0xffe1ff84050c5d) (w 0xaec64781b51935 0xd641a58530907b 0x214e1c486670d2a 0x245242ec03506d5)) (q (w 0x25c62448638892 0x4fe09f87469127 0x7e23a3c8130191 0x3341c385c30cce) (w 0xefc02386249027 0x225e097819a8c4b 0x46a441c88306b1 0xa1c15b411b912e))) (q (q (w 0x5342d480ff0456 0x67c0ce810b021e 0xe9a143c6210bee 0x22be1fa849f1062) (w 0x22f605b87bb00e9 0x32c460c5cb0935 0x232604c8ae69187 0x294a465c3550a15)) (q (w 0x126c18a86210d86 0x219c24e48cd851a 0x235e0a9827091a7 0x10da477c299191d) (w 0x2742224437837e 0x242654f877291ff 0x41a431c28510c5 0x56e0b2815b120a))))))) (q (q (q (q (q (q (w 0xfec1fb8c290ef9 0x24461d080ce9217 0xf7a48fc37d06cd 0x19641ef49358742) (w 0x19142e580c68cb3 0x24ee00d8c108c8b 0x1a2a4a3cb890dc5 0x1a5c37c494b8046)) (q (w 0x9ba4a9c6e50dd2 0xdba4b1c17b02ea 0x20b4371436f95ba 0x25be40586e2905b) (w 0x5b2322c64506d1 0xc54521494b9296 0x261640e86f492f3 0x32743b487270e9d))) (q (q (w 0xb161d082c49313 0x9ba4c5cc750dcd 0xe841e748419082 0x265e01e8ccc9327) (w 0x26662d988ab0d89 0xae44d0c3150c2d 0x26ee2248358936f 0x12824dec1d10435)) (q (w 0x35dc3b749bf8b62 0x25e42d88576938b 0x115c49645778942 0x1b3e22b86ce925b) (w 0xda24e5c653079d 0x2d6c24e4487890e 0x114c6ab83de939f 0xb8416c888508aa)))) (q (q (q (w 0xc8c339849d121a 0xd4065490d8742 0x32c1b283ce93c7 0x20ec36f49e787be) (w 0x27ae19b84469077 0x83249cc9390941 0x113c10449c39386 0x27ce14f827e93e3)) (q (w 0x263a4fbc68d0941 0x2816289898f862a 0x872094c1290355 0x7e2507c49b0c0a) (w 0x40c4944a11870e 0x2856321849e9253 0xda249cc3231271 0x234c2ca4a258636))) (q (q (w 0x28be42884a0945b 0xc92518cc770341 0x26ac3bb43258686 0xfbc1f9862e946f) (w 0x1a4e50a8692947f 0xe161c283810c5d 0x16ca521c02306f5 0x155c23b4a4588c2)) (q (w 0x1fee3fd849e88ef 0xa345164a4f85be 0x29462ab8680945b 0x297e11280190365) (w 0x1402355c6ab0ee5 0x8cc3af49f793ee 0x166c05f4a718eda 0x29ce6ce8774817f))))) (q (q (q (q (w 0x23b6464816b11d9 0x14fa4cfc99f0935 0x52c2cb4a7b8aae 0x2a3609486e294fb) (w 0x66a138c1db04e1 0x8dc37c4aa1837e 0x216c53a4aa78dba 0xc3c1cc485b98d2)) (q (w 0xf3c1de83aa861f 0xf142b14ac3878e 0x1b0c1468a2d0b22 0x338c68d4563862a) (w 0x2b2646c86c50872 0x2b6e19d81690a1d 0x8bc573c0311591 0xaec15e83e10512))) (q (q (w 0x33e257ac3150c2e 0x185c6474b01866e 0x109e1188426961b 0x59c0d781371015) (w 0x13c627883189017 0xdb2589c16b1719 0x6fc6874b19806a 0x239c2234b1b836a)) (q (w 0x212439848e7888a 0x2b6414283e11643 0x640168bf3036a 0x89401d80bf103e) (w 0x2cf669586f09647 0x1b1a591c5991645 0x2afc1ee4b3f870e 0x2d363da8d70957f)))) (q (q (q (w 0x1e1c3c288870efd 0x1c3a3c4c7810f12 0x2d3e39c87a101b6 0x1cdc539c0d914e5) (w 0x1e8207bc0f70e1a 0x20e467448a7914e 0x281c39948398576 0x30141ee4b5b8e76)) (q (w 0x2d7602486510dfe 0x342a5b8c1bf1239 0x1b1414b8295047a 0x29cc3e881bf12f2) (w 0x1cdc38687970eea 0x2dee5e5852e94e7 0x1dc24c9c2df1325 0xd3446549099212))) (q (q (w 0x26fe4df85329197 0x2e065358a6f00b9 0x15aa5c4cb690f35 0x1bb23d9cd370f66) (w 0x1e243798b8b949e 0x22d25c6c0490d4a 0x2252254c3790952 0xf1c3764895807a)) (q (w 0x166461748b585ae 0x22d41bc837d0b06 0x34406980490ca2 0x7a402c8099007a) (w 0x1dd44f78994916b 0x1504258888e971f 0x1bb45f885418a7e 0x223e2e980490d4a)))))) (q (q (q (q (q (w 0xbe41bc837d0bad 0x223c2aa858709ba 0x16641f6803d0ba6 0x164029822303a2) (w 0x1e3a447c8b503d2 0x1a6c3cb87a50c9e 0x72c07586e3004e 0x5c1978521031e)) (q (w 0x26401e80d10636 0x166c07c402782c2 0x26456a418f8052 0x9415180268a43) (w 0xf404c80d1031e 0xa74013464f82c2 0x63c012864f0a42 0xb5c08381610b32))) (q (q (w 0x225444784db1362 0x8940f1803d01a2 0x12fc04c805300b2 0x281c5c7402783d2) (w 0x15542a0418f8ba6 0x2fc40c784dd0b0e 0x1e242e983ed0dda 0x12418a86a50d2a)) (q (w 0x12fc5cb8b8d0dc6 0x9c05f805300b2 0x7440f48223044a 0x59401d81b2804f) (w 0x9e2cc8225004e 0xa143e885990f95 0x2fc37486e31626 0x14c112802713b6)))) (q (q (q (w 0x1dd448587f8804f 0x1bb43e887050ede 0x249414280530b32 0x261c4d680d101a6) (w 0x26402c81e9004e 0x9cc4d68d63017e 0x16404c8027124a 0x1dba013c22503d2)) (q (w 0x142a0c7c71f11de 0x1924398429d866a 0x1dd219ac7330e6e 0x33440985c3161a) (w 0x1cdc5ee83348a43 0x22cc3e8876e866b 0x174e5ee87368a83 0x190606686411631))) (q (q (w 0x1cd4324c1bf1071 0x1e02327c7370e62 0x19263c1876f0c92 0x166c142864f09d6) (w 0x25b42cc8555004e 0x7a469b81e30796 0x1c5c14c864e8f1f 0x1c5e362864f8e62)) (q (w 0x1eca3d2c0770126 0xa1468b827f002a 0x19262aa876f0c92 0x25b43d2878f04fd) (w 0x15540f183cb1a6e 0x7a4013859b0b32 0x1ecc275864e8f1f 0x19243c78273002a))))) (q (q (q (q (w 0x1554013859b0f4a 0x78c1e5896d0b32 0x6ca324c1e91a6e 0x1e3e11281651646) (w 0x10de39b84370e61 0x134034856b0b0d 0x10342c3456b8446 0x15ac02e804f07ae)) (q (w 0xf5e013822303c6 0x10dc2a085210f05 0x15062278780886f 0x110c2e985210f06) (w 0xa1440f84370892 0x1ce2290c3ed04fe 0x2ddc3ba456b806a 0x16f421b80e10f4b))) (q (q (w 0x148404f80930d36 0x166c2cc805707ca 0x23cc5c640e187da 0x19ba21bc4bd013e) (w 0x21e45c68443124e 0x107c21183b7086e 0x136425e80e100ba 0x38637183ed1bb2)) (q (w 0x1b8c2cc881f0c91 0x107e013859b0f1e 0x1b8c3da88490e85 0xa142cd8599103e) (w 0x108e013878f04fe 0x185c33380ab031d 0x1a6c19a80c50b86 0x108c03b809f0126)))) (q (q (q (w 0x1b8c2cc84dd103e 0x2ae013859b0f1e 0x74405580e10b0d 0x9c112822303d2) (w 0x1b82055c41f0f1e 0x207c3da8b6f0e8e 0x1e3c37180ab0296 0x2ae013859b0b32)) (q (w 0x3861ac81bf1899 0xf842d9802f14e5 0x13240cb8532831f 0xcd42278820866b) (w 0xf8434a867b171e 0x63c16b83150092 0x107e2e985b2866b 0xf6402b83350e6e))) (q (q (w 0xdec1be84ef05f2 0x8c40a8b39020e 0x6c13b816102d6 0x1b8c2cc80ab03c6) (w 0x1374013859b0f1e 0x1cc4070873a85f3 0x1a545c740e18e6e 0x1ba219ac3150b66)) (q (w 0x9fc14286f508f6 0x137419a837d12ee 0x27c049869a866b 0x1dcc19c8c448847) (w 0x113c3e8844913ea 0x10dc3e88774886f 0xcd4211827f050a 0xcd62cd86e30b32)))))))) (q (q (q (q (q (q (q (w 0x41c00c818b04fd 0x12f426684ef06f6 0xcd419d850b1b9e 0x2ac0f181e905f2) (w 0x155438b42f98f1e 0x25dc4658b810b0e 0x5ac13f8a4700ee 0x72c03580b6866b)) (q (w 0x41c29283d706ae 0xcd413a88b70556 0x1364179805d0d16 0x142c6e7818d097a) (w 0x78c0f4816b0676 0x166405582250446 0x9c2cd878f0dc6 0x1ed4590406b85f2))) (q (q (w 0xe620e5c02d07c2 0x1ef41bb80250056 0x166c37185990396 0x6240e58024866b) (w 0x1b8c0558335164a 0xa143c780270b36 0xf2c272418984ea 0x35f20e5c66f0d16)) (q (w 0x164c2c889ef0a26 0x2e042c3855511a6 0xa140c48339065e 0x1ac17c85990446) (w 0x3820c4c0270156 0x25dc211837d1332 0x63a070c09f0126 0x15543d9864f0d36)))) (q (q (q (w 0xdf41f380570b0e 0x20541bd88090396 0x9fc00d80150046 0x12fc26a822303c6) (w 0x1b8c03580e105f2 0x2ac2cd85990f1e 0x1ae0f48225004e 0x207c03582730311)) (q (w 0x9e013859b0b32 0x2d1c35c833b097d 0x229462a849c80d7 0x1422055c73d0e72) (w 0x1f9406440e182ce 0x63e18186848313 0x6220e5c31b1279 0x48c5cb41e3805a))) (q (q (w 0x32940b488888447 0x289a13ac04100b2 0x1b8a17cc01f1112 0x2a0408343358246) (w 0xdec1a6837886ef 0x20544bb82828797 0x10de4d082b687af 0x1742cf8b0b12e9)) (q (w 0x80c61a84bb0d72 0x286452e89a910be 0x6040b5801b0046 0x135642f820314ba) (w 0x1b842bf86c70ef1 0x16f44ba88b70f6a 0x1b3c2e244e586fa 0x1cc43b9871d018a))))) (q (q (q (q (w 0xb1c36787348a43 0x185c30c85c3018a 0x24c04f85211022 0x26403b885f050a) (w 0xa0c00c81b30dc6 0x139452e822903d2 0x8400c81b30dc6 0x135414180930132)) (q (w 0x7a41eb885f0406 0x7c4aa82ba8407 0x135630b83d78032 0x1b8a272c6cf0c31) (w 0x13941eb4521982a 0x170c06282c70e6a 0xa140f4812709aa 0x264049807710be))) (q (q (w 0x256a163c6e9013e 0xdec40484bb07d2 0x1344107810687af 0x8c1bd83d70242) (w 0x250c4c081810036 0x1bac42f8203058e 0x221c3b94181817e 0x1de43bb87710ef6)) (q (w 0x83e1fa82088407 0x89a163c3f503f1 0x49c37443d7804e 0xd461ab8350824f) (w 0x382213c0d9084d 0x9dc52f40e19722 0xbe600c82f889ab 0x56a272c0991725)))) (q (q (q (w 0xabc2df415b8132 0x19263e680c88b7f 0x26b2327c56f0491 0x36c218468b813e) (w 0x56e01d815a81b7 0x34ba218c8710dc5 0x23ec3964717813e 0x1d0e688821c8e7b)) (q (w 0x2cba3a3c7bb1095 0xc6c48f47718522 0xdac5eb878c8ef7 0x446d94487890e) (w 0x1ece1d0883a8f1f 0x1c8a08ec11d0dc5 0x1eee3b38797125a 0x2a123e6cd290dfd))) (q (q (w 0x1fba409c019003a 0x1afc2a848218b92 0xfdc227870a8d7f 0x271a41cc1f906b2) (w 0x10ec3d3483b8a4a 0x282447c7570e1a 0x35fc05c40138026 0x1c0c120876c8143)) (q (w 0x229611b8482912b 0x1ccc3c080850ec1 0x4a60af81289167 0x24e2403c319100d) (w 0x1e5c3c187a313de 0x8740fa85fa916b 0x1c2d041f5843e 0x34c05d85bc9197)))))) (q (q (q (q (q (w 0x242e043877c91f7 0x1d3a48fc73d0e7d 0x310439f492594e2 0x1fe43d349818e72) (w 0x8ac55449998f16 0x26c61198a74935b 0x1c1a4edcc950e6d 0x4c05c46238c46)) (q (w 0x79e16f81e68027 0x28662228b61088d 0x141e2838b2d0a1d 0x1bc2110c3390441) (w 0xe1c3b74a5d9596 0x28d619e8a3494bf 0x25f2194c3450651 0x275c4244a7181d2))) (q (q (w 0x2bc40bc85a693af 0xaec15c81310b2a 0x298e531826a94e7 0x75a32fc34b0cbd) (w 0x20ac37141d783b6 0x1bcc3a086ea9057 0xdac3754a818dca 0x1ddc562877c950b)) (q (w 0x2b2e1918368958b 0x2b5616f84b11355 0x1e1a585c01904fd 0x54c3a24b0d82a6) (w 0x2c5658a86e29643 0x1dca591c0bf0dc9 0x1b8a592c70b0462 0xb845614b2d969a)))) (q (q (q (w 0x2cbe0df85309587 0x1e6c3c68ad50f31 0x28244e7478d8f3e 0x1312504c3a11222) (w 0x36436e42e785ce 0x1f7c1f9845a898b 0x246c006445b86b2 0x1fc14587448fbf)) (q (w 0x2bcc67885a6968f 0x13ea579c22b045e 0x131a1a1c3430692 0x123a1a4c135025e) (w 0x1b84374881f01b2 0x185c10b8822891f 0x54c18a86c10db2 0x12c43b44b61851a))) (q (q (w 0xfd42c14b778ed6 0x2e3602088169703 0x8725c7c64306d9 0x131c25b86771976) (w 0x126c30284a10cfa 0x29744be881e9723 0x137c6c34b9381a6 0x2c3e14d8b0e976b)) (q (w 0x1b9c52982851a19 0xc5446686170d86 0x2bdc22482fb0df2 0x294c1598cc0977b) (w 0x185c34a86b30d86 0x1802529c4df062a 0x2e72177c85705de 0xb6c0cf86f50212))))) (q (q (q (q (w 0x12d417786eb16de 0x137427489dd0cee 0x214434682b71982 0x128430b86950d66) (w 0x2ef437187b7062a 0x2bdc17d8a530de6 0x11c422486f91a92 0x49c40f846b0dde)) (q (w 0x12b2177c6e90a6a 0x2c1a17dc4210722 0x11c617984218676 0xf461e88bdf05a9) (w 0x1ba2529c44f115d 0x229c49e4bbd817e 0xa643924bc78f46 0x16162c283d69793))) (q (q (w 0x2f4e3778d070df1 0x32625eac8dd1301 0x1e825ebc49f0b06 0xb1e3c887ad058e) (w 0xf723c8c6cd0ecd 0x6fc2424bdd8ca6 0x2b5e19d8ad6890b 0x2f7e19d88150a15)) (q (w 0x49a200c03f0801 0x14ac5164be3817e 0x25e2295c74d0b66 0x15dc2c14be5837e) (w 0x51c27a4577837e 0x1d0c6004317862e 0x18842e58605057a 0x120c1e0858e8e87)))) (q (q (q (w 0xadc4ee862f0abe 0x139c18a86c30c2e 0x163e18a86950a5e 0x2fae15b85290b21) (w 0x308a5f7cc310a11 0x33bc65a40e181c2 0x2fc60a9881d101a 0x17ac67785f30969)) (q (w 0x6e40de85a701fe 0x6f60a98c9f17e2 0x276648389d90aa1 0x2fc65a083e91651) (w 0x2b640ad816515f9 0xf2e1e582d482b7 0x1a66168840d0d31 0x374a17bc42d05ed))) (q (q (w 0xbcc1e5442d807a 0x2bf60758c1a8797 0x300e4e983af0795 0x17d235fc6bf0b0d) (w 0x25a433a855b0966 0x1e824b4c3230b52 0x113c2d94c199b5a 0x158e35785629843)) (q (w 0x13f42cb8aa90a6e 0x1284346851316ca 0xa34502849b0b6a 0x158e55485628d5f) (w 0x1abc29b8d650a5d 0x16c45b284fd0b2e 0x126c2da84a10d1a 0xd1c1468a05078a))))))) (q (q (q (q (q (q (w 0x27b229bc513145a 0x8bc1a385370606 0x16c441186c70a5e 0xf1424d86210942) (w 0x144c516828d140a 0x14de0a88bb28607 0x2732070c16701c1 0x1a3455546af812e)) (q (w 0x25e24f6c4a107c2 0x1b120ddc1bb047a 0xfd41e3423d8106 0x220c1b44aab85be) (w 0x111c221831b0892 0x199c4dd843e9107 0x31c32285c30636 0x17ea2e1c88300ee))) (q (q (w 0x23443b464584ca 0x26ee11b821c9107 0xf1a611c3871489 0x9641094c2587f6) (w 0xe8c4f342598096 0x28140fe89b68747 0x26da4f3caa913ba 0x1c01c4c298466)) (q (w 0x50c09b84d8985f 0x24ac1c7832c9863 0xe3e0c28ba2865b 0x1b144db82650871) (w 0x316c1c7827a9747 0x32a091c1230356 0xfec3fd438f810a 0x1e3e3c780d0986b)))) (q (q (q (w 0x207261bc07f0e39 0x218c13f4c418f6a 0x13f418d814b088a 0x184a431c513127a) (w 0x1b8a052c0a7014a 0x155c50240a7834a 0x123650a848c834b 0x14ca0adc09902b5)) (q (w 0xb6a309c57b056a 0x2e6437b4a158962 0x1b62626c2d71733 0x150a159c7450566) (w 0x11344394c51808a 0x64c135444b8896 0x1b42226c1db16be 0x7640de4c5582a6))) (q (q (w 0x17dc34681db03a6 0x6f624d84a118aa 0x11bc2368a6b0821 0x2cce59986f698ab) (w 0xe8438583fb0f3d 0x1b1262bc3c7079e 0x53a547c6df151e 0x33f262fc1dd03aa)) (q (w 0x154c37b4c6185ae 0x14ee1cd84af0a76 0xe3a2a9c39b17b9 0x26c43b4c6d806a) (w 0x2bfc4058baa98eb 0x1674650416782ce 0x6943bc480b824e 0x13d40a280749757))))) (q (q (q (q (w 0x211c65e4145862e 0x2aa415b823b047e 0x456142b78c5e 0x2b7e56f86e29587) (w 0x1cba3e5c7cb0e09 0x3a63bc7311046 0x31fe0818bfd0626 0x17d2262c4c50dc1)) (q (w 0x1a02640c3a10aae 0xe8a641c4550a32 0x27fc1b443a38106 0x76c1158a6293ff) (w 0x29846e44c858262 0xce44dc4c878672 0x267a4dcc339192e 0x267e13881db0332))) (q (q (w 0x1bda440c8810ded 0x79437b43b38766 0x159e2b386f683cb 0x1bda2a7c54f0ded) (w 0x154437b454d8a9a 0x12e625c86f68aa3 0x12fa2b4c5350ad1 0x151c37b44bf8a6a)) (q (w 0x152e2a586f68a8f 0x7b22a2c5450ded 0x14d41dc41ed8a6a 0xebe1d786f68773) (w 0xeda1d8c3b10ded 0x14d41dd43b78a6a 0x15262a486f68777 0x1bda0f8c53503e1)))) (q (q (q (w 0x159437b41e983d2 0x246e48d86f68acb 0x1bda25ec5350979 0x253c37b495b92b6) (w 0x27064e086f6929f 0x285a510ca210ded 0x1f6437b4a178a6a 0x25364a686f68fb3)) (q (w 0x1bda4d1c9a30ded 0x288c37b4ab7956e 0x296e29a8a5a9447 0x1bda427c84f0ded) (w 0x14d45244a4b9496 0x2b4656886f69493 0x1bda548c5351521 0x81c37b4b35966a))) (q (q (w 0x26464c886f6840f 0x2d0a588cb110ded 0x14d459b4b438a6a 0x2ee629a8bb8966f) (w 0x1bda5dfc535177d 0x301c37b4917922e 0x310e62186f6980f 0x1bda407c80f0ded)) (q (w 0x2ca437b4a899512 0x31ae63586f69653 0x1bda348c6910ded 0x26cc37b4bed97da) (w 0x322666a86f69367 0x1d22570cae10ded 0x14d43f547498a6a 0x1a2e29a868a8fd7)))))) (q (q (q (q (q (w 0xd423d5c5350f55 0x14d427243518a6a 0x122e29a848a89cb 0x1bda4c3c535130d) (w 0x1d2c37b400d801a 0x217e42f86f68e97 0x1bda422c8450ded 0x24b437b44118822)) (q (w 0x73629a81cc925b 0x4fa4a1c9430ded 0x14d44a5413f8a6a 0x2e765ce86f69297) (w 0x23b2543ca870ded 0x60437b48ed8a6a 0x80e29a82028303 0x1bda3c4c5350f11))) (q (q (w 0x14d452046cf8d9e 0x1eee3dd86f69483 0x1aa055c5350155 0x2ad437b406b8a6a) (w 0x286629a8a18956b 0x1bda1b8c3710ded 0x28d437b47df8fbe 0x2c3e58786f6946b)) (q (w 0x1bda1e8c3d10ded 0x2fc437b49d993b2 0x1afe35f86f697e3 0x1bda601cc030ded) (w 0xbbc37b4ab19562 0x1a6634c86f685df 0x1bda29ac53517ad 0x315437b4bd799ee)))) (q (q (q (w 0x1ede3db89d48def 0x1dd24eacd490dd1 0x128c3dd47918f22 0x221430887670146) (w 0x1eee3cb849d10ce 0x1c8a62ac0eb1105 0x16bc02447bb8f76 0x31e663c8bc6992b)) (q (w 0x9ba64bc231136d 0x1fc22b829309f2 0xec0b4881689f3 0x1ae401188709933) (w 0x2b744bc40418082 0x12842588cc890e3 0x32763c2878715bb 0x328e3cb83f50f3d))) (q (q (w 0x1da2652c0d1024d 0x3022657c76b0bde 0x63c2974cb389be 0xb4467418f8a62) (w 0x20de1c58836919f 0x1ddc3bc8d870ea1 0x1d9c3fc8760996b 0x33060ed8438996f)) (q (w 0x12246bc1db11ad 0x331654f8cc38ca2 0x1542664c1850551 0xe6c2a64ccd83a2) (w 0x77e0e081de999f 0x3112070c0e114cd 0x85c29f4cd18662 0x336e016872699ab))))) (q (q (q (q (w 0x332a670c5b30de1 0x30dc3b94ce582ba 0x1ca403f879e986f 0x187c418835899d3) (w 0x147628e859499e3 0x230a5a4cb491681 0x31f4378499f933e 0x1c8406b879699e7)) (q (w 0x33362aa8ccc99ef 0x9f405c820503d9 0x33e622487c0840b 0x3a67fcd6b0a85) (w 0x12c5fe80b70f3a 0x340600a815d020e 0x1bc2681cbe90f05 0x34243d34d059a76))) (q (q (w 0xae611982b89a0f 0x1a1a4e5c9cb093d 0x34263b9871d08ae 0x8725d5cbab0ef9) (w 0x248a688c755164a 0x16344e74923918e 0x76c1d087d51222 0x234e46989148b1b)) (q (w 0x56268dc51315b9 0x11ac5ec415982ea 0x348e1be84ac97b3 0x34a622785130cd9) (w 0xd7c0c089870775 0x34c601683e09a5f 0x15c05f86e9098a 0x2dc0934d378dc2)))) (q (q (q (w 0x34dc1bd4d3b81a6 0x196604286589a6f 0x1fbe37786e70fde 0x53c0ca82390579) (w 0x8f44fb802f0c2e 0x12c41f083150376 0x1bbc3f786f50302 0x1b7437983390676)) (q (w 0x1ba41cd831b06be 0x1314374414f817e 0x1ac4b58c028377 0x89414187ee80d7) (w 0xce4011802100d6 0x6ec18d839b029e 0x15c69b8379017e 0x1ba20a7c6e107ca))) (q (q (w 0x131605f82399092 0x9e4373865912e5 0x89437784c5050a 0x840d781b50366) (w 0x53c37183390046 0xc6c05f80570376 0x741cd86e11a6e 0x2f943af414f9a6e)) (q (w 0x1316410849e84f3 0x2f8c40f846b1031 0x2fc40f4659817e 0x640088d3a8fdf) (w 0x5c01080b69043 0x25cc410837a92e7 0xf3406980bf024e 0x196632c8ba9076a))))))))) (q (q (q (q (q (q (q (q (w 0x131269bc0f512e5 0x1b840a786591a5e 0x9545bf83729a77 0x350e05f859e9a83) (w 0xdec01689c907c5 0x2c1c3718d410a92 0x11142358d4304aa 0x1ed454780950442)) (q (w 0x1b8402e8659017e 0x2c1c371814f1a5e 0x2062110cd3b0672 0x34ec11083b70792) (w 0xf3c376414f829e 0x1bb41cd89ca8443 0x53c1f1c3e905ae 0x15264ea8978829f))) (q (q (w 0x1a541be87b5158a 0x361c37a4659862a 0x1d7a40cc6e50de6 0xd62491c923118e) (w 0x1824e4c6f11a26 0xe3c3734a8f829e 0x34ee377838f8dc2 0x22dc140849f0b92)) (q (w 0x1b9439386f29a83 0x95c0a44d4f805a 0x41c6a781b50f6a 0xd5416a83111a82) (w 0x142c2a586e30256 0xfc00c801b06e6 0xb41d7833b11ee 0x11c425c8b409a83)))) (q (q (q (w 0xc4c560850a88e3 0x3504300801b0676 0x2a3c1f48471075e 0x36ec1b94313829e) (w 0xc4c082833b0036 0xdea189ca8f07d2 0x2a3c1f483130676 0x16ca189c14f00b6)) (q (w 0x53c02d44719a26 0xd640f1837a9583 0xdf43788d130676 0x3cc05b41e38c02) (w 0x78e0f186e09a83 0xdec00c80111a81 0x78c40f8ca10676 0x285c1e483cd1582))) (q (q (w 0x2a3c1f283e90626 0x49408088b883c7 0x204c25e850b12d6 0xcdc58084210036) (w 0x78c1d9895111ea 0x78e54783e9029e 0x13742fa8b1f0df1 0x1bd440c84b11966)) (q (w 0x215408880490cf6 0x1b9424d86050222 0x2c1c3718b4b0de6 0xfa41f2814f0736) (w 0x78c54783b3097e 0x13ec0ba8b848627 0xc4e19c831282eb 0x285c27dc8bb0c01))))) (q (q (q (q (w 0xc4c54783e507d2 0x11e600c84788beb 0x1b940178c7303e9 0x181413084010dc6) (w 0x204e24d86c507c2 0x2a4c42ac54b0505 0xdec60180230622 0x21545a548f5952e)) (q (w 0x11e447a803f0036 0x17d437083e51026 0x11e60a78a8f07d2 0x13122fac01b1485) (w 0x11e6370831308f2 0x1b9c409c1bd0de9 0x332c025886e90ab 0xfc5838a4312e6))) (q (q (w 0x21bc42a86e290df 0x1b840f1881f1942 0x34c02d8a8f07d2 0x78e0a784790dca) (w 0x1974373861b0ddd 0xe6c0f18449093e 0x27ca0f1c6e10626 0x207c65080930bea)) (q (w 0x2a3c1f4847903c6 0x12fc5a5865883c7 0x12f447b43138dc6 0x1cc448f8be488f3) (w 0xcec3ed837a8beb 0x49c69b837a8c37 0x49426c46599042 0xdec45c84790202)))) (q (q (q (w 0x1964189833b0c36 0x12ac1d783cd028a 0x18041c88857094a 0xfa41f2859d0b32) (w 0x53c02d81e3151e 0x16643a48816828b 0x8c42b83af097e 0x108401f8b0706f2)) (q (w 0x2a3c1f481e3028a 0x1b241dd4145829e 0x12ac55d814483c7 0xeee16b89ca8627) (w 0xebc376839b0626 0x21b40a2431390ae 0x24644d744218956 0x186c02a81e28c37))) (q (q (w 0x78e0a2849b0c0a 0x78a30dc3e91575 0xc4c21086e50b32 0x78e42b83c90b3a) (w 0xde406883e90fe1 0x78c0a2803d12ee 0x1c1461a877c83c7 0x248c44689d70627)) (q (w 0x2c2416882d701a6 0x25dc1da837901a2 0x1bb44cb803d1a5e 0x16402980bf0b32) (w 0x275a210c14503c6 0x34417c83130616 0x278401e82d71246 0x12ac376886d1576)))))) (q (q (q (q (q (w 0xf241e680bf0b32 0x164376431390ae 0xc4c2104659828a 0x5140f1805300b2) (w 0xc4e19c8b3883c7 0x22ec1da809b076a 0xf40a2805903c6 0xeec1bc4421828a)) (q (w 0x108401e86590736 0x10f45d44421828a 0x19660f186f0887b 0x3442364c1091ac5) (w 0x1dda3edc39b12ce 0x1f6c088870f0b76 0x1f6c4b387548fb7 0x185c02485af0736))) (q (q (w 0x205c37147db862a 0xf421087db0fe3 0xc441cc47db828a 0x17f41ac486f9526) (w 0x2f448c8449043a 0x97c027869d16fe 0x24a40e780f90dca 0xf4020890510ee)) (q (w 0x18a2020c3af06fa 0xc5409c861716fe 0x10437181250f6a 0x21bc25f85451806) (w 0x1f6c55c806b0212 0xf41f2842103c6 0xcbc00b8023028a 0xc6c19c833b0042)))) (q (q (q (w 0x106210805f0cb2 0xe6c3ca8cc307b9 0x1042cd86ed03c6 0x1d9c03f83de80d7) (w 0x1e6a03fc7970e46 0x155434d830902fa 0x127c32e84bb0a9e 0x4444718308824b)) (q (w 0x74410f88c516c6 0x16bc24f865d024a 0x205c37186e50092 0x16cc32e807e824b) (w 0xb0c34d827f093e 0x3ac0928ab906fa 0xf4010802301a2 0xc6c21081e30736))) (q (q (w 0xce41f283e9142e 0x13ec0a2804100d6 0xcec03583e903c6 0x1ae1be85b28083) (w 0x1bc416b86010d36 0x344074839b1396 0x8401e86ed03c6 0xce40a2804100aa)) (q (w 0xb5c1f482208083 0xf41bd407f8736 0x4e60748882824b 0x51402083e30249) (w 0x108430d805e8083 0x4960a2804101a6 0x1540f188bb0769 0x2cc2092c145024a))))) (q (q (q (q (w 0x51401e804101a6 0x4944bb80d083c7 0x34c0a2803d03c6 0x31cc36c40418082) (w 0x4442f786f4824b 0x20520a2c6f30dca 0x9fc5dc81ed18fe 0x24c02d80f310f6)) (q (w 0x1efc0a241e3853e 0x2bf2110c04113a6 0x227c135425f807a 0x71c5f98109195e) (w 0xb5c05d8d01050a 0x5745218b5904ae 0x3cc0a580150046 0x78c02d88171656))) (q (q (w 0x8843718c55007e 0x1044e9849b0b6a 0x205c0b484bb1652 0x10405f89d30802) (w 0x200a110c03f0b3a 0x882161c3e7081e 0x205c01187bd190e 0x2fc01f82c313a6)) (q (w 0x25422342218082 0x10456343e38672 0x108602083ea87cf 0x2fc6a089d90169) (w 0x76c37344fb81e6 0x1bcc3728111043e 0x267a2a2c0490b5e 0x1d643cc8769010a)))) (q (q (q (w 0x22743b645fd8e72 0x44410f81db0b36 0x19ec2d785fd0dca 0x1b8c0f180bf0092) (w 0xf8c4e9822105ae 0x2fc030805b0082 0x27041e980ba83c7 0x9fc25d80150a9a)) (q (w 0xf4e14f8093148e 0x12c2b687130aa1 0x2ec05a83d500ca 0x540088ab287ab) (w 0x147c1cc43e38052 0x644bb801f1566 0xb040328d268733 0x13ec15288b7057e))) (q (q (w 0x12ec1f1839907aa 0x166c27983d31652 0x8844e9812b01e6 0x167402080bf07ce) (w 0x15b402684fa857f 0x2fc4838551054a 0x10840f182be8583 0x78e05f806100b6)) (q (w 0x844f985451651 0x16c11086e30046 0x274c0f1833b0976 0x78e05f80610082) (w 0xa7c425854513b1 0x2fc05a8d41117a 0xac19786e301e6 0xafc00c82c2857f))))))) (q (q (q (q (q (q (w 0x1cc20d80710fba 0x10411081e300d2 0x1c605f805b00c2 0x4c483893f0aa1) (w 0x148a039c0bf001a 0x78e009835d054e 0xe9c4f78a510f4d 0x20c428781e30892)) (q (w 0x2cf41ca84bd093e 0xa7425f8abc8443 0x1cba14ec01f06ae 0xafe5b787d51186) (w 0xafc371811f126d 0xa1415282a7020e 0x88414e801303c6 0xfb405f80730dca))) (q (q (w 0x8400c80770056 0xe54049801f012a 0x103c20a841b01e6 0xe3c3cb40738fba) (w 0x127c2e48831074e 0x78e59e86e316de 0x20c40a583a71169 0x12fc55e849f0442)) (q (w 0x2cf40f181c71052 0x34224841507da 0xd5c20c89270836 0x41c14f88a91a82) (w 0x3cc05a82a5054e 0x1a403987dd0056 0x16c0308dd907ca 0xdaa039c071017e)))) (q (q (q (w 0xafc24f88b30c86 0x2fcc37141e396de 0xfac16b81e30443 0x50459e86e503c7) (w 0x41c1dc80750276 0xa9c0068af704ae 0x350414282a5053e 0xb4c01588a9016a)) (q (w 0xa7607980bf059e 0x442a281a90dc5 0xf2426c8d41002a 0x78e0f180bf07d2) (w 0x2dbc24f86431509 0x4416b81ad0dc6 0xebc27d83eb002a 0xa7416a86e503c6))) (q (q (w 0x1cc2cd807100c2 0x25b20d6c0bf00b6 0x2cf40d683ad14c2 0x72416582850b3a) (w 0x51c09d814105aa 0x1cc14e80f30016 0x16c037806100e2 0x15a4109400b817e)) (q (w 0x2fc5a1884f03e2 0x51c2ce879c828f 0xc3400b859b0fbe 0x2e405a800f05a2) (w 0xa400a810701e6 0x1bc0058a03016a 0x2fc02d80f300c2 0x95a005c07300e2))))) (q (q (q (q (w 0x3cc00580751282 0x2e03980bf00b6 0x2954037ca5b0a89 0x2d605f800d067e) (w 0x12fc5a48a2f1311 0x104425d40b98dc6 0xcf44f980b9166a 0x941a782d5016a)) (q (w 0x1b8c02180bb16de 0x2fc0e2802902fe 0xa607982cb036a 0x27cc00b859b07a9) (w 0x2fc1d9891b18d6 0xcf405c40b581e6 0x11120a3c0bf0666 0x2cec18c40b18162))) (q (q (w 0x2ec2358a61072a 0x7b435781470162 0x6d40268065016a 0x12c08381c70286) (w 0x2fc07980670596 0xac6e080ba8163 0x2d403782d4816b 0x17dc0ce814b04fe)) (q (w 0x1be07980bf0936 0x17dc1b58c71033d 0x2d624f849b0c86 0xb5418c82d705e2) (w 0x16740158395167a 0x2c4037800d0176 0x71c371804316de 0x6d401481070286)))) (q (q (q (w 0x1c407980610596 0x12c032806700e6 0x2fc02d800b009a 0xc6416b80b48053) (w 0x1be05f81b50286 0x19ec5e78819109d 0x127c2e48d3b0092 0x1bc489814909ba)) (q (w 0x2dbc50180bf0256 0x2cf41ca829f0dc6 0xbc4278406f8b3a 0x16741ca8a0300de) (w 0xccc0b6802480df 0x31b43774025979e 0x1b8437386eb0b92 0x1bc16a8025093e))) (q (q (w 0xa7c15386e30086 0x76c16b8cae804b 0x12ec2918917100e 0x1fa2021c1690046) (w 0x1d943b6847f0aea 0x1be2037c7610ece 0x131c288898f0ae6 0x245c1f484af100e)) (q (w 0x7403781db0582 0x87410f8043035e 0xa9c14286e50de6 0x4f4084859d072a) (w 0x166c024867b0b5e 0x940e38bf3023e 0x194025804d015e 0x280c030807100e6)))))) (q (q (q (q (q (w 0x2c059805b00ce 0xa414f80bf120e 0x111400e8c1c8087 0x18401281c70086) (w 0x194033807300e2 0x280c05f805b009a 0x2c01480af0166 0x2dbc46186e08017)) (q (w 0x174c34840258dc6 0x2dbc15f88c30e6a 0x167437281a90dc6 0x95c03a813b0282) (w 0xa9c4838a030152 0x1dc07980bf050a 0x24c00f80950032 0x230c39387388053))) (q (q (w 0x190c1b587328087 0x136416b849f1186 0x2cf405f86e50086 0xb2c0da86e316de) (w 0x50c0e381370b3a 0x1dc079825b0596 0x3c3ce80128087 0x41c2ce8bfd0096)) (q (w 0x3cc0d781c504ae 0x3c03b8024801f 0x7c03880290086 0x2c00c80950126) (w 0x2e05f805b00e6 0xef402389e50755 0xc416f8a4f1396 0x9f2007c3e10d8a)))) (q (q (q (w 0x4e14282b1137a 0x26dc42483c51951 0xdaa012ca0511a6 0x1044e9402993fe) (w 0x2b4a032ca6b0087 0x12e4580406782e6 0x1c6209804280df 0x1112039c4b915b5)) (q (w 0x9b2054c33d11e6 0x1d1c02140af8516 0x10c20588028163 0x1f245a040b385e6) (w 0x166456840b58972 0x26742a740f385a2 0x3cc16a84ed044a 0x2e6425c888116d6))) (q (q (w 0x2642079c0b50fb2 0x26cc27a811f859e 0x12e407980230a0e 0x2d45cc87d9027a) (w 0xed42cc8a20816b 0x12e45b582d505e2 0xcec60340f3816a 0xebc292810109ea)) (q (w 0xb445b58ae11102 0x4ae2cc84b901e6 0x13d411280e11651 0x22042928101182e) (w 0x3cc4d182d116d6 0x38609585990972 0x3ce07080231445 0x3cc28182d31321))))) (q (q (q (q (w 0xfa417a412b81c2 0x4ac05a85991442 0x3cc281811e816b 0xd5455140e181c2) (w 0x38405a84b905aa 0x25b205ac12b01e6 0x1f944f840e188fa 0x47e474884481e7)) (q (w 0x12b2095c5410fa5 0x20cc104413788d6 0x5062b58c70827b 0x4a20a1c4070dfd) (w 0x210406241298202 0x52631283dc828f 0x172c30281f50c29 0xa1468687a482db))) (q (q (w 0x6b61c48aae82ff 0xb5c17986350dd9 0x78e25c89168393 0x16820f8cd4917c9) (w 0x65c0b640338066 0xf8424d8979005e 0x32469980c48427 0x82c1be8cfc84af)) (q (w 0x9b662d86e284b7 0x1f3214ec15b0dc5 0x2e043c542a59a0a 0xafe1fb81f8854f) (w 0x125422582ff0919 0x35ec6c08a288583 0xb403b81668633 0xc3a199cc010c2a)))) (q (q (q (w 0xc3e1b983eb1256 0x1d2219fc2f31579 0x21e21a7c0430836 0x5ac57084b90042) (w 0xdce68686e286ab 0xe3e3fd83630b05 0x87c64981150b51 0x36442d43998436)) (q (w 0x129c2d940d98462 0x28fc08c837f05be 0xe3c2d485ab0bbe 0x190c27583e10062) (w 0xa1413543ab893e 0x6ac67382ca8773 0x127c32180288357 0xf4e1cd8a0c8793))) (q (q (w 0x30021eac1111375 0x1b8a1f1c2b90f86 0x34ac1d343338666 0xfa6049894287cb) (w 0x103e2418ccd0871 0x29da20cc0c117c5 0x2fc5a144838132 0x1396272885e892b)) (q (w 0x111a177c0c105dd 0x13b619c809b0082 0xce41bd82d7079d 0x194400c86ed0736) (w 0x111a278c3b30092 0x53e2768339029e 0x53c00c83390f79 0xce400c8b5889e7)))))))) (q (q (q (q (q (q (q (w 0x13c44b684f3125e 0x1f44374414f829e 0x13ce05f892309e3 0x1b8c60a81b50471) (w 0x49c05f892309e6 0x329211cc0bf0136 0x49a279c0d3017e 0x13ce05f84f3007a)) (q (w 0xfc27ac4f10dc5 0x2fc491823909e6 0x2fc09f81ce89e7 0x8e42798312827f) (w 0x8e601f8b38839f 0x321c16782ed061d 0xce450c80410672 0x73e0e78095029e))) (q (q (w 0x207c13f828509e9 0x2fc59c89b90036 0xce40a7898709da 0x27c11c81cf013e) (w 0x1d420a7c339039e 0x2caa0e7c75f0faa 0x53c01f83390d72 0x8e601f83391672)) (q (w 0x8e40a7809b00c1 0x8e619c803f1672 0x1de43b589b10f61 0x2154370430f8eb6) (w 0xf40a7806089db 0x2f3c25f44f38626 0x53c19c80b11696 0x2c0427644f58472)))) (q (q (q (w 0x328424a84f5097a 0x6c11c86e3103e 0x13cc48d8313007a 0x26e40a786e50672) (w 0x248c343414f89e6 0x53c69883128473 0x53e189803d0dc2 0x53c04d80951941)) (q (w 0x26c04a81270b3a 0x26c3704313829e 0x1dc3624339829e 0xce4189814f09db) (w 0xc4e1d98442829f 0x5d619181751865 0xce6604867d0941 0x10e424f853917b9))) (q (q (w 0x86a279c237114a 0x13d6119857d0a72 0x25e414b823f0b4d 0xc5430b8aed1092) (w 0xb7c5348d1e89f7 0x155466745039326 0x8220f3c7e103ce 0x193441883dd180a)) (q (w 0x1c1a104c6170c3e 0x2ca2283c78b046e 0x374397450f8972 0x29bc03a451f8ebe) (w 0xac4135407584ba 0x126c2d785b518d2 0x170a12ec1db0092 0x125c4884539870e))))) (q (q (q (q (w 0x127a2a2c0c3153e 0x352a2b4c2df171e 0x60c5a2416982d2 0x5a419e809b0076) (w 0xc1434241838b6e 0xaf450881fb0ad7 0x15f630b86670576 0x15f2261c4c30a7d)) (q (w 0x5ee299853102f6 0xb8e01882e306d9 0xdb63b980850ebd 0x1c17f85a10895) (w 0x20c219836706d2 0x10ce1fe86fe86cf 0x1be455384070fe9 0x344c6d183e48897))) (q (q (w 0x260a1f2c3150cce 0x177e1d9809118de 0xf966d083e518fa 0x1be45df84071149) (w 0xf961f280bf0dca 0xf9463e825f1b41 0xf9637886dd0b36 0x101e2058c390419)) (q (w 0x1b7a1f2c59d07c9 0x17c410e41d783ae 0x267c6c988c28817 0x17f6084821e8be3) (w 0x14fa30dc46114a1 0x10a314ccdf19d6 0x2c65042c38586 0xf961f280550b3a)))) (q (q (q (w 0x10da01dc03b0dc5 0x52c2864659918e 0x1a1625d89c08a1b 0x207a348c4150375) (w 0x1a8c3d0469d87ca 0x147e28f87668d47 0x1c4e0d88bc30365 0x25543718b6f0171)) (q (w 0x134c02b8bab128a 0xc1c1428cc90552 0x12c1c980bb0622 0xd340118017003a) (w 0x25b422283ad1a6e 0xf9420a84ad0b32 0x34c04a8313097e 0x1a740a7846b179e))) (q (q (w 0xf9409383e50376 0x1ba402a830a8097 0x11ac45f409587ca 0x2e6069809b012a) (w 0x2e405dc3e51121 0x248c3ea404b8096 0x1754343800c8173 0x34c22486f9051a)) (q (w 0xd361f286e88553 0x2541a682a90dcd 0x34c4958599095a 0x23401584068553) (w 0x34c23984ad082a 0x270a015c0950552 0x306c00884a500aa 0xac069808d0baa)))))) (q (q (q (q (q (w 0xae05d804b012a 0x2563ea82b11981 0xb405dc14b12a9 0xa344618745086e) (w 0x1b9c042859913aa 0x8541f2804b0dde 0xf94374802b0dc2 0x12c02b86e48097)) (q (w 0x12e01583e50376 0x207a154c3af07d5 0xae1f2802b0096 0x207a025c07704e1) (w 0x2fac2bd43938b32 0x1be40f786f2875b 0x208405b801512aa 0xdf442b81bb009a))) (q (q (w 0x16640698af7095a 0xf9402183e7024e 0xf94348869d069a 0x24c093404d8d3a) (w 0x13601583e5009a 0xa0c0a581651659 0x126c21c85f703a2 0x1342cc86e513aa)) (q (w 0x15c1f2802b0d3a 0xf940dd802b0126 0x2b32026c3e5024e 0x1b9421b8439050a) (w 0x8c4026802b00b2 0x1ba402680590dca 0x1ed400d80550dba 0x34c1f2809901a2)))) (q (q (q (w 0xac026815b0dc6 0x12640bb85948057 0x18b4296852f01fe 0x1362af8a57159e) (w 0xe2c45785890a59 0x8d41168579009a 0x1fd443386950d66 0x1361fa849d062a)) (q (w 0x2bcc0a6821704d5 0xac414380330b4e 0x17dc15a822f0456 0xa4428e82cc8067) (w 0x2de12386070c12 0x2de05b81fb15dd 0xe7c2ad83ef157d 0xf1c17e81f882b7))) (q (q (w 0x59622e8cab147e 0x1e5a0bbc1db043d 0x91e39087730b72 0xeaa143c131112d) (w 0x31a410f8081025e 0x7445e942cd8c2a 0xe7e31f86e2869b 0x14ea1d5c28d192d)) (q (w 0x44468c821f03a2 0xf9654f879e875f 0xaea1c7c38f07c1 0x154c20743e78512) (w 0x4246264407893e 0x59e0b386e2881f 0x47e08f82a31089 0x1ec439f890d0f15))))) (q (q (q (q (w 0x13d41ee44738f3e 0x129635b85af0ca2 0xbf400383470291 0x1b141f086ff0ca6) (w 0x14d43cb849f0ff6 0x322c2c14149998a 0x1b141f080070dfe 0xbf624f865307ba)) (q (w 0xa3441e44d38ff6 0x14761d88ab489eb 0x194c3c182fd078d 0x1e8217ec49f149e) (w 0xbf617e8785071e 0x1fea29acd5d192d 0x4a229dc2fd1516 0x1e5a094c0bf038a))) (q (q (w 0xabc64241c58fae 0x87c11a8a3a855f 0x126c30281db18d2 0x194425283e48aa7) (w 0x1296328890907cb 0x1be2245c48b18c9 0xfcc194455f9702 0xb7c1cb838707de)) (q (w 0x1fe43c2432993a2 0x29a44b2835a8b73 0xe5c16f8387094e 0x181e1c58582894f) (w 0x185c3a682af14e9 0xabe24e8611062a 0xe844e546098d9a 0x18fe3b18cb68c23)))) (q (q (q (w 0x2e8a348c3a108ed 0xa34012469d8466 0x132390c7a30d6f 0x174c295474789be) (w 0x1ec41c386928f3b 0x1a4e3c5879f0f5a 0x1ef63788b3d0abd 0x1efe1cb820f0f15)) (q (w 0xfd43d6800f0f15 0x7dc32247c385fa 0x19165b788c283ef 0x1b8a3e9c4b90f91) (w 0xd8452947d789d6 0x52c3a247db92be 0x1e2c4d887528fcb 0x22223fdc76f0ec2))) (q (q (w 0x237a401c03f1486 0xbcc4014807805a 0xfb402187629007 0x10c179832c902f) (w 0x122c2578c80865b 0x1c1f886328917 0x272c66280cb05fe 0xd1424d85cb13c6)) (q (w 0xe8424f865d07be 0x8cc66046339222 0x122c31986e29033 0x1be401586ed0982) (w 0x122e26286e7010a 0x275463485ff17a5 0x1b940ed802b0dda 0x1bbc262848b0dce))))))) (q (q (q (q (q (q (w 0xe1c2be85328917 0x17fe25c8cb88afb 0x10a410c28d136d 0x4245eb433f867e) (w 0xd424d85f7033e 0x17fc31d86e3037e 0x17fe01580c1016a 0x29343a285371409)) (q (w 0x214375828d05b6 0x1274344849b0c42 0x1be426086f50a6f 0x131424586e70bfe) (w 0x74464445ff8dde 0x2d425c88690872 0x131401586e50916 0x1bd429b86f88e8b))) (q (q (w 0x17fc3a284c10dce 0x14de37784c501ba 0x122c06080b5103d 0x1042a845ff898a) (w 0x2814347855503a2 0x1bbc37a8085051a 0x14dc24585ff0dce 0x2dbc1f0448b8dd2)) (q (w 0xdfc22e83588a6f 0x15f634a857c88bb 0x1d722ffcce30d89 0x185c27a468f8c12) (w 0x117451f4745862a 0x1b14018866715d6 0xe3e1f0838f062a 0x70c57348298dda)))) (q (q (q (w 0x20ce57a83e10382 0xf9e30b83e70af9 0x2fb22bec8330eb9 0x2ccc1128b9d11e6) (w 0x11ac11c48418972 0x13b422242398892 0x1d143b642398472 0xcf4245859f0472)) (q (w 0x1a3c3b642398916 0x1b9c40c86e48d1f 0x8e627b82390d1e 0x1b92347c1dd1a3d) (w 0x10f451048458d3a 0x10f625c846713f2 0x122c2cf88410152 0x143a054c2390972))) (q (q (w 0x21142be48418762 0xf3a2bec0a90dce 0x2164326821d081e 0x1d4c4e287fb0c2e) (w 0x2104510839b0afa 0x12e40548b350dda 0x2a92054c48b0472 0x1ff211cc92f109a)) (q (w 0x2a419b82390082 0x2a6374848b0b3e 0x3304373423996f2 0x49c2358bce881f) (w 0x122c06080a90472 0x1ca40ed80ae8153 0xf82057c76d0eba 0xfd45f3423993b6))))) (q (q (q (q (w 0x1dc189457d8736 0x193637f86c50892 0x8e229cc0350a71 0x13ac3b042398182) (w 0x13f4257854e8ff7 0x5443b885170aaa 0x2b0c3658118908b 0x2aa42d3864b0bb6)) (q (w 0x185c21b81c10386 0x192e24f8653062a 0xfd4362807716b9 0x1b1242ac6ed109b) (w 0x87a42bc3e119ea 0xfb4326485984d2 0x1042326c8550086 0x11a623384691242))) (q (q (w 0x185c23589231079 0x34c44454855862a 0x216e3628077088a 0x216c37186cd0ff5) (w 0x2ef4245859f10aa 0x216e6c9887490ab 0x30c01a8b0d0565 0x17dc060885b10ea)) (q (w 0x18c407f42b38936 0xf142b0846502a2 0x2814469869f1456 0x1b9c257828d149a) (w 0x10a465c86f50df2 0xc5430b81270146 0x32f2318c49d0d12 0x209c1c0858f0562)))) (q (q (q (w 0x1dac28981bf16e2 0x1b0c34a87610eda 0x327c3d8469f862a 0x126c2fb898490b7) (w 0x6642d1486f837e 0x1274344886f006a 0x18c437182b30d3e 0x167c24580c10926)) (q (w 0x2e5a0ccc0a910aa 0xacc0848199095e 0xac24986310dc6 0x304245859f10aa) (w 0x122c0a78bbd0152 0x1b1434787608333 0x28c660843907c2 0x248c0d280ae8567))) (q (q (w 0x1be411982b2815f 0x16d418780af0dca 0x10a418a849b0c2e 0x2be0cc80a90916) (w 0x86c08c800103c1 0x70c2d385db0bf2 0xae45078aed052e 0x1d3c49287fb0d2e)) (q (w 0x16bc05784c10eda 0x66418a86170092 0x2be34e86f88003 0x1ba40cc80010dca) (w 0x111425a81ca8003 0x1b1442b80770cee 0x78644d874a8397 0x1daa159c1990dc9)))))) (q (q (q (w 0x126a187c76d034a 0x1d2437689250e86 0x66415984bf0002 0x2be15980af0152) (w 0x786021846903c1 0x10e400280450071 0x283c10983e10d8a 0x1bb46a38ba306be)) (q (w 0x122c05782b303c2 0x637480010b3e 0x1b94057cd47081d 0x99c46141e18332) (w 0xd1408c84ff000a 0x5dc2d384650bb6 0x16bc11a83bf0cc6 0x5f44e7868d1976))) (q (w 0xa3c14880490872 0x155c0de84a10a26 0x49c5d581db0146 0x7843af877d0ef2) (w 0x122c21484c10182 0x1b942cf84930152 0xdec1990002 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9150625497639458963487),(1,3320675157441081655302),(5,12953305245),(6,995415378846400626),(7,34458186293667916167774239),(9,93698650796007409249083425),(18,4427732046876047278112),(19,136901748514995),(20,826971452515142071626267508750),(21,1761313),(25,71950834144088291674063033848939421714),(27,351297264817397766),(28,351306060910419974),(29,10671480878),(32,1728719),(33,127008090284239),(36,420),(37,698121168120897578),(38,4464580493531110891553),(40,14832607381),(50,1121523315238363340),(51,3910984495093021761576),(53,114905475416096),(55,1058472920723611762),(56,1121523315909517519),(57,1058472919918043250),(58,75263159303789047847223432),(63,22952960199),(67,9150593953745940783137),(69,34457706651298201522634779),(74,4243043903368260231194),(80,544751652587908354480348020884),(82,14020070494798304485403),(83,97317987409966),(84,9150643533478849101855),(85,70730646661362233630933022),(87,1116994969887318071),(88,1040453024387555530),(89,1040455223410811022),(90,1058472921126355058),(91,63140763916742299490722996257324072984),(92,58035302232922388087365658),(93,78069688049707),(95,1581239),(98,157232310509594),(99,1288047087694594062),(100,157232310509582),(101,157232243359758),(102,1288072927291637791),(103,50583642456090),(108,4243043903368260214809),(109,436899197472727065),(112,8265127749902600339612),(121,1292586425476907040),(123,1008911880251703329),(125,13578425000093626638381),(126,9150287705671201431641),(127,222104838832168),(134,13208413748962376736809),(137,8634058098081557733406),(139,14462490573459618586630),(141,6125540257300004097690147737665578),(142,100616656707630),(143,6899870505871676227698),(145,8523238035801391882410),(146,1035927973074952234),(147,105563720744993),(148,1058472369222705325),(149,37222805957360571845676636953312346159),(150,7121285482350571135129),(155,8302021240248908120221),(156,96217939026073),(158,1445708812874612768),(159,6863013051470286520435),(160,569514684466311547505743290383),(161,544988887400054809),(162,8634112154473641590831),(163,2213875024315052974106),(164,554663031952743786334015193119),(167,1794255),(171,544994385294229583),(172,1342132619454136363),(173,517967289300721714),(177,108861181403217),(178,123323421648804472460861472),(179,1058448727105191982),(180,129758144454831),(182,8782565635006407006921444039057414),(186,7342497225312352008643822783447046),(187,1396179110363324454),(189,560846487607654415443412557148736283082784),(190,7785504860),(191,8265006138966416293949),(192,102816619053134),(193,129207314538655),(195,15772278959),(196,194065950040078),(198,1941645),(199,911160140673584439623822999596),(204,9150625497639460200479),(209,12322888965331752706062),(210,66528171876412),(213,6369154516018870414313640757256242),(214,7707612789455434045002531383943240),(219,1819489987075645487),(221,105563720712225),(222,9150625497639459643423),(226,8265123232001669980187),(228,1040445326731444255),(229,60152029481632442157308757580768870431),(230,1117005965138223182),(231,58035302350015978734583834),(235,5755929149780317921335),(239,282269975994118015583179309074),(241,9150643533478043730034),(242,100617462112370),(243,7627032830268672713271571842261071),(244,102816619585650),(246,100067639189619),(247,66527366348848),(248,1116992767508471840),(250,93695957139021584325107718),(251,513443896047656966),(252,1585320401054597152),(256,102816753819818),(257,7505070978810781986962331767668786),(258,544750443698991235197847158899),(259,1017933926738862194),(260,97024377391585950889074720),(261,1558296054712582170),(262,66498742218954119836795020),(263,12987052816778924843040),(264,129202146517073),(265,2312410116030310727779912348074015),(272,11812519982),(273,8523413693231168676015),(284,8265069139324829958175),(286,50029926801427),(289,1657453313853808688),(291,67707889543612267550670896),(292,16644497505),(294,86867928424477),(295,83571004416057),(299,14943150779229098213407),(300,75264635128894884081279129),(301,856717076402198422209696505882),(302,4243043903368260304929),(303,113812406788253),(310,1040432681274720302),(312,517946396431958042),(314,1058459724167897247),(316,7084387425724754419744),(323,1360118426701742121),(334,12550660142),(338,8264843990133142904864),(339,74961001311562375147143200),(340,972895731307823218),(343,34760528316430630261211168),(347,63145794518835846025728883961429983284),(348,11806461178467179749408),(351,12986944724889504055321),(352,117269752542751101043810383),(353,1040449725315358862),(354,12765664863547799822362),(355,871584749544235018415329902624),(356,19647258394225192691089440),(358,421997657215530296521655714769510531858463),(365,1630361895557619791),(369,12322888955435275247623),(371,7261360160768925175141195976376392),(373,827042477460455760500823244872),(375,74961555141778780117540895),(379,8486475169637500330190),(380,963884131993116827),(381,8302025738900263403673),(382,69521499696976107013406751),(385,36271722484437064148746288),(388,1558296054712647754),(389,85772108046369),(391,9150639005135041691706),(393,990912328974418034),(394,413),(395,16644907145),(396,61479127544630898358499888816437026822),(402,1486237360491970635),(403,981897974974726225),(404,58492806401818339813118527214350622752),(406,1058472921126330575),(409,86446866914381591642112031),(410,127005875298350),(412,517972787999858726),(415,1117019716349255887),(417,1630361895557537869),(420,1612345298024603689),(422,13651707627111436935255),(423,8523413693780991352947),(424,1067473522573025395),(426,129208119943282),(428,1585320401323032608),(429,12322888959833724805134),(435,6774564996098162299697608412880923),(436,1504246261309063182),(437,1504246261309030414),(438,8043645209524696244251),(439,1116998272919207993),(440,1058466873409724530),(441,103366643654702),(443,824257699667894444),(449,436899196935864351),(450,224306009874511),(454,3542153209056389070920),(455,3579060206901903228959),(457,136902083854369),(458,15034097870),(459,1585320401323024416),(460,93696068022148010619535378),(462,3357699280217553043462),(463,1121523314097201198),(465,856757880895007686586643243027),(467,1585320401323098192),(468,1873550777474736160),(469,292766415063351321),(470,940948080690393990570818633784),(471,886458763679773548575596142639),(472,120410819158130),(473,120410953375858),(475,117661972979827),(476,1414234190802993194),(477,13355376722),(483,188022394642502),(484,27506272508047993652527118),(485,8523364152535823220878),(487,188022327492678),(488,1058472920589369458),(489,1666456670857748530),(490,11437526317883374034969),(491,1121499123901980838),(494,188022394642514),(495,1558295504352788506),(496,2147737614),(497,299607786041985620508739362830),(498,1042420474522404676952757116983),(499,8356649893145104130275695577661472),(500,842273747042017394),(511,1837521980254421017),(512,1035941726299537583),(515,4464625524579582279735),(516,36271058496239748084465688),(517,166579770155046),(520,69823546729544850863652978),(524,100615783194655),(526,123709622419609),(527,67707889390457443955507230),(528,118761685901510),(529,123157852938333),(530,1117015867454570701),(531,2398324453952106733582),(533,1058470167984726170),(534,8523373161384681005215),(536,932341891298746414),(537,544988887400488992),(538,35737349390365),(539,35738154893360),(540,3758546994),(541,66524144877593),(542,614089292400860169294684274802),(549,9150269664884412571673),(550,6369444173129812637842476311650351),(557,8276094657397199660131296922034205),(558,1585320400450592800),(559,1842038772410589241),(561,126039150752886889338339354),(568,119853277642784),(569,614088989689704316686761353303),(571,4464630029828141572125),(572,129208052473971),(573,3948017598677716951072),(575,63778184716348),(576,1540284404713799705),(577,864793943195000865),(578,31435650374691410231549984),(579,827014676889565655717609332750),(580,544999333834850369),(581,9150625511933514039327),(582,481935193277063238),(583,977393282211627041),(584,105563586494497),(586,869297543829471347),(589,432),(590,416),(591,428),(592,424),(593,114860719424482289627127837),(594,8539508527291192037313336746631223),(595,3925396716716939072897929702307583000976818207),(596,977394931881746574),(604,129208120270962),(606,15436898419),(607,15705333875),(609,111829918476949987696984103),(610,119859249938463),(613,13208332681418425950255),(617,436897548205293599),(618,842273747646144667),(626,986391685038006431),(629,43433863675935),(630,10402136095),(632,105557143183392),(633,4464630028179209642009),(634,11806956639297712119840),(636,114860719424477891580616733),(637,1747463180235702304),(641,56826829551951518652948250043458215951),(643,9150512885651294593079),(646,1062978719843958827),(647,8671010161618616500338),(654,1121520566727778418),(655,8265006138415519318049),(656,11812429870),(659,1040455771018895529),(661,436899745752375328),(666,240188477803293724287950913561),(667,927828387811295263),(668,66196436693304503045455903),(669,69521499697014589987938336),(672,981897974974750798),(674,846785747067592254316488155151),(675,134705409581170),(676,9150449851748313333792),(677,124808731189362),(678,134155586912370),(679,134155586650226),(680,134154512908402),(681,299616249887777480768781172742),(687,1116946039740956704),(689,36271980932512178862719025),(690,136905641074802),(691,136905640812658),(692,463918595677175822),(693,36271648864110448331882540),(699,4464548958986394001440),(702,12618523272465672232991),(703,85766269313055),(704,12618563858742213533766),(705,53332220182560),(706,1121524412870746278),(710,4243161012352003268634),(711,36573990882371763364560936),(715,35738087735338),(720,26105495558),(721,13356496664934795034666),(722,26373931014),(723,213308745809960),(724,27179237382),(725,27447672838),(726,224853617901608),(727,3449143),(728,3481969),(729,53332488618016),(730,3547451),(731,129207382007967),(732,8486430071511235362848),(733,11806208971389616259097),(734,1008911880251736097),(735,63140195989465449921024832864002646063),(736,3350811),(737,542281209391555010140188172302),(740,3514655),(741,3547423),(743,216057524879400),(744,218256548134952),(745,1008926173902381086),(746,113810192195741),(747,7181500496),(748,113811198918822),(751,8080642284318211940466),(752,3350823),(753,3186987),(754,3910943956098768789544),(756,3350827),(757,3187043),(758,129207784661167),(759,517972787932479526),(760,510087517065877825004153069594),(761,463901001343385614),(762,74960485185573310054006814),(763,3547439),(765,4206118886174890352646),(766,170435509936178),(767,1751932692787879942),(768,13960339654),(769,2810167),(770,3547447),(771,53332220125216),(772,4243228554251785920544),(773,7896044216647773003834),(774,3350841),(775,3383611),(776,63228026216518),(777,931042135182645053182674739233),(778,1288077324331507738),(781,544998784078979101),(784,3547457),(785,62265287957243859372007472),(786,3431468238265322266630),(787,3187015),(788,4126059831970073725397927969633190445918314540),(789,3318087),(790,222656742391880),(791,224306009833544),(793,299616249887921613549110288410),(794,48384350666783),(796,3911088088881178435656),(797,8265069192108837552161),(799,74961665921335613148577824),(800,2914918868504595922975),(801,3514703),(802,927828387811287066),(803,292766414593589277),(804,2398346971950310744078),(805,18943567968570127782085891506013896743),(806,571994494475966632700049358879),(807,12281913441),(808,3449175),(809,3514711),(810,11585037196439035723823),(811,3948017612972844769340),(812,102258943918128),(813,66528238952536),(814,3514715),(815,32946770778245046251094044),(816,1824024375511933004),(818,13577744996137144623207),(822,32644576212319888159924256),(823,120410617757883),(825,391858252860145695),(828,123155906756641),(829,3449191),(830,3481959),(832,7785513052),(834,9150639029330808291442),(835,66528171753532),(836,3416427),(837,986405978688839795),(838,3481963),(840,4464630029828477116445),(841,614088990132480244039597957207),(843,544971292731113504),(844,9187514494833447780466),(845,123159933321309),(848,8265123235304366096417),(849,8486511185786645037089),(850,3449203),(851,8634085138376321482785),(852,3039585),(853,8043645194137707954209),(854,36272091640008665385730100),(855,986394433817034909),(856,1414180314733232157),(858,927828391167139870),(859,4427732046876047269920),(860,1040449725315760270),(861,15771983918),(862,123158188458017),(863,75264635327072511286788210),(864,481918149437308975),(866,2147737626),(867,7181303856),(868,93468018196519),(869,1441187618913452079),(870,35738087710752),(871,126037084249175721389563930),(872,2176963526168177623071),(873,436899197002973213),(874,517972787932512298),(875,940945655312424625848357388345),(876,26391433527334),(877,50031738748959),(891,75264155662188648540119154),(895,53332488683552),(900,1008923974476701785),(905,833264898855452814),(906,7600923335265207681112),(907,120409074057391),(912,579423642659188428715306999840),(915,463901001410535438),(917,1666447868724928562),(926,7084369466306188484638),(928,255041945181199821217651351566),(930,1040432123599085600),(931,4464575989931483521057),(933,990912328974811250),(934,35738087718944),(945,9150593984536695742522),(952,1711431637256331309),(957,1504317188130594886),(964,7505070978810781986970028349177906),(966,7261716727097430492021553269260367),(967,56826155070417468740812952),(968,8265006138411358478368),(970,1117015867252736089),(974,554663029886627372638989975582),(978,1008911880117026877),(981,103371644007129452095668311),(983,7600743172038122463310),(985,12765849523776905732127),(986,12885303343),(987,1360192652259409934),(988,1504255607157899334),(989,1008926175781945440),(990,1117015866715332640),(991,106394622638942783038742560),(992,12987624804168506245152),(993,41210733378200633430070590747286175775),(994,1117019166458323040),(995,9150621011629736509529),(996,15772434607),(997,1008911879848075288),(998,85768417247264),(999,544971292731105312),(1000,35738154819616),(1001,129208119844978),(1002,517946946456313882),(1003,95662813478943),(1004,1058473471284658290),(1005,856691080770604718462530174991),(1006,119311441690777),(1007,8154429267762761384050),(1008,1693419988130259032),(1009,8486484160886587252763),(1010,94012271190042),(1011,66527366414392),(1012,544992186270941263),(1013,74961665939322519102947388),(1014,103371644061172647422779471),(1015,123157584527393),(1016,1035927981263011886),(1017,12987624840456080990240),(1018,66527433523256),(1019,53332219789341),(1020,53332220174368),(1021,7600896259788017762335),(1022,1058466873409683663),(1023,1540287703248683087),(1024,1117019716349132998),(1025,1040449725315604655),(1026,129206576603295),(1027,11142477494095115051046),(1028,1035945575932575886),(1029,10604478497),(1030,11142297321521979711530),(1031,846779546565165170),(1032,1441187618644942880),(1033,1053874752089088031),(1034,13960339627),(1035,74961924220789191112073274),(1036,544998781192986679),(1037,1040440377856114857),(1038,11142315338119512449038),(1039,123158188507169),(1040,35738087784480),(1041,1441187618846343216),(1042,1711434386102509621),(1043,1657391190573965353),(1044,7895643356146212012063),(1045,1058470169864003630),(1046,1044962122311065646),(1047,932341340871843994),(1048,3514721),(1049,2914878330061172506655),(1050,8523382168583667310797),(1051,3579046697202935562289),(1052,106393515591103980252037152),(1053,129207784538284),(1054,11806956639297712128032),(1055,29319845736440270149648410),(1056,71032915284526946693070962),(1057,86322065391674),(1058,114861309107802550328320045),(1059,490938543704014888),(1060,35738154827808),(1061,1040449725382910154),(1062,8080218893171848118303),(1063,986407080079966322),(1064,3481903),(1065,1855536377958367264),(1067,1842015682263515167),(1068,11437247068317392617499),(1069,109416937314092790328025135),(1070,12322785372643577421855),(1071,103366643867762),(1072,3088727),(1073,114861309292490270379434082),(1074,3579064714900986708000),(1075,3416445),(1076,9150593972441799458873),(1077,12987052816778052313120),(1078,113812004143263),(1080,9150404799259365212192),(1081,213310893555784),(1082,1360122824748220430),(1083,96218006151322),(1085,12617998514),(1086,1589806406616612896),(1087,1062978718233223343),(1089,96218006151325),(1090,3416411),(1091,111829881547431942942285874),(1093,1040443126635159694),(1095,9150593966942228054066),(1097,8080516178031825715357),(1098,9150422813657874776121),(1100,1053928081825734717),(1102,1612355193964904486),(1104,36269877760486248263516184),(1105,8633787858466026315806),(1106,544999332492271641),(1107,8634112177563386011744),(1109,8265123215508995563547),(1110,113812004274351),(1111,544988887400505424),(1112,8486340030308973068315),(1113,8043708259925788049435),(1116,15906513068),(1117,15034130641),(1120,287),(1121,2080587790),(1122,8486484158686758821927),(1124,129205167079583),(1125,213859776479247),(1126,544986137279078459),(1127,113812741693455),(1128,102816753819802),(1129,7181402172),(1130,98967926169768),(1131,4243233054552609906714),(1132,2176963526717732093958),(1133,234211372563578886),(1134,1116979576859156510),(1135,11142315338119445266446),(1136,9150639008432972570679),(1138,1666398390298755122),(1139,8265127745504016564378),(1141,1116976274834137143),(1142,8670811987840037240947),(1143,1441187618040840221),(1144,1711431637323751453),(1145,15772434587),(1147,15772434575),(1148,1693419987257720888),(1149,554663635604325655665584472097),(1150,94018982895770),(1151,990912328102273183),(1152,1693419988063158328),(1153,2398324455052692160537),(1154,96218677321870),(1157,9150593972440189042721),(1158,4243233072146943696927),(1159,113810124955694),(1160,517964540790104090),(1162,208914390679612),(1165,986406529451376754),(1166,202317320814640),(1167,9150449851754554531870),(1169,105565599793213),(1170,9150449853955188408377),(1171,121510599155912),(1172,12886384817),(1174,62678270173213),(1176,8634112159971199967296),(1177,106115422740637),(1178,12765664862997775466522),(1180,486447589735653418),(1181,126458200187051),(1182,199018786078794),(1183,136355885252797),(1185,842273747041992818),(1187,96768433020974),(1188,119311374598343),(1189,70730241085226080816947315),(1190,124259646742642),(1191,1017933926604423282),(1193,1116998272918356000),(1194,93468018352177),(1195,8486466157489234174016),(1196,120410617782426),(1197,1017928977057505394),(1198,124807925784691),(1200,12282175574),(1201,1414190210337841178),(1203,53332421525578),(1204,2332729671694044334416522490560518),(1206,14765744338),(1207,1058448727910498350),(1208,986391685037965471),(1209,990903529190432916),(1210,1013413832088191132),(1211,13960339611),(1212,35737886392352),(1213,1657384043413250121),(1214,986376289995956366),(1215,1657384043480358991),(1216,113648177664750485858877470),(1217,986394431937814670),(1218,11142887295272188502030),(1221,981886983817388059),(1222,53332421574688),(1225,12618090917005437362255),(1226,1657384043480096815),(1228,9150593980134220038176),(1229,8486515704233438339277),(1232,321),(1233,124259109585010),(1234,13577290080341602082863),(1235,8486331036855090659496),(1236,136901614297260),(1237,1612355193965133894),(1238,1842007985548091441),(1240,11806461178467112640544),(1241,1121520564311597170),(1242,747764146627700804244639965211),(1243,35738154893344),(1245,1396182408629633049),(1247,6979977264),(1248,1117016966630621298),(1250,9150512907648506642489),(1251,15839617250),(1252,1585390228767113248),(1253,5839142982),(1254,869297544366366874),(1256,12322888965331752706122),(1258,136352328237113),(1261,8265069173412978876431),(1262,224854490456104),(1263,3210111814629971255314),(1265,1288072927291629594),(1267,15089918573191958429728),(1268,127558852591655),(1269,1058466323049865370),(1270,62871780058454819286024223),(1271,128657893728352),(1272,1585320401255989280),(1273,869297543829495962),(1274,864776896872423488),(1275,58830449360938),(1276,129207784677578),(1277,968388282986971182),(1278,225331384385924658206408327174),(1280,297137346941367964621597106216),(1282,7785504828),(1283,1657383493724545103),(1284,56826413126651923451830359),(1285,53332488683599),(1287,3758546982),(1288,1585320401054588960),(1289,208914994782300),(1290,13355960682153648021583),(1292,986405979695562867),(1293,555402301942516203269331313979016284880902),(1294,1121523315976626377),(1295,1819489987679649832),(1298,1504313881341321230),(1299,126458200187035),(1300,222108463186019),(1301,1630361895557636173),(1302,59379802447931),(1304,11142887365091109683214),(1305,1711434386572664924),(1306,1058466323385000050),(1307,108207347222540873015803968),(1308,129207382007995),(1309,3763342978612457521158),(1310,127008761258150),(1311,1837521980254511180),(1312,842273197286178931),(1314,53331682918429),(1315,129205234262173),(1316,8670983144970533838963),(1317,777500097263769101223275757627),(1318,1441218405574598697),(1319,56630755123279),(1320,66528171884636),(1321,544988887333396560),(1323,202317119627341),(1324,202317119479885),(1326,123158188490785),(1327,927847082864812096),(1328,121510733349021),(1329,6368939076971017257972522568499240),(1330,87971601793039),(1331,8560329705972183711912),(1332,12618090908207934595091),(1333,136903762043084),(1334,1585320400987529296),(1336,986375740105891982),(1337,117279825469317511861731360),(1338,1441187618846343200),(1340,2140056525022651834408),(1341,1666398390298886194),(1342,94012606734386),(1343,1062978719843696715),(1344,569514684465991779837639254030),(1345,130306826453197),(1347,846779546565034098),(1348,1121511768487010418),(1350,8486322025807008301102),(1352,8670987648570161225843),(1354,1504255607157899278),(1356,1121530463204868153),(1357,1121523865060548665),(1358,986399382491603098),(1359,1540294300586934359),(1360,1360122824748253222),(1364,224854490382385),(1365,12618117938603604238415),(1366,127006881923177),(1367,940870701837821535947617566792),(1368,1058466321506164850),(1369,1058459723429658766),(1371,1121520566459342962),(1373,113812742340767),(1378,111230326025539916791283760),(1380,160950038792278780001248337926),(1381,12322906976431257542670),(1383,544999883657510952),(1386,108203325485547936780312655),(1387,129758144356527),(1388,103366643802266),(1390,517973337956999210),(1391,1058448728715903022),(1393,1711427238203187229),(1394,544995485342662708),(1396,103916399558813),(1397,1842004685268148230),(1398,1441218405574549536),(1400,14020966698481915174944),(1401,960732746783178471124440047654),(1402,23878683279861126248267807),(1404,11806208973589042167833),(1405,986403780672577695),(1407,102816485294234),(1408,129207784661199),(1409,986391685037899933),(1410,1058449279075868826),(1411,113813011087535),(1412,1013397337870123150),(1413,103366643761295),(1415,869297544567799922),(1416,1121520564580032626),(1417,129205234262175),(1418,1040428282355720238),(1419,10551947455322220896270),(1420,12322780866295170981919),(1421,91268995096625),(1422,127008761233447),(1424,481918149437284378),(1425,1581110),(1426,8043645190834743615543),(1427,864795044317896860),(1428,1017928976990388338),(1431,1657384041869484079),(1432,120407261962382),(1433,1017933926738837618),(1434,8338914727845095194738),(1435,842273197621723251),(1438,15034073169),(1439,58830382293040),(1440,1040455772025569454),(1442,15906611372),(1443,409863304178384925),(1445,8523413693780991590574),(1446,11142761267607527350314),(1447,8486511167094544711713),(1448,17833574512392270791196678),(1449,129204025663563),(1450,164380478373928),(1451,2039872),(1452,1008927826459050126),(1453,111229809408600771780157470),(1454,8080367511959618904096),(1455,11437499272096421175334),(1456,3947895998188907528239),(1457,8486511180284925698087),(1458,1414162722278776874),(1459,981886983817895994),(1460,13651113095330943262770),(1461,129207784546474),(1462,86866720579599),(1463,113260301246479),(1464,1657383492113670191),(1465,986394433816969373),(1466,8043645160598039691296),(1467,8634112156672665083962),(1468,123158187483167),(1469,13577857567431432994846),(1470,927847081589481519),(1472,544988887064903712),(1473,7600923336362504347663),(1474,2140029502325308669958),(1475,986391134678106271),(1476,916146359274931756155043266610),(1477,117654657105999),(1478,8486434619096563007647),(1480,299615947804099218073278840870),(1481,1008926725940297761),(1482,213862662881379),(1483,1040455773099507878),(1485,4243142995755611521030),(1486,1058473471284396146),(1487,1008893738108059706),(1488,101716571013289),(1490,127008760971335),(1491,96218408771726),(1493,9150639008433576607804),(1494,9150287705671201398812),(1495,9150566928848098377817),(1496,224308023312483),(1497,4464639043075850993704),(1498,108203325485547936780050479),(1499,986391685037899935),(1501,119857237205085),(1502,1499200),(1503,8121131123),(1504,103366643679391),(1506,8486321976872633163830),(1507,109416420787301503696896074),(1508,1035913683047817277),(1509,128653464543262),(1510,120960977551517),(1511,129207382007965),(1512,1657391190574424112),(1513,13651707627107141738546),(1514,113648177664750485791768606),(1516,1013430326775996573),(1517,13355929156955920621615),(1519,129758144364751),(1520,1121523315976298665),(1521,100615918420001),(1522,35737886384160),(1523,1540279456911474719),(1524,7896134288640320413774),(1526,1049459124130234482),(1527,129207784415402),(1528,69823804979442338237890674),(1530,10671562806),(1531,1049437680767713326),(1532,1008921775722152029),(1533,927841585306673206),(1534,65288783476248604570755208),(1535,7600878300365559554063),(1536,1288077324331507726),(1541,1058466322848104590),(1542,108202698242195238399959087),(1543,96768767614991),(1544,1035945575932321934),(1545,96768432914478),(1547,1117019716348870822),(1548,8486511163792654278743),(1549,87971601817742),(1551,129208053096635),(1552,53332421509152),(1553,53331615809565),(1554,1540297598853234713),(1555,1117021365884239977),(1556,544971293066715168),(1557,1058472370632253582),(1558,103371422700298190545748056),(1559,351319806684839951),(1560,127006882013353),(1563,8043645193032022056987),(1565,1117012564825276509),(1566,2250764014361342468136),(1567,111613048217770),(1568,11142698170476856205326),(1569,1099002568590942322),(1570,990912328102273181),(1571,129207314825403),(1572,6899906535768945041562),(1573,842273747780321437),(1575,932341340871843997),(1576,13651108582383788711955),(1577,1040432131317530791),(1579,103372308143979643743690822),(1580,120410617364555),(1582,106114751733806),(1583,284758549830683712087677796358),(1584,936862531476611143),(1585,1040437628540108969),(1587,930967483828784874551069016104),(1588,1396179110363332663),(1589,120410953048178),(1591,120410617364623),(1592,8486430115490425069607),(1593,126456051392551),(1594,120408268603551),(1595,96721149956651034312310814),(1596,7342811701981790002521733363228768),(1597,8486466127797655748697),(1600,544998783407841367),(1601,7785373773),(1604,1017933376915914866),(1606,9150625516330956423214),(1607,1441187618913378336),(1608,1396148323769171987),(1609,1819518574713471015),(1610,311),(1611,292766964819165209),(1612,1058472368484507807),(1613,127005875372078),(1614,70730646877534465519370282),(1616,123155906789409),(1617,9150593986729276547159),(1619,222657614946376),(1621,224306882388040),(1622,1824008982013550664),(1624,747805852612901954708832616486),(1625,13208413755560050876454),(1626,7261682063566002567025611843829807),(1627,8265069188805604884512),(1630,114861530212022954393804848),(1631,1013413282802032797),(1632,63225878478903),(1634,63228026224727),(1635,869295894964731965),(1636,864795044787683505),(1637,113811266068650),(1640,8670960626971792859293),(1641,13208337187768711716937),(1642,111829918476946136319320103),(1643,3579087224650907090984),(1644,792729753094307879),(1645,644071375254192175),(1646,1441187618846343215),(1647,11437526291494759424041),(1648,123151476981792),(1650,113811266068653),(1652,9150566931048664883227),(1654,14429904920),(1655,1823983689688825871),(1656,1445708812874547232),(1657,123155772538913),(1659,8265123215508592926751),(1660,12987624842105348431904),(1661,544757697290793402271590973580),(1663,111834161457776018038775858),(1665,8265105228602035347534),(1667,1117015867520909405),(1668,65893541421349664530628668),(1669,27504981055796855435386886),(1671,96768164479022),(1673,14630527069),(1674,96768433111086),(1675,927827290380312637),(1676,108202661326189092844003375),(1677,63229100089386),(1678,842268248410013742),(1679,222853085496267777941774155791),(1680,10469515325),(1681,1013430876934242385),(1682,136345952133207),(1684,32342344752912631238877216),(1685,13825220689),(1686,106114953125934),(1688,9596829727),(1690,102816485367922),(1692,12550758446),(1694,119853277708320),(1695,1040432130646196270),(1697,16644833463),(1698,25390246441291430295126031),(1699,136343804387383),(1702,29319845682384428492775456),(1708,12027736552154121953286),(1710,3579087224651779645480),(1712,102260688543771),(1713,93469629595694),(1721,113643491624268673533354039),(1722,128656685768782),(1725,111829881506892948957519927),(1726,1053962166686457949),(1735,86871888371745),(1737,7600896314764337471503),(1746,9150566947541339070491),(1747,9150422813660022513722),(1748,1116978477548707933),(1749,927827291655610446),(1752,14020579451587936239676),(1756,1058472371437617359),(1761,1288149344155074591),(1762,119850727104539),(1766,1841998088198307855),(1767,129207784521915),(1770,1819482840048721960),(1772,14564311239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bb4375828d0c95 0x87437381d30056 0x130402484390b5e 0x1b940de8d470852) (w 0x53c0cc848b0002 0x6a2000c6e90916 0x6a637181998296 0x86a0deccd90dc5)) (q (w 0x16bc3ac81db0466 0x6d40cc41e18092 0xd9437185330a02 0x1a543c1823906c6) (w 0x13f20ccc02d062a 0x1bb211cc1510a2e 0x53c3c5428f82ca 0xd8e04088da8567))) (q (q (w 0x144c207c97b1955 0x5e427e446593ce 0x309c299446982a2 0x26ac00481168917) (w 0x32cc23481bf0b9e 0x26388870f0962 0x3fc08bc66112c1 0x225411f85190a36)) (q (w 0x15ec2448aed124a 0xc5426f86170d66 0x8fe2ab87690cb6 0x14a407f81170af1) (w 0x4c435986e502f2 0xd2c4db823b0466 0xc5436185910d0e 0x1d3437c8557051a)))) (q (q (q (w 0xa344db82410dba 0x1ba400086f9047e 0x5e60da81a8822f 0x2b220d4c367072d) (w 0x8fe57a81c30382 0xd2e1cb844906e1 0x13ea1b3c3f51421 0x2bb467785a1036e)) (q (w 0x1a120dbc3150c2e 0xdc6394846d067a 0xdc436e8241136d 0xecc48d831300ae) (w 0x3c159437180ee 0xdc437684290f5a 0x1e82159c28d00f2 0x1e0a236c00f0f86))) (q (q (w 0x322236c46d0c9e 0x10a42368c0b005a 0x13ee24f85c900ee 0x272c00381b70071) (w 0xe6c236835f07c2 0x13ec25d894f1382 0x1bb404080770852 0xa3403c83710566)) (q (w 0x3340ef8a6288db 0x127c2e489b70262 0x77e10a849b0b6a 0x3c458846b0395) (w 0x2040ef84290182 0x8ec24e86890e9a 0x164a0e5c28d136e 0xfc42ba85910cbe))))) (q (q (q (q (w 0xe6c4e583dd05fe 0x302c25d894f1382 0x194c21483e1005a 0x1bac18a86c3093e) (w 0xacc23684930396 0x1e41b886ed136e 0x131408b800100ee 0x45e36286e7051a)) (q (w 0x10e41f080451a3d 0x26dc6a3875c8397 0x77e08b86e7051a 0x185c0ef89b10dc9) (w 0x45e08b86e7062a 0x77e03b802d1815 0x264a08bc1170dd1 0x45a159c49f0ca6))) (q (q (w 0x264c3cf437196f2 0x264c3c5446d8f5a 0x194c37687ad0f3e 0x1bca249c02b093e) (w 0xacc37744fb8002 0x82c5a985948567 0x293c1fc839c8417 0x1bb41ef85690062)) (q (w 0x10bc4e544fd8056 0x127c32e845509fa 0x10be01586ed05be 0x227227ec3470a59) (w 0xf6c065839d000a 0xad45e840cb87f2 0xe763f087e70b12 0xeb611d85610759)))) (q (q (q (w 0x2964065802b1715 0xc5434a802b0dda 0x12433d84df0b92 0x3584375849f019e) (w 0x32e08b84fb0df2 0xfe414683ad056d 0x114c217839d0ec2 0x185c37680cb08aa)) (q (w 0xc5436186b30d2a 0xac27d86f91ac2 0xfe431a40cb822e 0xb7637388cd05ba) (w 0xe3429685890c25 0x1154229839d07f2 0x1a5406e86ed05ba 0xd7c01583150d66))) (q (q (w 0x13ec37c80cb09be 0x10fa065c6ef022e 0xfb41cd81370ef6 0xb7c23583c7079e) (w 0x190c01586ed01a6 0x13ec375849f0ca6 0x45c1b880c1024e 0xa3450242dd8196)) (q (w 0x1be42ab86e70dea 0xe3601584bd1522 0xec430985551495 0xa3409b82d506fa) (w 0x1b9c24782fb09be 0x1acc34a80d30376 0x11ac24d85b5062a 0x1bcc1c6899b0df2)))))) (q (q (q (q (q (w 0x3041b8812705ba 0x32c08b80010056 0x32e12d88ae8003 0x2722000c0010dd1) (w 0x11c208bc61f1062 0xb76378825b967a 0xaf211fc031047d 0x30843b242bd8386)) (q (w 0xdc61c3876085f7 0xaf21c6c9a11079 0xc406442bd845e 0x1dc050898a873b) (w 0x29d426e8a9a87b7 0x10be14685d7140a 0x11c637683f3094d 0x1b8a17dc37105f5))) (q (q (w 0x27e422242238446 0x129e3a286e6891f 0xb3c16884170821 0x104644586e285a3) (w 0xc43128c510b55 0x28ac1ff80c90d8a 0x17b4202876b16ee 0x16cc25e80570e06)) (q (w 0x127c2e483710b06 0x1a2423880490d4a 0xf0433386430ca6 0xc5424f849d0dc6) (w 0xdc43fd85b30b06 0x17fc53943ff8ed2 0xc543618617051a 0x1d345548caa882f)))) (q (q (q (w 0x10bc3888af9080a 0xe1c3fc83ed00ae 0x17b420b83150c2e 0xffc25e83e10062) (w 0x1f5c00082dd094e 0x129c16e83ff1052 0x2cf42e140578dd6 0xffe02b82dd0766)) (q (w 0x2ccc63582250365 0x256423e8a350976 0xb41d986990886 0x15c25383ff09da) (w 0x1da20d9c00105ba 0x6cc376838f001e 0xb7402b84a70852 0x20a41d985388367))) (q (q (w 0x15c0d986e30dce 0x15e37886eb05ba 0x116a0d9c1cb0d89 0x140c2d58b9b06fe) (w 0xe741f98a691396 0x14ec16f8c010c2a 0x199c06087690ec2 0x127c32985c9062a)) (q (w 0x17240ed82cc8397 0xb3602485af093e 0xb40848c7102f1 0x30040bb874d0b2e) (w 0x72c1c7875303b6 0x5ec42441798dda 0x1b920bdc3150d2a 0x5c41b141cb80ae))))) (q (q (q (q (w 0x165c3ea822f0456 0x185c57a828d14ea 0x127c2e4839d062a 0x72c373836383b6) (w 0x106c41b842e86ff 0x29d422c87070456 0x364304852b0e9a 0xc5430b837f0ec2)) (q (w 0x28fa06cc0010396 0x11740bd81b3135a 0xc5433383711846 0xe20d9c4d3059a) (w 0x5dc3668081000a 0x300430a81b30ec2 0x1242e485af0dca 0x130406c86ed093e))) (q (q (w 0xb7421480010ade 0x14d420440d980ae 0x2f3c3b541cb8782 0x11240e584e10bae) (w 0x117415e83970e36 0x1da465b83711846 0xc5433386170ade 0x1822166c6e507b2)) (q (w 0xfb418a8617085e 0xd8c166437f8ff2 0x279c20742cd8dca 0x1d3415e846486c7) (w 0x1e143b086090a56 0x1a5430b86e5059a 0x17242d78179062a 0x406c849f0092)))) (q (q (q (w 0x28ea06cc05705ba 0x2dbc08c4179825e 0xc9a166c5a50bba 0x1be21cec1f913e2) (w 0x13ac01880810aa6 0x1b9c26083e10d8a 0x8d400282cc8063 0x1b1421c821f0102)) (q (w 0x76c02485af07c2 0x304018878b0ec2 0x36ac37f40318982 0x1e400586de859b) (w 0x1d8a005c0c10d8a 0x160c03b84490626 0x2c1b886c50b66 0xc4262859d0de2))) (q (q (w 0x2040bc821e8063 0xc203cc1db18d2 0x160a018cb230b36 0xfb41bc81c506fa) (w 0x2ce02182f30166 0x1b140e283f50291 0x3694059859d0dda 0xc41f086c5005a)) (q (w 0xf8446785828293 0x53c01841798392 0xf2a0a4c59b0292 0x1be21bcc043081a) (w 0x1bc40a480310c9a 0xfd40bc41498b3a 0x2ab43fa43cb8062 0x16743cb43ff8212))))))) (q (q (q (q (q (q (w 0x52436d879f0796 0xf2c37644058dda 0x1d9a1e5c4050eda 0xf2e20283cb0b3a) (w 0xf84362802d0165 0x166c01881490796 0x2ce3d7878a8063 0x52629f85570f3d)) (q (w 0x1ab21e5c42507a1 0xe8465143d183fe 0xb5c0e484059396 0x103658e81768813) (w 0x105e3b288171989 0x7f44f58b510095 0x43c085839b074a 0x1a940bb85430a7e))) (q (q (w 0x76c02484390b5e 0x1242d7840c8097 0x522206c0bf0dca 0x103425781499af6) (w 0x1024352841703b6 0x1bb405f86e50092 0x166c0a780310056 0x2d440ce44098b3a)) (q (w 0xb2a206c49b0bee 0x64e0da81930772 0x103425981fd0a7d 0x2bac33b8193103a) (w 0x8a40bb810f0216 0x16bc35285f70b6a 0x126c21c80c30102 0x3040ed85f10092)))) (q (q (q (w 0x2fc37280d30982 0x18920fec4090062 0xb641708be7068a 0x127c32986351416) (w 0xd142cd8762868b 0x17c424f8643152a 0x7f43b08d930ece 0x1bb405f86e50182)) (q (w 0x7f620480310056 0x1be41dcc4af14f5 0x4240d581c7182e 0x1a942da822902ee) (w 0x12424d84390b5e 0x2fc37280d303b6 0x1b8c2cd80310dce 0x286a0e3c59d03fa))) (q (q (w 0x9ac0408aeb029a 0x1a940ed87d50caa 0x43c24d85b50092 0xb40e4816283fb) (w 0x1bbc4618a5307ea 0x1bc42cd8dc50df2 0x53c018802b0dda 0x1b9440986e282c7)) (q (w 0x9a40d04409817e 0xb5451e8109043e 0x1dc061848f0662 0x126c2fb80490b5e) (w 0x12e437180c10c8a 0x58c01888410dca 0x103605f81c70812 0xc9c42e82d71681))))) (q (q (q (q (w 0x30404288b3038a 0x127c32186450dc6 0x1b8c0b180bf0182 0x10340e384090972) (w 0x99424b88d2838b 0x4241cd821f17ce 0x1bb43728b971652 0x4240d542658056)) (q (w 0x16bc21c821f0452 0x6ae24d85b50092 0x272c5f383ef13bd 0xc6c18f84470736) (w 0x127c32982690a02 0x20403b849d0d12 0x6d459e891c863f 0x12bc18f85a2864f))) (q (q (w 0x194c37a826504d2 0x1a2402485af093e 0x99601586ed093a 0x8741378229198d) (w 0x6c40d781090296 0x16bc06988c3005a 0x1b9424d85b50092 0x9940d541af817e)) (q (w 0x1a5419381af01a6 0x1bc405f86e5062a 0x71437a8163038e 0x328c1a241ab8062) (w 0x6ac459859b152a 0xc9c0d780c3010a 0xc5424f86950c86 0x1bb406086f10dea)))) (q (q (q (w 0x7140b180310056 0x1b9c0e381c50fa6 0x4440bb40318b3a 0x6ae2cd87ac82c7) (w 0x324c28a815115b9 0x16a403c84b10a7e 0xf84634821f000a 0x12435285af0322)) (q (w 0x6aa002c1db0102 0x6b42d940798062 0x13fc18d84450892 0x127434483150d86) (w 0xe6450241ab8a26 0x6ac134826702a2 0x213404080490b5e 0x1bd403b8b5d07e6))) (q (q (w 0x1bb442680790de2 0x12ec05f8005166a 0x2c8c20486f10dea 0x8e41cc40058062) (w 0x16bc0ed84b11712 0x127434480490d4a 0x370a03cc0850102 0x1b1424f85c9000a)) (q (w 0x6ae01886f2800b 0x111c0a8831b0da9 0x150c29f839b0732 0x2fc37281db0962) (w 0x1be2040c08100ee 0x1bb42cd8b290afa 0x127c32980bf0056 0x1242d786a50102)))))) (q (q (q (q (q (w 0x1437886f50976 0x21437781ab0062 0x6d412186f88103 0xc5434a859b035e) (w 0x102400280810de6 0x1c44e40058062 0x12433d811507c2 0x45620186068103)) (q (w 0x1e141fa83451529 0x1d1c3c541518f5a 0x1b9401586ed0346 0x54424f8643017e) (w 0xac24f86430dda 0x5462cd814f0186 0x1bcc37c8aab0dd5 0xac376849f0ca6))) (q (q (w 0x6ac19b88088357 0xac0a888c3005a 0x14018800b0b36 0x44442c85f2800b) (w 0x1600286f082a3 0xb5c06541af9b8a 0x1eb41fa8635089e 0xb424f865d0f32)) (q (w 0x32e01586ed1186 0x6c601587470dd9 0x6ac06581c58df2 0x6bc05f86e50b36) (w 0x1bc400580050062 0xf84607821e800b 0x1b9a005c0490b5e 0xbc0fa4005800a)))) (q (q (q (w 0x1f7421040318222 0x322065c2d505da 0x172c30280c50062 0x162ce80048063) (w 0x1e2c28380b311f1 0x8a40c940c58f0a 0x64e24d85b50872 0x1b820d5c4490b65)) (q (w 0xe844b341af800a 0x7d618c858c838f 0x2e32121cd251a79 0x1aa00fc82f003e) (w 0x20bc12f89771776 0x9961798aba80d7 0x1b7a121c2430dd9 0x97c01e82110da6))) (q (q (w 0x84600286e10dde 0x1dc0688c73100d 0x9a625f88d7067e 0x99425d80411651) (w 0x1bd403586e304d2 0x1b9c37082430422 0x126c2fb8005017e 0x75a035c14f0b36)) (q (w 0x1d9c002873704be 0x175439141d78f4e 0x1d9c3cb81d7125a 0x166c0a7806b0e6e) (w 0xd4c3a5406b800a 0x2c8a0ebc8350656 0x26d44b1406b80d6 0x211c4bf421188d2))))) (q (q (q (q (w 0x21ac26f822d046a 0xf042cd873f17aa 0x199c34a86b30b66 0x1ce418a86b50ff2) (w 0x99600287370e66 0x6aa134cb3d0b65 0x1fe20d5c5b7167a 0x6ac132426f87ea)) (q (w 0x15437642ed80d6 0x8dc36b870d18ce 0x15ec1de822d046a 0x1f142ab88e50cb6) (w 0x1e840ed859b0f4e 0x1b0c35282ed0ece 0xc5402486950d66 0x10aa116c06b04ca))) (q (q (w 0x23cc21542358136 0xbb66d38cb684cb 0x1bc4035822d04b5 0x329c514853e845b) (w 0x4542d986a511ba 0x1cfc35a81db0092 0xc6626080050e5e 0xc7e17680550c7d)) (q (w 0x166c27b81ab0631 0x8d2116c06b045a 0x1a942ab853f095e 0x1d9c3d381db0092) (w 0x166c002822d0e6e 0x26c19e8a18845b 0xc9e35a841e8633 0x20c4195c0550fe5)))) (q (q (q (w 0x140358327093e 0xfd41ce4345845a 0x199a1a9c7bf1a0e 0xd143768353062a) (w 0x1bc42cd806b045a 0x5260ed8148845b 0x18bc2ac85150b59 0x28ac29f83c112fe)) (q (w 0xe5c26f8115021a 0x1cfc0ed88a30ff2 0x20c439787330e72 0x19ec18a8695093e) (w 0x127434480490d4a 0xbb602a82ec821b 0x1e143c5855716d1 0x1f1c0a888d6868b))) (q (q (w 0x34402a86e3005a 0xd143fc809b18ea 0x126c30282ed03b6 0x1bd408680490d4a) (w 0xb44c14151800a 0xfd4163835b1b52 0x76c1a287f9070e 0x544376863f0f7e)) (q (w 0x1a9424f88310c86 0x1437a810d0092 0x5466898396821b 0x43417d81db068a) (w 0x1a9424f88310dea 0x166c116806b0092 0xc7c397410d8de2 0x189c17542c7800a)))))))) (q (q (q (q (q (q (q (w 0x190c39a81130582 0x1cac4b64113893e 0xe5c08a84490226 0x1ccc35a873f0ff2) (w 0x124352849f1062 0x44e1ec81db0982 0x2d04068807f18dd 0xcac05f8c750136)) (q (w 0x194c25f80050226 0x127c08682c71062 0x1fe035822d0dea 0x2e5a089cb3d054d) (w 0x126c302821f0212 0x12fc16381db00fe 0x166c086822d00d6 0x32640d7407f8de2))) (q (q (w 0x10cc316410d817e 0x12dc33a8a57194e 0x4343718111098e 0x1e143c5811509be) (w 0x1a5427b807f00d6 0x436024867b062a 0xd2a08acb3d1701 0x3082116c49f1062)) (q (w 0x8b40a842a7967a 0x20c403f826f0dda 0x341a0a8c10d093e 0x4340a883970356) (w 0x127c41881af00d6 0xca43fc410d8de2 0xb7c1d789ca82a3 0x12433d849b0c0a)))) (q (q (q (w 0x4362cd810c8357 0x1fc08684b904c9 0x1dc407f410d835e 0x13a42b88ca7104a) (w 0x1fe443583970a26 0x1cbc399873f16b6 0x1b0c34a849f1062 0x2b8c38f422d862a)) (q (w 0x45437642c79b56 0x1e2c6ba82c70bbe 0x33e208ac06b0ec2 0x20c41d9896d00aa) (w 0x28042c042c7893e 0x2cfc22e80910266 0x2e041f78da9140e 0x127c41886530b06))) (q (q (w 0x2cf422483150d2a 0x45416386ed0f7e 0xc5441886c3045a 0x1ac37a8005093e) (w 0x96c2cd807f021a 0x2fc37286f100d6 0x1fe3ca87f680d7 0x1b9c0ed86b10ddd)) (q (w 0x43624d85b50dbe 0x4561f680430f8d 0x4ce289846115c5 0x6bc075814f0219) (w 0x12cc2a1410d80d6 0x36ac61186de845b 0x6bc59e80eb0b66 0x436378810d00d6))))) (q (q (q (q (w 0x1be436e84df0895 0x1ac0d780ef0de6 0x291419f8b3c84b7 0x3bc07586df00fe) (w 0x1ac12d86e10972 0x1bc42cd8005021a 0xc54361813280ff 0x6bc07586e70dbe)) (q (w 0x1bc403f86f500d6 0x1f3407e87c080d7 0xe6c62c89f680ff 0x3ae02486a50a86) (w 0x3f636f84f90ddd 0x15ea086c1150f29 0x76c2ab8b5f0986 0x96e1fd84f2822b))) (q (q (w 0x1e7a163cc750dc5 0x29fa175c76d0946 0xe6c22042ed8a22 0xcae07e86f4863f) (w 0x1b8a0afc15f0dc5 0xfc37141a7834e 0x5760ae86e2807f 0x1b8a19fc8ad0dc5)) (q (w 0x6443324345920a 0xef60c88a6686b7 0x1b8a204c87f0dc5 0x6445a0440d966e) (w 0x107e0c88b4a882f 0x269a210cba10dc5 0x2c1c37144258322 0x61e0c386e28857)))) (q (q (q (w 0x1b8a219c8770dc5 0x1f24371444195b2 0x116e5f086e28897 0x1b8a232c1911295) (w 0x20bc3714469960a 0x11f626a86e288e3 0x1b8a251c7170dc5 0x332c37142f985f2)) (q (w 0xdde1bb86e2894f 0x1b8a13ac2750dc5 0x2b5c37144c38bb2 0x131e0c88bf0898b) (w 0x1b8a269cb8d0dc5 0x220c37144018802 0x48e09186e289ab 0x1b8a0c8c1910f6d))) (q (q (w 0x339437141398272 0x13e664c86e289e7 0x1b8a27dcba70dc5 0x47c371407380e6) (w 0x5fe0bf86e2823f 0x1b8a09fc13f0dc5 0x1c4c37141838306 0x140e63186e28a03)) (q (w 0x1b8a0b4c1690dc5 0x313c37141298252 0x2e00586e28a0f 0x1b8a00fc01f0dc5) (w 0xac37645159006 0x39e2e680e68a2f 0x1bc2296c03d1855 0x716379806b038a)))))) (q (q (q (q (q (w 0x1d840d1802d1661 0x166c0e241a38ece 0x68e0d18768838b 0xf4e58083d30ff9) (w 0xa4442281d10d81 0x337c2e880e68523 0x16d45b286050876 0x1be2073c1530936)) (q (w 0xac02f443b915e 0x84446c80e68a6b 0x17dc069885b17b6 0x1274344849b0b6a) (w 0x84603b80d081cf 0x34c18c84b90469 0x71403586f50056 0xa4446c4235835e))) (q (q (w 0x2864170810b0326 0x741b58a31130a 0x2440168b3d058e 0x1b0c373802b12fa) (w 0x1a2424d85f7062a 0x1bac24f8643093a 0x53c11a80d309ee 0x64e0358517035e)) (q (w 0x1b9c0c981330dbd 0x1bc411a83150d86 0x64e12f81ae8267 0x1bbc37c8bbf1259) (w 0x1b7c34d82930b26 0x166c18a86c30326 0x12e20c9c1330dce 0x12e211ac4af1af6)))) (q (q (q (w 0x1a9413284af0292 0x1ac28b80d30092 0x1b9c0d781c50b36 0x39a0a4c6f50266) (w 0x43c0858b97095e 0x306c01688df0212 0x1415680a309aa 0x166c0e2802b01a6)) (q (w 0x17dc27b86e7035e 0x1ac0c981490936 0xc5436186e701fa 0x1274442849b0b6a) (w 0x2fc37281330292 0xb5c1ff40058b3a 0x39e11a86ee80d7 0x1407ec0010dc1))) (q (q (w 0x52600286e88267 0x66a0c9c0e90a0d 0x2e442fb814d0372 0x6be08884df0936) (w 0x132a0e2c0050b3d 0x13f415b425f896e 0x23344c083ad159e 0x219c30b86b30386)) (q (w 0x10dc1f883f90b62 0x1f9c250849d062a 0x1cc4146873909be 0x115c3f2820a84cb) (w 0xc543618773186e 0x82e38e849f0cba 0x4ca148c0f1058d 0x5da149c21509f2))))) (q (q (q (q (w 0xb1a15bc49b0c0a 0x44415b42c781a6 0x143af8777035e 0x10dc131819a835f) (w 0x17dc00287b50dce 0x126c30281110432 0xa4c27b81af0466 0x66c66e87688337)) (q (w 0xc5430b81af0466 0x66e37c829309ee 0x19e3b480671019 0x143bb81ab0edd) (w 0x866088821e835f 0x143af81630eed 0xda0b1c49b0c0a 0x1d8417280c11922))) (q (q (w 0x346426587270c76 0x126c30280050222 0x98e28b80490cf6 0x1f4415e822b00cd) (w 0x143af8279037e 0x126c2fb83150c2e 0x9e615786e880cf 0xa4e37384f7000a)) (q (w 0x1415bc6cd0dd1 0x13dc033c06706d7 0x52c17643f98526 0x174c2cb8967145a) (w 0x163404287310e6e 0x76c28b86a10742 0x27e41cd843e810b 0x1dd43dc831b1396)))) (q (q (q (w 0x23ea1ffc49f0c86 0x14440c68a2d0892 0x52c03b850917de 0xffc14685970faa) (w 0x214548863b05be 0x147c0ed85170056 0xfe425e80050d46 0x52c01d87f0831b)) (q (w 0x5240ed82150b2e 0x58c0c6c18d0dce 0x19dc1d2822c87ff 0x8b62d685a70b42) (w 0x8bc1158111021e 0x165c0a68439043e 0x1a941ff86e703b6 0x63424d80490c0a))) (q (q (w 0x166427b83f90a2e 0x77c1f0418d8336 0x13220efc6e10d8a 0xe429483f9800e) (w 0xf8436287e30ac6 0x8ac3a680490cf6 0xffe18a861714ea 0xffc21fc79d0e6d)) (q (w 0x8ac531821703b2 0xa343a68a750262 0x15bc27b835f03be 0x185c3738149031a) (w 0x66c24d85b5062a 0x14a41fc878483bf 0x19ec2b188330072 0xf84115874d0092))))))) (q (q (q (q (q (q (w 0x85c18a861714ea 0x16d41158a6303b2 0x29d43a681310936 0xe614683150c2e) (w 0x2aa4295834b051d 0x8ac01c87370e66 0x185c27b874d14ea 0x127c32983150cce)) (q (w 0x76619387368073 0x15bc0ef803905b9 0x1b9c0a4818d0336 0x77e1b586e68073) (w 0xe60cd85990072 0xe210bc2fb0ecd 0x13dc033821509f2 0x297c61087728073))) (q (q (w 0xa3e002881e80cf 0x85427c82fb8072 0xad466d837a8697 0x4442658a0f05ae) (w 0x1ba437980490cf6 0x145808337095e 0x68a1fcc34b0072 0xbec24f864301a6)) (q (w 0x68e01c851707f2 0xad45798b9504c5 0x17dc27b8111141e 0xfe40d181af0936) (w 0x63401c85170696 0x280418283c684c7 0x1464117822b108e 0x26943658a6d0a66)))) (q (q (q (w 0x1e843c281bf070e 0x6bc0d1828d04c6 0xe428b856f07f2 0xc5434a86670c2e) (w 0xd2c0cd849f0ca6 0x17ac003825e8347 0xad43938af3006e 0x17dc0888c91141e)) (q (w 0x12433d849b0c0a 0x13dc37980078182 0x1437386e906be 0xbec1a58039031a) (w 0xc6c257850c806f 0x274468c8aa10a22 0x1da43b08111134a 0x17dc18a86950ece))) (q (q (w 0x19ec24f86430936 0x145c01b81af0092 0x1a12fc34b0072 0x1e28b84f70356) (w 0x146411583f30d59 0x113c23f8a6d074e 0x1e141c389a50d96 0x145c2b780070f32)) (q (w 0xa3434a86670c2e 0x6ac3c14007862a 0x6bc12f80070f42 0xd2c17d81a3006e) (w 0xe428b818d0336 0xdea003c19b0b32 0xe3c39840378636 0x2da01cc7750ede))))) (q (q (q (q (w 0x56c24b83f3025e 0x1cc431a81770436 0x3dc03185170eea 0x126c30283150d86) (w 0x4e4382415b83b6 0x1dd4137876e831b 0x206437c419b8efa 0x1437386e90347)) (q (w 0x1cf4660872e8357 0x113441141af8e7e 0xa3431086050b6a 0x98e0488a9c84bf) (w 0x87a137c5bf06b1 0x53411642fb821e 0x5362cb822f0456 0x131a1a5c25f0935))) (q (q (w 0xb5c20b438f8972 0x12e422543f9878e 0x2dd4037819a87ff 0xfd43e780050f22) (w 0xffc3c8838f0dda 0x1400381ab042a 0x1db4366877c80df 0x1c0d583ff00de)) (q (w 0x7ac0f1406f800a 0x1b0c13782ba8337 0x16da0f1c6170cce 0x1bc137c0b5087a) (w 0x2a437083ff071e 0x6ac10a8007000a 0x2e7409d83bc80df 0x87209dc4b9062e)))) (q (q (q (w 0x85408483f90c06 0x35cc43083f8862f 0xfd418b8b9d09ba 0x8cc10a85170972) (w 0xfd432983f8862f 0x12e43be8775093e 0x1bc00283ff0a2e 0xfe60d58215000e)) (q (w 0xc5414686170d95 0x1bc11983170ece 0x1c0d583ff07f2 0x8a45fe819a862f) (w 0xa343e58729086e 0x1e9c0df80e501c6 0x34c09d83170eda 0xac1e5800507fe))) (q (q (w 0x6ac10a800700de 0x1bc015826f07f2 0x1405481ab0dc2 0xfb437f406f800e) (w 0x1d7c11a87728153 0x1d8209dc007000a 0x1d7c39787670366 0x15bc00384c1000a)) (q (w 0x23cc247419b80de 0x111a0d9c83b0662 0x9c42a180770736 0x9be02486a503b6) (w 0x12bc0a585050dce 0x1d9c06c872e862f 0xfaa1e5c0050ebe 0x15541cd8587099a)))))) (q (q (q (q (q (w 0x31a429f85430452 0x126c30284af03b6 0x25521fcc0490d4a 0xf2c0bd843d8076) (w 0x1d7c3b3876106e2 0x1304002831707f2 0x19401581b30ade 0xc5e003806f14d6)) (q (w 0x1d841b881bf02f5 0x1e441fc84478ebe 0xac0328a6b062e 0x1bc2b784c1000a) (w 0x66a18bc1b3000e 0x9ba0cdc0050a3e 0x9be257814b0a0a 0xe2226c6c9043d))) (q (q (w 0x2e6a01cc0050d9a 0x2e0c16c8b2f0a32 0x11fe54a87b9070e 0x11fc3ba803304bd) (w 0xe9418d80390c76 0x9bc17d85430a16 0x10a4002819b03b6 0x181418a8695095e)) (q (w 0x127c321849b0b6a 0x53c18c80490d4a 0xce37681b302d2 0xf2a01cc525062e) (w 0x1c6a0b4c0050a3e 0x1d841e58c2304c6 0xcc015826f0ece 0xb3c0d9850b029e)))) (q (q (q (w 0xf2a019c0390662 0x1a942a181db0136 0x20d41cd84450092 0x22e454183570056) (w 0x12bc003803306a2 0xce01c83310366 0xe63b381c70ec9 0x1dd20cdc5250989)) (q (w 0x29ac1fc406780ce 0x1bb4157813a8367 0x1a9400384f70366 0x85c41d806f0092) (w 0x1a8209dc19b0066 0x21628b8085046a 0x145c00380e7138d 0x149401980490d4a))) (q (q (w 0x2972073c13b0dce 0xa4c40f86bd0326 0x9e410b413b800a 0x2120cdc4f7000a) (w 0x14042c0490d4a 0x12040c641b3800e 0x1dcc2c683a1186e 0x52c5b5418d8eea)) (q (w 0x63437782350b2e 0x127c02486530d4a 0x1b9c0d981db0a2e 0x14073813b0336) (w 0x147a073c033000e 0x2160038005010a 0xd2a0e3c1f50ee5 0x1a9417d81c7029a))))) (q (q (q (q (w 0x145c24d80490c0a 0x77c373814d83b6 0x1c26084f7000a 0xce01980e7038f) (w 0xaba073c6530319 0x162c66a418d89ee 0x1a942f1818f1962 0x1242d386950bee)) (q (w 0x8ac11783150936 0x1d7c5f281bf0fa2 0x1c26084f7000a 0x7e20efc06f0ade) (w 0xfb41be83d30d52 0xcdc021884b0162 0x2c04257804a8163 0x77c0ed80b10dda))) (q (q (w 0x71c3c88b01095e 0x5bc00380050526 0x11245e7404b8066 0x297c61185b30e3a) (w 0x634058c7750ede 0x1b9c058828d0fa2 0x66a058c0050096 0x12e02580b1038e)) (q (w 0x46405b85e11955 0x86c17082d9025e 0x3dc0ad806302ee 0x76c3ba8517058e) (w 0x126c30283150d86 0x230c13381fc80c7 0x2e0c36881770436 0x126c30281db0e62)))) (q (q (q (w 0x4c409a89be8163 0xfcc1fb8439016e 0x199c53686c31416 0xf341db40b7862a) (w 0x2dc22484430142 0xcc082856f0122 0x1dbc3ba802b01a6 0x53c3af80b103b6)) (q (w 0x1304037804b0a2e 0x28fa050c005000e 0x1c5403e85ab0a32 0x27d438e81cf0b2a) (w 0x18c17d80a11246 0x199c361860514da 0x297c0ed83150936 0x143af87750ede))) (q (q (w 0x1bc2b784c1042a 0x53c003804b0a2e 0x8ac11785e480c7 0x1f627b85970872) (w 0x8ac11782fb0459 0x1241a586050d4a 0x145c27b807d0936 0x130403186e703b6)) (q (w 0x1c025803302de 0x18c0e3813a80c7 0x286073849e80fb 0x1654184823505d9) (w 0x1a94146844f0742 0x12437786c30cba 0x2c628b8315093e 0x28405884d50f75))))))))) (q (q (q (q (q (q (q (q (w 0x140af86e70366 0x145c0698033000e 0x150a050c0630096 0x1704257808903ba) (w 0xb1426e8a3f077a 0xe841d38533063a 0xe40df80e3089e 0x1d9c3b2876106e2)) (q (w 0x1974352814d0ebe 0x12406086670d2a 0x2840428315093e 0x130427b8215000a) (w 0x145c0198101000e 0xce03e80630096 0xca01cc0770129 0x1e0a019c06f0b32))) (q (q (w 0x63a025c3e1047e 0xe2c34a83ef108e 0x263414a8297045e 0x1f445f28c21062a) (w 0x143af8765037e 0x1c037856f0982 0xe3c3768791056e 0x1c002814f00e6)) (q (w 0x1a031c033042a 0x111a03ec03307fe 0x1f43c8836b000a 0x15bc260800500c6) (w 0x1bc2cc800700de 0x414169883a80c7 0x143c64481eb076a 0x216147806280fb)))) (q (q (q (w 0x12e419e809b091d 0x1f625c807c8113 0x1f404485990109 0x1c03780630056) (w 0x6ba003c033042a 0xce10a80050002 0xe5a031c97b19ad 0x1de42898857081e)) (q (w 0x1ddc3ba876f0e62 0x1be18a86950cce 0x12e00280d90095 0x1cdc39986b506fd) (w 0x53c0b4806f0096 0x12e0198007000a 0x1be002836d0d89 0x1e600380790d89))) (q (q (w 0x1e403ec7e30d89 0x1b9c025806f055e 0x1cdc3ce873080f3 0x12c00286e700f2) (w 0x126c30283988097 0xad421c407983b6 0x8e403c40858606 0xe9429f849d0d12)) (q (w 0x12435284b10a86 0x1a8c373851703b6 0x1c002804b0d4e 0x1e60f087ac8097) (w 0x1403b80910171 0xc6c224831e8113 0x24f41cb80918a86 0x1dd43b787791262))))) (q (q (q (q (w 0x12435283150cce 0x1be204ac49d0d12 0x8546a38079022a 0x126c30283150d66) (w 0x18a04dc0490d4a 0x8e4289852b0aba 0x1a2434a84b10a7e 0x12435281db093a)) (q (w 0x18e18a8617057a 0x8ac50381c10ad5 0x33042dc878507ce 0xabc18a869500c6) (w 0x53c04a809b0ade 0x140ed804b0112 0x28b2031c6e7000e 0x27bc4538bc70122))) (q (q (w 0x2240a7809500c6 0x1a2402486a5000a 0x76c0258007093a 0x24a402740638dce) (w 0x343c45d8b59017a 0x4244fd8023002a 0x248c0c9821f1822 0x9c41358077050a)) (q (w 0x1448784d30296 0x126c2da8605042a 0x22637381db0096 0x2240338d130a55) (w 0x31e4373800500c6 0x18c0448067055e 0x127434480050dce 0xec5c94063800e)))) (q (q (q (w 0x34c01c80d08113 0xb459e84868073 0x190c10187890072 0xac02486a5093e) (w 0x1b9c00f808903b6 0x14025806301a6 0x30f200fc007042a 0x166403c404b852a)) (q (w 0xeac36e4063842a 0x1400088dc80f3 0x1a94258853f0b32 0x7c03181db0092) (w 0x18e3738149055e 0x7c374829100f1 0x1e6373800500c6 0x1ba40318a7d09a5))) (q (q (w 0x1b9c0ed8215000a 0x1dcc50a877880c7 0x68a044c7770ede 0x18c044801f0b32) (w 0x1424e868900f2 0x1bd200fc6e7000e 0x31a415a822b0606 0x126c30281ab0ade)) (q (w 0x1c00f86e70dd2 0x18e0b1801f800a 0xdf401683750ec1 0x21d416b831b06ca) (w 0x444265893d16e2 0x1a543b48b770ed6 0x19ec24d85f7062a 0x1c24e86890092)))))) (q (q (q (q (q (w 0x165a03cc063003e 0x2560ed809182a6 0x76c04a82190f51 0x181400f806300f2) (w 0x345200fc0070936 0x165c0da814b0bfa 0x76c24d86050e9a 0x18e37380050dd2)) (q (w 0x15bc0848ba502b5 0x14398800102ee 0x1c24d8605097e 0x28142ae808480f3) (w 0x2bc2b781db051a 0x7c00386f500f2 0xca03cc0630dce 0xe2019c0790b32))) (q (q (w 0x18c01981490076 0xa5c0c740338dce 0x1f3c11580398a26 0x1d7c0df88110fa2) (w 0x7c26080050ed6 0xcc18a86950c2e 0x244304401f800e 0xcc00f81db0292)) (q (w 0x1bd40a9825c803f 0xcc0a486e7000e 0x1a540c7401f803e 0x1f4418a822b052e) (w 0xce3e781bf17ca 0x1b0c6ae8aaf0dfd 0xc541c58389045e 0x6fc3638be50fa2)))) (q (q (q (w 0x10b2031c5130f9e 0x1e6032804305a6 0x29d2042c41b0085 0x24618a86171a8e) (w 0x1bd204acd4717c9 0x7c0e2856f0d6e 0x26e00386e70292 0xad42b181d30871)) (q (w 0x144c46984990d8e 0x52437886f5051a 0x7c37381c50ade 0x309200fc09b000e) (w 0x2440a4406b80d6 0x3b426a40918dce 0x7c2cc80908137 0x2862cc801e8123))) (q (q (w 0x198431784e70fe9 0x3fc1e28bb31456 0x13040e08a051552 0x293414683ad122a) (w 0x1cc439d826518ee 0x854000891f0e7e 0x127443386890dce 0xc543598617000a)) (q (w 0x166400380910a2e 0xec58d401f803e 0x7c10e81091046 0x185c0a486e71a8e) (w 0x28424d8605062a 0x6fc5b086f4803f 0x52400f80070dce 0x8dc03589ba800f))))) (q (q (q (q (w 0x127c329849b0c0a 0x1cc421f872e803f 0x193c39b406b800a 0x4003872d0e7e) (w 0x1c3724091800a 0x2d1c05d88488143 0x1fd2057c6df0516 0x1c3402c82410e12)) (q (w 0x2c600287750326 0x2c40a780af0f2d 0x1d9c3ba87a70f8a 0x24448780a10492) (w 0x7e43b34091800a 0x187c307883104d6 0x74414282bb0c2e 0x1404027826d017a))) (q (q (w 0x3e45ac89291176 0x11c40da879506fa 0x14c0a58015102a 0x13ec2088d0f00b2) (w 0x28419a8bbd1a7e 0x140488133121e 0x14ac1a483628123 0x14aa057c5130e9a)) (q (w 0x2ec3a640b19afa 0x1bc05880b79a36 0x2dc3d1407d80fa 0x53c03e87750f42) (w 0x34c40c386e7000a 0x1de4498893c80fb 0x228c0578820816f 0x1ce439887370e76)))) (q (q (q (w 0x1a5433d86e700fa 0x61c00283150092 0x129c0da874c80fb 0x202418d80b70046) (w 0x1274373868900b2 0x1f40c3890f000a 0x25ec0d6407d8142 0x113c610898d015f)) (q (w 0x1da43b387650a26 0xc5436186950ed6 0x2e62798376816f 0x1bc39086b70161) (w 0x61c0a7806b016e 0x1ae048807d0ade 0x3e42b2847519f5 0x10402982250aa2))) (q (q (w 0x5c1978cc91ac6 0x289c21980b90046 0x12ec4d980591012 0x243c050814f04ea) (w 0x244002807d00d6 0x343c0ae813e802f 0x28401f83351a7e 0xb3c1bc406b802e)) (q (w 0xfbc1e8406f80ca 0x940be83010712 0x1d942278c21131a 0x51a03ec76b0ece) (w 0x1b41ed80bd1246 0x2d642a386bf00d2 0x33245fb845b0dc2 0x95413681e5020e))))))) (q (q (q (q (q (q (w 0x57417c801500ba 0x343c20880410296 0x1bb403e80051a7e 0xcd4039814f0a2a) (w 0x1ac00b80a1177a 0x17601f80910ade 0x3e40278cc90179 0x5445d892916b2)) (q (w 0x343c2088471102a 0x243c02984fb1ac6 0x5c050833500ba 0x289c2194015800a) (w 0x207c00bc02b01a6 0x11c2027c015000a 0xcd4147803b09f6 0x5406986e5009e))) (q (q (w 0x13e2cc8015800e 0x28413a805d8266 0x1ae2cc80fc80d3 0x14c004406d800a) (w 0x2124098823b0482 0x2eac18789b705d6 0x19ec34489230dbe 0x12742da865d0d86)) (q (w 0x126c24f83150092 0x17404d814f009e 0x28400a8007000a 0x28143bc400980d2) (w 0x6d42a885551092 0x10c46b18041044a 0x248c02c88090046 0x2402e890f0136)))) (q (q (q (w 0x1a400a80050142 0x2400b806a8013 0x11c2004c015000a 0x358c27d88150956) (w 0x28419a805d121e 0x1faa004c009002a 0x1cc200ac69b0b66 0x14000872f0d9a)) (q (w 0x5c02c852c802f 0x2f7a00bc0090142 0x2f440f7851106fa 0x1cfc3988739037e) (w 0xc5434a80050002 0x5c015852d0012 0x1b541be8c60802f 0x6fc0f789ab02a6))) (q (q (w 0x1e9c3d088a70f46 0x5c00287750ece 0x13e00480490cf6 0xc6c16b835b06e9) (w 0x24c40a986d5146e 0x1d7c3bc87770efa 0xc5434a8017000a 0x17600480490cf6)) (q (w 0x2f92034c6cd0ed5 0x174035c053049e 0x1ce09980090142 0x191c394808d1611) (w 0x174039876d037e 0x9240998009009e 0x13e099803d0142 0x225202ec02d1881))))) (q (q (q (q (w 0x522039cbe500a6 0x284099800900d6 0x13c09980730d6e 0x24050801700d2) (w 0x137c5bd404f8292 0x1cfc3988739037e 0x1242034c3150d2a 0x1a406980530baa)) (q (w 0x240008017009e 0x22000c0a1000a 0x5e0a486e70d9a 0x11dc38e80ed0ba9) (w 0x4cc00287730742 0x1c2c34886fa809f 0x34c2ea8a5c80d3 0x248c5b3868680d7))) (q (q (w 0x14c0344073800a 0x145c039804f01be 0x17540a780b50dbe 0x1b94099806b01a6) (w 0x140008007002e 0x33a461d8910809f 0x1754027876d0f3e 0x53c05a851701a6)) (q (w 0x14099801700d6 0x144c65e40018002 0x1dac3af81bf0d96 0x844590404f800a) (w 0x248c02786f500ba 0x185c34a86c30bee 0x2400283150936 0x5c06985d50002)))) (q (q (q (w 0x5a000c6f90266 0x42cc8005103e 0xe60fd80388013 0x1aa027c37d1009) (w 0x400480170b32 0x15c3704001800a 0x52400280a10002 0x1bb400081128013)) (q (w 0x15e12480a0802f 0x17605080590011 0x3062034c05317d1 0x291419487250272) (w 0x199c2c180691842 0x1ae24f8643062a 0x182a039c0011679 0x160c035805309ea))) (q (q (w 0x418a861700e6 0x13dc02e86ed0012 0x160a03ec0a10292 0x2459e800100d2) (w 0x1a6000805d0142 0x2cfc65581c313cd 0x1fe41cb83f300d6 0xc543338069070e)) (q (w 0x12fc02e86ed0446 0x524004800100fa 0x28203ec6f10142 0x14c382408d80b2) (w 0x143b787f907ee 0x1bb400480a10002 0x17400b409180ba 0xfdc14488a0802f)))))) (q (q (q (q (q (w 0x26fc09a81fb0ec6 0x2f943e887f90aee 0x1bb40038017070e 0x1f404881bf00ba) (w 0x6fc2bb817a8163 0x1b343b040b7870e 0x2ee03e80b98002 0x28fc271860d0489)) (q (w 0x1fe44df82bf02f6 0x1f440fd8853070e 0x2f60df831517ca 0x15bc24f88310176) (w 0x17437680910162 0x1f6378807d000e 0x1ac1f6842f0dcd 0xc5403986170b06))) (q (q (w 0x15c00086ed0292 0x1ae004805d0142 0x2fdc35f8949073d 0x7942a5854711aa) (w 0x34fc0ae89a904da 0xcd45cb803b0442 0x174050805700d6 0x2603e80090002)) (q (w 0x1452f8b810ef9 0x2cf424240578002 0x1e2c3c283f509be 0x1ac1c3855e80d7) (w 0x1bb4000800900ae 0x20c405e405780ba 0x2e4035c007093e 0x1bb402b856f0292)))) (q (q (q (w 0x5a02bc00900ba 0x13040048149016e 0x15bc035401780ae 0x1bb40a4801700d2) (w 0x26378800900ba 0x4cc05080590631 0x7346ba8488802f 0x128433e84df15aa)) (q (w 0x1bcc37a86f900af 0x1bb40008149002e 0x5e050813300b2 0x1bba02ec08d0265) (w 0x127c32986eb1326 0x1ae00086ea80d3 0x6379800100d1 0x1a63c080b30f55))) (q (q (w 0xb7c2368c7b0fd9 0x1bb2034cc5700d2 0x600b805d0002 0x400bc5990011) (w 0x17603680088003 0x79c1fd80530db9 0x1ac35986530df2 0x1bb425d8315093e)) (q (w 0x404680a10306 0x242cc86f300ba 0x248c105875e8003 0x1aec21e406b800a) (w 0x26c491806b1092 0xcaa035c009000a 0xc54361849b0b6a 0x1b9c04d849f0cba))))) (q (q (q (q (w 0x2402e800100d6 0x60a486e70d9a 0x2ef400289230719 0x4cc05080010136) (w 0x600485990012 0x2f9402986cd1129 0x40a480a10266 0x14c35e4001802e)) (q (w 0x5e37280050013 0x26c0a480530615 0x409980070dca 0x1c5fa405d838a) (w 0x196412786f880d7 0x52400287b500d6 0xe4a02ec13300ba 0x16000805d000a))) (q (q (w 0x142cc8007002d 0x1e0a000c05d0002 0x9840004005859a 0x5e2008000800f) (w 0x311202ecc1f0001 0x294427f84490636 0x3ac25887ad0a26 0x1a3404b86af03a2)) (q (w 0x186a035c0010942 0x346c3d6406d8a26 0x1ac36f814b00da 0x1ae0a586f50de2) (w 0x1ec461388e11201 0x1b618a86b30eb6 0x1b7a035c06b0b3d 0x69447882851606)))) (q (q (q (w 0x437c85130aae 0x2039c3150d86 0x1cc378407d96e6 0x166c02e806b0dea) (w 0x1ce206800080d7 0x2046cd390001 0xa6c00040919a6a 0x28615080008137)) (q (w 0x2058c16b0001 0x25c000409f813e 0x27604e8000812f 0x204cc0990001) (w 0x24c00040b384ee 0x23e04780008127 0x205bc29f0001 0x9fc00040b984f6))) (q (q (w 0x2f614080008177 0x2060c27d0001 0x1c0aa40d98506 0x38e0f4800081bf) (w 0x2073c2730001 0xa8c00040eb82c2 0x3f6003884281f3 0x2089c33f0001)) (q (w 0x21ec000411592b6 0x4be51c80008233 0x2098ca470001 0x19bc00041338812) (w 0x4e65888000826b 0x2e1209dc4950001 0x2edc000413f800e 0x5265e08000828f)))))))) (q (q (q (q (q (q (w 0x20a6c007173d 0x3474000415392de 0x56e468800082ab 0x20afc2010001) (w 0x311c00041619892 0x5a661f800082c7 0x20b5c00714f1 0x1c658416f901e)) (q (w 0x60e544800082ef 0xa0c3cc4b0001 0x1c2fd4003800e 0x22e003808a831b) (w 0x20c9cae90001 0x1104000419b8d16 0x6ae1b980008347 0x20d6c85f0001))) (q (q (w 0x4b400041af997e 0x6ce4998000825b 0x20e0cdcf0001 0x20ac00041c39286) (w 0x71e2348000838b 0x20e7c8c90001 0x224c00041d395be 0x77e47f800083b7)) (q (w 0x20f0c9f30001 0x2a1c00041e5939a 0x7a623e800083cf 0x20f5c8ed0001) (w 0x2bec00041ef9626 0x6060c0800083eb 0x20fcc4a30001 0x9c00041fd87ae)))) (q (q (q (w 0x8065208000804f 0x2101c4230001 0x2c2c000420b92e2 0x85e50480008423) (w 0x2110cb0f0001 0xa7400042239562 0x8d63578000845b 0x211cc5850001)) (q (w 0x48c000423b90c6 0x8fe57f80008247 0x2122cb870001 0x120c000424f89ca) (w 0x816102800084bb 0x20acc00702b1 0x21b4000425f97b2 0x98e668800084c3))) (q (q (w 0x2009c0130001 0xfa4000411f823e 0x59e0b3800084cb 0x20b6c00702d9) (w 0x1c109417f82fe 0x99e19980008427 0x5d2000c3550001 0x1c0184175800e)) (q (w 0x1e003804a8063 0x12e18d84491799 0x1fc2135c345020d 0x554135426d9a62) (w 0x2341364155847e 0x12c411d426b8dc2 0x1bd42de86a3012e 0x1b0c346806b04d6))))) (q (q (q (q (w 0x1ae02e83150942 0x1b820d5c0b70355 0xb40de423b89da 0x15b44a6896c837b) (w 0x9ae1038c430766 0x213c083830d00e9 0x29ac16a80f9015a 0x256402d805101c2)) (q (w 0x27c1d980bb0626 0x12ec103826b0a3a 0x146046806b00ba 0x1bc437083f505f9) (w 0x87a03ac6ed0df2 0x18142e58c01037a 0x1d4c6118718837b 0x1b8403e8d2d037a))) (q (q (w 0x2cfc3b7420783a2 0xa140da82bb0ef2 0x1cec012873084db 0x1d6c012875084df) (w 0x81c136826f037a 0x2ec06c828503a2 0x185c376823b0ade 0x1e0a012c49b062a)) (q (w 0x9439b87a1001e 0x1d409c86ed0852 0x12ec046814f00a2 0x363a007c06b00ba) (w 0x1d1c35140258356 0x1b9428b80251216 0x207a012c6f1001e 0x3c01280518b36)))) (q (q (q (w 0xb406386e0801f 0x4240cc83e0804b 0x1f144538cb31356 0x1cdc3d387a10f46) (w 0x128433e868d0492 0x1ac07181f880d7 0x17602e800f029e 0x1ae129811d03f9)) (q (w 0x76c36f8c230dd5 0x174046806b029e 0x3a02ec6f1001e 0x2340ed40759a86) (w 0x1742de807500d6 0x1e2a007c00f017e 0xf741fa87ad0ffe 0xa1405c405d8dda))) (q (q (w 0x66614280ba80eb 0x6ae5fd8c210ea9 0x4b662e812d0dbd 0x145c5a78aab0189) (w 0x1fa431d40c58dca 0x2eec13441bd8d46 0x23400b800f03c2 0x7e4614806683f3)) (q (w 0x1be400b800f0356 0x7e604680bb050a 0xfd40de81e11b1d 0x23437c81f90a2e) (w 0xc9a0dec6f1002e 0x6f403b800f0d8a 0x1e343c041f9802e 0x81e25e83a111e6)))))) (q (q (q (q (w 0x1be4083812d0189 0x93435d81290442 0x81c18a86b3103e 0x19f424f865300ba) (w 0x17601585170942 0x6c43cc87db0f09 0x145c24f865d1186 0x3140d88738818b)) (q (w 0x145c03b805d0d26 0x3c00b81f90dca 0x1fe202ec6f1037a 0xc5433383870352) (w 0x37a062c49f0c86 0x25ec0b888730bc6 0x346c2898b3f08b2 0x1e643cd845d072e))) (q (q (w 0xc5434a86670f02 0x4a66ba8c9c81bf 0x138c173412d870e 0x7fc2ad816b0353) (w 0x36c434084b102e6 0xe243c28d750f0e 0x1b0c25e844b018a 0x3084250867d062a)) (q (w 0xf6436280c5889e 0xf3c1b08c2e82d7 0xe8460080830612 0x4b40b586ed0c2a) (w 0x37c610844f0602 0x199c329865d073a 0x126c18a849f0b96 0x4b625e83270896)))) (q (w 0xe5c0e5830519a5 0x199c3c0879908ba 0x188415e84a10cfa 0xe7415383150936) (w 0x112c25783150cce 0x19c0d5856f07b2 0x17400780170b36 0x2d7))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15772475506),(1,405339361438220294),(2,8265069172312930631712),(3,292767513971089448),(4,1008911881929482273),(5,6493501639416145510431),(6,995415378846400626),(7,1035951074295660590),(9,11437674915780759052321),(10,614085967374930076490271260704),(11,126457730220078),(15,8522940745993075220505),(18,1288116364443385882),(19,16711606451),(20,826971452515142071626267508750),(21,1761313),(24,130870426294833415283015711),(25,3984956122821074214944),(27,113812742193227),(28,911160140636690955875054460976),(29,10671480878),(31,13892706350),(32,1728719),(33,127008090284239),(36,420),(37,120407060095051),(38,4464580493531110891553),(39,129206509101137),(40,136904231338017),(43,5030616999908144163299599250546753),(46,9150621011631750234158),(49,34458333899133606997385248),(50,1121523315238363340),(51,8265123243003228979232),(52,6937198172229635205747204971978839),(53,136901479964718),(54,74962034928266984528175210),(55,1121523315238363278),(56,1121523315909517519),(57,100065893834798),(58,11946770493),(60,1121523315238363295),(62,120409476645021),(63,12987624806371220529184),(64,4464575966838048153607),(66,1121523315238363289),(67,9150593953745940783137),(68,896339319089546946721430265920),(69,4206263018957299744795),(70,1400878),(71,10671595675),(72,12148170866),(73,1286299),(74,1116928445407158304),(75,14698127515),(76,1302683),(77,12953559221),(78,14698143899),(79,1794203),(80,12685058205),(82,14020070494798304485403),(83,97317987409966),(84,119303521927200),(85,70730646661362233630933022),(87,63145794023657715576957774874429562961),(88,1925291),(89,12013887643),(90,1058472921126355058),(91,12953559197),(92,12617924778),(93,12617859226),(94,103366039781530),(95,1581239),(96,12617924762),(98,2564866109610984573041303018653695122677686299),(99,1288047087694594062),(100,157232310509582),(101,968390482010407065),(102,1288072927291637791),(103,50583642456090),(108,11946770586),(109,436899197472727065),(111,4746653365566619899653058256551968),(112,8265127749902600339612),(113,12282388594),(115,12685041835),(117,1417387),(121,1292586425476907040),(123,1008911880251703329),(124,12684992669),(125,13578425000093626638381),(126,10537361498),(127,222104838832168),(134,9150593980686123450457),(137,13892976686),(138,124258908299378),(139,1445778640318627872),(140,1540274),(141,6125540257300004097690147737665578),(142,100616656707630),(143,756691059396722734),(145,1040432131183296558),(146,1035927973074952234),(147,105563720744993),(148,8634112167667781189674),(149,37222805957360571845676636953312346159),(150,4665508871871541987058650513260576),(151,15772385499),(152,15772123293),(153,129758144315438),(154,14698561738),(155,8302021240248908120221),(156,136904365744242),(157,106114281848947),(158,1445708812874612768),(159,207189775000682502),(160,569514684466311547505743290383),(161,544988887400054809),(162,8634112154473641590831),(163,120409141100703),(164,12617777311),(166,123155973890144),(167,1794255),(168,7140235156471965309218570082312224),(169,129203757498414),(170,93468824289326),(171,544994385294229583),(172,163834548273195),(173,12416622746),(174,11611234350),(175,12416622762),(176,824252201572737178),(177,15772377298),(178,123323421648804472460861472),(179,129202952192046),(180,13624639658),(181,4766935776983992642666986650058784),(182,1072090531616979522691956727814),(183,103366375325810),(186,896300930824261719804348612614),(187,91284894117780385517895718),(188,8523328060508898328607),(189,297136440615920120724659240992),(190,7785504860),(191,1008911876090208302),(192,12281856078),(193,136903292002418),(195,100617462038685),(196,194065950040078),(198,513438948245331974),(199,911160140673584439623822999596),(200,1360192643736584206),(201,12684951709),(204,11409768509),(205,120410885709939),(209,12617728046),(210,66528171876412),(211,94019452526638),(212,7261357683377246598994092756631593),(213,8043708257722670956576),(214,12617965682),(215,123707675893917),(216,544992186270670881),(217,12953313437),(219,299601136285768839410089058310),(221,105563720712225),(224,15772434634),(225,100616723710066),(226,129207784407086),(227,129205233991726),(228,1040445326731444255),(230,1117005965138223182),(231,15772041375),(233,129204562903086),(235,8523382168583600185458),(236,8265123243000947015710),(237,986388935117963421),(239,120960977551519),(240,106114281873562),(241,560801459441345159118217034637714884255776),(242,106114818744474),(243,103366375194738),(244,100617327697966),(245,1058445978661765235),(246,100067639189619),(247,15772123295),(248,1116992767508471840),(250,120410617757855),(251,513443896047656966),(254,136901547188390),(256,100066967896179),(257,15033655389),(258,66497856874319423049252979),(259,59487983418475003351288718900278779987),(260,97024377391585950889074720),(261,120409141166239),(262,66498742218954119836795020),(263,12987052816778924843040),(264,12617859215),(265,282276625491972282262648782879),(267,6936498252499659743319),(268,1396172513025081391),(273,129207314604146),(278,1302574),(282,120409476710557),(284,136904835522726),(285,10604470304),(286,50029926801427),(287,12148097178),(289,1117012568717402144),(290,120408470012063),(291,67707889543612267550670896),(295,120409141207199),(299,14943150779229098213407),(300,75264635128894884081279129),(301,544998782669348889),(302,105563518935073),(303,123709756686493),(304,13892845727),(305,1058466873409642653),(306,100616723734642),(307,10552596003906138669087),(309,1117016967100424306),(323,1360118426701742121),(338,8264843990133142904864),(340,972895731307823218),(345,981847947598291023),(348,11806461178467179749408),(350,1441187618577784864),(352,117269752542751101043810383),(353,1040449725315358862),(354,12765664863547799822362),(356,19647258394225192691089440),(360,9187519000632232583282),(365,1630361895557619791),(366,123159933730848),(369,12322888955435275247623),(375,74961555141778780117540895),(379,8486475169637500330190),(380,963884131992952878),(388,1558296054712647754),(389,85772108046369),(393,990912328974418034),(394,413),(402,1486237360491970635),(403,67707889606663762314788894),(406,1058472921126330575),(410,127005875298350),(412,517972787999858726),(417,1630361895557537869),(422,13651707627111436935255),(423,8523413693780991352947),(425,871584749322847063534669062176),(428,1585320401323032608),(435,12987052816778589233184),(436,1504246261309063182),(439,1116998272919207993),(449,436899196935864351),(450,224306009874511),(457,136902083854369),(458,15034097870),(459,1585320401323024416),(463,1121523314097201198),(465,856757880895007686586643243027),(468,1873550777474736160),(471,886458763679773548575596142639),(472,120410819158130),(473,120410953375858),(475,117661972979827),(476,1666456664817950770),(477,13355376722),(483,188022394642502),(484,27506272508047993652527118),(487,188022327492678),(490,11437526317883374034969),(494,188022394642514),(495,1558295504352788506),(496,2147737614),(497,299607786041985620508739362830),(498,1042420474522404676952757116983),(511,129208119345198),(514,74961665939299977369673798),(515,4464625524579582279735),(517,166579770155046),(523,1040455772025569327),(524,100615783194655),(526,123709622419609),(527,8523413693780991590447),(528,101716235460654),(530,8486331036855090610223),(531,2398324453952106733582),(533,113813011087406),(538,35737349390365),(539,35738154893360),(540,3758546994),(541,1116946040076558416),(549,15772434478),(550,11437747015705591955502),(557,1121523315976249390),(559,1842038772410589241),(561,126039150752886889338339354),(562,70730241085224981237751855),(569,614088989689704316686761353303),(572,129208052473971),(573,3948017598677716951072),(581,111230326043575207766655024),(582,481935193277063238),(585,74961887300278891743961121),(589,432),(590,416),(591,428),(592,424),(594,8539508527291192037313336746631223),(596,977394931881746574),(604,129208120270962),(606,15436898419),(607,15705333875),(609,113810863341614),(629,43433863675935),(630,10402136095),(632,105557143183392),(640,833264898251276334),(641,1040437628204556334),(651,704545),(654,1121520566727778418),(656,11812429870),(659,1040455771018895529),(662,1058472370632253599),(666,12215058465),(667,927828387811295263),(668,66196436693304503045455903),(672,981897974974750798),(674,846785747067592254316488155151),(675,134705409581170),(676,9150449851748313333792),(677,124808731189362),(678,134155586912370),(679,134155586650226),(690,136905641074802),(691,136905640812658),(692,463918595677175822),(703,85766269313055),(705,53332220182560),(711,36573990882371763364560936),(720,26105495558),(724,27179237382),(725,27447672838),(727,3449143),(728,3481969),(729,53332488618016),(733,11806208971389616259097),(734,1008911880251736097),(740,3514655),(741,3547423),(745,1008926173902381086),(747,7181500496),(756,3350827),(759,517972787932479526),(761,463901001343385614),(762,74960485185573310054006814),(763,3547439),(768,13960339654),(770,3547447),(776,63228026216518),(784,3547457),(785,62265287957243859372007472),(788,4126059831970073725397927969633190445918314540),(789,3318087),(790,222656742391880),(791,224306009833544),(793,299616249887921613549110288410),(796,3911088088881178435656),(797,8265069192108837552161),(800,2914918868504595922975),(801,3514703),(802,927828387811287066),(804,2398346971950310744078),(808,3449175),(809,3514711),(811,3948017612972844769340),(814,3514715),(816,1824024375511933004),(822,32644576212319888159924256),(825,391858252860145695),(828,123155906756641),(829,3449191),(830,3481959),(832,7785513052),(836,3416427),(838,3481963),(843,544971292731113504),(844,9187514494833447780466),(845,123159933321309),(848,8265123235304366096417),(849,8486511185786645037089),(850,3449203),(853,8043645194137707954209),(860,1040449725315760270),(861,15771983918),(862,123158188458017),(866,2147737626),(867,7181303856),(871,126037084249175721389563930),(876,26391433527334),(891,75264155662188648540119154),(928,255041945181199821217651351566),(964,7505070978810781986970028349177906),(967,56826155070417468740812952),(970,1117015867252736089),(978,1008911880117026877),(985,12765849523776905732127),(986,12885303343),(990,1117015866715332640),(994,1117019166458323040),(997,1008911879848075288),(999,544971292731105312),(1000,35738154819616),(1004,1058473471284658290),(1006,119311441690777),(1007,8154429267762761384050),(1015,123157584527393),(1020,53332220174368),(1024,1117019716349132998),(1029,10604478497),(1030,11142297321521979711530),(1032,1441187618644942880),(1034,13960339627),(1037,1040440377856114857),(1039,123158188507169),(1043,1657391190573965353),(1046,1044962122311065646),(1048,3514721),(1051,3579046697202935562289),(1052,106393515591103980252037152),(1055,29319845736440270149648410),(1060,35738154827808),(1062,8080218893171848118303),(1063,986407080079966322),(1064,3481903),(1065,1855536377958367264),(1074,3579064714900986708000),(1076,9150593972441799458873),(1080,9150404799259365212192),(1081,213310893555784),(1086,1589806406616612896),(1091,111829881547431942942285874),(1095,9150593966942228054066),(1100,1053928081825734717),(1102,1612355193964904486),(1106,544999332492271641),(1109,8265123215508995563547),(1111,544988887400505424),(1116,15906513068),(1120,287),(1121,2080587790),(1122,8486484158686758821927),(1125,213859776479247),(1129,7181402172),(1134,1116979576859156510),(1138,1666398390298755122),(1139,8265127745504016564378),(1141,1116976274834137143),(1143,1441187618040840221),(1145,15772434587),(1147,15772434575),(1150,94018982895770),(1153,2398324455052692160537),(1158,4243233072146943696927),(1160,517964540790104090),(1162,208914390679612),(1165,986406529451376754),(1166,202317320814640),(1167,9150449851754554531870),(1171,121510599155912),(1172,12886384817),(1178,12765664862997775466522),(1180,486447589735653418),(1181,126458200187051),(1182,199018786078794),(1183,136355885252797),(1187,96768433020974),(1188,119311374598343),(1193,1116998272918356000),(1194,93468018352177),(1195,8486466157489234174016),(1196,120410617782426),(1198,124807925784691),(1204,2332729671694044334416522490560518),(1206,14765744338),(1209,990903529190432916),(1210,1013413832088191132),(1211,13960339611),(1212,35737886392352),(1213,1657384043413250121),(1222,53332421574688),(1225,12618090917005437362255),(1226,1657384043480096815),(1228,9150593980134220038176),(1233,124259109585010),(1243,35738154893344),(1250,9150512907648506642489),(1253,5839142982),(1258,136352328237113),(1261,8265069173412978876431),(1262,224854490456104),(1263,3210111814629971255314),(1265,1288072927291629594),(1268,127558852591655),(1270,62871780058454819286024223),(1271,128657893728352),(1272,1585320401255989280),(1278,225331384385924658206408327174),(1287,3758546982),(1288,1585320401054588960),(1289,208914994782300),(1292,986405979695562867),(1294,1121523315976626377),(1295,1819489987679649832),(1298,1504313881341321230),(1300,222108463186019),(1305,1711434386572664924),(1307,108207347222540873015803968),(1310,127008761258150),(1311,1837521980254511180),(1316,8670983144970533838963),(1320,66528171884636),(1321,544988887333396560),(1326,123158188490785),(1327,927847082864812096),(1328,121510733349021),(1330,87971601793039),(1332,12618090908207934595091),(1333,136903762043084),(1336,986375740105891982),(1344,569514684465991779837639254030),(1350,8486322025807008301102),(1354,1504255607157899278),(1356,1121530463204868153),(1359,1540294300586934359),(1360,1360122824748253222),(1367,940870701837821535947617566792),(1369,1058459723429658766),(1371,1121520566459342962),(1378,111230326025539916791283760),(1381,12322906976431257542670),(1394,544995485342662708),(1400,14020966698481915174944),(1418,1040428282355720238),(1419,10551947455322220896270),(1420,12322780866295170981919),(1425,1581110),(1426,8043645190834743615543),(1427,864795044317896860),(1438,15034073169),(1442,15906611372),(1446,11142761267607527350314),(1450,164380478373928),(1451,2039872),(1454,8080367511959618904096),(1457,8486511180284925698087),(1462,86866720579599),(1463,113260301246479),(1464,1657383492113670191),(1466,8043645160598039691296),(1469,13577857567431432994846),(1470,927847081589481519),(1473,7600923336362504347663),(1483,1040455773099507878),(1493,9150639008433576607804),(1494,9150287705671201398812),(1495,9150566928848098377817),(1496,224308023312483),(1498,108203325485547936780050479),(1502,1499200),(1503,8121131123),(1506,8486321976872633163830),(1508,1035913683047817277),(1509,128653464543262),(1510,120960977551517),(1512,1657391190574424112),(1513,13651707627107141738546),(1514,113648177664750485791768606),(1521,100615918420001),(1522,35737886384160),(1523,1540279456911474719),(1526,1049459124130234482),(1527,129207784415402),(1532,1008921775722152029),(1535,7600878300365559554063),(1541,1058466322848104590),(1542,108202698242195238399959087),(1545,96768432914478),(1552,53332421509152),(1558,103371422700298190545748056),(1560,127006882013353),(1569,1099002568590942322),(1577,1040432131317530791),(1579,103372308143979643743690822),(1583,284758549830683712087677796358),(1589,120410953048178),(1593,126456051392551),(1600,544998783407841367),(1601,7785373773),(1604,1017933376915914866),(1606,9150625516330956423214),(1607,1441187618913378336),(1610,311),(1611,292766964819165209),(1613,127005875372078),(1616,123155906789409),(1617,9150593986729276547159),(1619,222657614946376),(1622,1824008982013550664),(1626,7261682063566002567025611843829807),(1634,63228026224727),(1648,123151476981792),(1654,14429904920),(1655,1823983689688825871),(1656,1445708812874547232),(1657,123155772538913),(1659,8265123215508592926751),(1663,111834161457776018038775858),(1665,8265105228602035347534),(1668,65893541421349664530628668),(1669,27504981055796855435386886),(1673,14630527069),(1674,96768433111086),(1675,927827290380312637),(1676,108202661326189092844003375),(1677,63229100089386),(1680,10469515325),(1681,1013430876934242385),(1684,32342344752912631238877216),(1685,13825220689),(1694,119853277708320),(1697,16644833463),(1698,25390246441291430295126031),(1702,29319845682384428492775456),(1708,12027736552154121953286),(1710,3579087224651779645480),(1713,93469629595694),(1722,128656685768782),(1726,1053962166686457949),(1749,927827291655610446),(1752,14020579451587936239676),(1756,1058472371437617359),(1766,1841998088198307855),(1770,1819482840048721960),(1772,14564311239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ac37688c104cd 0xe246ba8aae82d7 0x30842278301070e 0x199c2b786ef13e2) (w 0xc9c0b583150d86 0x1740078017025a 0x146378805d00a2 0x35f41cb405d9a86)) (q (w 0x112c37a412d8f0e 0x156c0d4416b897a 0xc841c586e9000e 0x308468d88d31426) (w 0xc54361844f127a 0x12c4250868d0cfa 0xa1403b80bc800f 0x74406781a98296))) (q (q (w 0xe842278d1b11a6 0x1a941af8007110e 0x5ac05f86ef0092 0x20dc0c78978800f) (w 0x284c57882970ab6 0x113c610851311a6 0x1bbc0b580070eee 0xc5431086950d86)) (q (w 0x1fbc2b780bf0936 0x1e007805100ba 0x69c083824b03f9 0x1bc20b5c06b02ba) (w 0x264c3c94007800e 0x194c3d4879b0f0e 0x25ec062418f893e 0xf646ba81290d8a)))) (q (q (q (w 0x12c416d83150d2a 0x4b406f84a10d1a 0x1e12062c3150cce 0xc9c06f80c50706) (w 0x36c40d482c4818b 0x1e242a0812903a2 0x8f4465412d8efe 0x12341cb8acb0582)) (q (w 0x1a9409683870ff2 0x199c36186430cba 0x124062818f01be 0x3c1938315093e) (w 0x31625e844b000e 0xc8c25882e302e9 0xb7c1d0867281bf 0x1a8c350863b0dc2))) (q (q (w 0x1a3406f412d8a2e 0x127c11e84a10c86 0x1e843cb87a30f06 0x1c09680c50e6e) (w 0x2fc00784bd0896 0xb44aa400780a2 0x1dcc06382bb018b 0x18842e586cf0e6a)) (q (w 0x1a6c1cb86710cd2 0x99436f8077050a 0x2fc35d81d302de 0xea2063c0e30302) (w 0x1dc142869b08c6 0x2340e1816f04ca 0x31c25d81150736 0x1440038181001e))))) (q (q (q (q (w 0xaec0628b16818f 0xa1436786190b8a 0x5bc13286df00ee 0x31607186bb03a6) (w 0x5fc0e182030cad 0x454083839b02ba 0x31425d87a30272 0x31c39b87970eea)) (q (w 0x60403580bf001e 0x3e028805d000e 0x3c2de8093023d 0x2fc02e806b000e) (w 0x2444377400780a2 0x1e1168006801f 0x110a028c25d0299 0x2a3202ec4670762))) (q (q (w 0x11ac4ba8b270202 0x16740aa801d088a 0x68c04680d9047e 0x24fc2a740c5800e) (w 0x37e4ea821a818f 0x1cea08ac4bd0895 0x1e6a08fc7391a36 0x1a096c7991a36)) (q (w 0x6640d2414d8b3a 0x45404686f900da 0x39c0634115829a 0x1b9400586e082bb) (w 0x234005c0d903a2 0x3d417b84ac82eb 0x36006805b082a 0x1bb437083e30dd1)))) (q (q (q (w 0x2c9c26186e5001a 0x152c2ce8175014e 0x1c0b3802d0896 0xa1406c86f9018a) (w 0x3608a808d0176 0x2f4411e8171027d 0x1dbc04085131272 0xae43b987770ef2)) (q (w 0x167418a86950c2e 0x1c05d82850dca 0x31400686e1002e 0x1bca006c08d0df2) (w 0x32040c6f51a36 0x28da006c6e109da 0x31c05c40a792ae 0x19f411980a68173))) (q (q (w 0x1b9401584a10872 0x23dc257859d03a2 0x1be40b381d3002e 0x49a053c00d000e) (w 0x1c053859d0126 0x24343c240a7801a 0x8cc02b8bd50f32 0x1b9428b806d0112)) (q (w 0x128434683150d66 0x1b604b812680af 0x53403680570925 0x29c00b800d00e6) (w 0x32240e880de802f 0x534062849b0c0a 0x12ec00686e50056 0x113202bc017014e)))))) (q (q (q (q (q (w 0xb464481d10166 0x126c30286e11186 0x1dc0a68127012e 0x29c25d801700ae) (w 0x36006802b0dca 0x1ea200bc3e10dc1 0x4b40948993121a 0x1c2cc800c80af)) (q (w 0x1664003400d845a 0x59c23c81c2814f 0x1cc2059c6bb001a 0x14840da88490d8a) (w 0x24c0b78127050a 0x3405f88f3097a 0x2ce05980770d76 0x2eac42481b50225))) (q (q (w 0xd7c0c080bf050a 0x316059800d0346 0x26dc063c24119d9 0x1c2cc80c481bf) (w 0x89c12881ba818b 0x2fc0738107023a 0x39c01f815481cf 0x10640d180a101f2)) (q (w 0x31600680c50dc2 0x2ec14280df0dd1 0x2fc015808d0df2 0x740aa40df801a) (w 0x37c04681c31432 0x2cc04040df801a 0x268c0ae40818296 0x3404080e303ce)))) (q (q (q (w 0x1bb2040c0b30976 0x3d60e880e797a6 0xac0638199136d 0x128434680890df2) (w 0x362063c0bf0386 0x12435280c701ea 0x31406f80810386 0x1c2cc800d0166)) (q (w 0x304a040c09f000f 0x2eac42481b5004a 0x2f22012c49f0b92 0xdf416b8ac5113a) (w 0x8404989770856 0x3405f8947036a 0x92010c1090df2 0x1c03b80bf00ea))) (q (q (w 0x1d6046800d0166 0x1c03a802b05f1 0x24c00340c5801a 0x1d437080d50dbe) (w 0x2fc04080c50112 0x2cc00684a10d1a 0xbe4015802480eb 0x1dc05f84c30042)) (q (w 0xc5434a808d000e 0x3405984a10cfa 0x9646e80aa8043 0x74401284ed000d) (w 0x124a012c0b300ea 0x145c036820711ca 0x74401080250056 0x12433e86a500ea))))) (q (q (q (q (w 0x1c00680bf0942 0x38c4d180b8800f 0x2cc25d800d000e 0x362003c0a7011a) (w 0x8946b14021811a 0x3404680210076 0x1e0038099000e 0x194c3768405078d)) (q (w 0x1844377400d893e 0x275421b402585ae 0x2ec0c2800a8077 0x140c4a9400b811a) (w 0x2c0838b15036a 0x1c03980210122 0xac030400b811a 0x24343b7400b8016))) (q (q (w 0x8639887790ee6 0x1b1439a84571221 0x8ec005406d8dbe 0x130c4ae837a80eb) (w 0x2060e2821102d2 0x251c0c280191565 0x1d4049880a8113 0x149c64d400b8016)) (q (w 0x34c4244075991a 0x167c45c8b45095a 0x30c46ec801d0266 0x2ec1428185020e) (w 0x345449481b5177a 0x54c35d84c3017e 0x2c19a8075097e 0x1aec09181e9000e)))) (q (q (q (w 0x1c0058075097e 0x38c046812280eb 0x2e003800b00ea 0x1bb202dc34f00b5) (w 0x20202dc05b00da 0x1b6039808d0112 0x27c03684bf00b5 0x1cc03b80070126)) (q (w 0x1dc36281d880b7 0x1cc02d809f0b32 0x166c1c9405b8016 0xd7202dc05b0016) (w 0x161c4a48a6b0fbe 0xe7c27784210a8e 0x3e40c9852308b6 0xe54008801d0176))) (q (q (w 0x55406c803f0b32 0x152c50e406d800e 0x1c15483eb05aa 0x2adc16a407394d6) (w 0xd7403984d105e2 0x345403080070fbe 0x1b41558b270316 0xfc00e8011072a)) (q (w 0xffc005859b0b32 0x2340aa80bb01b2 0x1ba01fc05b000e 0x1c00580610032) (w 0xa6443e4061807e 0x80c37886e906b2 0x1b7c4a381b5167a 0x2c2cd85990126))))))) (q (q (q (q (q (q (w 0x207c030808d007e 0xfe005859b0b32 0x18601f808d047d 0x91c41f82bb0ee9) (w 0x161c23183ed0c32 0x358c0da8285099e 0x148408c820302be 0x24c046809f0032)) (q (w 0x4e4003859b0b32 0x1dc1cd85670122 0xfc1ff80610306 0x18602d80070016) (w 0x202c07b80a104b1 0xfc048856700c2 0x2c02d85990b36 0x71c0b08b26807f))) (q (q (w 0x20b202dc0bf03a6 0x345402d84bf0472 0x14040b581c300d6 0x2c19a81fd0496) (w 0x140400c803f000e 0xcd400581fd0496 0x1e1168007007e 0x16cc32183690f05)) (q (w 0x11445d7400b893e 0x662d98583175a 0x21445b78c730341 0x167400a403f8942) (w 0x20540a7802b06fa 0x30414280b71276 0x1c0a5803f03da 0x129200ac2010b36)))) (q (q (q (w 0x1bb43be875107ea 0x6744068140807f 0x1de202dc1bf1542 0x1ddc3be8751176a) (w 0x5cc5aa817680c3 0xa5c685879880d7 0x203402d814f0d8a 0x8ac30b82bd0fa2)) (q (w 0x6fc1f0802f17ca 0x16e2508851062a 0x3752036c0390f51 0x17cc36c828719de) (w 0x1ce08884a110a2 0x1cc03ac14b01b1 0x87c0e881dd03aa 0x16bc3bb8111043a))) (q (q (w 0x31cc00340738092 0x2a840e880748103 0x1b940398081043e 0x1242d784a110a2) (w 0x317a039c6e1000e 0x17bc271821f05ca 0x1de465a81111a36 0x5403940758eee)) (q (w 0x4444ea821c802b 0x862040c0490b5e 0x32b2044c0490b5e 0x294433a84e7077e) (w 0x146c25985310a5e 0x2394314853f0372 0x16bc18a86950aae 0x1bca046c0490d4a))))) (q (q (q (q (w 0x26c06081d10112 0x8fa044c007002a 0x16c37440918296 0x1c00a823f0296) (w 0x1ac550405b8112 0x6fc3e88811045e 0x1ce4398811100d7 0x540f9808900b6)) (q (w 0x128442883150c2e 0x14ba02dc4f7000e 0x16c372408989ba 0x24468d86f480b7) (w 0x16e00a805b0de6 0x672053c1110db1 0x1eb2055c4a110a2 0x7440da80a7011a))) (q (q (w 0x166c0ad80c10596 0x52c27b81f30136 0x34c00a8073047e 0x1ce003805b0dca) (w 0x15a046c09b0175 0x52c232811f1276 0x29a02bc105011a 0x1c00a86e50122)) (q (w 0xad403a408d8de6 0x19f43728517043a 0x23402485af0942 0x5402b86f30222) (w 0x16c37285170056 0x1c039849f0ca6 0x15e37084ed002b 0x54202dc3af079d)))) (q (q (q (w 0x3fa039c6431062 0x87203ac68301f6 0x107c003408d832e 0xcf4058850a8123) (w 0x29a46ac8be68137 0x1d43158cef074a 0x8bc11586530d2a 0x2f943e8849f062a)) (q (w 0x232053c7cf005e 0x126c43880b38c0a 0x2dbc00b40b991d6 0x2e43744017800e) (w 0x5c003806f0586 0x1ba205cc02d00ae 0x1bb4003835f014e 0x5c1f084c10172))) (q (q (w 0x78445540a780ae 0x1ae41f6850502f2 0x302c19680910086 0x28a205cc6c500ee) (w 0x1be43778c8104ae 0x1dc60580b90dda 0x130424f86c50b92 0x1c00b83e1005a)) (q (w 0x15c053859b09ee 0xdf40ca89ec8173 0x1a5428985d70a5e 0x114c43940c5862a) (w 0x28cc2738c830b42 0x1be45df86ef03ba 0xbc062814f01ce 0x12435283150d86)))))) (q (q (q (q (q (w 0x12fc04886f50b36 0x5c05383e10172 0x15e370800700ae 0x1b92048c37d1449) (w 0x3574107405780ae 0x26541c5803909d2 0x6fc5b888110fa2 0x126c310849f1062)) (q (w 0x29e28983150d2a 0x26c05d818b1689 0x26e097809f0162 0x27e129812103f9) (w 0xe205ccbbd00ad 0xc545f287d10d2a 0x1a063c787018b 0x39e37580df89d6))) (q (q (w 0x6dc023804511c9 0x1a9436283e1005e 0xbc0db40458092 0x6fc01c86f4808f) (w 0x1a542b78be50fa2 0x2ea07ac007062a 0x2a840a586df0126 0x8a414281fd0212)) (q (w 0x1c5f287d111de 0x126c2fb86210127 0x70205cc0570172 0x27c43cf40bb8676) (w 0x2e437c40fb8f4e 0x15c0038bbd008a 0xc6c50c40458dc2 0xac3ba8a9500af)))) (q (q (q (w 0x190c2cc80b980ee 0x41602288c3093e 0x14f41e183850791 0x16a42d586750966) (w 0x20c35289cb05c2 0x230c02483a1198a 0x1dbc5c181050ee6 0x13dc0228517000e)) (q (w 0xe9467f8a688107 0x424087800303ba 0x18ec4ed89e3033e 0x17dc24f86530b92) (w 0x145c02486a50936 0x35406e84290b32 0x166c2608083037e 0x14ba001c007008a))) (q (q (w 0x13642f384dd02b2 0x42408782d70b52 0xe8c055819f1396 0x18ec35089db0742) (w 0x127c32e86530b92 0xc5434a849b0bee 0x6fc00185990a2e 0x1b942cd808301ba)) (q (w 0x13dc00384c1008a 0x2e0c05c89e28007 0x127c32185c90ede 0x28f42828a188107) (w 0x81410f8a610212 0x8d403e80b703a2 0x1b9401580d3012e 0x1e0c05289e28173))))) (q (q (q (q (w 0x2e436f80d70f4e 0x127c2e480030106 0xc54361849b0c0a 0x2f3206bc007008a) (w 0x107423584ad0122 0x96c05287050e3a 0x1dbc5c1877d13c6 0x190c2e480d3000e)) (q (w 0x145c18a86c3093e 0x2943224091808a 0x2e4052c6df0df2 0x1b0c06b8a490122) (w 0xac24d83150c0a 0xc00380450dca 0xac01f87748123 0x145c3d98cf6807f))) (q (q (w 0x1dc1a681e48173 0x1a9424f85c913c6 0x85a06bc5170092 0x35c0e687810a82) (w 0x277a06bc0b70a2e 0x155c1d183f11906 0x1e0c3cb8c2d020b 0xfc05c80d70f4e)) (q (w 0x197432985c9001a 0xac28b8049093e 0x272c1c089de807f 0xfc41d083a30792) (w 0x2e0c3be84a50ee6 0x197432985c90ede 0x1e2a05cc049093e 0x2e206bc7810c66)))) (q (q (q (w 0x24401fc03f0b3a 0x11428b86e50056 0x10da048c003000e 0x1b9443481bf0026) (w 0x126c30280dd055a 0x36428284168027 0x272c05082d703da 0x11ac1cd8bcd040a)) (q (w 0x1b7c04b801304be 0xc003851701a6 0x2e6022809101aa 0x3431d81050d41) (w 0x1724156802b010e 0xf9424f865d0ca6 0x21e28b86e50092 0xc241b484491a45))) (q (q (w 0x272c17f82e112d2 0xd437783a10746 0x194c32185c901a6 0xfb4003849f0cba) (w 0x41628b804907ca 0x7540858ae50b1d 0x874641857b07e2 0x7343c0878b0872)) (q (w 0x21c08289c516fa 0x12430286b307ca 0xab405c849b062a 0x145c37280030122) (w 0xe00384c1008a 0x1f4048c0eb08c9 0xac5ab86e9014a 0x11400183150d86)))))))) (q (q (q (q (q (q (q (w 0x8428b407d800e 0x1f402280030b36 0x1b94015807d007e 0x8600380450a2e) (w 0xfe055814b0401 0x16642de89db012e 0x8406e82ad037e 0x4a03ec007008a)) (q (w 0x4e06a86df012e 0x11ac5e680230401 0x1f436f80970026 0x11401080d5000e) (w 0x18ec48686a08027 0xab428b86f50b32 0x320c2c7407d808a 0x4145be87811aea))) (q (q (w 0x8cc2ab821d0216 0x4c03e808708e6 0x126c3028021055a 0x145c37280070006) (w 0xc22001c4c1008a 0x277c4fe8029068e 0x1914003401385c2 0xe001801500ee)) (q (w 0x64a010cbe30089 0x2c6406082d71036 0x2f34472831b03a2 0x97c235877d0736) (w 0x20c0108599012e 0x127c02486430d4a 0x2fc00380450ede 0x27c2cf40218006)))) (q (q (q (w 0x6fc055814b03b6 0x37405f85bd13b6 0x1bac01a836880fb 0xf741f6813706fa) (w 0xc6c12f839b01a6 0x194c321846b179a 0x1f40938517093e 0xc05f80450042)) (q (w 0xfbc54f4021800e 0x1dbc28b8a5f0052 0x19d43308cc48053 0x155c64084b31906) (w 0x1dd42cc877d121a 0x2e0c3b983a30052 0x190c2e484c10ede 0x2fc24f865d0ca6))) (q (q (w 0x8428b80070006 0x9540fe4029808a 0x6fc0cf81090b3e 0x17dc05f80f713b6) (w 0xa42cc80dd0936 0x1f600380450006 0x2e5a041c57f0089 0xac06c81d10772)) (q (w 0x67c0a5810901fa 0x17dc3cf81bf0156 0x21e02486a50936 0x4c4b483c10611) (w 0x33144e582ff05c2 0xe8424f865d0c86 0x172426080870746 0x145c24f865d0ca6))))) (q (q (q (q (w 0x84014807d0106 0x4e3758045000e 0x4c01a80c301ad 0x145c003802100fa) (w 0x15a2009c4c1008a 0x18ec04b803500ae 0x145c01586a30b7a 0x2f8c0014021817e)) (q (w 0xf344b94029808a 0x97c2358a19076e 0x34c0108029012e 0x4c00180450056) (w 0xacc3794003800e 0x11400980030a2e 0x207c02240038dd6 0x860a780028027))) (q (q (w 0x230c1ef802d006d 0x163a014c49f0cba 0x1ec48840378562 0x145c67b869b0dbe) (w 0x1f605b813080af 0xb5c03e84bf082d 0x166c02b80bf001a 0x1c02280210056)) (q (w 0x115c06740578026 0x1aac36f83a100f6 0x1ee02280210a2e 0x52c03ec7b50155) (w 0x12bc2a181d101b2 0x30c20b80490d4a 0x272c16b802900ee 0x145c00386ef0742)))) (q (q (q (w 0xa602280030042 0x145c041c3a10775 0x74440d4087808a 0x27e25781070a86) (w 0x21c04f8c5309b5 0x1a9409880f90142 0xa437783a10092 0x11428b802100f6)) (q (w 0xd1c41380368053 0x2dc42898a33034a 0x1dcc3cf879b037e 0xde18a86c30d2a) (w 0x21c40083910c01 0x1c01484bf006e 0xc02b85990042 0x167402b4029808a))) (q (q (w 0x12f46dc40298052 0x2dc456240378056 0x20c30040578916 0xdc3da805706fa) (w 0xc00985990dde 0x1c01483150d2a 0x4e01080450a2e 0x1e643cb81b10f3d)) (q (w 0x1f145b18338806f 0xf0422a86390f42 0xb1449a854505fe 0x166c0068037198a) (w 0xac24f865d0ca6 0x145c05f86e51186 0x2fc00a80770b3a 0x1c01080290026)))))) (q (q (q (q (q (w 0x1b84001835f008a 0x8040a581248007 0x4e0f58002801b 0x1ba4298817b1ae9) (w 0x1ed418a86f10d2a 0x1c260856f167a 0x1c3da800d0026 0x363da800c802b)) (q (w 0x1f4468b83970f49 0x1a6c033849f1062 0x1c00a809d011e 0x24c37440158006) (w 0x5424d86210bee 0x12fc0128416802b 0x1e437681eb029e 0x560018015000e))) (q (q (w 0x1a010c0c50f45 0xc04c8015001a 0x2a840a580bc801b 0x8a40fe8109044a) (w 0x1c3e88be5050a 0x56374849b0bee 0x360018099001a 0xb437481bf007d)) (q (w 0x9600380d301a2 0x144004800d0006 0x1a006c00d0006 0x107c030402983e2) (w 0xdbc5f2403f897e 0x1ed42a4404580aa 0x1c030c6e900af 0x346a14067801a)))) (q (q (q (w 0x144012400d80ce 0xc004800d0006 0xb5c0a24009801a 0x3600384bf083e) (w 0x1bc436e8d130285 0x105c00340258df2 0x16e16f805a80a3 0x344033c01b0401)) (q (w 0x1ee069826080f3 0x20e00480bf0025 0x77c2248b3d19c1 0x24001813b0046) (w 0x21c2cd8024810f 0x96004800300aa 0x21e59e869b19c1 0x24600380910275))) (q (q (w 0x199c378859b06a5 0x9404886ed062a 0x22012c0090106 0x1bc4418807f0b36) (w 0xc02a81b3093e 0x23c043407f8012 0x960018025013a 0x2fc13080ef00bd)) (q (w 0x1fc01280090006 0x34405f8066804b 0x9406980090006 0x1dc00785168013) (w 0x2404e808f0d36 0x1df2004c003004a 0xa1401387d11a12 0xc00381cf03de))))) (q (q (q (q (w 0x13c2007c09b0026 0x1c00781af050a 0x22007c0090006 0x8c45f240138b32) (w 0x1b7437286e9004b 0x52c0c34027800e 0x1b7c08d80ed0f1e 0xa1410a8435052e)) (q (w 0x1304034407783f6 0x1bb4142824f00ee 0x1ed437487d112f2 0x126c2fb849f0ca6) (w 0x24013801500b2 0xfaa00ac0070006 0x3c0048413001a 0xfa006c0150082))) (q (q (w 0x12433d800d008a 0xc00a800f000e 0x10d45de400d80be 0x98407687b50dbe) (w 0xc0048015001a 0x3c403c400d800e 0x34001800900a6 0x262ce8008801b)) (q (w 0x2d1429282d30419 0x142c0c586e90616 0x2c4008801d00a6 0xc0a480d103d6) (w 0x3e004800d01a6 0x424289808909ad 0xb43da81910dea 0x4c0348c5705ae)))) (q (q (q (w 0x344015819b097e 0x127c329800301a6 0xc5434a849b0bee 0x3428b800f000e) (w 0x14c033400f8012 0x3406980d1001e 0x34c13080030012 0x2640018009001a)) (q (w 0x33400340038006 0x1c3a004c0030302 0x16bc003823100b6 0x2fba006c67b0ca2) (w 0xc25c81ad0162 0x1b840dd80e6801f 0x4e1d981628023 0x7bc00ac2850fa1))) (q (q (w 0x4437480070056 0x1160018000807f 0x1f2a02cc7d1000d 0x1ba402c805b81ca) (w 0x166008820b050a 0x2d8c118840b1541 0x52c02c870d0eae 0x1ba40088007048a)) (q (w 0x240c5e2886480b3 0x1c36e838707ee 0x240c3ab405f8dda 0x74429a805f0e1a) (w 0x16600386e900b2 0x340c07282090b75 0x1643c187070ea6 0x1ba4003809d008a))))))) (q (q (q (q (q (q (w 0x17e008803f0dda 0x19ac310800d1021 0x1c0d588390936 0x36374805b070e) (w 0x1d5c5b18231141d 0x1c374800d0e1a 0x1e0c681812a801b 0x1bb402f8001001a)) (q (w 0x60038003007e 0x249c2b28a991a99 0x2fb44ac82d50892 0xecc48d82d10626) (w 0xac0018007013a 0xac08b8810807f 0x8c40d5405b870e 0x34a4385405f8056))) (q (q (w 0xfc02d805f0e22 0x4378802b000e 0x247201fc0110dd2 0x16ec30e85b11a56) (w 0x1e0c38387530f0e 0x6fc0158001007e 0x34201fc0070dd2 0x740708147015a)) (q (w 0x246c18989590046 0x2c92011c09d0766 0xac1c3805b1842 0x96012870c80b7) (w 0x8c012805b0c45 0x6fc01f86990dca 0x1c37480110056 0xe1c0bd40238006)))) (q (q (q (w 0x6fc0104025837e 0x8401280c68043 0x1640064025837e 0x15bc35e80250982) (w 0x1bb400386e90002 0x18c3c3400d8046 0x1af4372800d0f06 0x400386e90006)) (q (w 0xdbc35e8be48003 0x637480070002 0x2006cc6b028d 0x14d403040018b32) (w 0x522000c001000e 0x540f34023850a 0x4404c80070006 0x70a00ac0010dd2))) (q (q (w 0xc2a012c00311fa 0x540698025011e 0x600886e90002 0x1ddc008c0310935) (w 0x60400387310ea2 0x56001800106be 0x1dcc012c0f30191 0x1c2a01fc7310eea)) (q (w 0x1c4213870d004a 0xb4001806503ae 0x16602183ed00de 0x1643aa80250ead) (w 0x75c038835f0302 0x1bc016800300ca 0x16ea012c04307da 0x1cb42e98737027a))))) (q (q (q (q (w 0xfc0df80250dfa 0x10c0eb802d07da 0x1c038806500de 0xc000835f0302) (w 0xc1188212804b 0x53c000403f800e 0xfbc28c8d4480b3 0xf84610823d0602)) (q (w 0x1c34385898d0066 0x1d5a01fc007007e 0xfc380875501b6 0x130437080b50dd2) (w 0x60401280590dda 0x96001800106be 0x130401280f50dd1 0x1c3a00ac015004b))) (q (q (w 0xbc0fb403f8022 0x325c1f086c50872 0xfc00180070462 0x6043728003000e) (w 0x9400a800306be 0xf8200ac6e10002 0x1c24d89790166 0xf8411e8046804b)) (q (w 0x16401287550eba 0x54374836f000e 0xc000835f0302 0x2ea00ac1bb0dc2) (w 0x3082012c0030972 0xc5ba844f015e 0x1dcc18a86c30d2a 0x9a01fc7790a26)))) (q (q (q (w 0x4001835f0302 0x11e64a83d4804f 0x400a807b004d 0x13ac01887848003) (w 0x5600380030936 0xbc0c685611149 0xf84362888f0f4e 0x43400380bf02f2)) (q (w 0x42cd859d0982 0x1c32013c003002e 0x1304086802702f2 0x5c000859b0b3a) (w 0x405f86e50dc2 0x1e844c68798802f 0x440034027821a 0xc637980118006))) (q (q (w 0x2fc37286e1002e 0x166c00040178002 0x6cc027801880b3 0xc00b80010026) (w 0x1c341ea87a6809f 0x1140438027009e 0x1c00980490b5e 0x16400080030366)) (q (w 0x28443864027802e 0x1418a801f0cce 0x5c0d980251332 0x9c3ca80010dda) (w 0x11c3d3402580b2 0xa92023c70d0f42 0x5c00086ed0366 0x9c0128047808e)))))) (q (q (q (q (q (w 0x5f2012c00700b2 0x1bd4020854d0aaa 0xc0d9869b0976 0xa145fc8914804f) (w 0x1bd404e800d0766 0x1bc459e8018801b 0x1b0c00b81b3001a 0x360018001062a)) (q (w 0xbcc130803d0951 0x6600b800d0086 0x3601280590019 0x12ec006826b004d) (w 0x5c02c80030032 0x101a006c001004a 0x26641b3870d046e 0x1618a8667000a))) (q (q (w 0x3ec107801f0e19 0x6cc002814f0d36 0x5c18a86670006 0x343ca80010dda) (w 0x164006804700b2 0x16740004005800e 0x42ce8004801b 0x19e4002c0011646)) (q (w 0x33ca00bc0010b3a 0x400280170366 0xc0094001801a 0x365ff83e0800b) (w 0x98a009c0730cfd 0x54006401788de 0xb22006c045000e 0x17a44ee866d02b2)))) (q (q (q (w 0x138c33a8677194e 0x6fc60684b709c2 0x1ccc08880131a32 0x1cc439687370e72) (w 0x143768045001a 0x1c21484f70006 0x118467888ee800b 0x88c0a78004801b)) (q (w 0x443bb40058006 0x373451f40138ea2 0x263411e83e10712 0x563ba87731842) (w 0xfcc1f7862d00e9 0x8bc115869510a6 0x2f943e8831502f2 0x78a00cc4c1037e))) (q (q (w 0xfcc1f78cef143e 0xf8411e822f0456 0x1c18a821302f2 0x1d200fc44f0006) (w 0x1ac08888c504ae 0x1a54428822f0456 0x2f943e885c90c2e 0x13dc24f83150942)) (q (w 0x1437280070ade 0x9637086e9008a 0x9e37080df0edd 0x107c00ac0150dd9) (w 0x1b840028007004e 0x9401480030972 0xa600887ac804f 0xf600980070f9e))))) (q (q (q (q (w 0x1f441c4845f0c5d 0x308420183fd17ca 0x1d5c3aa875d131a 0x17d40038013007a) (w 0x140038025004e 0x40413282aa800b 0x6b421280b10206 0x38c000800704aa)) (q (w 0x142cf800f0006 0x25400340058b32 0x1637280050dd2 0x5bc14286490dd1) (w 0x171c4288b4d0296 0x6045b6835f0012 0x1b8400387b50006 0x3e40f8005800a))) (q (q (w 0x4e00180b104c9 0x1bca012c599001d 0x1bac5b687b50e82 0xc44183837d0fb2) (w 0x107419b82d5026e 0x25c00b8bcd00ba 0x145c069800708d6 0x4009800f0dca)) (q (w 0x5e0018005024e 0x20400180b50de5 0x3c3728007002e 0x9400281270026) (w 0xc37b8312800b 0x14e4003400f812e 0x345c6d5847a8027 0x2141d980130f0e)))) (q (q (q (w 0x4e00380010006 0x65c42480191a2d 0x126c1f0802f02da 0xc00986ed09d6) (w 0xca009c0070ade 0x1c009801793de 0x277442440138982 0x5b417481970c6e)) (q (w 0x8bc045802f1396 0x126c1f083f307de 0x13ac5ae82130d8a 0x28c26084290006) (w 0x1c0108007012e 0x3c37684c10ade 0x2f24647400f8026 0x1c18a80110c2e))) (q (q (w 0x35d43404013801e 0x112418d80cb0c82 0x246c4ac82d70aaa 0xecc4278c430626) (w 0x147400380010836 0x1ea200cc0030976 0x1bb400887a1014e 0x1c00980970032)) (q (w 0x1b9400286e9001e 0x2e0c0c48358801f 0x1c000808514be 0x1dd43b9844f002a) (w 0x1e1a009c00f000e 0x13ac3e886950072 0x2140df831517ca 0x1c260856f0002))))))))) (q (q (q (q (q (q (w 0x1e6c192893c802b 0x59412b84b50b66 0x277407f86770c7a 0x5b40cb8849052e) (w 0x199c32885c9005e 0xf84117822b0d12 0x12424f849b09d6 0x1bb4109849d062a)) (q (w 0x1c2608003002a 0x1c0098017000a 0x4e260800f000a 0x563ba803f0eed) (w 0xc5434a801100d9 0x1c0df8be50fa2 0x3c009856f002a 0x3e37086e5000a))) (q (q (w 0x1e2c4e2808d0d2d 0x1242d784eb07c2 0x1c00780118dd2 0x10c0eb87dc8027) (w 0x5600080030026 0x5e3ba884d0ef9 0x5c37c82330425 0xc00380150dda)) (q (w 0x1dd200ac6e5001e 0x34f4378401796ea 0x54009804307da 0x1df41fa80168027) (w 0x7c65140178eea 0x21a4109401982f2 0x1bb400880170032 0x3c00180070026)))) (q (q (q (w 0xf82008c6e5002a 0xa41198697011a 0x1c02485af0dd2 0x1b84372800f0022) (w 0x264608008801f 0xd0a007c6e1001e 0x462c789dd1762 0x145c026857302f9)) (q (w 0x3e40f800e8027 0x1ba402b80158b32 0xd0420e4017800e 0x42c1be858f095a) (w 0x1be410e8b710a26 0xbbc3da89d50dea 0x12434a85af0dd2 0xc0698015062a))) (q (q (w 0x14003800f0002 0x10da00ac0170dca 0x247c26f88270022 0x1a545bd85990e7e) (w 0x127418a86c70d12 0x1cc439d8bcb037e 0x140018007002a 0x260048005801e)) (q (w 0x9940a5807d000d 0x1c01a8009024e 0x1b8400280030302 0x2614c87d0800b) (w 0x1ba400380230fa1 0x2436f400f800a 0x4003800f01d2 0x522007c0050dd2))))) (q (q (q (q (w 0x2cf45b8401181d2 0x1c18a86950dd2 0x3c03d80450dea 0x154002400f800a) (w 0xb454040158002 0x3400086df14e2 0x1bc461086ef000e 0x1ed400280150dda)) (q (w 0x3c59e86e9000e 0x3c00a852c801b 0x1b92006c005001a 0x1f44001889900c6) (w 0x440004015800e 0x5400487228023 0x1f441428011000e 0x1c00680050dd2))) (q (q (w 0x1d040478a648013 0x1ed452e86eb167a 0x145c372807b0de6 0x14003800901a6) (w 0x348421b4009801e 0xea006c6f90466 0x166400681af050a 0x1ba400386e50f6a)) (q (w 0x1402980050012 0x262cd80058002 0x4d4224831b0015 0x2dbc01583b312da) (w 0x2e0018b3d000e 0x2a52006c7bd0dd9 0x1bc437588af0096 0x1be4650849f0c86)))) (q (q (q (w 0x2400586ed001a 0x2e0038b6f167a 0x2c003853703b1 0x1bc45298036800f) (w 0x1c28b86e50df2 0x2fc59e80450012 0x55a003c00b000a 0x1bc437786eb089e)) (q (w 0x142cd86f50df2 0x142003c00b000e 0x3382005c005017e 0x7459e84450892) (w 0x14077809d01a2 0x3616e80070002 0x1be4007c1b10de5 0xbd400586f10b36))) (q (q (w 0x239c0fa854b059e 0x34400d801d048a 0x3bc00181b3013a 0x1b940158001000e) (w 0xe0068005017e 0x2cf437880090875 0x3428b80030d36 0xe00280070366)) (q (w 0x2a40214007829e 0x1bc41218d130006 0x2600380050b36 0x2fc37080310dc9) (w 0x27a2004c009000a 0x4c370821d0392 0xfd402684dd1a26 0x181437c86e50a2e)))))) (q (q (w 0x11437a86f10936 0x242cd80bf0006 0x1bc2003c007000a 0x166c37c8007001e) (w 0x1405f80090dca 0x40778260800f 0x16740038003000a 0xa)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h8 h31 h55 h56 h59 h61 h69 h72 h75 h95 h126 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u11 := (R u75 Z512 75)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u62 := (R (R (R Z3917 u8 8) u72 72) u126 126)
  have good : Claims4 f s2573931 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1316 82),Z2239,Z3575⟩,⟨Z630,(R Z1498 u125 125),(R u63 Z2388 63),Z3792⟩,⟨(R u82 Z906 82),(R u34 Z1810 34),(R (R Z2726 u55 55) u61 61),Z3923⟩,⟨(R u82 Z1107 82),(R u56 Z2014 56),(R u128 Z3109 128),Z4104⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),Z1369,Z2267,Z3619⟩,⟨(R Z667 u73 73),Z1532,(R Z2460 u64 64),Z3833⟩,⟨Z952,Z1860,(R (R (R Z2800 u114 114) u120 120) u126 126),Z3951⟩,⟨(R (R Z1155 u31 31) u55 55),Z2076,Z3317,Z4135⟩⟩,⟨⟨Z346,Z1413,(R Z2324 u111 111),Z3684⟩,⟨Z724,(R u128 Z1647 128),Z2594,Z3868⟩,⟨(R u82 Z1008 82),Z1905,(R (R Z2935 u59 59) u61 61),Z4017⟩,⟨(R u56 Z1197 56),(R u34 Z2128 34),Z3449,(R u56 Z1197 56)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z1447,(R u62 Z2345 62),Z3747⟩,⟨Z790,Z1764,(R u56 Z2653 56),(R (R Z3897 u8 8) u72 72)⟩,⟨(R u69 Z1057 69),Z1962,(R u62 Z2978 62),Z4053⟩,⟨(R Z1260 u17 17),(R (R Z2195 u11 11) u59 59),Z3506,(R Z1260 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1325 82),Z2247,Z3585⟩,⟨(R Z639 u5 5),Z1502,(R u63 Z2396 63),Z3803⟩,⟨Z917,(R u98 Z1827 98),(R (R Z2748 u119 119) u125 125),Z3929⟩,⟨(R u82 Z1119 82),(R u56 Z2025 56),(R u62 Z3194 62),Z4111⟩⟩,⟨⟨(R u69 Z281 69),Z1394,Z2276,Z3635⟩,⟨Z703,(R Z1548 u126 126),Z2479,Z3840⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z1877 u5 5) u33 33),(R u56 Z2872 56),Z3959⟩,⟨(R Z1176 u95 95),(R Z2088 u33 33),Z3325,Z4153⟩⟩,⟨⟨(R u1 Z426 1),Z1421,Z2329,Z3697⟩,⟨(R (R Z749 u11 11) u31 31),(R u128 Z1652 128),(R (R Z2619 u55 55) u59 59),Z3876⟩,⟨Z1021,(R u34 Z1917 34),Z2948,Z4029⟩,⟨(R (R Z1231 u72 72) u120 120),(R u98 Z2148 98),Z3465,(R (R Z1231 u72 72) u120 120)⟩⟩,⟨⟨(R u75 Z595 75),Z1464,Z2357,Z3759⟩,⟨Z804,(R Z1769 u33 33),(R u56 Z2665 56),(R (R Z3903 u8 8) u72 72)⟩,⟨(R u69 Z1065 69),(R Z1982 u55 55),(R (R Z3012 u114 114) u126 126),Z4059⟩,⟨Z1274,(R u75 Z2211 75),Z3525,Z1274⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R u82 Z1334 82),Z2254,Z3591⟩,⟨Z648,(R u62 Z1509 62),(R u63 Z2402 63),Z3809⟩,⟨Z935,(R u98 Z1837 98),Z2753,Z3935⟩,⟨Z1129,Z2042,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4118⟩⟩,⟨⟨Z318,Z1400,Z2283,Z3642⟩,⟨Z715,Z1618,Z2499,Z3854⟩,⟨(R u18 Z981 18),Z1886,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3966⟩,⟨(R (R Z1180 u95 95) u119 119),Z2096,Z3335,Z4160⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1428,Z2333,Z3719⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1736 98),Z2636,Z3881⟩,⟨Z1032,(R u98 Z1937 98),(R (R Z2961 u123 123) u125 125),Z4035⟩,⟨Z1235,(R u98 Z2157 98),Z3489,Z1235⟩⟩,⟨⟨(R u75 Z600 75),(R (R Z1473 u31 31) u61 61),Z2368,Z3764⟩,⟨Z810,Z1780,Z2683,(R (R Z3909 u8 8) u72 72)⟩,⟨(R u18 Z1077 18),Z1991,Z3085,Z4068⟩,⟨(R (R Z1287 u73 73) u81 81),Z2226,Z3539,(R (R Z1287 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R (R Z1363 u31 31) u59 59),Z2258,Z3615⟩,⟨(R u69 Z658 69),(R u62 Z1516 62),Z2450,Z3828⟩,⟨(R Z940 u17 17),Z1850,(R u62 (R u56 Z2767 56) 62),Z3944⟩,⟨Z1141,(R (R Z2063 u72 72) u120 120),(R u128 (R u127 Z3296 127) 128),Z4127⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z1406,(R Z2300 u61 61),Z3661⟩,⟨Z720,(R (R Z1629 u31 31) u64 64),Z2525,Z3861⟩,⟨(R u82 Z998 82),(R u69 Z1893 69),Z2922,Z3975⟩,⟨(R u56 Z1186 56),(R (R Z2115 u73 73) u97 97),Z3376,(R u56 Z1186 56)⟩⟩,⟨⟨(R u75 Z557 75),Z1436,(R u62 Z2341 62),Z3735⟩,⟨Z783,Z1751,(R (R Z2645 u119 119) u123 123),Z3885⟩,⟨(R (R Z1048 u5 5) u17 17),(R u98 Z1949 98),Z2969,Z4044⟩,⟨Z1247,Z2170,Z3496,Z1247⟩⟩,⟨⟨Z621,(R Z1494 u95 95),(R Z2379 u126 126),Z3784⟩,⟨(R Z829 u72 72),(R (R Z1796 u67 67) u97 97),Z2710,(R (R Z3916 u8 8) u72 72)⟩,⟨(R u18 Z1089 18),(R (R Z2009 u111 111) u119 119),(R (R Z3092 u59 59) u64 64),Z4074⟩,⟨(R u18 Z1297 18),Z2231,Z3553,(R u18 Z1297 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R u82 Z1319 82),Z2240,Z3578⟩,⟨Z631,(R (R Z1499 u95 95) u125 125),(R u63 Z2390 63),Z3799⟩,⟨(R u82 Z907 82),(R u34 Z1811 34),Z2736,Z3924⟩,⟨(R u82 Z1109 82),Z2016,(R u128 Z3110 128),Z4105⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R u75 Z1370 75),Z2269,Z3620⟩,⟨Z671,Z1534,(R u128 Z2473 128),Z3835⟩,⟨Z961,Z1866,(R (R (R Z2801 u114 114) u120 120) u126 126),Z3952⟩,⟨Z1156,Z2077,Z3318,Z4136⟩⟩,⟨⟨(R (R Z351 u67 67) u72 72),Z1415,(R (R Z2325 u111 111) u125 125),Z3686⟩,⟨Z726,(R u128 Z1648 128),Z2598,Z3873⟩,⟨(R u82 Z1009 82),(R u34 Z1906 34),(R (R Z2938 u59 59) u61 61),Z4022⟩,⟨(R u56 Z1200 56),(R u34 Z2131 34),Z3460,(R u56 Z1200 56)⟩⟩,⟨⟨Z565,Z1452,(R u62 Z2348 62),Z3749⟩,⟨Z793,Z1765,(R u56 Z2654 56),(R (R Z3900 u8 8) u72 72)⟩,⟨Z1058,Z1965,(R Z2989 u50 50),Z4054⟩,⟨Z1262,(R (R Z2196 u11 11) u59 59),Z3517,Z1262⟩⟩⟩,⟨⟨⟨Z187,(R u82 Z1329 82),Z2250,Z3586⟩,⟨(R Z643 u5 5),Z1503,(R u63 Z2398 63),Z3805⟩,⟨Z922,(R u98 Z1828 98),(R (R Z2750 u119 119) u125 125),Z3930⟩,⟨(R u82 Z1120 82),(R u56 Z2028 56),(R u62 Z3195 62),Z4112⟩⟩,⟨⟨(R u69 Z282 69),Z1395,Z2277,Z3637⟩,⟨Z707,(R Z1552 u126 126),(R u128 Z2481 128),Z3841⟩,⟨(R (R Z969 u67 67) u81 81),Z1880,(R u56 Z2875 56),Z3963⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2089 u33 33),Z3327,Z4155⟩⟩,⟨⟨Z497,Z1424,Z2330,Z3706⟩,⟨(R (R Z750 u11 11) u31 31),(R Z1653 u95 95),(R (R Z2620 u55 55) u59 59),Z3877⟩,⟨Z1023,(R u34 Z1922 34),Z2958,Z4031⟩,⟨(R (R Z1232 u72 72) u120 120),(R u98 Z2151 98),Z3467,(R (R Z1232 u72 72) u120 120)⟩⟩,⟨⟨(R u75 Z596 75),(R (R Z1469 u31 31) u61 61),Z2359,Z3760⟩,⟨Z806,(R Z1770 u33 33),(R Z2671 u50 50),(R (R Z3906 u8 8) u72 72)⟩,⟨(R u69 Z1069 69),(R Z1983 u55 55),(R (R Z3016 u114 114) u126 126),Z4060⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R Z2217 u111 111) u123 123),Z3527,(R (R Z1282 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z1337,Z2255,Z3596⟩,⟨(R u69 Z652 69),(R u62 Z1510 62),Z2435,Z3823⟩,⟨Z936,(R u98 Z1838 98),(R u62 (R u56 Z2755 56) 62),Z3937⟩,⟨Z1130,(R (R Z2060 u72 72) u120 120),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4119⟩⟩,⟨⟨Z319,Z1401,Z2285,Z3644⟩,⟨Z716,Z1620,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3858⟩,⟨(R u18 Z983 18),(R u69 Z1887 69),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3969⟩,⟨(R (R Z1181 u95 95) u119 119),Z2102,Z3337,Z4165⟩⟩,⟨⟨(R u75 Z544 75),Z1429,(R u62 Z2335 62),Z3722⟩,⟨Z777,(R u98 Z1739 98),(R (R Z2641 u119 119) u123 123),Z3882⟩,⟨Z1038,(R u98 Z1942 98),(R (R Z2964 u123 123) u125 125),Z4038⟩,⟨Z1236,(R u98 Z2160 98),Z3491,Z1236⟩⟩,⟨⟨(R u75 Z601 75),Z1478,Z2370,Z3765⟩,⟨Z815,Z1789,(R (R Z2694 u114 114) u120 120),(R (R Z3912 u8 8) u72 72)⟩,⟨(R u18 Z1081 18),(R (R Z2005 u111 111) u119 119),Z3086,Z4069⟩,⟨Z1288,Z2228,Z3540,Z1288⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R (R (R Z1364 u11 11) u31 31) u59 59),Z2259,Z3616⟩,⟨(R u69 Z659 69),Z1527,(R Z2456 u64 64),Z3829⟩,⟨(R Z941 u17 17),Z1852,(R u62 (R u56 Z2768 56) 62),Z3945⟩,⟨(R (R Z1151 u31 31) u55 55),Z2064,(R u128 (R u127 Z3297 127) 128),Z4128⟩⟩,⟨⟨(R u69 Z340 69),Z1407,(R Z2302 u61 61),Z3665⟩,⟨Z721,(R (R Z1630 u31 31) u64 64),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3862⟩,⟨(R u82 Z999 82),(R u69 Z1894 69),Z2932,Z3976⟩,⟨Z1187,(R (R Z2116 u73 73) u97 97),Z3384,Z1187⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z1437,Z2342,Z3738⟩,⟨Z784,Z1752,(R (R Z2646 u119 119) u123 123),Z3886⟩,⟨Z1051,(R u98 Z1950 98),(R u62 Z2971 62),Z4045⟩,⟨Z1248,Z2172,Z3498,Z1248⟩⟩,⟨⟨Z622,(R (R Z1495 u95 95) u125 125),(R Z2380 u126 126),Z3787⟩,⟨(R u18 Z890 18),Z1799,(R (R Z2721 u55 55) u61 61),Z3918⟩,⟨(R u18 Z1094 18),(R (R Z2010 u111 111) u119 119),(R (R Z3093 u59 59) u64 64),Z4076⟩,⟨(R u18 Z1299 18),Z2233,Z3560,(R u18 Z1299 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u82 Z1322 82),Z2241,Z3579⟩,⟨Z634,Z1500,(R u63 Z2392 63),Z3800⟩,⟨(R u82 Z910 82),(R u34 Z1813 34),Z2745,Z3925⟩,⟨(R u82 Z1113 82),(R u56 Z2017 56),(R u128 Z3115 128),Z4108⟩⟩,⟨⟨(R u69 Z244 69),(R u75 Z1381 75),Z2270,Z3632⟩,⟨Z674,Z1538,(R u128 Z2475 128),Z3837⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z1874 u5 5) u33 33),(R (R (R Z2805 u114 114) u120 120) u126 126),Z3955⟩,⟨Z1161,Z2080,Z3319,Z4138⟩⟩,⟨⟨(R u1 Z423 1),Z1418,(R (R Z2326 u111 111) u125 125),Z3688⟩,⟨(R (R Z747 u11 11) u31 31),(R u128 Z1650 128),(R (R Z2615 u55 55) u59 59),Z3874⟩,⟨(R u82 Z1011 82),(R u34 Z1910 34),Z2946,Z4024⟩,⟨Z1210,(R u34 Z2134 34),Z3462,Z1210⟩⟩,⟨⟨(R u75 Z593 75),Z1453,Z2351,Z3756⟩,⟨Z796,Z1766,Z2656,(R (R Z3901 u8 8) u72 72)⟩,⟨(R u69 Z1063 69),Z1971,Z2994,Z4055⟩,⟨Z1265,(R u75 Z2200 75),Z3521,Z1265⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u82 Z1331 82),Z2252,Z3587⟩,⟨(R u69 Z646 69),(R u62 Z1504 62),(R u63 Z2399 63),Z3806⟩,⟨Z926,(R u98 Z1829 98),(R Z2751 u125 125),Z3931⟩,⟨(R u82 Z1121 82),(R Z2033 u8 8),(R u62 Z3196 62),Z4114⟩⟩,⟨⟨Z300,Z1398,Z2278,Z3639⟩,⟨Z713,Z1606,(R Z2483 u111 111),Z3848⟩,⟨Z970,Z1881,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3964⟩,⟨(R Z1178 u119 119),Z2091,Z3328,Z4156⟩⟩,⟨⟨Z498,Z1425,Z2331,Z3716⟩,⟨(R u75 Z751 75),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2623,Z3879⟩,⟨Z1025,(R u98 Z1932 98),(R (R Z2959 u123 123) u125 125),Z4032⟩,⟨(R (R Z1233 u72 72) u120 120),(R u98 Z2152 98),Z3471,(R (R Z1233 u72 72) u120 120)⟩⟩,⟨⟨(R u75 Z598 75),(R (R Z1470 u31 31) u61 61),Z2362,Z3762⟩,⟨Z807,Z1777,Z2681,(R (R Z3907 u8 8) u72 72)⟩,⟨(R Z1071 u81 81),(R Z1984 u55 55),(R (R Z3017 u114 114) u126 126),Z4063⟩,⟨(R (R Z1285 u73 73) u81 81),Z2223,Z3536,(R (R Z1285 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z1341,Z2256,Z3613⟩,⟨(R u69 Z653 69),(R u62 Z1513 62),Z2446,Z3826⟩,⟨Z937,(R u98 Z1839 98),(R u56 Z2757 56),Z3938⟩,⟨Z1132,(R (R Z2061 u72 72) u120 120),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4122⟩⟩,⟨⟨Z320,Z1403,(R Z2297 u61 61),Z3649⟩,⟨Z718,Z1623,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3859⟩,⟨(R u18 Z985 18),(R u69 Z1888 69),Z2912,Z3971⟩,⟨Z1182,(R (R Z2112 u73 73) u97 97),Z3339,Z1182⟩⟩,⟨⟨(R u75 Z545 75),Z1430,(R u62 Z2337 62),Z3726⟩,⟨Z780,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2642 u119 119) u123 123),Z3883⟩,⟨(R (R Z1044 u5 5) u17 17),(R u98 Z1943 98),Z2965,Z4040⟩,⟨Z1239,(R u98 Z2161 98),Z3493,Z1239⟩⟩,⟨⟨Z617,Z1479,(R Z2376 u126 126),Z3773⟩,⟨Z816,(R (R Z1794 u67 67) u97 97),(R (R Z2699 u114 114) u120 120),(R (R Z3913 u8 8) u72 72)⟩,⟨(R u18 Z1083 18),(R Z2006 u111 111),Z3087,Z4070⟩,⟨(R u18 Z1290 18),Z2229,Z3542,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R (R (R Z1366 u11 11) u31 31) u59 59),Z2262,Z3617⟩,⟨Z660,Z1528,(R Z2458 u64 64),Z3830⟩,⟨Z948,Z1854,(R u62 Z2773 62),Z3946⟩,⟨(R (R Z1153 u31 31) u55 55),Z2065,(R u128 (R u127 Z3300 127) 128),Z4130⟩⟩,⟨⟨(R u69 Z341 69),Z1411,Z2307,Z3670⟩,⟨Z722,(R (R Z1631 u31 31) u64 64),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3864⟩,⟨(R u82 Z1000 82),(R u69 Z1898 69),(R (R Z2933 u59 59) u61 61),Z3978⟩,⟨(R u56 Z1189 56),(R u34 Z2119 34),Z3385,(R u56 Z1189 56)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z1440,(R u62 Z2343 62),Z3739⟩,⟨Z787,Z1754,Z2647,(R (R Z3895 u8 8) u72 72)⟩,⟨(R u69 Z1052 69),Z1955,(R u62 Z2972 62),Z4048⟩,⟨Z1251,(R Z2191 u59 59),Z3500,Z1251⟩⟩,⟨⟨Z624,(R (R Z1496 u95 95) u125 125),(R Z2381 u126 126),Z3789⟩,⟨(R u18 Z894 18),(R u34 Z1800 34),(R (R Z2722 u55 55) u61 61),Z3919⟩,⟨Z1100,Z2011,(R (R Z3094 u59 59) u64 64),Z4077⟩,⟨(R u18 Z1303 18),Z2235,Z3572,(R u18 Z1303 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R u82 Z1323 82),Z2242,Z3582⟩,⟨Z637,Z1501,(R u63 Z2394 63),Z3801⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1826 98),(R (R Z2747 u119 119) u125 125),Z3928⟩,⟨(R u82 Z1115 82),(R u56 Z2019 56),(R Z3121 u123 123),Z4109⟩⟩,⟨⟨(R (R (R Z269 u2 2) u5 5) u8 8),(R (R Z1389 u95 95) u123 123),Z2275,Z3633⟩,⟨Z675,Z1540,(R u128 Z2477 128),Z3839⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z1875 u5 5) u33 33),(R u56 Z2871 56),Z3956⟩,⟨Z1167,(R Z2086 u33 33),Z3321,Z4139⟩⟩,⟨⟨(R u1 Z424 1),Z1420,(R (R Z2328 u111 111) u125 125),Z3691⟩,⟨(R Z748 u31 31),(R u128 Z1651 128),(R (R Z2616 u55 55) u59 59),Z3875⟩,⟨(R u82 Z1012 82),(R u34 Z1916 34),Z2947,Z4028⟩,⟨Z1213,(R u98 Z2145 98),Z3464,Z1213⟩⟩,⟨⟨(R u75 Z594 75),Z1455,Z2356,Z3758⟩,⟨(R Z798 u8 8),(R Z1768 u33 33),(R u56 Z2664 56),(R (R Z3902 u8 8) u72 72)⟩,⟨Z1064,(R Z1979 u55 55),Z2995,Z4056⟩,⟨Z1268,(R u75 Z2205 75),Z3524,Z1268⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u82 Z1332 82),Z2253,Z3589⟩,⟨Z647,(R u62 Z1507 62),(R u63 Z2401 63),Z3808⟩,⟨Z934,(R u98 Z1836 98),(R (R Z2752 u119 119) u125 125),Z3934⟩,⟨Z1126,Z2039,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4115⟩⟩,⟨⟨Z317,Z1399,Z2281,Z3641⟩,⟨Z714,Z1617,Z2488,Z3849⟩,⟨(R u18 Z972 18),(R u69 Z1882 69),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3965⟩,⟨(R (R Z1179 u95 95) u119 119),Z2093,Z3333,Z4159⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1426,(R u62 Z2332 62),Z3718⟩,⟨(R u75 Z755 75),(R u98 Z1735 98),Z2624,Z3880⟩,⟨Z1027,(R u98 Z1936 98),(R (R Z2960 u123 123) u125 125),Z4034⟩,⟨(R (R Z1234 u72 72) u120 120),(R u98 Z2154 98),Z3488,(R (R Z1234 u72 72) u120 120)⟩⟩,⟨⟨(R u75 Z599 75),(R (R Z1471 u31 31) u61 61),Z2364,Z3763⟩,⟨Z809,Z1778,Z2682,(R (R Z3908 u8 8) u72 72)⟩,⟨Z1076,Z1985,Z3071,Z4067⟩,⟨(R (R Z1286 u73 73) u81 81),Z2224,Z3538,(R (R Z1286 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z1343,Z2257,Z3614⟩,⟨Z654,(R u62 Z1515 62),Z2448,Z3827⟩,⟨(R Z938 u17 17),(R u98 Z1841 98),(R u62 Z2762 62),Z3940⟩,⟨Z1135,(R (R Z2062 u72 72) u120 120),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4124⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z1404,(R Z2299 u61 61),Z3651⟩,⟨Z719,(R (R Z1628 u31 31) u64 64),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3860⟩,⟨(R u82 Z997 82),Z1892,Z2921,Z3972⟩,⟨Z1184,(R (R Z2114 u73 73) u97 97),Z3341,Z1184⟩⟩,⟨⟨(R u75 Z548 75),Z1432,(R u62 Z2339 62),Z3733⟩,⟨Z781,Z1746,(R Z2644 u123 123),Z3884⟩,⟨(R (R Z1046 u5 5) u17 17),(R u98 Z1948 98),(R u62 Z2966 62),Z4041⟩,⟨Z1242,(R u98 Z2163 98),Z3495,Z1242⟩⟩,⟨⟨Z618,Z1490,(R Z2378 u126 126),Z3774⟩,⟨(R Z825 u72 72),(R (R Z1795 u67 67) u97 97),Z2700,(R (R Z3915 u8 8) u72 72)⟩,⟨(R u18 Z1087 18),(R (R Z2008 u111 111) u119 119),Z3091,Z4073⟩,⟨(R u18 Z1293 18),Z2230,Z3543,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R (R (R Z1367 u11 11) u31 31) u59 59),Z2265,Z3618⟩,⟨(R u69 Z664 69),Z1529,(R Z2459 u64 64),Z3831⟩,⟨Z950,Z1855,Z2789,Z3949⟩,⟨(R (R Z1154 u31 31) u55 55),Z2067,(R u128 (R (R Z3316 u120 120) u126 126) 128),Z4131⟩⟩,⟨⟨(R u69 Z342 69),Z1412,(R (R Z2323 u111 111) u125 125),Z3680⟩,⟨Z723,(R u128 Z1645 128),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3866⟩,⟨(R u82 Z1007 82),(R Z1899 u97 97),(R (R Z2934 u59 59) u61 61),Z3979⟩,⟨(R u56 Z1191 56),(R u34 Z2122 34),Z3445,(R u56 Z1191 56)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z1441,Z2344,Z3745⟩,⟨Z789,Z1763,(R u56 Z2652 56),(R (R Z3896 u8 8) u72 72)⟩,⟨Z1053,Z1958,(R u62 Z2977 62),Z4050⟩,⟨(R Z1259 u17 17),(R (R Z2193 u11 11) u59 59),Z3505,(R Z1259 u17 17)⟩⟩,⟨⟨Z628,(R (R Z1497 u95 95) u125 125),(R u63 Z2385 63),Z3791⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1801 34),(R (R Z2724 u55 55) u61 61),Z3922⟩,⟨(R u82 Z1103 82),Z2013,(R (R Z3096 u59 59) u64 64),Z4103⟩,⟨(R u18 Z1306 18),Z2236,Z3574,(R u18 Z1306 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
